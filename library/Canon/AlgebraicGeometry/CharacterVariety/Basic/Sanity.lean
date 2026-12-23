import Canon.AlgebraicGeometry.CharacterVariety.Basic
import Canon.AlgebraicGeometry.CharacterVariety.Basic.Widening.Agreement
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Tests for `Canon.AlgebraicGeometry.CharacterVariety.Basic`

## Surface groups

`SurfaceGroup g` is the group `⟨a₁, b₁, …, a_g, b_g | ∏ᵢ [aᵢ, bᵢ]⟩` and `IsSurfaceGroup π` asks
for an isomorphism of `π` with one of genus at least two. The tests pin the presentation down
by its universal property, compute the genus-one group as `ℤ²`, show that the genus is an
invariant, and exclude the sphere and torus groups, every commutative group, every free
group of finite rank and the groups of the closed non-orientable surfaces. The group of the
octagon with opposite sides identified is a surface group of genus two.

## The representation scheme

`points G A` is the group `G(A)` of `A`-valued points of the algebraic group cut out by the
equations of `G`, `RepresentationAlgebra Γ G` the universal representation algebra `R(Γ, G)`
with its universal representation `universalRep`, and `representationScheme Γ G` its spectrum.
The tests compute `G(A)` for `GL_n`, `SL_n` and the trivial group, identify it with the
homomorphisms `k[G] → A`, prove the universal property with uniqueness, compute the algebra
for the trivial group and for `ℤ`, find the nilpotent of the algebra of the group of order two
in characteristic two, where the scheme is therefore not reduced, and match the closed points
of the scheme with the representations `Γ → G(k)`.
-/

namespace IsSurfaceGroupSanity

open commutatorElement

/-- The defining relation holds: `∏ᵢ [aᵢ, bᵢ] = 1` in `π₁(Σ_g)`. -/
theorem prod_commutator_generators (g : ℕ) :
    (List.ofFn fun i : Fin g => ⁅(PresentedGroup.of (Sum.inl i) : SurfaceGroup g),
      (PresentedGroup.of (Sum.inr i) : SurfaceGroup g)⁆).prod = 1 := by
  have h : (PresentedGroup.mk {SurfaceGroup.relator g}) (SurfaceGroup.relator g) = 1 :=
    PresentedGroup.one_of_mem (Set.mem_singleton _)
  rw [SurfaceGroup.relator, map_list_prod, List.map_ofFn] at h
  refine Eq.trans (congrArg _ (congrArg _ (funext fun i => ?_))) h
  simp only [Function.comp_apply, map_commutatorElement]; rfl

/-- The universal property of `π₁(Σ_g)`: tuples `(Aᵢ, Bᵢ)` in any group with
`∏ᵢ [Aᵢ, Bᵢ] = 1` are the images of the generators under a unique homomorphism. -/
theorem existsUnique_hom {G : Type*} [Group G] (g : ℕ) (A B : Fin g → G)
    (h : (List.ofFn fun i => ⁅A i, B i⁆).prod = 1) :
    ∃! φ : SurfaceGroup g →* G, (∀ i, φ (PresentedGroup.of (Sum.inl i)) = A i) ∧
      ∀ i, φ (PresentedGroup.of (Sum.inr i)) = B i := by
  refine ⟨PresentedGroup.toGroup (f := Sum.elim A B) fun r hr => ?_,
    ⟨fun i => by simp, fun i => by simp⟩, fun ψ hψ => ?_⟩
  · rw [Set.mem_singleton_iff.1 hr, SurfaceGroup.relator, map_list_prod, List.map_ofFn, ← h]
    exact congrArg _ (congrArg _ (funext fun i => by
      simp only [Function.comp_apply, map_commutatorElement, FreeGroup.lift_apply_of,
        Sum.elim_inl, Sum.elim_inr]))
  · exact PresentedGroup.ext fun i => by cases i <;> simp [hψ.1, hψ.2]

/-- The generators `a₀, b₀` of the torus group commute. -/
theorem commute_genus_one : Commute (PresentedGroup.of (Sum.inl 0) : SurfaceGroup 1)
    (PresentedGroup.of (Sum.inr 0)) := by
  have h := prod_commutator_generators 1
  rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at h
  exact commutatorElement_eq_one_iff_commute.1 h

/-- The torus group `π₁(Σ_1)` is `ℤ²`. -/
theorem nonempty_genus_one_mulEquiv :
    Nonempty (SurfaceGroup 1 ≃* Multiplicative ℤ × Multiplicative ℤ) := by
  let a : SurfaceGroup 1 := PresentedGroup.of (Sum.inl 0)
  let b : SurfaceGroup 1 := PresentedGroup.of (Sum.inr 0)
  obtain ⟨φ, ⟨hφa, hφb⟩, -⟩ := existsUnique_hom (G := Multiplicative ℤ × Multiplicative ℤ) 1
    (fun _ => (Multiplicative.ofAdd 1, 1)) (fun _ => (1, Multiplicative.ofAdd 1))
    (by simp [commutatorElement_def])
  have hc : ∀ m n : Multiplicative ℤ, Commute (zpowersHom (SurfaceGroup 1) a m)
      (zpowersHom (SurfaceGroup 1) b n) := fun m n => by
    rw [zpowersHom_apply, zpowersHom_apply]
    exact commute_genus_one.zpow_zpow _ _
  let ψ : Multiplicative ℤ × Multiplicative ℤ →* SurfaceGroup 1 :=
    MonoidHom.noncommCoprod (zpowersHom _ a) (zpowersHom _ b) hc
  have hψ : ∀ m n : Multiplicative ℤ, ψ (m, n) = a ^ m.toAdd * b ^ n.toAdd := fun m n => by
    rw [MonoidHom.noncommCoprod_apply, zpowersHom_apply, zpowersHom_apply]
  refine ⟨MulEquiv.ofBijective φ ⟨?_, ?_⟩⟩
  · have hψφ : ψ.comp φ = MonoidHom.id _ := PresentedGroup.ext fun i => by
      rcases i with i | i
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        rw [MonoidHom.comp_apply, hφa, hψ]
        simp [a]
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        rw [MonoidHom.comp_apply, hφb, hψ]
        simp [b]
    exact Function.LeftInverse.injective (g := ψ) fun x => DFunLike.congr_fun hψφ x
  · rintro ⟨m, n⟩
    refine ⟨a ^ m.toAdd * b ^ n.toAdd, ?_⟩
    rw [map_mul, map_zpow, map_zpow, hφa, hφb]
    ext <;> simp [← ofAdd_zsmul]

/-- The torus group is commutative. -/
theorem mul_comm_genus_one (x y : SurfaceGroup 1) : x * y = y * x := by
  obtain ⟨e⟩ := nonempty_genus_one_mulEquiv
  apply e.injective
  rw [map_mul, map_mul, mul_comm]

/-- In a commutative group every assignment of the `2g` generators kills the surface relator. -/
theorem lift_relator_of_comm {A : Type*} [CommGroup A] (g : ℕ) (f : Fin g ⊕ Fin g → A) :
    FreeGroup.lift f (SurfaceGroup.relator g) = 1 := by
  unfold SurfaceGroup.relator
  rw [map_list_prod]
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hy
  rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
  exact Commute.all _ _

/-- The abelianisation of `π₁(Σ_g)` is free abelian on the `2g` generators `aᵢ, bᵢ`: a
homomorphism to a commutative group is a free choice of their images. -/
theorem existsUnique_hom_of_comm {A : Type*} [CommGroup A] (g : ℕ) (f : Fin g ⊕ Fin g → A) :
    ∃! φ : SurfaceGroup g →* A, ∀ i, φ (PresentedGroup.of i) = f i := by
  refine ⟨PresentedGroup.toGroup (f := f) fun r hr => ?_, fun i => by simp, fun ψ hψ => ?_⟩
  · rw [Set.mem_singleton_iff.1 hr]; exact lift_relator_of_comm g f
  · exact PresentedGroup.ext fun i => by simp [hψ]

/-- Evaluation at the generators, `Hom(π₁(Σ_g), A) ≃ A^{2g}` for commutative `A`. -/
noncomputable def homEquivOfComm (A : Type*) [CommGroup A] (g : ℕ) :
    (SurfaceGroup g →* A) ≃ (Fin g ⊕ Fin g → A) where
  toFun φ i := φ (PresentedGroup.of i)
  invFun f := PresentedGroup.toGroup (f := f) fun r hr => by
    rw [Set.mem_singleton_iff.1 hr]; exact lift_relator_of_comm g f
  left_inv φ := PresentedGroup.ext fun i => by simp
  right_inv f := funext fun i => by simp

/-- `H¹(Σ_g; ℤ/2)` has `2^{2g}` elements. -/
theorem card_hom_zmod_two (g : ℕ) :
    Nat.card (SurfaceGroup g →* Multiplicative (ZMod 2)) = 2 ^ (2 * g) := by
  rw [Nat.card_congr (homEquivOfComm _ g), Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_multiplicative, ZMod.card, two_mul]

/-- The genus is an invariant of the group `π₁(Σ_g)`. -/
theorem genus_eq_of_mulEquiv {g h : ℕ} (e : SurfaceGroup g ≃* SurfaceGroup h) : g = h := by
  have key : Nat.card (SurfaceGroup g →* Multiplicative (ZMod 2)) =
      Nat.card (SurfaceGroup h →* Multiplicative (ZMod 2)) :=
    Nat.card_congr
      { toFun := fun φ => φ.comp e.symm.toMonoidHom
        invFun := fun φ => φ.comp e.toMonoidHom
        left_inv := fun φ => MonoidHom.ext fun x => by simp
        right_inv := fun φ => MonoidHom.ext fun x => by simp }
  rw [card_hom_zmod_two, card_hom_zmod_two] at key
  have := Nat.pow_right_injective (le_refl 2) key
  omega

/-- The presented groups `π₁(Σ_g)` that are surface groups are exactly those of genus `g ≥ 2`:
the sphere group (`g = 0`) and the torus group (`g = 1`) are excluded. -/
theorem isSurfaceGroup_surfaceGroup_iff (g : ℕ) : IsSurfaceGroup (SurfaceGroup g) ↔ 2 ≤ g :=
  ⟨fun ⟨_, hh, ⟨e⟩⟩ => genus_eq_of_mulEquiv e ▸ hh, fun hg => ⟨g, hg, ⟨MulEquiv.refl _⟩⟩⟩

/-- The genus-two surface group is a surface group. -/
theorem isSurfaceGroup_genus_two : IsSurfaceGroup (SurfaceGroup 2) :=
  (isSurfaceGroup_surfaceGroup_iff 2).2 le_rfl

/-- The torus group `π₁(Σ_1)` is not a surface group. -/
theorem not_isSurfaceGroup_genus_one : ¬ IsSurfaceGroup (SurfaceGroup 1) := fun h => by
  have := (isSurfaceGroup_surfaceGroup_iff 1).1 h; omega

/-- The sphere group `π₁(Σ_0)` is not a surface group. -/
theorem not_isSurfaceGroup_genus_zero : ¬ IsSurfaceGroup (SurfaceGroup 0) := fun h => by
  have := (isSurfaceGroup_surfaceGroup_iff 0).1 h; omega

/-- Being a surface group is invariant under isomorphism. -/
theorem isSurfaceGroup_congr {π π' : Type*} [Group π] [Group π'] (e : π ≃* π') :
    IsSurfaceGroup π ↔ IsSurfaceGroup π' :=
  ⟨fun ⟨g, hg, ⟨f⟩⟩ => ⟨g, hg, ⟨e.symm.trans f⟩⟩, fun ⟨g, hg, ⟨f⟩⟩ => ⟨g, hg, ⟨e.trans f⟩⟩⟩

/-- The genus of a surface group is unique. -/
theorem genus_unique {π : Type*} [Group π] {g h : ℕ} (e : π ≃* SurfaceGroup g)
    (e' : π ≃* SurfaceGroup h) : g = h :=
  genus_eq_of_mulEquiv (e.symm.trans e')

/-- Images of the generators in `S₃`: `a₀, b₀ ↦ (0 1)`, `a₁, b₁ ↦ (1 2)`, the rest to `1`. -/
def toPermGen (g : ℕ) : Fin g ⊕ Fin g → Equiv.Perm (Fin 3) :=
  Sum.elim (fun i => if i.1 = 0 then Equiv.swap 0 1 else if i.1 = 1 then Equiv.swap 1 2 else 1)
    (fun i => if i.1 = 0 then Equiv.swap 0 1 else if i.1 = 1 then Equiv.swap 1 2 else 1)

theorem lift_toPermGen_relator (g : ℕ) :
    FreeGroup.lift (toPermGen g) (SurfaceGroup.relator g) = 1 := by
  unfold SurfaceGroup.relator
  rw [map_list_prod]
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hy
  rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
  simp only [FreeGroup.lift_apply_of, toPermGen, Sum.elim_inl, Sum.elim_inr]
  exact Commute.refl _

/-- For `g ≥ 2` the group `π₁(Σ_g)` is not commutative: `a₀` and `a₁` do not commute. -/
theorem exists_not_commute (g : ℕ) (hg : 2 ≤ g) :
    ∃ x y : SurfaceGroup g, x * y ≠ y * x := by
  let φ : SurfaceGroup g →* Equiv.Perm (Fin 3) :=
    PresentedGroup.toGroup (f := toPermGen g) fun r hr => by
      rw [Set.mem_singleton_iff.1 hr]; exact lift_toPermGen_relator g
  refine ⟨PresentedGroup.of (Sum.inl ⟨0, by omega⟩), PresentedGroup.of (Sum.inl ⟨1, by omega⟩),
    fun h => ?_⟩
  have h' := congrArg φ h
  simp only [map_mul, φ, PresentedGroup.toGroup.of, toPermGen, Sum.elim_inl] at h'
  simp only [if_true, one_ne_zero, if_false] at h'
  exact absurd (congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) h') (by decide)

/-- No commutative group is a surface group. -/
theorem not_isSurfaceGroup_of_comm (π : Type*) [CommGroup π] : ¬ IsSurfaceGroup π := by
  rintro ⟨g, hg, ⟨e⟩⟩
  obtain ⟨x, y, hxy⟩ := exists_not_commute g hg
  refine hxy ?_
  have := mul_comm (e.symm x) (e.symm y)
  rw [← map_mul, ← map_mul] at this
  exact e.symm.injective this

/-- `ℤ² = π₁(T²)`, the fundamental group of the torus (genus `1`), is not a surface group. -/
theorem not_isSurfaceGroup_int_prod_int : ¬ IsSurfaceGroup (Multiplicative (ℤ × ℤ)) :=
  not_isSurfaceGroup_of_comm _

/-- The infinite cyclic group is not a surface group. -/
theorem not_isSurfaceGroup_int : ¬ IsSurfaceGroup (Multiplicative ℤ) :=
  not_isSurfaceGroup_of_comm _

/-- The trivial group `π₁(S²)` is not a surface group. -/
theorem not_isSurfaceGroup_punit : ¬ IsSurfaceGroup PUnit :=
  not_isSurfaceGroup_of_comm _

/-- A surface group is infinite: it surjects onto `ℤ`. -/
theorem infinite_of_isSurfaceGroup {π : Type*} [Group π] (h : IsSurfaceGroup π) : Infinite π := by
  obtain ⟨g, hg, ⟨e⟩⟩ := h
  obtain ⟨φ, hφ, -⟩ := existsUnique_hom_of_comm (A := Multiplicative ℤ) g
    (fun _ => Multiplicative.ofAdd 1)
  have hsurj : Function.Surjective (φ.comp e.toMonoidHom) := by
    intro z
    refine ⟨e.symm (PresentedGroup.of (Sum.inl ⟨0, by omega⟩) ^ z.toAdd), ?_⟩
    simp [hφ, ← ofAdd_zsmul]
  exact Infinite.of_surjective _ hsurj

/-- A homomorphism from `π₁(Σ_g)` to `S₃` never sends `a₀ ↦ (0 1)`, `b₀ ↦ (1 2)` and the other
generators to `1`: the relator would go to a three-cycle. -/
theorem hom_perm_ne (g : ℕ) (hg : 1 ≤ g) (φ : SurfaceGroup g →* Equiv.Perm (Fin 3)) :
    (fun i => φ (PresentedGroup.of i)) ≠
      Sum.elim (fun i : Fin g => if i.1 = 0 then Equiv.swap 0 1 else 1)
        (fun i : Fin g => if i.1 = 0 then Equiv.swap 1 2 else 1) := by
  intro h
  have hrel := congrArg φ (prod_commutator_generators g)
  rw [map_list_prod, List.map_ofFn, map_one] at hrel
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  rw [List.ofFn_succ, List.prod_cons, List.prod_eq_one, mul_one] at hrel
  · simp only [Function.comp_apply, map_commutatorElement] at hrel
    have ha := congrFun h (Sum.inl 0)
    have hb := congrFun h (Sum.inr 0)
    simp only [Sum.elim_inl, Sum.elim_inr, Fin.val_zero, if_true] at ha hb
    rw [ha, hb] at hrel
    exact absurd (congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) hrel) (by decide)
  · intro x hx
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    simp only [Function.comp_apply, map_commutatorElement]
    have ha := congrFun h (Sum.inl i.succ)
    have hb := congrFun h (Sum.inr i.succ)
    simp only [Sum.elim_inl, Sum.elim_inr, Fin.val_succ, Nat.succ_ne_zero, if_false] at ha hb
    rw [ha, hb, commutatorElement_self]

/-- There are fewer than `6^{2g}` homomorphisms from `π₁(Σ_g)` to `S₃` for `g ≥ 1`. -/
theorem card_hom_perm_lt (g : ℕ) (hg : 1 ≤ g) :
    Nat.card (SurfaceGroup g →* Equiv.Perm (Fin 3)) < 6 ^ (2 * g) := by
  have hinj : Function.Injective
      (fun (φ : SurfaceGroup g →* Equiv.Perm (Fin 3)) (i : Fin g ⊕ Fin g) =>
        φ (PresentedGroup.of i)) :=
    fun φ ψ h => PresentedGroup.ext fun i => congrFun h i
  have hns : ¬ Function.Surjective
      (fun (φ : SurfaceGroup g →* Equiv.Perm (Fin 3)) (i : Fin g ⊕ Fin g) =>
        φ (PresentedGroup.of i)) := fun hs => by
    obtain ⟨φ, hφ⟩ := hs (Sum.elim (fun i : Fin g => if i.1 = 0 then Equiv.swap 0 1 else 1)
        (fun i : Fin g => if i.1 = 0 then Equiv.swap 1 2 else 1))
    exact hom_perm_ne g hg φ hφ
  have : Finite (SurfaceGroup g →* Equiv.Perm (Fin 3)) := Finite.of_injective _ hinj
  have := Fintype.ofFinite (SurfaceGroup g →* Equiv.Perm (Fin 3))
  have := Fintype.card_lt_of_injective_not_surjective _ hinj hns
  rw [Nat.card_eq_fintype_card]
  refine lt_of_lt_of_eq this ?_
  rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_perm, Fintype.card_fin,
    two_mul]
  rfl

/-- Homomorphisms out of isomorphic groups correspond. -/
theorem card_hom_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) (A : Type*) [Group A] :
    Nat.card (G →* A) = Nat.card (H →* A) :=
  Nat.card_congr
    { toFun := fun φ => φ.comp e.symm.toMonoidHom
      invFun := fun φ => φ.comp e.toMonoidHom
      left_inv := fun φ => MonoidHom.ext fun x => by simp
      right_inv := fun φ => MonoidHom.ext fun x => by simp }

/-- A free group of rank `n` has `|A|^n` homomorphisms to a finite group `A`. -/
theorem card_hom_freeGroup (n : ℕ) (A : Type*) [Group A] [Fintype A] :
    Nat.card (FreeGroup (Fin n) →* A) = Fintype.card A ^ n := by
  rw [← Nat.card_congr (FreeGroup.lift (α := Fin n) (β := A)), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin]

/-- No free group of finite rank is a surface group: the relator `∏ᵢ [aᵢ, bᵢ]` is a genuine
relation. The count of homomorphisms to `ℤ/2` forces rank `2g`, and then `S₃` receives `6^{2g}`
homomorphisms from the free group but fewer from `π₁(Σ_g)`. -/
theorem not_isSurfaceGroup_freeGroup (n : ℕ) : ¬ IsSurfaceGroup (FreeGroup (Fin n)) := by
  rintro ⟨g, hg, ⟨e⟩⟩
  have h2 := card_hom_congr e (Multiplicative (ZMod 2))
  rw [card_hom_freeGroup, card_hom_zmod_two, Fintype.card_multiplicative, ZMod.card] at h2
  have hn : n = 2 * g := Nat.pow_right_injective (le_refl 2) h2
  have h3 := card_hom_congr e (Equiv.Perm (Fin 3))
  rw [card_hom_freeGroup, Fintype.card_perm, Fintype.card_fin, hn] at h3
  have := card_hom_perm_lt g (by omega)
  rw [← h3] at this
  exact lt_irrefl _ this

/-- Orientability: the abelianisation of a surface group is free abelian of even rank `2g`.
A surface group has exactly `|A|^{2g}` homomorphisms to every finite commutative group `A`,
with `g ≥ 2` its genus. -/
theorem card_hom_of_isSurfaceGroup {π : Type*} [Group π] (h : IsSurfaceGroup π) :
    ∃ g : ℕ, 2 ≤ g ∧ ∀ (A : Type) [CommGroup A] [Fintype A],
      Nat.card (π →* A) = Fintype.card A ^ (2 * g) := by
  obtain ⟨g, hg, ⟨e⟩⟩ := h
  refine ⟨g, hg, fun A _ _ => ?_⟩
  rw [card_hom_congr e A, Nat.card_congr (homEquivOfComm A g), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, two_mul]

/-- The relator `c₀² c₁² ⋯ c_{k-1}²` of the closed non-orientable surface of genus `k`. -/
def nonorientableRelator (k : ℕ) : FreeGroup (Fin k) :=
  (List.ofFn fun i : Fin k => FreeGroup.of i ^ 2).prod

/-- The fundamental group `⟨c₀, …, c_{k-1} | c₀² ⋯ c_{k-1}²⟩` of the closed non-orientable
surface of genus `k`, the connected sum of `k` projective planes. -/
abbrev NonorientableSurfaceGroup (k : ℕ) : Type := PresentedGroup {nonorientableRelator k}

/-- Every assignment of the generators to `ℤ/2` kills the relator `c₀² ⋯ c_{k-1}²`. -/
theorem lift_nonorientableRelator_zmod_two (k : ℕ) (f : Fin k → Multiplicative (ZMod 2)) :
    FreeGroup.lift f (nonorientableRelator k) = 1 := by
  unfold nonorientableRelator
  rw [map_list_prod]
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hy
  rw [map_pow, FreeGroup.lift_apply_of]
  have h2 : ∀ z : Multiplicative (ZMod 2), z ^ 2 = 1 := by decide
  exact h2 _

/-- The non-orientable surface group of genus `k` has `2^k` homomorphisms to `ℤ/2`. -/
theorem card_hom_nonorientable_zmod_two (k : ℕ) :
    Nat.card (NonorientableSurfaceGroup k →* Multiplicative (ZMod 2)) = 2 ^ k := by
  have e : (NonorientableSurfaceGroup k →* Multiplicative (ZMod 2)) ≃
      (Fin k → Multiplicative (ZMod 2)) :=
    { toFun := fun φ i => φ (PresentedGroup.of i)
      invFun := fun f => PresentedGroup.toGroup (f := f) fun r hr => by
        rw [Set.mem_singleton_iff.1 hr]; exact lift_nonorientableRelator_zmod_two k f
      left_inv := fun φ => PresentedGroup.ext fun i => by simp
      right_inv := fun f => funext fun i => by simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_multiplicative, ZMod.card]

/-- The defining relation `c₀² ⋯ c_{k-1}² = 1` of the non-orientable surface group. -/
theorem prod_sq_generators (k : ℕ) :
    (List.ofFn fun i : Fin k =>
      (PresentedGroup.of i : NonorientableSurfaceGroup k) ^ 2).prod = 1 := by
  have h : (PresentedGroup.mk {nonorientableRelator k}) (nonorientableRelator k) = 1 :=
    PresentedGroup.one_of_mem (Set.mem_singleton _)
  rw [nonorientableRelator, map_list_prod, List.map_ofFn] at h
  refine Eq.trans (congrArg _ (congrArg _ (funext fun i => ?_))) h
  simp only [Function.comp_apply, map_pow]; rfl

/-- For `k ≥ 1` the non-orientable surface group of genus `k` has fewer than `3^k`
homomorphisms to `ℤ/3`: its abelianisation has `2`-torsion, `c₀ ↦ 1`, `cᵢ ↦ 0` is not one. -/
theorem card_hom_nonorientable_zmod_three_lt (k : ℕ) (hk : 1 ≤ k) :
    Nat.card (NonorientableSurfaceGroup k →* Multiplicative (ZMod 3)) < 3 ^ k := by
  have hinj : Function.Injective
      (fun (φ : NonorientableSurfaceGroup k →* Multiplicative (ZMod 3)) (i : Fin k) =>
        φ (PresentedGroup.of i)) :=
    fun φ ψ h => PresentedGroup.ext fun i => congrFun h i
  have hns : ¬ Function.Surjective
      (fun (φ : NonorientableSurfaceGroup k →* Multiplicative (ZMod 3)) (i : Fin k) =>
        φ (PresentedGroup.of i)) := fun hs => by
    obtain ⟨φ, hφ⟩ := hs fun i => if i.1 = 0 then Multiplicative.ofAdd 1 else 1
    have hrel := congrArg φ (prod_sq_generators k)
    rw [map_list_prod, List.map_ofFn, map_one] at hrel
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [List.ofFn_succ, List.prod_cons, List.prod_eq_one, mul_one] at hrel
    · simp only [Function.comp_apply, map_pow] at hrel
      have h0 := congrFun hφ 0
      simp only [Fin.val_zero, if_true] at h0
      rw [h0] at hrel
      exact absurd hrel (by decide)
    · intro x hx
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
      simp only [Function.comp_apply, map_pow]
      have hi := congrFun hφ i.succ
      simp only [Fin.val_succ, Nat.succ_ne_zero, if_false] at hi
      rw [hi, one_pow]
  have : Finite (NonorientableSurfaceGroup k →* Multiplicative (ZMod 3)) :=
    Finite.of_injective _ hinj
  have := Fintype.ofFinite (NonorientableSurfaceGroup k →* Multiplicative (ZMod 3))
  have := Fintype.card_lt_of_injective_not_surjective _ hinj hns
  rw [Nat.card_eq_fintype_card]
  refine lt_of_lt_of_eq this ?_
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_multiplicative, ZMod.card]

/-- Orientability is part of the notion: the fundamental group of a closed non-orientable
surface is not a surface group. Its count of homomorphisms to `ℤ/2` would force genus `k = 2g`
of the same Euler characteristic, and then `ℤ/3` sees the `2`-torsion of its abelianisation. -/
theorem not_isSurfaceGroup_nonorientable (k : ℕ) :
    ¬ IsSurfaceGroup (NonorientableSurfaceGroup k) := by
  intro h
  obtain ⟨g, hg, hcard⟩ := card_hom_of_isSurfaceGroup h
  have h2 := hcard (Multiplicative (ZMod 2))
  rw [card_hom_nonorientable_zmod_two, Fintype.card_multiplicative, ZMod.card] at h2
  have hk : k = 2 * g := Nat.pow_right_injective (le_refl 2) h2
  have h3 := hcard (Multiplicative (ZMod 3))
  rw [Fintype.card_multiplicative, ZMod.card, ← hk] at h3
  exact absurd h3 (card_hom_nonorientable_zmod_three_lt k (by omega)).ne

/-- The boundary word `a b c d a⁻¹ b⁻¹ c⁻¹ d⁻¹` of the octagon whose opposite sides are
identified. -/
def octagonRelator : FreeGroup (Fin 4) :=
  FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2 * FreeGroup.of 3 * (FreeGroup.of 0)⁻¹ *
    (FreeGroup.of 1)⁻¹ * (FreeGroup.of 2)⁻¹ * (FreeGroup.of 3)⁻¹

/-- The fundamental group `⟨a, b, c, d | a b c d a⁻¹ b⁻¹ c⁻¹ d⁻¹⟩` of the closed surface
obtained from an octagon by identifying opposite sides. -/
abbrev OctagonGroup : Type := PresentedGroup {octagonRelator}

/-- The defining relation of the octagon group. -/
theorem octagon_rel :
    (PresentedGroup.of 0 : OctagonGroup) * PresentedGroup.of 1 * PresentedGroup.of 2 *
      PresentedGroup.of 3 * (PresentedGroup.of 0)⁻¹ * (PresentedGroup.of 1)⁻¹ *
      (PresentedGroup.of 2)⁻¹ * (PresentedGroup.of 3)⁻¹ = 1 := by
  have h : (PresentedGroup.mk {octagonRelator}) octagonRelator = 1 :=
    PresentedGroup.one_of_mem (Set.mem_singleton _)
  exact h

/-- The defining relation of the genus-two group: `[a₀, b₀] [a₁, b₁] = 1`. -/
theorem genus_two_rel :
    ⁅(PresentedGroup.of (Sum.inl 0) : SurfaceGroup 2),
        (PresentedGroup.of (Sum.inr 0) : SurfaceGroup 2)⁆ *
      ⁅(PresentedGroup.of (Sum.inl 1) : SurfaceGroup 2),
        (PresentedGroup.of (Sum.inr 1) : SurfaceGroup 2)⁆ = 1 := by
  have h := prod_commutator_generators 2
  simpa [List.ofFn_succ] using h

/-- The octagon with opposite sides identified is the closed orientable surface of genus two:
its fundamental group `⟨a, b, c, d | a b c d a⁻¹ b⁻¹ c⁻¹ d⁻¹⟩` is a surface group. In the
generators `x = b c d`, `t = a⁻¹ c d`, `v = a⁻¹ c d a`, `s = a⁻¹ c⁻¹ a` the relator is a
conjugate of `[x, t] [v, s]`. -/
theorem isSurfaceGroup_octagonGroup : IsSurfaceGroup OctagonGroup := by
  let a : OctagonGroup := PresentedGroup.of 0
  let b : OctagonGroup := PresentedGroup.of 1
  let c : OctagonGroup := PresentedGroup.of 2
  let d : OctagonGroup := PresentedGroup.of 3
  let p : SurfaceGroup 2 := PresentedGroup.of (Sum.inl 0)
  let q : SurfaceGroup 2 := PresentedGroup.of (Sum.inr 0)
  let r : SurfaceGroup 2 := PresentedGroup.of (Sum.inl 1)
  let s : SurfaceGroup 2 := PresentedGroup.of (Sum.inr 1)
  have hoct : a * b * c * d * a⁻¹ * b⁻¹ * c⁻¹ * d⁻¹ = 1 := octagon_rel
  have hsurf : ⁅p, q⁆ * ⁅r, s⁆ = 1 := genus_two_rel
  -- the homomorphism from the genus-two group
  obtain ⟨ψ, ⟨hψa, hψb⟩, -⟩ := existsUnique_hom (G := OctagonGroup) 2
    ![b * c * d, a⁻¹ * c * d * a] ![a⁻¹ * c * d, a⁻¹ * c⁻¹ * a] (by
      simp only [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
        List.prod_cons, List.prod_nil, mul_one]
      have : ⁅b * c * d, a⁻¹ * c * d⁆ * ⁅a⁻¹ * c * d * a, a⁻¹ * c⁻¹ * a⁆ =
          a⁻¹ * (a * b * c * d * a⁻¹ * b⁻¹ * c⁻¹ * d⁻¹) * a := by
        simp only [commutatorElement_def]; group
      rw [this, hoct]; group)
  have hψp : ψ p = b * c * d := hψa 0
  have hψq : ψ q = a⁻¹ * c * d := hψb 0
  have hψr : ψ r = a⁻¹ * c * d * a := hψa 1
  have hψs : ψ s = a⁻¹ * c⁻¹ * a := hψb 1
  -- the homomorphism from the octagon group
  let A : SurfaceGroup 2 := q⁻¹ * r
  let C : SurfaceGroup 2 := A * s⁻¹ * A⁻¹
  let D : SurfaceGroup 2 := C⁻¹ * A * q
  let B : SurfaceGroup 2 := p * q⁻¹ * A⁻¹
  let φ : OctagonGroup →* SurfaceGroup 2 :=
    PresentedGroup.toGroup (f := ![A, B, C, D]) fun w hw => by
      rw [Set.mem_singleton_iff.1 hw]
      simp only [octagonRelator, map_mul, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      have : A * B * C * D * A⁻¹ * B⁻¹ * C⁻¹ * D⁻¹ = A * (⁅p, q⁆ * ⁅r, s⁆) * A⁻¹ := by
        simp only [commutatorElement_def, A, B, C, D]; group
      rw [this, hsurf]; group
  have hφa : φ a = A := by simp [φ, a]
  have hφb : φ b = B := by simp [φ, b]
  have hφc : φ c = C := by simp [φ, c]
  have hφd : φ d = D := by simp [φ, d]
  have h₁ : ψ.comp φ = MonoidHom.id OctagonGroup := PresentedGroup.ext fun i => by
    fin_cases i
    · change ψ (φ a) = a
      rw [hφa, map_mul, map_inv, hψq, hψr]; group
    · change ψ (φ b) = b
      rw [hφb]
      simp only [B, A, map_mul, map_inv, hψp, hψq, hψr]; group
    · change ψ (φ c) = c
      rw [hφc]
      simp only [C, A, map_mul, map_inv, hψq, hψr, hψs]; group
    · change ψ (φ d) = d
      rw [hφd]
      simp only [D, C, A, map_mul, map_inv, hψq, hψr, hψs]; group
  have h₂ : φ.comp ψ = MonoidHom.id (SurfaceGroup 2) := PresentedGroup.ext fun i => by
    rcases i with i | i <;> fin_cases i
    · change φ (ψ p) = p
      rw [hψp, map_mul, map_mul, hφb, hφc, hφd]
      simp only [A, B, C, D]; group
    · change φ (ψ r) = r
      rw [hψr]
      simp only [map_mul, map_inv, hφa, hφc, hφd, A, C, D]; group
    · change φ (ψ q) = q
      rw [hψq]
      simp only [map_mul, map_inv, hφa, hφc, hφd, A, C, D]; group
    · change φ (ψ s) = s
      rw [hψs]
      simp only [map_mul, map_inv, hφa, hφc, A, C]; group
  exact ⟨2, le_rfl, ⟨MonoidHom.toMulEquiv φ ψ h₁ h₂⟩⟩

end IsSurfaceGroupSanity

namespace RepresentationSchemeSanity

open Matrix Matrix.GeneralLinearGroup MvPolynomial

universe u

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Field k]
  {Γ : Type u} [Group Γ] {G : Subgroup (GL n k)}
  {A : Type*} [CommRing A] [Algebra k A] {B : Type*} [CommRing B] [Algebra k B]

/-! ### The functor of points `A ↦ G(A)` -/

/-- `A ↦ G(A)` is functorial: a `k`-algebra map `A → B` carries `G(A)` into `G(B)`. -/
theorem map_mem_points (f : A →ₐ[k] B) {M : GL n A} (hM : M ∈ points G A) :
    GeneralLinearGroup.map (f : A →+* B) M ∈ points G B := by
  intro q hq
  have h := congrArg f (hM q hq)
  rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at h
  exact h

/-- The homomorphism `G(f) : G(A) → G(B)` induced by a `k`-algebra map `f : A → B`: it applies
`f` to every matrix entry. -/
noncomputable def pointsMap (G : Subgroup (GL n k)) (f : A →ₐ[k] B) :
    points G A →* points G B :=
  ((GeneralLinearGroup.map (f : A →+* B)).comp (points G A).subtype).codRestrict (points G B)
    fun M => map_mem_points f M.2

/-- `A ↦ G(A)` respects composition of algebra maps and identities. -/
theorem pointsMap_comp {C : Type*} [CommRing C] [Algebra k C] (g : B →ₐ[k] C)
    (f : A →ₐ[k] B) :
    pointsMap G (g.comp f) = (pointsMap G g).comp (pointsMap G f) ∧
      pointsMap G (AlgHom.id k A) = MonoidHom.id (points G A) :=
  ⟨MonoidHom.ext fun _ => Subtype.ext (Units.ext (Matrix.ext fun _ _ => rfl)),
    MonoidHom.ext fun _ => Subtype.ext (Units.ext (Matrix.ext fun _ _ => rfl))⟩

/-- The rational points `G` lie in `G(A)` for every `k`-algebra `A`. -/
theorem algebraMap_mem_points {g : GL n k} (hg : g ∈ G) :
    GeneralLinearGroup.map (algebraMap k A) g ∈ points G A :=
  map_mem_points (Algebra.ofId k A) (toPoints G ⟨g, hg⟩).2

/-- A larger group has more points. -/
theorem points_mono {H : Subgroup (GL n k)} (h : G ≤ H) : points G A ≤ points H A :=
  fun _ hM q hq => hM q (vanishingIdeal_anti_mono
    (by rintro _ ⟨g, hg, rfl⟩; exact ⟨g, h hg, rfl⟩) hq)

/-- No non-zero polynomial vanishes on all invertible matrices: `GL_n(k)` is dense in the
space of all matrices when `k` is infinite. -/
theorem vanishingIdeal_top [Infinite k] :
    vanishingIdeal k {x : n × n → k | ∃ g ∈ (⊤ : Subgroup (GL n k)),
      x = fun ij => (g : Matrix n n k) ij.1 ij.2} = ⊥ := by
  refine eq_bot_iff.2 fun q hq => ?_
  let D : MvPolynomial (n × n) k := (Matrix.of fun i j => (X (i, j) : MvPolynomial (n × n) k)).det
  have hD : ∀ x : n × n → k, eval x D = (Matrix.of fun i j => x (i, j)).det := by
    intro x
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, eval_X]
  have h0 : q * D = 0 := by
    refine MvPolynomial.funext fun x => ?_
    rw [map_mul, map_zero, hD]
    by_cases hx : (Matrix.of fun i j => x (i, j)).det = 0
    · rw [hx, mul_zero]
    · have h := hq x ⟨GeneralLinearGroup.mkOfDetNeZero _ hx, Subgroup.mem_top _, rfl⟩
      rw [aeval_eq_eval] at h
      rw [h, zero_mul]
  have hD0 : D ≠ 0 := fun h => by
    have h1 := hD fun ij => (1 : Matrix n n k) ij.1 ij.2
    rw [h, map_zero] at h1
    have h2 : (Matrix.of fun i j => (1 : Matrix n n k) i j) = 1 := rfl
    rw [h2, Matrix.det_one] at h1
    exact zero_ne_one h1
  exact Ideal.mem_bot.2 ((mul_eq_zero.1 h0).resolve_right hD0)

/-- For `G = GL_n` over an infinite field the functor of points is `A ↦ GL_n(A)`. -/
theorem points_top [Infinite k] : points (⊤ : Subgroup (GL n k)) A = ⊤ := by
  refine eq_top_iff.2 fun M _ q hq => ?_
  rw [vanishingIdeal_top, Ideal.mem_bot] at hq
  rw [hq, map_zero]

/-- For the trivial group the functor of points is trivial. -/
theorem points_bot : points (⊥ : Subgroup (GL n k)) A = ⊥ := by
  refine eq_bot_iff.2 fun M hM => ?_
  rw [Subgroup.mem_bot]
  refine Units.ext (Matrix.ext fun i j => ?_)
  have hq : (X (i, j) - C ((1 : Matrix n n k) i j) : MvPolynomial (n × n) k) ∈
      vanishingIdeal k {x : n × n → k | ∃ g ∈ (⊥ : Subgroup (GL n k)),
        x = fun ij => (g : Matrix n n k) ij.1 ij.2} := by
    rintro _ ⟨g, hg, rfl⟩
    rw [Subgroup.mem_bot.1 hg, map_sub, aeval_X, aeval_C, Units.val_one]
    exact sub_self _
  have h := hM _ hq
  rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at h
  rw [h, Units.val_one, Matrix.one_apply, Matrix.one_apply]
  split_ifs
  · exact map_one _
  · exact map_zero _

/-- `G(k)` is Zariski closed: taking points a second time changes nothing. -/
theorem points_points : points (points G k) A = points G A := by
  have h : vanishingIdeal k {x : n × n → k | ∃ g ∈ points G k,
        x = fun ij => (g : Matrix n n k) ij.1 ij.2} =
      vanishingIdeal k
        {x : n × n → k | ∃ g ∈ G, x = fun ij => (g : Matrix n n k) ij.1 ij.2} := by
    refine le_antisymm (vanishingIdeal_anti_mono ?_) ?_
    · rintro _ ⟨g, hg, rfl⟩
      exact ⟨g, (toPoints G ⟨g, hg⟩).2, rfl⟩
    · rintro q hq _ ⟨g, hg, rfl⟩
      exact hg q hq
  ext M
  change (∀ q ∈ vanishingIdeal k _, _) ↔ ∀ q ∈ vanishingIdeal k _, _
  rw [h]

/-- For `G = SL_n(k)` over an infinite field, `G(A) = SL_n(A)`: the invertible matrices of
determinant one. -/
theorem mem_points_specialLinearGroup_iff [Infinite k] (M : GL n A) :
    M ∈ points (Matrix.SpecialLinearGroup.toGL (n := n) (R := k)).range A ↔
      (M : Matrix n n A).det = 1 := by
  constructor
  · intro hM
    have hq : (Matrix.of fun i j => (X (i, j) : MvPolynomial (n × n) k)).det - 1 ∈
        vanishingIdeal k {x : n × n → k | ∃ g ∈ (Matrix.SpecialLinearGroup.toGL
          (n := n) (R := k)).range, x = fun ij => (g : Matrix n n k) ij.1 ij.2} := by
      rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
      rw [map_sub, map_one, AlgHom.map_det, sub_eq_zero]
      have h : (aeval fun ij : n × n => ((Matrix.SpecialLinearGroup.toGL s : GL n k) :
          Matrix n n k) ij.1 ij.2).mapMatrix (Matrix.of fun i j => (X (i, j) :
            MvPolynomial (n × n) k)) = (s : Matrix n n k) := by
        ext i j
        simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X]
        rfl
      rw [h, s.2]
    have h := hM _ hq
    rw [map_sub, map_one, AlgHom.map_det, sub_eq_zero] at h
    have h' : (aeval fun ij : n × n => (M : Matrix n n A) ij.1 ij.2).mapMatrix
        (Matrix.of fun i j => (X (i, j) : MvPolynomial (n × n) k)) = (M : Matrix n n A) := by
      ext i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X]
    rwa [h'] at h
  · intro hM q hq
    rcases isEmpty_or_nonempty n with hn | ⟨⟨j₀⟩⟩
    · rw [Subsingleton.elim M 1]
      exact (points _ A).one_mem q hq
    let σ : n × n → MvPolynomial (Option (n × n)) k := fun ij =>
      if ij.2 = j₀ then X none * X (some ij) else X (some ij)
    obtain ⟨N, Q, hdvd, hev⟩ := repRelations.exists_det_pow_mul_sub_rename (aeval σ q)
    have hQ : Q = 0 := by
      have hQmem : Q ∈ vanishingIdeal k {x : n × n → k | ∃ g ∈ (⊤ : Subgroup (GL n k)),
          x = fun ij => (g : Matrix n n k) ij.1 ij.2} := by
        rintro _ ⟨g, -, rfl⟩
        have hg0 : (g : Matrix n n k).det ≠ 0 := (Matrix.isUnits_det_units g).ne_zero
        let v : Option (n × n) → k := fun o =>
          o.elim ((g : Matrix n n k).det)⁻¹ fun ij => (g : Matrix n n k) ij.1 ij.2
        have hv : v none * (Matrix.of fun i j => v (some (i, j))).det = 1 :=
          inv_mul_cancel₀ hg0
        have h1 := hev v hv
        let d : n → k := fun j => if j = j₀ then ((g : Matrix n n k).det)⁻¹ else 1
        have hdet : ((g : Matrix n n k) * Matrix.diagonal d).det = 1 := by
          rw [Matrix.det_mul, Matrix.det_diagonal, Finset.prod_ite_eq' Finset.univ j₀,
            if_pos (Finset.mem_univ _), mul_inv_cancel₀ hg0]
        have h2 : eval v (aeval σ q) = 0 := by
          rw [← aeval_eq_eval, ← AlgHom.comp_apply, comp_aeval]
          have h3 := hq _ ⟨Matrix.SpecialLinearGroup.toGL ⟨_, hdet⟩, ⟨_, rfl⟩, rfl⟩
          refine Eq.trans (congrArg (fun f => aeval f q) (funext fun ij => ?_)) h3
          change aeval v (if ij.2 = j₀ then X none * X (some ij) else X (some ij)) =
            ((g : Matrix n n k) * Matrix.diagonal d) ij.1 ij.2
          rw [Matrix.mul_diagonal]
          by_cases hj : ij.2 = j₀
          · simp only [d, v, hj, if_true, map_mul, aeval_X, Option.elim_none, Option.elim_some]
            exact mul_comm _ _
          · simp only [d, v, hj, if_false, aeval_X, Option.elim_some, mul_one]
        rw [h2, mul_zero] at h1
        rw [aeval_eq_eval]
        exact h1
      rw [vanishingIdeal_top] at hQmem
      exact Ideal.mem_bot.1 hQmem
    rw [hQ, map_zero, sub_zero] at hdvd
    obtain ⟨c, hc⟩ := hdvd
    let w : Option (n × n) → A := fun o => o.elim 1 fun ij => (M : Matrix n n A) ij.1 ij.2
    have hD : aeval w (Matrix.of fun i j =>
        (X (some (i, j)) : MvPolynomial (Option (n × n)) k)).det = 1 := by
      rw [AlgHom.map_det, ← hM]
      congr 1
      ext i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X, w,
        Option.elim_some]
    have h4 := congrArg (aeval w) hc
    rw [map_mul, map_pow, hD, one_pow, one_mul, map_mul, map_sub, map_mul, hD, aeval_X, map_one,
      ← AlgHom.comp_apply, comp_aeval] at h4
    refine Eq.trans (congrArg (fun f => aeval f q) (funext fun ij => ?_)) (h4.trans ?_)
    · change (M : Matrix n n A) ij.1 ij.2 =
        aeval w (if ij.2 = j₀ then X none * X (some ij) else X (some ij))
      by_cases hj : ij.2 = j₀
      · simp only [w, hj, if_true, map_mul, aeval_X, Option.elim_none, Option.elim_some, one_mul]
      · simp only [w, hj, if_false, aeval_X, Option.elim_some]
    · simp only [w, Option.elim_none, mul_one, sub_self, zero_mul]

/-- The coordinate ring `k[G]` of the algebraic group cut out by the equations of `G`: the
polynomials in the matrix entries and the inverse of the determinant, modulo those vanishing
on `G`. -/
abbrev CoordinateRing (G : Subgroup (GL n k)) : Type _ :=
  MvPolynomial (Option (n × n)) k ⧸ vanishingIdeal k
    {v : Option (n × n) → k | ∃ g ∈ G, v = fun o =>
      o.elim ((g : Matrix n n k).det)⁻¹ fun ij => (g : Matrix n n k) ij.1 ij.2}

open scoped TensorProduct in
/-- `G(A)` is the set of algebra homomorphisms `k[G] → A`, an algebra homomorphism `f`
giving the matrix of its values on the coordinate functions, and the product of `G(A)` is
`(f, g) ↦ m ∘ (f ⊗ g) ∘ Δ` for the comultiplication `Δ(x_{ij}) = ∑ₗ x_{il} ⊗ x_{lj}` of
`k[G]`. -/
theorem exists_comul_equiv_points (G : Subgroup (GL n k)) (A : Type*) [CommRing A]
    [Algebra k A] :
    ∃ (Δ : CoordinateRing G →ₐ[k] CoordinateRing G ⊗[k] CoordinateRing G)
      (e : (CoordinateRing G →ₐ[k] A) ≃ points G A),
      (∀ i j, Δ (Ideal.Quotient.mk _ (X (some (i, j)))) =
        ∑ l, Ideal.Quotient.mk _ (X (some (i, l))) ⊗ₜ[k]
          Ideal.Quotient.mk _ (X (some (l, j)))) ∧
      (∀ f i j, ((e f : GL n A) : Matrix n n A) i j =
        f (Ideal.Quotient.mk _ (X (some (i, j))))) ∧
      ∀ f g, e ((Algebra.TensorProduct.lift f g fun _ _ => Commute.all _ _).comp Δ) =
        e f * e g :=
  let ⟨Δ, e, h1, h2, h3, _⟩ := points.exists_comul_equiv_algHom_mul G A
  ⟨Δ, e, h1, h2, h3⟩

/-! ### The inclusion `G → G(k)` -/

/-- `toPoints` is the inclusion of `G` into its `k`-points. -/
theorem toPoints_coe (g : G) : ((toPoints G g : points G k) : GL n k) = g := rfl

/-- `toPoints` is Mathlib's inclusion of the subgroup `G` of `GL_n(k)` in the subgroup
`G(k)`. -/
theorem toPoints_eq_inclusion (h : G ≤ points G k) : toPoints G = Subgroup.inclusion h := rfl

/-- `toPoints` is the only homomorphism `G → G(k)` that keeps the matrix. -/
theorem eq_toPoints_of_coe (f : G →* points G k)
    (hf : ∀ g : G, ((f g : points G k) : GL n k) = g) : f = toPoints G :=
  MonoidHom.ext fun g => Subtype.ext (hf g)

/-- `G` embeds into `G(k)`, and fills it exactly when `G` is cut out of `GL_n(k)` by polynomial
equations, that is when `G` is an algebraic group. -/
theorem toPoints_bijective_iff :
    Function.Bijective (toPoints G) ↔ ∃ S : Set (MvPolynomial (n × n) k), ∀ g : GL n k,
      g ∈ G ↔ ∀ q ∈ S, aeval (fun ij : n × n => (g : Matrix n n k) ij.1 ij.2) q = 0 :=
  toPoints.bijective_iff G

/-- The `k`-points of `SL_n` are `SL_n(k)` itself. -/
theorem toPoints_specialLinearGroup_bijective [Infinite k] :
    Function.Bijective (toPoints (Matrix.SpecialLinearGroup.toGL (n := n) (R := k)).range) := by
  refine ⟨fun _ _ e => Subtype.ext (congrArg (fun x : points _ k => (x : GL n k)) e),
    fun M => ?_⟩
  have hM := (mem_points_specialLinearGroup_iff (M : GL n k)).1 M.2
  exact ⟨⟨M, ⟨⟨_, hM⟩, Units.ext rfl⟩⟩, Subtype.ext rfl⟩

/-- A subgroup that is not Zariski closed: the powers of `2` in `ℚ^× = GL_1(ℚ)` are dense, so
their closure has the rational point `-1`, which is no power of `2`, and the inclusion
`G → G(ℚ)` is not onto. -/
theorem toPoints_zpowers_not_surjective :
    ¬ Function.Surjective (toPoints (Subgroup.zpowers
      (GeneralLinearGroup.scalar (Fin 1) (Units.mk0 (2 : ℚ) two_ne_zero)))) := by
  intro h
  have hg : ∀ m : ℤ, ((GeneralLinearGroup.scalar (Fin 1) (Units.mk0 (2 : ℚ) two_ne_zero) ^ m :
      GL (Fin 1) ℚ) : Matrix (Fin 1) (Fin 1) ℚ) 0 0 = 2 ^ m := by
    intro m
    rw [← map_zpow, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.diagonal_apply_eq, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  have hI : vanishingIdeal ℚ {x : Fin 1 × Fin 1 → ℚ | ∃ a ∈ Subgroup.zpowers
      (GeneralLinearGroup.scalar (Fin 1) (Units.mk0 (2 : ℚ) two_ne_zero)),
      x = fun ij => (a : Matrix (Fin 1) (Fin 1) ℚ) ij.1 ij.2} = ⊥ := by
    refine eq_bot_iff.2 fun q hq => Ideal.mem_bot.2 ?_
    refine MvPolynomial.funext_set (fun _ => Set.range fun m : ℤ => (2 : ℚ) ^ m)
      (fun _ => Set.infinite_range_of_injective
        (zpow_right_injective₀ (by norm_num) (by norm_num))) fun x hx => ?_
    obtain ⟨m, hm⟩ := hx (0, 0) (Set.mem_univ _)
    have h1 := hq x ⟨_, ⟨m, rfl⟩, funext fun ij => ?_⟩
    · rw [map_zero, ← h1, aeval_eq_eval]
    · obtain ⟨i, j⟩ := ij
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      exact hm.symm.trans (hg m).symm
  have ht : GeneralLinearGroup.scalar (Fin 1) (-1 : ℚˣ) ∈ points (Subgroup.zpowers
      (GeneralLinearGroup.scalar (Fin 1) (Units.mk0 (2 : ℚ) two_ne_zero))) ℚ := fun q hq => by
    rw [hI, Ideal.mem_bot] at hq
    rw [hq, map_zero]
  obtain ⟨⟨_, m, rfl⟩, ha⟩ := h ⟨_, ht⟩
  have h2 := congrArg (fun x : points (Subgroup.zpowers (GeneralLinearGroup.scalar (Fin 1)
    (Units.mk0 (2 : ℚ) two_ne_zero))) ℚ =>
      ((x : GL (Fin 1) ℚ) : Matrix (Fin 1) (Fin 1) ℚ) 0 0) ha
  change ((GeneralLinearGroup.scalar (Fin 1) (Units.mk0 (2 : ℚ) two_ne_zero) ^ m :
      GL (Fin 1) ℚ) : Matrix (Fin 1) (Fin 1) ℚ) 0 0 =
    ((GeneralLinearGroup.scalar (Fin 1) (-1 : ℚˣ) : GL (Fin 1) ℚ) :
      Matrix (Fin 1) (Fin 1) ℚ) 0 0 at h2
  rw [hg, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
    Units.val_neg, Units.val_one] at h2
  have h3 : (0 : ℚ) < 2 ^ m := zpow_pos (by norm_num) m
  rw [h2] at h3
  norm_num at h3

/-! ### The ideal of relations -/

/-- The relations say that `γ ↦ (x_{γ,i,j})` is multiplicative. -/
theorem mul_mem_repRelations (γ δ : Γ) (i j : n) :
    (X (γ * δ, i, j) - ∑ l, X (γ, i, l) * X (δ, l, j) : MvPolynomial (Γ × n × n) k) ∈
      repRelations Γ G :=
  Ideal.subset_span (Or.inl (Or.inl ⟨γ, δ, i, j, rfl⟩))

/-- The relations say that the identity of `Γ` goes to the identity matrix. -/
theorem one_mem_repRelations (i j : n) :
    (X ((1 : Γ), i, j) - C ((1 : Matrix n n k) i j) : MvPolynomial (Γ × n × n) k) ∈
      repRelations Γ G :=
  Ideal.subset_span (Or.inl (Or.inr ⟨i, j, rfl⟩))

/-- The relations say that every matrix `(x_{γ,i,j})` satisfies the equations of `G`. -/
theorem rename_mem_repRelations (γ : Γ) {q : MvPolynomial (n × n) k}
    (hq : ∀ g ∈ G, aeval (fun ij : n × n => (g : Matrix n n k) ij.1 ij.2) q = 0) :
    rename (fun ij : n × n => (γ, ij.1, ij.2)) q ∈ repRelations Γ G :=
  Ideal.subset_span (Or.inr ⟨γ, q, by rintro _ ⟨g, hg, rfl⟩; exact hq g hg, rfl⟩)

/-- Nothing else is imposed: an assignment of the coordinates kills the relations exactly when
it comes from a representation `Γ → G(A)`. -/
theorem repRelations_le_ker_iff (φ : MvPolynomial (Γ × n × n) k →ₐ[k] A) :
    repRelations Γ G ≤ RingHom.ker φ ↔ ∃ ρ : Γ →* points G A,
      φ = aeval fun x : Γ × n × n => ((ρ x.1 : GL n A) : Matrix n n A) x.2.1 x.2.2 :=
  repRelations.le_ker_iff φ

/-- The relations are the polynomials vanishing on the universal representation. -/
theorem mem_repRelations_iff (p : MvPolynomial (Γ × n × n) k) :
    p ∈ repRelations Γ G ↔ aeval (fun x : Γ × n × n =>
      ((RepresentationAlgebra.universalRep (G := G) x.1 : GL n (RepresentationAlgebra Γ G)) :
        Matrix n n (RepresentationAlgebra Γ G)) x.2.1 x.2.2) p = 0 := by
  have h : aeval (fun x : Γ × n × n =>
      ((RepresentationAlgebra.universalRep (G := G) x.1 : GL n (RepresentationAlgebra Γ G)) :
        Matrix n n (RepresentationAlgebra Γ G)) x.2.1 x.2.2) p =
      Ideal.Quotient.mkₐ k (repRelations Γ G) p := by
    rw [aeval_unique (Ideal.Quotient.mkₐ k (repRelations Γ G))]
    rfl
  rw [h, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]

/-- The relations are consistent: the trivial representation is a point of every
representation scheme. -/
theorem one_notMem_repRelations : (1 : MvPolynomial (Γ × n × n) k) ∉ repRelations Γ G := by
  intro h
  have h1 := (repRelations_le_ker_iff (G := G) (aeval fun x : Γ × n × n =>
    (((1 : Γ →* points G k) x.1 : GL n k) : Matrix n n k) x.2.1 x.2.2)).2 ⟨1, rfl⟩ h
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

/-- A coordinate of a group element that some representation moves is not constant modulo the
relations: here `Γ = G = GL_1(ℚ)` with its tautological representation, and the element `2`. -/
theorem X_sub_one_notMem_repRelations :
    (X ((GeneralLinearGroup.scalar (Fin 1) (Units.mk0 (2 : ℚ) two_ne_zero) :
      GL (Fin 1) ℚ), 0, 0) - 1 : MvPolynomial (GL (Fin 1) ℚ × Fin 1 × Fin 1) ℚ) ∉
      repRelations (GL (Fin 1) ℚ) (⊤ : Subgroup (GL (Fin 1) ℚ)) := by
  intro h
  have h1 := (repRelations_le_ker_iff (aeval fun x : GL (Fin 1) ℚ × Fin 1 × Fin 1 =>
    (((((toPoints (⊤ : Subgroup (GL (Fin 1) ℚ))).comp Subgroup.topEquiv.symm.toMonoidHom) x.1 :
      GL (Fin 1) ℚ)) : Matrix (Fin 1) (Fin 1) ℚ) x.2.1 x.2.2)).2 ⟨_, rfl⟩ h
  rw [RingHom.mem_ker, map_sub, map_one, aeval_X] at h1
  change ((GeneralLinearGroup.scalar (Fin 1) (Units.mk0 (2 : ℚ) two_ne_zero) : GL (Fin 1) ℚ) :
    Matrix (Fin 1) (Fin 1) ℚ) 0 0 - 1 = 0 at h1
  rw [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply_eq] at h1
  norm_num at h1

/-! ### The universal representation and its universal property -/

/-- The universal representation sends `γ` to the matrix of its coordinates `x_{γ,i,j}`. -/
theorem universalRep_apply (γ : Γ) (i j : n) :
    ((RepresentationAlgebra.universalRep (G := G) γ : GL n (RepresentationAlgebra Γ G)) :
      Matrix n n (RepresentationAlgebra Γ G)) i j = Ideal.Quotient.mk _ (X (γ, i, j)) := rfl

/-- The homomorphism `lift ρ` sends the coordinate `x_{γ,i,j}` to the entry `ρ(γ)_{ij}`. -/
theorem lift_mk_X (ρ : Γ →* points G A) (γ : Γ) (i j : n) :
    RepresentationAlgebra.lift ρ (Ideal.Quotient.mk _ (X (γ, i, j))) =
      ((ρ γ : GL n A) : Matrix n n A) i j :=
  aeval_X _ _

/-- Every representation factors through the universal one: `ρ = G(lift ρ) ∘ ρ_U`. -/
theorem pointsMap_lift_comp_universalRep (ρ : Γ →* points G A) :
    (pointsMap G (RepresentationAlgebra.lift ρ)).comp RepresentationAlgebra.universalRep = ρ :=
  MonoidHom.ext fun γ => Subtype.ext (Units.ext (Matrix.ext fun i j => lift_mk_X ρ γ i j))

/-- The factorisation matrix by matrix: applying `lift ρ` to the entries of the universal matrix
of `γ` gives the matrix `ρ(γ)`, with rows and columns in their places. -/
theorem map_lift_universalRep (ρ : Γ →* points G A) (γ : Γ) :
    ((RepresentationAlgebra.universalRep (G := G) γ : GL n (RepresentationAlgebra Γ G)) :
      Matrix n n (RepresentationAlgebra Γ G)).map (RepresentationAlgebra.lift ρ) =
      ((ρ γ : GL n A) : Matrix n n A) :=
  Matrix.ext fun i j => lift_mk_X ρ γ i j

/-- An algebra homomorphism is recovered from the representation it induces:
`f = lift (G(f) ∘ ρ_U)`. -/
theorem lift_pointsMap_comp_universalRep (f : RepresentationAlgebra Γ G →ₐ[k] A) :
    RepresentationAlgebra.lift ((pointsMap G f).comp RepresentationAlgebra.universalRep) = f :=
  Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun x =>
    lift_mk_X ((pointsMap G f).comp RepresentationAlgebra.universalRep) x.1 x.2.1 x.2.2)

/-- The universal property: for every `k`-algebra `A` and every representation `ρ : Γ → G(A)`
there is exactly one algebra homomorphism `f : R(Γ, G) → A` with `ρ = G(f) ∘ ρ_U`. -/
theorem existsUnique_pointsMap_comp_universalRep (ρ : Γ →* points G A) :
    ∃! f : RepresentationAlgebra Γ G →ₐ[k] A,
      (pointsMap G f).comp RepresentationAlgebra.universalRep = ρ :=
  ⟨RepresentationAlgebra.lift ρ, pointsMap_lift_comp_universalRep ρ,
    fun f hf => by rw [← hf, lift_pointsMap_comp_universalRep]⟩

/-- `ρ ↦ lift ρ` is a bijection from the representations `Γ → G(A)` onto the algebra
homomorphisms `R(Γ, G) → A`: the representation algebra represents `A ↦ Hom(Γ, G(A))`. -/
theorem lift_bijective : Function.Bijective
    (RepresentationAlgebra.lift :
      (Γ →* points G A) → RepresentationAlgebra Γ G →ₐ[k] A) :=
  ⟨fun ρ ρ' h => by
    rw [← pointsMap_lift_comp_universalRep ρ, h, pointsMap_lift_comp_universalRep],
    fun f => ⟨_, lift_pointsMap_comp_universalRep f⟩⟩

/-- A group element on which the universal representation is trivial is in the kernel of every
representation. -/
theorem eq_one_of_universalRep_eq_one {γ : Γ}
    (h : RepresentationAlgebra.universalRep (G := G) γ = 1) (ρ : Γ →* points G A) :
    ρ γ = 1 := by
  rw [← pointsMap_lift_comp_universalRep ρ, MonoidHom.comp_apply, h, map_one]

/-- The universal representation of `G` itself is faithful, because the tautological one is. -/
theorem universalRep_self_injective : Function.Injective
    (RepresentationAlgebra.universalRep : G →* points G (RepresentationAlgebra G G)) := by
  intro g h e
  have h1 := congrArg (pointsMap G (RepresentationAlgebra.lift (toPoints G))) e
  rw [← MonoidHom.comp_apply, ← MonoidHom.comp_apply, pointsMap_lift_comp_universalRep] at h1
  exact Subtype.ext (congrArg (fun x : points G k => (x : GL n k)) h1)

/-- The universal representation into the trivial group is trivial. -/
theorem universalRep_bot (γ : Γ) :
    RepresentationAlgebra.universalRep (G := (⊥ : Subgroup (GL n k))) γ = 1 := by
  have h : ∀ g : GL n (RepresentationAlgebra Γ (⊥ : Subgroup (GL n k))),
      g ∈ points (⊥ : Subgroup (GL n k))
        (RepresentationAlgebra Γ (⊥ : Subgroup (GL n k))) → g = 1 := fun g hg => by
    rwa [points_bot, Subgroup.mem_bot] at hg
  exact Subtype.ext (h _ (RepresentationAlgebra.universalRep γ).2)

/-- The universal representation into `SL_n` has determinant one. -/
theorem det_universalRep_specialLinearGroup [Infinite k] (γ : Γ) :
    ((RepresentationAlgebra.universalRep
      (G := (Matrix.SpecialLinearGroup.toGL (n := n) (R := k)).range) γ :
        GL n (RepresentationAlgebra Γ (Matrix.SpecialLinearGroup.toGL (n := n) (R := k)).range)) :
      Matrix n n (RepresentationAlgebra Γ
        (Matrix.SpecialLinearGroup.toGL (n := n) (R := k)).range)).det = 1 :=
  (mem_points_specialLinearGroup_iff _).1 (RepresentationAlgebra.universalRep γ).2

/-! ### The representation algebra -/

/-- The representation algebra is never the zero ring. -/
theorem nontrivial_representationAlgebra : Nontrivial (RepresentationAlgebra Γ G) :=
  Ideal.Quotient.nontrivial_iff.2 fun h =>
    one_notMem_repRelations ((Ideal.eq_top_iff_one _).1 h)

/-- If every coordinate is constant modulo the relations, the representation algebra is `k`. -/
theorem algebraMap_bijective_of_forall_mem
    (h : ∀ (γ : Γ) (i j : n), (X (γ, i, j) - C ((1 : Matrix n n k) i j) :
      MvPolynomial (Γ × n × n) k) ∈ repRelations Γ G) :
    Function.Bijective (algebraMap k (RepresentationAlgebra Γ G)) := by
  have := nontrivial_representationAlgebra (Γ := Γ) (G := G)
  refine ⟨(algebraMap k (RepresentationAlgebra Γ G)).injective, fun x => ?_⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨a, rfl⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩
  | mul_X p x hp =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨γ, i, j⟩ := x
    refine ⟨a * (1 : Matrix n n k) i j, ?_⟩
    rw [map_mul, ha, map_mul]
    congr 1
    exact (Ideal.Quotient.eq.2 (h γ i j)).symm

/-- For the trivial group `Γ` the representation algebra is `k`: there is one representation. -/
theorem algebraMap_bijective_of_subsingleton [Subsingleton Γ] :
    Function.Bijective (algebraMap k (RepresentationAlgebra Γ G)) :=
  algebraMap_bijective_of_forall_mem fun γ i j => by
    rw [Subsingleton.elim γ 1]
    exact one_mem_repRelations i j

/-- For the trivial group `G` the representation algebra is `k`. -/
theorem algebraMap_bijective_bot :
    Function.Bijective (algebraMap k (RepresentationAlgebra Γ (⊥ : Subgroup (GL n k)))) :=
  algebraMap_bijective_of_forall_mem fun γ i j => by
    have h := rename_mem_repRelations (G := (⊥ : Subgroup (GL n k))) γ
      (q := X (i, j) - C ((1 : Matrix n n k) i j)) (by
        intro g hg
        rw [Subgroup.mem_bot.1 hg, map_sub, aeval_X, aeval_C, Units.val_one]
        exact sub_self _)
    rwa [map_sub, rename_X, rename_C] at h

/-- The representation algebra keeps its nilpotents. In characteristic two the scheme of the
representations of the group of order two in `GL_1` is the group scheme `μ₂`, which is not
reduced: the class of `x_σ - 1` has square zero, and it is not zero, because `σ ↦ 1 + ε` is a
representation over the dual numbers. -/
theorem not_isReduced_representationAlgebra_of_charTwo [Infinite k] [CharP k 2] :
    ¬ IsReduced (RepresentationAlgebra (Multiplicative (ZMod 2))
      (⊤ : Subgroup (GL (Fin 1) k))) := by
  intro hred
  have h2k : (2 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 2
  -- the class of `x_σ` squares to one
  have h1 := Ideal.Quotient.eq_zero_iff_mem.2 (mul_mem_repRelations
    (G := (⊤ : Subgroup (GL (Fin 1) k))) (Multiplicative.ofAdd (1 : ZMod 2))
    (Multiplicative.ofAdd (1 : ZMod 2)) 0 0)
  have h3 := Ideal.Quotient.eq_zero_iff_mem.2 (one_mem_repRelations
    (Γ := Multiplicative (ZMod 2)) (G := (⊤ : Subgroup (GL (Fin 1) k))) 0 0)
  have hσ : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := rfl
  rw [hσ, map_sub, Fin.sum_univ_one, map_mul] at h1
  rw [map_sub, Matrix.one_apply_eq, C_1, map_one] at h3
  have h2R : (2 : RepresentationAlgebra (Multiplicative (ZMod 2))
      (⊤ : Subgroup (GL (Fin 1) k))) = 0 := by
    rw [← map_ofNat (algebraMap k (RepresentationAlgebra (Multiplicative (ZMod 2))
      (⊤ : Subgroup (GL (Fin 1) k)))) 2, h2k, map_zero]
  have hsq : (Ideal.Quotient.mk (repRelations (Multiplicative (ZMod 2))
      (⊤ : Subgroup (GL (Fin 1) k))) (X (Multiplicative.ofAdd (1 : ZMod 2), 0, 0)) - 1) ^ 2 = 0 := by
    linear_combination h3 - h1 + (1 - Ideal.Quotient.mk (repRelations (Multiplicative (ZMod 2))
      (⊤ : Subgroup (GL (Fin 1) k))) (X (Multiplicative.ofAdd (1 : ZMod 2), 0, 0))) * h2R
  have h0 := IsReduced.eq_zero _ ⟨2, hsq⟩
  -- the representation `σ ↦ 1 + ε` over the dual numbers
  have hu : (1 + DualNumber.eps : DualNumber k) * (1 + DualNumber.eps) = 1 := by
    have h2D : (2 : DualNumber k) = 0 := by
      rw [← map_ofNat (algebraMap k (DualNumber k)) 2, h2k, map_zero]
    linear_combination (DualNumber.eps_mul_eps (R := k)) + DualNumber.eps * h2D
  let g : points (⊤ : Subgroup (GL (Fin 1) k)) (DualNumber k) :=
    ⟨GeneralLinearGroup.scalar (Fin 1) ⟨1 + DualNumber.eps, 1 + DualNumber.eps, hu, hu⟩, by
      rw [points_top]; exact Subgroup.mem_top _⟩
  have hg : g * g = 1 := Subtype.ext (by
    rw [Subgroup.coe_mul, ← map_mul, OneMemClass.coe_one]
    rw [show (⟨1 + DualNumber.eps, 1 + DualNumber.eps, hu, hu⟩ : (DualNumber k)ˣ) *
      ⟨1 + DualNumber.eps, 1 + DualNumber.eps, hu, hu⟩ = 1 from Units.ext hu, map_one])
  let φ : ZMod 2 →+ Additive (points (⊤ : Subgroup (GL (Fin 1) k)) (DualNumber k)) :=
    ZMod.lift 2 ⟨zmultiplesHom _ (Additive.ofMul g), by
      rw [zmultiplesHom_apply, natCast_zsmul, two_nsmul, ← ofMul_mul, hg, ofMul_one]⟩
  have hφ : φ 1 = Additive.ofMul g := by
    rw [← Int.cast_one, ZMod.lift_coe, zmultiplesHom_apply, one_smul]
  let ρ : Multiplicative (ZMod 2) →* points (⊤ : Subgroup (GL (Fin 1) k)) (DualNumber k) :=
    AddMonoidHom.toMultiplicativeLeft φ
  have hρ : ρ (Multiplicative.ofAdd (1 : ZMod 2)) = g := congrArg Additive.toMul hφ
  have h5 := congrArg (RepresentationAlgebra.lift ρ) h0
  rw [map_sub, lift_mk_X, hρ, map_one (RepresentationAlgebra.lift ρ),
    map_zero (RepresentationAlgebra.lift ρ)] at h5
  have h6 : ((g : GL (Fin 1) (DualNumber k)) : Matrix (Fin 1) (Fin 1) (DualNumber k)) 0 0 =
      1 + DualNumber.eps := by
    show ((GeneralLinearGroup.scalar (Fin 1) _ : GL (Fin 1) (DualNumber k)) :
      Matrix (Fin 1) (Fin 1) (DualNumber k)) 0 0 = _
    rw [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
  rw [h6, add_sub_cancel_left] at h5
  exact one_ne_zero (TrivSqZeroExt.inr_injective (R := k) (M := k) h5)

/-- The representation algebra of `ℤ` represents `G`: its `A`-valued points are the elements
of `G(A)`, by evaluating the universal representation at the generator. -/
theorem pointsMap_universalRep_ofAdd_one_bijective :
    Function.Bijective (fun f : RepresentationAlgebra (Multiplicative ℤ) G →ₐ[k] A =>
      pointsMap G f (RepresentationAlgebra.universalRep (Multiplicative.ofAdd 1))) := by
  constructor
  · intro f f' h
    rw [← lift_pointsMap_comp_universalRep f, ← lift_pointsMap_comp_universalRep f']
    exact congrArg _ (MonoidHom.ext_mint h)
  · intro M
    refine ⟨RepresentationAlgebra.lift (zpowersHom (points G A) M), ?_⟩
    have h := DFunLike.congr_fun (pointsMap_lift_comp_universalRep
      (zpowersHom (points G A) M)) (Multiplicative.ofAdd 1)
    rw [MonoidHom.comp_apply] at h
    refine h.trans ?_
    rw [zpowersHom_apply, toAdd_ofAdd, zpow_one]

/-! ### The representation scheme -/

/-- The representation scheme is affine, with the representation algebra as its ring of global
functions. -/
theorem isAffine_representationScheme :
    AlgebraicGeometry.IsAffine (representationScheme Γ G) ∧
      Nonempty ((representationScheme Γ G).presheaf.obj (Opposite.op ⊤) ≅
        CommRingCat.of (RepresentationAlgebra Γ G)) :=
  ⟨AlgebraicGeometry.isAffine_Spec _, ⟨AlgebraicGeometry.Scheme.ΓSpecIso _⟩⟩

/-- For the trivial group `Γ` the representation scheme is a single point. -/
theorem subsingleton_representationScheme [Subsingleton Γ] :
    Subsingleton (representationScheme Γ G) :=
  (PrimeSpectrum.comap_injective_of_surjective (algebraMap k (RepresentationAlgebra Γ G))
    algebraMap_bijective_of_subsingleton.2).subsingleton

/-- The representation scheme of any group into the trivial group is a single point. -/
theorem subsingleton_representationScheme_bot :
    Subsingleton (representationScheme Γ (⊥ : Subgroup (GL n k))) :=
  (PrimeSpectrum.comap_injective_of_surjective
    (algebraMap k (RepresentationAlgebra Γ (⊥ : Subgroup (GL n k))))
    algebraMap_bijective_bot.2).subsingleton

/-- The representation scheme need not be reduced. In characteristic two the scheme of the
representations of the group of order two in `GL_1` is the group scheme `μ₂`, a point with
the nilpotent function `x_σ - 1`. -/
theorem not_isReduced_representationScheme_of_charTwo [Infinite k] [CharP k 2] :
    ¬ AlgebraicGeometry.IsReduced (representationScheme (Multiplicative (ZMod 2))
      (⊤ : Subgroup (GL (Fin 1) k))) := fun h =>
  not_isReduced_representationAlgebra_of_charTwo
    ((AlgebraicGeometry.affine_isReduced_iff _).1 h)

/-- The point of the representation scheme given by a representation `ρ : Γ → G(k)`: the kernel
of the homomorphism `h_ρ = lift ρ : R(Γ, G) → k`. -/
noncomputable def closedPoint (ρ : Γ →* points G k) : representationScheme Γ G :=
  (⟨RingHom.ker (RepresentationAlgebra.lift ρ), RingHom.ker_isPrime _⟩ :
    PrimeSpectrum (RepresentationAlgebra Γ G))

/-- The kernel of `h_ρ` is a maximal ideal: a representation `Γ → G(k)` gives a closed point. -/
theorem isClosed_singleton_closedPoint (ρ : Γ →* points G k) :
    IsClosed ({closedPoint ρ} : Set (representationScheme Γ G)) :=
  (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2
    (RingHom.ker_isMaximal_of_surjective _ fun c => ⟨algebraMap k _ c, AlgHom.commutes _ c⟩)

/-- Different representations give different closed points. -/
theorem closedPoint_injective :
    Function.Injective (closedPoint : (Γ →* points G k) → representationScheme Γ G) := by
  intro ρ ρ' h
  have hk : RingHom.ker (RepresentationAlgebra.lift ρ) =
      RingHom.ker (RepresentationAlgebra.lift ρ') :=
    congrArg (fun x : PrimeSpectrum (RepresentationAlgebra Γ G) => x.asIdeal) h
  refine lift_bijective.1 (AlgHom.ext fun x => ?_)
  have hx : x - algebraMap k _ (RepresentationAlgebra.lift ρ x) ∈
      RingHom.ker (RepresentationAlgebra.lift ρ) := by
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      sub_self]
  rw [hk, RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
    sub_eq_zero] at hx
  exact hx.symm

/-- For a finitely generated group the representation algebra is finitely generated: the
coordinates of a finite generating set and of its inverses generate it. -/
theorem finiteType_representationAlgebra [Group.FG Γ] :
    Algebra.FiniteType k (RepresentationAlgebra Γ G) := by
  obtain ⟨S, hS, hfin⟩ := Group.fg_iff.1 (inferInstance : Group.FG Γ)
  have hT : ((fun x : Γ × n × n => (Ideal.Quotient.mk (repRelations Γ G) (X x))) ''
      ((S ∪ S⁻¹) ×ˢ Set.univ)).Finite := ((hfin.union hfin.inv).prod Set.finite_univ).image _
  refine ⟨⟨hT.toFinset, ?_⟩⟩
  rw [Set.Finite.coe_toFinset]
  have hX : ∀ (γ : Γ) (i j : n), Ideal.Quotient.mk (repRelations Γ G) (X (γ, i, j)) ∈
      Algebra.adjoin k ((fun x : Γ × n × n => (Ideal.Quotient.mk (repRelations Γ G) (X x))) ''
        ((S ∪ S⁻¹) ×ˢ Set.univ)) := by
    intro γ
    have hγ : γ ∈ Submonoid.closure (S ∪ S⁻¹) := by
      rw [← Subgroup.closure_toSubmonoid, hS]
      exact Submonoid.mem_top γ
    induction hγ using Submonoid.closure_induction with
    | mem γ h =>
      exact fun i j => Algebra.subset_adjoin ⟨(γ, i, j), ⟨h, Set.mem_univ _⟩, rfl⟩
    | one =>
      intro i j
      rw [Ideal.Quotient.eq.2 (one_mem_repRelations (Γ := Γ) (G := G) i j)]
      exact Subalgebra.algebraMap_mem _ _
    | mul γ δ _ _ hγ hδ =>
      intro i j
      rw [Ideal.Quotient.eq.2 (mul_mem_repRelations (G := G) γ δ i j), map_sum]
      exact Subalgebra.sum_mem _ fun l _ => by
        rw [map_mul]
        exact Subalgebra.mul_mem _ (hγ i l) (hδ l j)
  have key : ∀ p : MvPolynomial (Γ × n × n) k, Ideal.Quotient.mk (repRelations Γ G) p ∈
      Algebra.adjoin k ((fun x : Γ × n × n => (Ideal.Quotient.mk (repRelations Γ G) (X x))) ''
        ((S ∪ S⁻¹) ×ˢ Set.univ)) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => exact Subalgebra.algebraMap_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact Subalgebra.add_mem _ hp hq
    | mul_X p x hp =>
      rw [map_mul]
      exact Subalgebra.mul_mem _ hp (hX x.1 x.2.1 x.2.2)
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact key p

/-- Over an algebraically closed field and for a finitely generated group, the closed points of
the representation scheme are exactly the points given by the representations `Γ → G(k)`. -/
theorem range_closedPoint [IsAlgClosed k] [Group.FG Γ] :
    Set.range (closedPoint : (Γ →* points G k) → representationScheme Γ G) =
      {x | IsClosed {x}} := by
  refine Set.Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨ρ, rfl⟩
    exact isClosed_singleton_closedPoint ρ
  · let y : PrimeSpectrum (RepresentationAlgebra Γ G) := x
    have hm : y.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal y).1 hx
    let _ : Field (RepresentationAlgebra Γ G ⧸ y.asIdeal) := Ideal.Quotient.field _
    have hft : Algebra.FiniteType k (RepresentationAlgebra Γ G ⧸ y.asIdeal) :=
      have := finiteType_representationAlgebra (Γ := Γ) (G := G)
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k y.asIdeal)
        (Ideal.Quotient.mkₐ_surjective k _)
    have hfin : Module.Finite k (RepresentationAlgebra Γ G ⧸ y.asIdeal) :=
      finite_of_finite_type_of_isJacobsonRing k _
    have hbij : Function.Bijective (algebraMap k (RepresentationAlgebra Γ G ⧸ y.asIdeal)) :=
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    let e : k ≃ₐ[k] RepresentationAlgebra Γ G ⧸ y.asIdeal :=
      AlgEquiv.ofBijective (Algebra.ofId k _) hbij
    let f : RepresentationAlgebra Γ G →ₐ[k] k :=
      (e.symm : _ →ₐ[k] k).comp (Ideal.Quotient.mkₐ k y.asIdeal)
    refine ⟨(pointsMap G f).comp RepresentationAlgebra.universalRep, ?_⟩
    refine PrimeSpectrum.ext (Ideal.ext fun r => ?_)
    change r ∈ RingHom.ker (RepresentationAlgebra.lift
      ((pointsMap G f).comp RepresentationAlgebra.universalRep)) ↔ r ∈ y.asIdeal
    rw [lift_pointsMap_comp_universalRep, RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem]
    exact e.symm.map_eq_zero_iff

end RepresentationSchemeSanity
