/-
The Alexander module of the group of a cable.
-/
import Canon.Lemmas.Alexander.CrossedHom
import Canon.Lemmas.Alexander.TorusKnot
import Canon.Lemmas.LaurentPolynomial.ExpandOrder
import Mathlib.RingTheory.FiniteType

/-!
# The Alexander module of the group of a cable

The group `P` of a cable of type `(p, q)` of a knot with group `G` is the pushout of `G` and an
infinite cyclic group along `m = μ ^ p λ ^ q` and `c ^ q` (`Alexander.IsCablePushout`).  It maps to
the torus knot group `⟨x, y | x ^ p = y ^ q⟩` by `g ↦ x ^ φ g` and `c ↦ y`, and when the class of
`m μ ^ (-p)` in the Alexander module of `G` vanishes, the Alexander module of `P` is the sum of
that of `G`, with `T ^ q` substituted for `T`, and that of the torus knot group.

## Main results

* `Alexander.crossClass_eq_zero_of_commute`: peripheral elements have vanishing class.
* `Alexander.exists_cableHom`, `Alexander.cableHom_surjective`, `Alexander.ker_cableHom`
* `Alexander.exists_linearEquiv_cableModule`
* `Alexander.IsAlexanderPolynomialOfGroup.cable`
* `Alexander.exists_intCast_smul_eq_zero_of_cableHom`
-/

open LaurentPolynomial

noncomputable section

namespace Alexander

section Cross

variable {G : Type*} [Group G] (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ) (μ : G)
  (hμ : φ μ = Multiplicative.ofAdd 1)

/-- The crossed class vanishes at the unit element. -/
theorem crossClass_one : crossClass φ hφ μ hμ 1 = 0 := by
  have h := crossClass_mul φ hφ μ hμ 1 1
  rwa [mul_one, map_one, toAdd_one, T_zero, one_smul, left_eq_add] at h

/-- The crossed class of an inverse. -/
theorem crossClass_inv (g : G) :
    crossClass φ hφ μ hμ g⁻¹ =
      -((T (-(φ g).toAdd) : ℤ[T;T⁻¹]) • crossClass φ hφ μ hμ g) := by
  have h := crossClass_mul φ hφ μ hμ g⁻¹ g
  rw [inv_mul_cancel, crossClass_one, map_inv, toAdd_inv] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The crossed class vanishes at the powers of `μ`. -/
theorem crossClass_zpow_self (n : ℤ) : crossClass φ hφ μ hμ (μ ^ n) = 0 := by
  have h : (⟨μ ^ n * μ ^ (-(Multiplicative.toAdd (φ (μ ^ n)))),
      MonoidHom.mem_ker.2 (map_mul_zpow_neg_eq_one φ μ hμ (μ ^ n))⟩ : φ.ker) = 1 := by
    apply Subtype.ext
    simp [map_zpow, hμ]
  unfold crossClass
  rw [h]
  rfl

include hμ in
/-- If the kernel of `φ` is the commutator subgroup, `T - 1` acts surjectively on the Alexander
module. -/
theorem exists_T_sub_one_smul_eq (hker : φ.ker = commutator G) (x : Alexander.Module φ hφ) :
    ∃ y : Alexander.Module φ hφ, ((T 1 - 1 : ℤ[T;T⁻¹])) • y = x := by
  suffices H : ∀ g ∈ commutator G,
      ∃ y : Alexander.Module φ hφ, (T 1 - 1 : ℤ[T;T⁻¹]) • y = crossClass φ hφ μ hμ g by
    induction x using Module.induction_on with
    | h k =>
      rw [← crossClass_of_mem_ker φ hφ μ hμ k]
      exact H k (hker ▸ k.2)
  intro g hg
  rw [commutator_eq_closure] at hg
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨a, b, rfl⟩ := hg
    refine ⟨geom (φ a).toAdd • crossClass φ hφ μ hμ b -
      geom (φ b).toAdd • crossClass φ hφ μ hμ a, ?_⟩
    rw [commutatorElement_def, crossClass_mul, crossClass_mul, crossClass_mul, crossClass_inv,
      crossClass_inv]
    simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, smul_neg, smul_sub, smul_smul, ← T_add]
    rw [show (φ a).toAdd + (φ b).toAdd + -(φ a).toAdd = (φ b).toAdd by ring, add_neg_cancel,
      T_zero, one_smul, mul_comm (T 1 - 1 : ℤ[T;T⁻¹]), mul_comm (T 1 - 1 : ℤ[T;T⁻¹]),
      geom_mul, geom_mul, sub_smul, sub_smul, one_smul, one_smul]
    abel
  | one => exact ⟨0, by rw [crossClass_one, smul_zero]⟩
  | mul g h _ _ hg hh =>
    obtain ⟨y, hy⟩ := hg
    obtain ⟨z, hz⟩ := hh
    refine ⟨y + (T (φ g).toAdd : ℤ[T;T⁻¹]) • z, ?_⟩
    rw [crossClass_mul, smul_add, hy, smul_comm, hz]
  | inv g _ hg =>
    obtain ⟨y, hy⟩ := hg
    refine ⟨-((T (-(φ g).toAdd) : ℤ[T;T⁻¹]) • y), ?_⟩
    rw [crossClass_inv, smul_neg, smul_comm, hy]

/-- In a finitely generated Alexander module of a group with infinite cyclic abelianisation, the
class of an element that commutes with `μ` vanishes, up to its power of `μ`. -/
theorem crossClass_eq_zero_of_commute (hker : φ.ker = commutator G)
    [_root_.Module.Finite ℤ[T;T⁻¹] (Alexander.Module φ hφ)] {g : G} (hg : Commute μ g) :
    crossClass φ hφ μ hμ g = 0 := by
  have hinj := OrzechProperty.injective_of_surjective_endomorphism
    ((T 1 - 1 : ℤ[T;T⁻¹]) • LinearMap.id : Alexander.Module φ hφ →ₗ[ℤ[T;T⁻¹]] _)
    fun x => exists_T_sub_one_smul_eq φ hφ μ hμ hker x
  apply hinj
  have h := congrArg (crossClass φ hφ μ hμ) hg.eq
  rw [crossClass_mul, crossClass_mul, crossClass_self, hμ, toAdd_ofAdd, zero_add, smul_zero,
    add_zero] at h
  simp [sub_smul, h]

/-- The hypothesis on `m = μ ^ p * λ ^ q`, for `λ` in the kernel commuting with `μ`. -/
theorem crossClass_zpow_mul_zpow_eq_zero (hker : φ.ker = commutator G)
    [_root_.Module.Finite ℤ[T;T⁻¹] (Alexander.Module φ hφ)] {l : G} (hl : Commute μ l) (p q : ℤ) :
    crossClass φ hφ μ hμ (μ ^ p * l ^ q) = 0 := by
  rw [crossClass_mul, crossClass_zpow_self,
    crossClass_eq_zero_of_commute φ hφ μ hμ hker (hl.zpow_right q), smul_zero, add_zero]

end Cross

/-- A homomorphism to a semidirect product over `φ` induces a linear map on the Alexander module,
which sends the crossed class of `g` to the first component of the image of `g` when it sends the
element `m` to the generator. -/
theorem exists_linearMap_of_semi {Γ : Type*} [Group Γ] (φ : Γ →* Multiplicative ℤ)
    (hφ : Function.Surjective φ) {m : Γ} (hm : φ m = Multiplicative.ofAdd 1)
    {A : Type*} [AddCommGroup A] [_root_.Module ℤ[T;T⁻¹] A]
    (H : Γ →* Multiplicative A ⋊[tAut A] Multiplicative ℤ) (hH : ∀ g, (H g).right = φ g)
    (hHm : H m = SemidirectProduct.inr (Multiplicative.ofAdd 1)) :
    ∃ f : Alexander.Module φ hφ →ₗ[ℤ[T;T⁻¹]] A,
      (∀ k : φ.ker, f (Module.mk φ hφ k) = (H k).left.toAdd) ∧
        ∀ g, f (crossClass φ hφ m hm g) = (H g).left.toAdd := by
  have hker : ∀ k : φ.ker, (H k).right = 1 := fun k => by rw [hH]; exact MonoidHom.mem_ker.1 k.2
  let F : φ.ker →* Multiplicative A :=
    { toFun := fun k => (H k).left
      map_one' := by rw [OneMemClass.coe_one, map_one]; rfl
      map_mul' := fun k l => by
        rw [Subgroup.coe_mul, map_mul, SemidirectProduct.mul_left, hker k, map_one]
        rfl }
  refine ⟨Module.liftLinear φ hφ F fun g k => ?_, fun k => rfl, fun g => ?_⟩
  · change ((H (g * k * g⁻¹)).left).toAdd = _
    rw [map_mul, map_mul, map_inv, semi_conj_left _ _ (hker k), tAut_apply, hH]
    rfl
  · rw [crossClass, Module.liftLinear_mk]
    change ((H (g * m ^ (-(φ g).toAdd))).left).toAdd = _
    rw [map_mul, map_zpow, hHm, ← map_zpow, SemidirectProduct.mul_left,
      SemidirectProduct.left_inr, map_one, mul_one]

/-- `P` is the pushout of `G` and an infinite cyclic group with generator `c` along `m` and
`c ^ q`. -/
structure IsCablePushout {G P : Type} [Group G] [Group P] (j : G →* P) (c : P) (m : G) (q : ℤ) :
    Prop where
  /-- The relation. -/
  rel : j m = c ^ q
  /-- A homomorphism on `G` and an image of `c` that satisfy the relation extend. -/
  exists_hom : ∀ (H : Type) [Group H] (f : G →* H) (x : H), f m = x ^ q →
    ∃ h : P →* H, h.comp j = f ∧ h c = x
  /-- The extension is unique. -/
  hom_ext : ∀ (H : Type) [Group H] (h h' : P →* H), h.comp j = h'.comp j → h c = h' c → h = h'

variable {G P : Type} [Group G] [Group P] {φ₁ : G →* Multiplicative ℤ} {μ m : G} {j : G →* P}
  {c : P} {p q : ℤ}

/-- The homomorphism of the group of a cable to the torus knot group. -/
theorem exists_cableHom (hP : IsCablePushout j c m q) (hm : φ₁ m = Multiplicative.ofAdd p) :
    ∃ ψ : P →* PresentedGroup {FreeGroup.zpowRelator p q},
      (∀ g, ψ (j g) = PresentedGroup.of 0 ^ (φ₁ g).toAdd) ∧ ψ c = PresentedGroup.of 1 := by
  obtain ⟨h, h1, h2⟩ := hP.exists_hom _ ((zpowersHom _
      (PresentedGroup.of 0 : PresentedGroup {FreeGroup.zpowRelator p q})).comp φ₁)
    (PresentedGroup.of 1) (by
      rw [MonoidHom.comp_apply, hm, zpowersHom_apply, toAdd_ofAdd,
        PresentedGroup.of_zero_zpow_eq_of_one_zpow])
  exact ⟨h, fun g => DFunLike.congr_fun h1 g, h2⟩

section Hom

variable {ψ : P →* PresentedGroup {FreeGroup.zpowRelator p q}}
  (hψj : ∀ g, ψ (j g) = PresentedGroup.of 0 ^ (φ₁ g).toAdd) (hψc : ψ c = PresentedGroup.of 1)

include hψj in
/-- The degree of the image of `g` is `q` times that of `g`. -/
theorem torusGroupHom_cableHom_apply (g : G) :
    torusGroupHom p q (ψ (j g)) = Multiplicative.ofAdd (q * (φ₁ g).toAdd) := by
  rw [hψj, map_zpow, torusGroupHom_of_zero, ← Int.ofAdd_mul]

include hψj hψc in
/-- For coprime `p` and `q` the degree on the group of a cable is surjective. -/
theorem cableHom_surjective (hμ : φ₁ μ = Multiplicative.ofAdd 1) (hpq : IsCoprime p q) :
    Function.Surjective ((torusGroupHom p q).comp ψ) := by
  obtain ⟨u, w, huw⟩ := hpq
  intro z
  refine ⟨(j μ ^ w * c ^ u) ^ z.toAdd, ?_⟩
  simp only [MonoidHom.comp_apply, map_zpow, map_mul, torusGroupHom_cableHom_apply hψj, hψc,
    torusGroupHom_of_one, hμ, toAdd_ofAdd, mul_one]
  rw [← Int.ofAdd_mul, ← Int.ofAdd_mul, ← ofAdd_add, show q * w + p * u = 1 by linarith,
    ← Int.ofAdd_mul, one_mul, ofAdd_toAdd]

include hψj hψc in
/-- For coprime `p` and `q` the kernel of the degree on the group of a cable is the commutator
subgroup. -/
theorem ker_cableHom (hP : IsCablePushout j c m q) (hμ : φ₁ μ = Multiplicative.ofAdd 1)
    (hker : φ₁.ker = commutator G) (hm : φ₁ m = Multiplicative.ofAdd p) (hpq : IsCoprime p q) :
    ((torusGroupHom p q).comp ψ).ker = commutator P := by
  refine le_antisymm (fun g hg => ?_) (Abelianization.commutator_subset_ker _)
  obtain ⟨u, w, huw⟩ := hpq
  set X : Abelianization P := Abelianization.of (j μ) with hX
  set Y : Abelianization P := Abelianization.of c with hY
  have hG : ∀ g : G, Abelianization.of (j g) = X ^ (φ₁ g).toAdd := by
    intro g
    have h1 : g * μ ^ (-(φ₁ g).toAdd) ∈ commutator G := by
      rw [← hker, MonoidHom.mem_ker]
      exact map_mul_zpow_neg_eq_one φ₁ μ hμ g
    have h2 := Abelianization.commutator_subset_ker (Abelianization.of.comp j) h1
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, map_mul, map_zpow, map_mul, map_zpow, zpow_neg,
      mul_inv_eq_one] at h2
    exact h2
  have hXY : X ^ p = Y ^ q := by
    rw [hY, ← map_zpow Abelianization.of c q, ← hP.rel, hG, hm, toAdd_ofAdd]
  set t : Abelianization P := X ^ w * Y ^ u with ht
  have htq : t ^ q = X := by
    rw [ht, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm u q, zpow_mul Y q u, ← hXY, ← zpow_mul,
      ← zpow_add, show w * q + p * u = 1 by linarith, zpow_one]
  have htp : t ^ p = Y := by
    rw [ht, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm w p, zpow_mul X p w, hXY, ← zpow_mul,
      ← zpow_add, show q * w + u * p = 1 by linarith, zpow_one]
  have key : (zpowersHom (Abelianization P) t).comp ((torusGroupHom p q).comp ψ) =
      Abelianization.of := by
    refine hP.hom_ext _ _ _ (MonoidHom.ext fun g => ?_) ?_
    · simp only [MonoidHom.comp_apply, zpowersHom_apply, torusGroupHom_cableHom_apply hψj,
        toAdd_ofAdd, zpow_mul, htq, hG]
    · simp only [MonoidHom.comp_apply, zpowersHom_apply, hψc, torusGroupHom_of_one,
        toAdd_ofAdd, htp, hY]
  rw [← Abelianization.ker_of, MonoidHom.mem_ker, ← key, MonoidHom.comp_apply,
    MonoidHom.mem_ker.1 hg, map_one]

include hψj hψc in
/-- **The Alexander module of the group of a cable.**  It is the product of the module presented
by a presentation matrix of that of `G` with `T ^ q` substituted for `T` and the Alexander module
of the torus knot group, the second component being induced by the map to that group. -/
theorem exists_linearEquiv_cableModule (hP : IsCablePushout j c m q)
    (hφ₁ : Function.Surjective φ₁) (hμ : φ₁ μ = Multiplicative.ofAdd 1)
    (hm : φ₁ m = Multiplicative.ofAdd p) (hm0 : crossClass φ₁ hφ₁ μ hμ m = 0)
    (hpq : IsCoprime p q) (hφ : Function.Surjective ((torusGroupHom p q).comp ψ))
    {s r : ℕ} {M : Matrix (Fin s) (Fin r) ℤ[T;T⁻¹]}
    (hM : _root_.Module.IsPresentationMatrix ℤ[T;T⁻¹] (Alexander.Module φ₁ hφ₁) M) :
    ∃ e : Alexander.Module ((torusGroupHom p q).comp ψ) hφ ≃ₗ[ℤ[T;T⁻¹]]
        ((Fin s → ℤ[T;T⁻¹]) ⧸ LinearMap.range (M.map (expandHom q)).mulVecLin) ×
          Alexander.Module (torusGroupHom p q) (surjective_torusGroupHom hpq),
      ∀ k, (e (Module.mk _ hφ k)).2 =
        Module.mk _ (surjective_torusGroupHom hpq)
          ⟨ψ k, MonoidHom.mem_ker.2 (MonoidHom.mem_ker.1 k.2)⟩ := by
  obtain ⟨u, w, huw⟩ := id hpq
  set φ := (torusGroupHom p q).comp ψ with hφdef
  set φT := torusGroupHom p q with hφT
  have hφT' := surjective_torusGroupHom hpq
  set x : PresentedGroup {FreeGroup.zpowRelator p q} := PresentedGroup.of 0 with hx
  set y : PresentedGroup {FreeGroup.zpowRelator p q} := PresentedGroup.of 1 with hy
  -- elements of degree one
  set t : P := j μ ^ w * c ^ u with ht
  set tT : PresentedGroup {FreeGroup.zpowRelator p q} := x ^ w * y ^ u with htT
  have hψt : ψ t = tT := by
    simp [ht, htT, hψj, hψc, hμ, hx, hy]
  have htT1 : φT tT = Multiplicative.ofAdd 1 := by
    rw [htT, map_mul, map_zpow, map_zpow, hx, hy, hφT, torusGroupHom_of_zero,
      torusGroupHom_of_one, ← Int.ofAdd_mul, ← Int.ofAdd_mul, ← ofAdd_add]
    congr 1
    linarith
  have ht1 : φ t = Multiplicative.ofAdd 1 := by rw [hφdef, MonoidHom.comp_apply, hψt, htT1]
  have hφj : ∀ g, (φ (j g)).toAdd = q * (φ₁ g).toAdd := fun g =>
    congrArg Multiplicative.toAdd (torusGroupHom_cableHom_apply hψj g)
  have hφjk : ∀ k : φ₁.ker, j k ∈ φ.ker := fun k => by
    rw [MonoidHom.mem_ker, ← toAdd_eq_zero, hφj, MonoidHom.mem_ker.1 k.2]
    simp
  set crossG := crossClass φ₁ hφ₁ μ hμ with hcrossG
  set crossT := crossClass φT hφT' tT htT1 with hcrossT
  set crossP := crossClass φ hφ t ht1 with hcrossP
  -- the semilinear map induced by `j`
  let Ψ : Alexander.Module φ₁ hφ₁ →+ Alexander.Module φ hφ :=
    Module.lift φ₁ hφ₁
      { toFun := fun k => Multiplicative.ofAdd (Module.mk φ hφ ⟨j k, hφjk k⟩)
        map_one' := by
          rw [← ofAdd_zero, ← Module.mk_one φ hφ]
          congr 2
          exact Subtype.ext (by simp)
        map_mul' := fun k l => by
          rw [← ofAdd_add, ← Module.mk_mul]
          congr 2
          exact Subtype.ext (by simp) }
  have hΨk : ∀ k, Ψ (Module.mk φ₁ hφ₁ k) = Module.mk φ hφ ⟨j k, hφjk k⟩ := fun k => rfl
  have hΨ : ∀ (a : ℤ[T;T⁻¹]) v, Ψ (a • v) = expandHom q a • Ψ v := by
    refine Module.map_smul_of_T φ₁ hφ₁ (expandHom q) Ψ fun n k => ?_
    obtain ⟨g, hg⟩ := hφ₁ (Multiplicative.ofAdd n)
    have e1 := T_smul_mk φ₁ hφ₁ g k
    rw [hg, toAdd_ofAdd] at e1
    have e2 := T_smul_mk φ hφ (j g) ⟨j k, hφjk k⟩
    rw [hφj, hg, toAdd_ofAdd] at e2
    rw [e1, hΨk, hΨk, expandHom_T, e2]
    congr 1
    exact Subtype.ext (by simp)
  -- the module with the substituted presentation and the semilinear map to it
  obtain ⟨π, hπ, hπker⟩ := hM
  set R := LinearMap.range (M.map (expandHom q)).mulVecLin with hR
  let σv : (Fin s → ℤ[T;T⁻¹]) →+ (Fin s → ℤ[T;T⁻¹]) ⧸ R :=
    R.mkQ.toAddMonoidHom.comp ((expandHom q).toAddMonoidHom.compLeft (Fin s))
  have hσv : π.toAddMonoidHom.ker ≤ σv.ker := by
    intro v hv
    have hv' : v ∈ LinearMap.ker π := hv
    rw [hπker] at hv'
    obtain ⟨z, rfl⟩ := hv'
    refine (Submodule.Quotient.mk_eq_zero R).2 ⟨fun i => expandHom q (z i), ?_⟩
    funext i
    exact ((expandHom q).map_mulVec M z i).symm
  let ι : Alexander.Module φ₁ hφ₁ →+ (Fin s → ℤ[T;T⁻¹]) ⧸ R :=
    π.toAddMonoidHom.liftOfSurjective hπ ⟨σv, hσv⟩
  have hιπ : ∀ v, ι (π v) = σv v := fun v =>
    π.toAddMonoidHom.liftOfRightInverse_comp_apply _ _ ⟨σv, hσv⟩ v
  have hι : ∀ (a : ℤ[T;T⁻¹]) v, ι (a • v) = expandHom q a • ι v := by
    intro a v
    obtain ⟨v, rfl⟩ := hπ v
    rw [← map_smul, hιπ, hιπ]
    show R.mkQ _ = _ • R.mkQ _
    rw [← map_smul]
    congr 1
    funext i
    simp
  let Φ₁ : ((Fin s → ℤ[T;T⁻¹]) ⧸ R) →ₗ[ℤ[T;T⁻¹]] Alexander.Module φ hφ :=
    R.liftQ (Fintype.linearCombination ℤ[T;T⁻¹] fun i => Ψ (π (Pi.single i 1))) (by
      rw [hR, LinearMap.range_le_ker_iff]
      refine LinearMap.pi_ext' fun k => LinearMap.ext_ring ?_
      have h0 : π (M.mulVecLin (Pi.single k 1)) = 0 := by
        rw [← LinearMap.mem_ker, hπker]
        exact LinearMap.mem_range_self _ _
      rw [pi_eq_sum_univ (M.mulVecLin (Pi.single k 1)), map_sum] at h0
      simp only [map_smul] at h0
      have h1 := congrArg Ψ h0
      rw [map_sum, map_zero] at h1
      simp only [hΨ] at h1
      simp [Fintype.linearCombination_apply, Matrix.mulVec_single, ← Pi.single_apply] at h1 ⊢
      simpa [Pi.single_comm] using h1)
  have hΦι : ∀ v, Φ₁ (ι v) = Ψ v := by
    intro v
    obtain ⟨v, rfl⟩ := hπ v
    rw [hιπ]
    show Fintype.linearCombination ℤ[T;T⁻¹] (fun i => Ψ (π (Pi.single i 1)))
      (fun i => expandHom q (v i)) = _
    conv_rhs => rw [pi_eq_sum_univ v, map_sum, map_sum]
    rw [Fintype.linearCombination_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hΨ]
    congr 3
    funext k
    simp [Pi.single_apply, eq_comm]
  -- crossed homomorphisms and their homomorphisms
  have hTmul := crossClass_mul φT hφT' tT htT1
  have hcrossTx : ∀ n : ℤ, (φT (x ^ n)).toAdd = q * n := fun n => by
    rw [map_zpow, hx, hφT, torusGroupHom_of_zero, Int.toAdd_zpow, toAdd_ofAdd, mul_comm]
  let X := semiHom φT (fun v => ((0 : (Fin s → ℤ[T;T⁻¹]) ⧸ R), crossT v)) fun g h => by
    refine Prod.ext (by simp) ?_
    simpa using hTmul g h
  let cG : G → ((Fin s → ℤ[T;T⁻¹]) ⧸ R) × Alexander.Module φT hφT' :=
    fun g => (ι (crossG g), crossT (x ^ (φ₁ g).toAdd))
  let HG := semiHom (φ.comp j) cG fun g h => by
    refine Prod.ext ?_ ?_
    · show ι (crossG (g * h)) = ι (crossG g) + _ • ι (crossG h)
      rw [hcrossG, crossClass_mul, map_add, hι, expandHom_T, MonoidHom.comp_apply, hφj]
    · show crossT (x ^ (φ₁ (g * h)).toAdd) = crossT _ + _ • crossT _
      rw [map_mul, toAdd_mul, zpow_add, hcrossT, hTmul, hcrossTx, MonoidHom.comp_apply, hφj]
  have hXm : HG m = X y ^ q := by
    rw [← map_zpow, hy, ← PresentedGroup.of_zero_zpow_eq_of_one_zpow, ← hx, semiHom_apply,
      semiHom_apply]
    refine SemidirectProduct.ext ?_ ?_
    · show Multiplicative.ofAdd (ι (crossG m), crossT (x ^ (φ₁ m).toAdd)) = _
      rw [hm0, map_zero, hm, toAdd_ofAdd]
    · refine Multiplicative.toAdd.injective ?_
      show (φ (j m)).toAdd = (φT (x ^ p)).toAdd
      rw [hφj, hm, toAdd_ofAdd, hcrossTx]
  obtain ⟨H, hHj, hHc⟩ := hP.exists_hom _ HG (X y) hXm
  have hHj' : ∀ g, H (j g) = HG g := fun g => DFunLike.congr_fun hHj g
  have hHr : ∀ g, (H g).right = φ g := fun g => DFunLike.congr_fun
    (hP.hom_ext _ (SemidirectProduct.rightHom.comp H) φ
      (MonoidHom.ext fun g => by
        simp only [MonoidHom.comp_apply, hHj']
        rfl)
      (by rw [MonoidHom.comp_apply, hHc, hφdef, MonoidHom.comp_apply, hψc]; rfl)) g
  have hXinr : X tT = SemidirectProduct.inr (Multiplicative.ofAdd 1) := by
    rw [semiHom_apply]
    refine SemidirectProduct.ext ?_ htT1
    show Multiplicative.ofAdd ((0 : (Fin s → ℤ[T;T⁻¹]) ⧸ R), crossT tT) = 1
    rw [hcrossT, crossClass_self]
    rfl
  have hHμ : H (j μ) = X x := by
    rw [hHj', semiHom_apply, semiHom_apply]
    refine SemidirectProduct.ext ?_ ?_
    · show Multiplicative.ofAdd (ι (crossG μ), crossT (x ^ (φ₁ μ).toAdd)) = _
      rw [hcrossG, crossClass_self, map_zero, hμ, toAdd_ofAdd, zpow_one]
    · refine Multiplicative.toAdd.injective ?_
      show (φ (j μ)).toAdd = (φT x).toAdd
      rw [hφj, hμ, toAdd_ofAdd, hx, hφT, torusGroupHom_of_zero, toAdd_ofAdd, mul_one]
  obtain ⟨f, hfk, hf⟩ := exists_linearMap_of_semi φ hφ ht1 H hHr (by
    rw [ht, map_mul, map_zpow, map_zpow, hHμ, hHc, ← map_zpow, ← map_zpow, ← map_mul, ← htT,
      hXinr])
  -- the map back on the torus summand
  let HP := semiHom φ crossP (crossClass_mul φ hφ t ht1)
  have hPj : ∀ g, crossP (j g) = Ψ (crossG g) + crossP (j μ ^ (φ₁ g).toAdd) := by
    intro g
    have hk : j (g * μ ^ (-(φ₁ g).toAdd)) * j μ ^ (φ₁ g).toAdd = j g := by
      rw [← map_zpow, ← map_mul, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
    conv_lhs => rw [← hk, hcrossP, crossClass_mul]
    have hk0 : (g * μ ^ (-(φ₁ g).toAdd)) ∈ φ₁.ker :=
      MonoidHom.mem_ker.2 (map_mul_zpow_neg_eq_one φ₁ μ hμ g)
    have e := crossClass_of_mem_ker φ hφ t ht1 ⟨_, hφjk ⟨_, hk0⟩⟩
    rw [show φ (j (g * μ ^ (-(φ₁ g).toAdd))) = 1 from MonoidHom.mem_ker.1 (hφjk ⟨_, hk0⟩),
      toAdd_one, T_zero, one_smul]
    rw [show (crossClass φ hφ t ht1 (j (g * μ ^ (-(φ₁ g).toAdd)))) = _ from e]
    rfl
  have hrel : ∀ a ∈ ({FreeGroup.zpowRelator p q} : Set (FreeGroup (Fin 2))),
      FreeGroup.lift ![HP (j μ), HP c] a = 1 := by
    rintro a rfl
    rw [FreeGroup.zpowRelator, map_mul, map_inv, map_zpow, map_zpow, FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of, mul_inv_eq_one]
    show HP (j μ) ^ p = HP c ^ q
    rw [← map_zpow HP, ← map_zpow HP, ← hP.rel, semiHom_apply, semiHom_apply]
    refine SemidirectProduct.ext ?_ ?_
    · show Multiplicative.ofAdd (crossP (j μ ^ p)) = Multiplicative.ofAdd (crossP (j m))
      rw [hPj m, hm0, map_zero, zero_add, hm, toAdd_ofAdd]
    · refine Multiplicative.toAdd.injective ?_
      show (φ (j μ ^ p)).toAdd = (φ (j m)).toAdd
      rw [map_zpow, Int.toAdd_zpow, hφj, hφj, hm, hμ, toAdd_ofAdd, toAdd_ofAdd]
      ring
  let S := PresentedGroup.toGroup hrel
  have hSx : S x = HP (j μ) := PresentedGroup.toGroup.of hrel
  have hSy : S y = HP c := PresentedGroup.toGroup.of hrel
  have hSr : ∀ g, (S g).right = φT g := DFunLike.congr_fun
    (PresentedGroup.ext (φ := SemidirectProduct.rightHom.comp S) (ψ := φT) fun i => by
      fin_cases i
      · show (S x).right = φT x
        rw [hSx]
        show φ (j μ) = _
        rw [hφdef, MonoidHom.comp_apply, hψj, hμ, toAdd_ofAdd, zpow_one]
      · show (S y).right = φT y
        rw [hSy]
        show φ c = _
        rw [hφdef, MonoidHom.comp_apply, hψc])
  obtain ⟨sT, -, hsT⟩ := exists_linearMap_of_semi φT hφT' htT1 S hSr (by
    rw [htT, map_mul, map_zpow, map_zpow, hSx, hSy, ← map_zpow HP, ← map_zpow HP, ← map_mul HP,
      ← ht, semiHom_apply]
    refine SemidirectProduct.ext ?_ ht1
    show Multiplicative.ofAdd (crossP t) = 1
    rw [hcrossP, crossClass_self]
    rfl)
  have hsTx : ∀ n : ℤ, sT (crossT (x ^ n)) = crossP (j μ ^ n) := fun n => by
    rw [hcrossT, hsT, map_zpow, hSx, ← map_zpow]
    rfl
  have hsTy : sT (crossT y) = crossP c := by
    rw [hcrossT, hsT, hSy]
    rfl
  let Φ := Φ₁.coprod sT
  -- the composites
  have hlin : ∀ (f g : Alexander.Module φT hφT' →ₗ[ℤ[T;T⁻¹]]
      ((Fin s → ℤ[T;T⁻¹]) ⧸ R) × Alexander.Module φT hφT'),
      f (crossT x) = g (crossT x) → f (crossT y) = g (crossT y) → f = g := by
    intro f g hfx hfy
    have e : semiHom φT (fun v => f (crossT v)) (fun a b => by simp [hcrossT, hTmul]) =
        semiHom φT (fun v => g (crossT v)) (fun a b => by simp [hcrossT, hTmul]) :=
      PresentedGroup.ext fun i => by
        fin_cases i
        · show semiHom _ _ _ x = semiHom _ _ _ x
          rw [semiHom_apply, semiHom_apply, hfx]
        · show semiHom _ _ _ y = semiHom _ _ _ y
          rw [semiHom_apply, semiHom_apply, hfy]
    refine Module.linearMap_ext φT hφT' fun k => ?_
    have e' : f (crossT k) = g (crossT k) :=
      congrArg (fun v => v.left.toAdd) (DFunLike.congr_fun e k.1)
    rwa [hcrossT, crossClass_of_mem_ker] at e'
  have h1 : f ∘ₗ Φ = LinearMap.id := by
    refine LinearMap.prod_ext ?_ ?_
    · refine Submodule.linearMap_qext _ (LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_)
      show f (Φ (R.mkQ (Pi.single i 1), 0)) = (R.mkQ (Pi.single i 1), 0)
      have hi : R.mkQ (Pi.single i 1) = ι (π (Pi.single i 1)) := by
        rw [hιπ]
        show R.mkQ _ = R.mkQ _
        congr 1
        funext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk]
      rw [hi, LinearMap.coprod_apply, map_zero, add_zero, hΦι]
      generalize π (Pi.single i 1) = v
      induction v using Module.induction_on with
      | h k =>
        rw [hΨk, hfk]
        show ((H (j k)).left).toAdd = _
        rw [hHj']
        show (ι (crossG k), crossT (x ^ (φ₁ k).toAdd)) = _
        rw [hcrossG, crossClass_of_mem_ker, MonoidHom.mem_ker.1 k.2, toAdd_one, zpow_zero,
          hcrossT, crossClass_one]
    · refine hlin _ _ ?_ ?_
      · show f (Φ (0, crossT x)) = (0, crossT x)
        rw [LinearMap.coprod_apply, map_zero, zero_add, ← zpow_one x, hsTx, zpow_one,
          hcrossP, hf, hHμ, zpow_one]
        rfl
      · show f (Φ (0, crossT y)) = (0, crossT y)
        rw [LinearMap.coprod_apply, map_zero, zero_add, hsTy, hcrossP, hf, hHc]
        rfl
  have hext : ∀ {A : Type} [AddCommGroup A] [_root_.Module ℤ[T;T⁻¹] A]
      (f g : Alexander.Module φ hφ →ₗ[ℤ[T;T⁻¹]] A),
      (∀ a, f (crossP (j a)) = g (crossP (j a))) → f (crossP c) = g (crossP c) → f = g := by
    intro A _ _ f g hfj hfc
    have e : semiHom φ (fun v => f (crossP v)) (fun a b => by
          simp [hcrossP, crossClass_mul]) =
        semiHom φ (fun v => g (crossP v)) (fun a b => by simp [hcrossP, crossClass_mul]) :=
      hP.hom_ext _ _ _ (MonoidHom.ext fun a => by
        simp only [MonoidHom.comp_apply, semiHom_apply, hfj]) (by
        simp only [semiHom_apply, hfc])
    refine Module.linearMap_ext φ hφ fun k => ?_
    have e' : f (crossP k) = g (crossP k) :=
      congrArg (fun v => v.left.toAdd) (DFunLike.congr_fun e k.1)
    rwa [hcrossP, crossClass_of_mem_ker] at e'
  have h2 : Φ ∘ₗ f = LinearMap.id := by
    refine hext _ _ (fun a => ?_) ?_
    · rw [LinearMap.id_apply, LinearMap.comp_apply, hcrossP, hf, ← hcrossP, hPj, hHj']
      show Φ (ι (crossG a), crossT (x ^ (φ₁ a).toAdd)) = _
      rw [LinearMap.coprod_apply, hΦι, hsTx]
    · rw [LinearMap.id_apply, LinearMap.comp_apply, hcrossP, hf, ← hcrossP, hHc]
      show Φ (0, crossT y) = _
      rw [LinearMap.coprod_apply, map_zero, zero_add, hsTy]
  refine ⟨LinearEquiv.ofLinearMap f Φ h1 h2, fun k => ?_⟩
  have hmap : ∀ g, Module.map φ hφ φT hφT' ψ hφdef.symm (crossP g) = crossT (ψ g) := fun g => by
    rw [hcrossP, hcrossT, crossClass, Module.map_mk, crossClass]
    congr 1
    refine Subtype.ext ?_
    show ψ (g * t ^ (-(φ g).toAdd)) = ψ g * tT ^ (-(φT (ψ g)).toAdd)
    rw [map_mul, map_zpow, hψt]
    rfl
  have h3 : (LinearMap.snd ℤ[T;T⁻¹] _ _) ∘ₗ f =
      Module.map φ hφ φT hφT' ψ hφdef.symm := by
    refine hext _ _ (fun a => ?_) ?_
    · rw [hmap, hψj a, LinearMap.comp_apply, hcrossP, hf, hHj']
      rfl
    · rw [hmap, hψc, LinearMap.comp_apply, hcrossP, hf, hHc]
      rfl
  exact (LinearMap.congr_fun h3 (Module.mk φ hφ k)).trans (Module.map_mk ..)

include hψj hψc in
/-- **The Alexander polynomial of a cable.**  If `Δ ≠ 0` is an order of the Alexander module of
`G` and `Δ'` one of that of `⟨x, y | x ^ p = y ^ q⟩`, then `Δ(T ^ q) Δ'` is an Alexander
polynomial of the group of the cable. -/
theorem IsAlexanderPolynomialOfGroup.cable (hP : IsCablePushout j c m q)
    (hφ₁ : Function.Surjective φ₁) (hμ : φ₁ μ = Multiplicative.ofAdd 1)
    (hker : φ₁.ker = commutator G) (hm : φ₁ m = Multiplicative.ofAdd p)
    (hm0 : crossClass φ₁ hφ₁ μ hμ m = 0) (hpq : IsCoprime p q) (hq : q ≠ 0) {Δ Δ' : ℤ[T;T⁻¹]}
    (hΔ : _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ₁ hφ₁) Δ) (hΔ0 : Δ ≠ 0)
    (hΔ' : _root_.Module.IsOrderB ℤ[T;T⁻¹]
      (Alexander.Module (torusGroupHom p q) (surjective_torusGroupHom hpq)) Δ') :
    IsAlexanderPolynomialOfGroup P (expandHom q Δ * Δ') := by
  have hφ := cableHom_surjective hψj hψc hμ hpq
  obtain ⟨s, r, M, hM⟩ : ∃ (s r : ℕ) (M : Matrix (Fin s) (Fin r) ℤ[T;T⁻¹]),
      _root_.Module.IsPresentationMatrix ℤ[T;T⁻¹] (Alexander.Module φ₁ hφ₁) M :=
    _root_.Module.exists_isPresentationMatrix_iff.2 (by
      by_contra hcon
      exact hΔ0 (zero_dvd_iff.1
        ((_root_.Module.isOrder_zero_of_not_finitePresentation hcon).dvd_dvd hΔ).1))
  obtain ⟨e, -⟩ := exists_linearEquiv_cableModule hψj hψc hP hφ₁ hμ hm hm0 hpq hφ hM
  obtain ⟨_⟩ := LaurentPolynomial.nonempty_gcdMonoid_int
  refine ⟨_, hφ, ker_cableHom hψj hψc hP hμ hker hm hpq,
    _root_.Module.IsOrderB.map_linearEquiv e.symm (_root_.Module.IsOrderB.prod ?_ hΔ')⟩
  exact hM.isOrder_map_expandHom hq hΔ hΔ0 ⟨_, Submodule.mkQ_surjective _, Submodule.ker_mkQ _⟩

include hψj hψc in
/-- When the order of the Alexander module of `G` is a unit, the map to the torus knot group is
injective on rational Alexander modules: a class that it kills is killed by an integer. -/
theorem exists_intCast_smul_eq_zero_of_cableHom (hP : IsCablePushout j c m q)
    (hφ₁ : Function.Surjective φ₁) (hμ : φ₁ μ = Multiplicative.ofAdd 1)
    (hm : φ₁ m = Multiplicative.ofAdd p) (hm0 : crossClass φ₁ hφ₁ μ hμ m = 0)
    (hpq : IsCoprime p q) (hq : q ≠ 0) {Δ : ℤ[T;T⁻¹]}
    (hΔ : _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ₁ hφ₁) Δ) (hu : IsUnit Δ)
    (hφ : Function.Surjective ((torusGroupHom p q).comp ψ)) :
    ∃ n : ℤ, n ≠ 0 ∧ ∀ k : ((torusGroupHom p q).comp ψ).ker,
      Module.mk (torusGroupHom p q) (surjective_torusGroupHom hpq)
          ⟨ψ k, MonoidHom.mem_ker.2 (MonoidHom.mem_ker.1 k.2)⟩ = 0 →
        n • Module.mk _ hφ k = 0 := by
  obtain ⟨s, r, M, hM⟩ : ∃ (s r : ℕ) (M : Matrix (Fin s) (Fin r) ℤ[T;T⁻¹]),
      _root_.Module.IsPresentationMatrix ℤ[T;T⁻¹] (Alexander.Module φ₁ hφ₁) M :=
    _root_.Module.exists_isPresentationMatrix_iff.2 (by
      by_contra hcon
      exact hu.ne_zero (zero_dvd_iff.1
        ((_root_.Module.isOrder_zero_of_not_finitePresentation hcon).dvd_dvd hΔ).1))
  obtain ⟨e, he⟩ := exists_linearEquiv_cableModule hψj hψc hP hφ₁ hμ hm hm0 hpq hφ hM
  have hord := hM.isOrder_map_expandHom hq hΔ hu.ne_zero (N := _ ⧸
    LinearMap.range (M.map (expandHom q)).mulVecLin)
    ⟨_, Submodule.mkQ_surjective _, Submodule.ker_mkQ _⟩
  obtain ⟨n, hn, hkill⟩ := hord.exists_intCast_smul_eq_zero (hu.map _)
  refine ⟨n, hn, fun k hk => e.injective ?_⟩
  rw [map_zsmul, map_zero]
  refine Prod.ext (hkill _) ?_
  rw [Prod.smul_snd, he, hk, smul_zero]
  rfl

end Hom

end Alexander
