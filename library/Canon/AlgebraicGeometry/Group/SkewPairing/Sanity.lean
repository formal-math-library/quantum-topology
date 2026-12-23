import Canon.AlgebraicGeometry.Group.SkewPairing
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

universe u

open CategoryTheory AlgebraicGeometry.FunctorOfPoints

namespace AlgebraicGeometry.FunctorOfPoints.SkewPairingSanity

/-- The constant `R`-functor with value the abelian group `M`. -/
abbrev constGroup (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] :
    CommAlgCat.{u} R ⥤ AddCommGrpCat.{u} :=
  (Functor.const _).obj (AddCommGrpCat.of M)

/-- The image of a unit `t ∈ Rˣ` in `Bˣ`. -/
def unitIn {R : Type u} [CommRing R] (t : Rˣ) (B : CommAlgCat.{u} R) : Bˣ :=
  Units.map (algebraMap R B : R →* B) t

variable {R : Type} [CommRing R]

/-- The Heisenberg 2-cocycle `c(x, y) = t^{x₁ y₂}` on the constant group `ℤ²`. -/
def heisenbergCocycle (t : Rˣ) (A : CommAlgCat R) : GmFamily (power (constGroup R (ℤ × ℤ)) 2) A :=
  fun B _ x => unitIn t B ^ ((x 0 : ℤ × ℤ).1 * (x 1 : ℤ × ℤ).2)

/-- Its commutator pairing `e(x, y) = c(x, y) c(y, x)⁻¹ = t^{x₁ y₂ − x₂ y₁}`. -/
def commutatorPairing (t : Rˣ) (A : CommAlgCat R) : GmFamily (power (constGroup R (ℤ × ℤ)) 2) A :=
  fun B _ x => unitIn t B ^ ((x 0 : ℤ × ℤ).1 * (x 1 : ℤ × ℤ).2 - (x 0 : ℤ × ℤ).2 * (x 1 : ℤ × ℤ).1)

/-- A family `t^{e(x)}` on a constant group is natural. -/
theorem constFamily_mem_gmMaps {M : Type} [AddCommGroup M] {d : ℕ} (e : (Fin d → M) → ℤ)
    (t : Rˣ) (A : CommAlgCat R) :
    (fun B _ x => unitIn t B ^ e x : GmFamily (power (constGroup R M) d) A) ∈ gmMaps _ A := by
  intro B B' s f x
  show unitIn t B' ^ e x = Units.map (f.hom : B →* B') (unitIn t B ^ e x)
  rw [map_zpow]; congr 1; exact Units.ext (f.hom.commutes _).symm

/-- The map `λ(x) = t^{x²}` from the constant group `ℤ` to `G_m`. -/
def squareMap (t : Rˣ) (A : CommAlgCat R) : (mapsToGm (constGroup R ℤ)).obj A :=
  ⟨fun B _ (x : ℤ) => unitIn t B ^ (x * x), fun B B' s f (x : ℤ) => by
    show unitIn t B' ^ (x * x) = Units.map (f.hom : B →* B') (unitIn t B ^ (x * x))
    rw [map_zpow]; congr 1; exact Units.ext (f.hom.commutes _).symm⟩

/-- The factorization `G →𝟙 G →𝟙 G` of multiplication by `n` when `n` acts trivially. -/
def idFactorization {S : Type u} [CommRing S] (G : CommAlgCat.{u} S ⥤ AddCommGrpCat.{u}) (n : ℕ)
    (h : ∀ A (x : G.obj A), x = n • x) : TorsionFactorization G G n where
  q := 𝟙 G
  j := 𝟙 G
  j_q A x := h A x
  q_locallySurjective A y := ⟨A, 𝟙 A, RingHom.FaithfullyFlat.of_bijective
    ⟨fun _ _ e => e, fun b => ⟨b, rfl⟩⟩, RingHom.FinitePresentation.id _, y, by simp⟩
  j_injective _ := fun _ _ e => e
  range_j_isClosed _ x := ⟨⊥, Subfunctor.ext (funext fun C => Set.ext fun f =>
    ⟨fun _ i hi => by rw [(Submodule.mem_bot _).1 hi, map_zero], fun _ => ⟨x.app C f, rfl⟩⟩)⟩

/-- Over `Y^X` with `X` the point, evaluation at `(A, 𝟙, ⋆)` is a bijection `Y^pt(A) ≃ Y(A)`.
Catalogue: ht-not-weil-restriction-of-scalars. -/
theorem bijective_eval_weilRestriction_punit {S : Type u} [CommRing S]
    (Y : CommAlgCat.{u} S ⥤ Type u) (A : CommAlgCat.{u} S) :
    Function.Bijective
      (fun φ : (weilRestrictionHom ((Functor.const _).obj PUnit.{u + 1}) Y).obj A =>
        φ.1 A (𝟙 A) PUnit.unit) := by
  have key : ∀ (φ : (weilRestrictionHom ((Functor.const _).obj PUnit.{u + 1}) Y).obj A)
      (B : CommAlgCat.{u} S) (s : A ⟶ B) (x : PUnit.{u + 1}),
      φ.1 B s x = Y.map s (φ.1 A (𝟙 A) PUnit.unit) := fun φ B s x => by
    have := φ.2 A B (𝟙 A) s PUnit.unit
    rw [Category.id_comp] at this
    exact this
  refine ⟨fun φ φ' h => Subtype.ext (funext fun B => funext fun s => funext fun x => ?_),
    fun y => ⟨⟨fun B s _ => Y.map s y, fun B B' s f x => by simp⟩, by simp⟩⟩
  have h' : φ.1 A (𝟙 A) PUnit.unit = φ'.1 A (𝟙 A) PUnit.unit := h
  rw [key φ, key φ', h']

/-- `Y^∅` is a point: there is exactly one map from the empty functor.
Catalogue: ht-not-weil-restriction-of-scalars. -/
theorem nonempty_unique_weilRestriction_pempty {S : Type u} [CommRing S]
    (Y : CommAlgCat.{u} S ⥤ Type u) (A : CommAlgCat.{u} S) :
    Nonempty (Unique ((weilRestrictionHom ((Functor.const _).obj PEmpty.{u + 1}) Y).obj A)) :=
  ⟨{ default := ⟨fun _ _ x => x.elim, fun _ _ _ _ x => x.elim⟩
     uniq := fun _ => Subtype.ext (funext fun _ => funext fun _ => funext fun x => x.elim) }⟩

/-- The commutator pairing of the Heisenberg extension of `ℤ²` is skew-symmetric.
Catalogue: ht-def-bilinear-skew-symmetric-and-2-cocycle-maps-on-a-group-scheme. -/
theorem isSkewSymmetric_commutatorPairing (t : Rˣ) (A : CommAlgCat R) :
    IsSkewSymmetric (constGroup R (ℤ × ℤ)) (commutatorPairing t A) := by
  refine ⟨fun B s x i y z => ?_, fun B s x i j hij => ?_⟩
  · simp only [commutatorPairing]
    rw [← zpow_add]; congr 1
    fin_cases i <;> simp <;> ring
  · simp only [commutatorPairing]
    rw [← zpow_neg]; congr 1
    fin_cases i <;> fin_cases j <;> simp_all
    all_goals ring

/-- The commutator pairing of the Heisenberg extension of `ℤ²` is bilinear in the two-variable
sense of the source.
Catalogue: ht-def-bilinear-skew-symmetric-and-2-cocycle-maps-on-a-group-scheme. -/
theorem isBilinear_commutatorPairing (t : Rˣ) (A : CommAlgCat R) :
    IsBilinear (constGroup R (ℤ × ℤ)) (commutatorPairing t A) := by
  intro B s x y z
  simp only [commutatorPairing, ← zpow_add]
  constructor <;> congr 1 <;> simp
  all_goals ring

/-- The Heisenberg cocycle `t^{x₁ y₂}` satisfies the 2-cocycle identity.
Catalogue: ht-def-bilinear-skew-symmetric-and-2-cocycle-maps-on-a-group-scheme. -/
theorem isCocycle_heisenbergCocycle (t : Rˣ) (A : CommAlgCat R) :
    IsCocycle (constGroup R (ℤ × ℤ)) (heisenbergCocycle t A) := by
  intro B s x y z
  simp only [heisenbergCocycle, ← zpow_add]
  congr 1; simp; ring

/-- Over `ℚ` with `t = 2` the Heisenberg cocycle is not symmetric (`c(e₁, e₂) = 2 ≠ 1 = c(e₂, e₁)`).
Catalogue: ht-def-bilinear-skew-symmetric-and-2-cocycle-maps-on-a-group-scheme. -/
theorem not_isSymmetricCocycle_heisenbergCocycle :
    ¬ IsSymmetricCocycle (constGroup ℚ (ℤ × ℤ))
      (heisenbergCocycle (Units.mk0 (2 : ℚ) two_ne_zero) (CommAlgCat.of ℚ ℚ)) := by
  intro h
  have := congrArg Units.val
    (h.2 (CommAlgCat.of ℚ ℚ) (𝟙 _) ((1, 0) : ℤ × ℤ) ((0, 1) : ℤ × ℤ))
  norm_num [heisenbergCocycle, unitIn] at this

/-- `Skew_G^(1)` is the Cartier dual: a natural `b : G → G_m` is in `Skew_G^(1)` iff it is a
homomorphism. Catalogue: ht-def-group-scheme-skew-g-d-of-skew-symmetric-multilinear-forms-on. -/
theorem mem_skewSubgroup_one_iff {S : Type u} [CommRing S]
    (G : CommAlgCat.{u} S ⥤ AddCommGrpCat.{u})
    (A : CommAlgCat.{u} S) (b : GmFamily (power G 1) A) :
    b ∈ skewSubgroup G 1 A ↔ b ∈ gmMaps (power G 1) A ∧
      ∀ (B : CommAlgCat.{u} S) (s : A ⟶ B) (x y : G.obj B),
        b B s ![x + y] = b B s ![x] * b B s ![y] := by
  have upd : ∀ (B : CommAlgCat.{u} S) (x : Fin 1 → G.obj B) (i : Fin 1) (v : G.obj B),
      Function.update x i v = ![v] := fun B x i v => funext fun k => by
    rw [Subsingleton.elim k i, Function.update_self, Subsingleton.elim i 0]; rfl
  constructor
  · rintro ⟨hn, hm, -⟩
    refine ⟨hn, fun B s x y => ?_⟩
    have := hm B s ![x] 0 x y
    rwa [upd, upd, upd] at this
  · rintro ⟨hn, hh⟩
    refine ⟨hn, fun B s x i y z => ?_, fun B s x i j hij => ?_⟩
    · rw [upd, upd, upd]; exact hh B s y z
    · exact absurd hij (by have := i.isLt; have := j.isLt; omega)

/-- For the trivial group `G = 0` and `d ≥ 1`, `Skew_0^(d)(A)` is the trivial group.
Catalogue: ht-def-group-scheme-skew-g-d-of-skew-symmetric-multilinear-forms-on. -/
theorem skew_punit_eq_one {S : Type u} [CommRing S] (d : ℕ) (A : CommAlgCat.{u} S)
    (b : (skew (constGroup S PUnit.{u + 1}) (d + 1)).obj A) : b = 1 := by
  refine Subtype.ext (funext fun B => funext fun s => funext fun x => ?_)
  have h := b.2.2.1 B s x 0 0 0
  have e : ∀ v : PUnit.{u + 1}, Function.update x 0 v = x := fun v =>
    Subsingleton.elim (α := Fin (d + 1) → PUnit.{u + 1}) _ _
  rw [e, e] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

/-- For `G = 0` every natural `c : G × G → G_m` is a 2-cocycle: cocycles are not normalised.
Catalogue: ht-con-group-schemes-of-cocycles-symmetric-cocycles-and-skew-symmet. -/
theorem cocycleSubgroup_punit {S : Type u} [CommRing S] (A : CommAlgCat.{u} S) :
    cocycleSubgroup (constGroup S PUnit.{u + 1}) A =
      gmMaps (power (constGroup S PUnit.{u + 1}) 2) A := by
  ext c
  refine ⟨fun h => h.1, fun h => ⟨h, fun B s x y z => ?_⟩⟩
  have e : ∀ v w : Fin 2 → (constGroup S PUnit.{u + 1}).obj B, c B s v = c B s w := fun v w =>
    congrArg (c B s) (Subsingleton.elim (α := Fin 2 → PUnit.{u + 1}) v w)
  rw [e ![x + y, z] ![x, y], e ![x, y + z] ![x, y], e ![y, z] ![x, y]]

/-- Over `ℚ` the Heisenberg cocycle is a point of `CoCyc_G` outside `CoCyc_G^s`.
Catalogue: ht-con-group-schemes-of-cocycles-symmetric-cocycles-and-skew-symmet. -/
theorem exists_cocycle_not_symmetric :
    ∃ c : (cocycles (constGroup ℚ (ℤ × ℤ))).obj (CommAlgCat.of ℚ ℚ),
      c.1 ∉ symmetricCocycleSubgroup (constGroup ℚ (ℤ × ℤ)) (CommAlgCat.of ℚ ℚ) :=
  ⟨⟨heisenbergCocycle (Units.mk0 (2 : ℚ) two_ne_zero) (CommAlgCat.of ℚ ℚ),
    constFamily_mem_gmMaps (fun x : Fin 2 → ℤ × ℤ => (x 0).1 * (x 1).2) _ _,
    isCocycle_heisenbergCocycle _ _⟩,
    fun h => not_isSymmetricCocycle_heisenbergCocycle ⟨h.1.2, h.2⟩⟩

/-- `CoCyc_G^s` is the set of natural maps satisfying `IsSymmetricCocycle`.
Catalogue: ht-con-group-schemes-of-cocycles-symmetric-cocycles-and-skew-symmet. -/
theorem mem_symmetricCocycleSubgroup_iff {S : Type u} [CommRing S]
    (G : CommAlgCat.{u} S ⥤ AddCommGrpCat.{u}) (A : CommAlgCat.{u} S) (c : GmFamily (power G 2) A) :
    c ∈ symmetricCocycleSubgroup G A ↔ c ∈ gmMaps (power G 2) A ∧ IsSymmetricCocycle G c :=
  ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

/-- A cocycle is symmetric iff its antisymmetrization `c(x, y) c(y, x)⁻¹` is trivial.
Catalogue: ht-con-group-schemes-of-cocycles-symmetric-cocycles-and-skew-symmet. -/
theorem mem_symmetricCocycleSubgroup_iff_antisymm {S : Type u} [CommRing S]
    (G : CommAlgCat.{u} S ⥤ AddCommGrpCat.{u}) (A : CommAlgCat.{u} S) (c : GmFamily (power G 2) A) :
    c ∈ symmetricCocycleSubgroup G A ↔ c ∈ cocycleSubgroup G A ∧
      ∀ (B : CommAlgCat.{u} S) (s : A ⟶ B) (x y : G.obj B), c B s ![x, y] * (c B s ![y, x])⁻¹ = 1 :=
  ⟨fun h => ⟨h.1, fun B s x y => mul_inv_eq_one.2 (h.2 B s x y)⟩,
    fun h => ⟨h.1, fun B s x y => mul_inv_eq_one.1 (h.2 B s x y)⟩⟩

/-- The kernel of the antisymmetrisation `CoCyc_G → Skew_G^(2)` is `CoCyc_G^s`: a cocycle maps to
the trivial pairing iff it is symmetric.
Catalogue: ht-con-group-schemes-of-cocycles-symmetric-cocycles-and-skew-symmet. -/
theorem cocyclesToSkew_app_eq_one_iff {S : Type u} [CommRing S]
    (G : CommAlgCat.{u} S ⥤ AddCommGrpCat.{u}) (A : CommAlgCat.{u} S) (c : (cocycles G).obj A) :
    (cocyclesToSkew G).app A c = 1 ↔ c.1 ∈ symmetricCocycleSubgroup G A := by
  constructor
  · intro h
    refine ⟨c.2, fun B s x y => ?_⟩
    have e := congrArg (fun b : (skew G 2).obj A => b.1 B s ![x, y]) h
    change c.1 B s ![x, y] * (c.1 B s (![x, y] ∘ Equiv.swap 0 1))⁻¹ = 1 at e
    have sw : (![x, y] ∘ Equiv.swap 0 1 : Fin 2 → G.obj B) = ![y, x] := by
      ext k; fin_cases k <;> rfl
    rw [sw] at e
    exact mul_inv_eq_one.1 e
  · intro h
    refine Subtype.ext (funext fun B => funext fun s => funext fun x => ?_)
    change c.1 B s x * (c.1 B s (x ∘ Equiv.swap 0 1))⁻¹ = 1
    have hx : x = ![x 0, x 1] := by ext k; fin_cases k <;> rfl
    have sw : x ∘ Equiv.swap 0 1 = ![x 1, x 0] := by ext k; fin_cases k <;> rfl
    rw [sw, hx, mul_inv_eq_one]
    exact h.2 B s (x 0) (x 1)

/-- The composite `CoCyc_G^s → CoCyc_G → Skew_G^(2)` is trivial: a symmetric cocycle, included
into the cocycles, has trivial antisymmetrisation.
Catalogue: ht-con-group-schemes-of-cocycles-symmetric-cocycles-and-skew-symmet. -/
theorem symmetricCocyclesToCocycles_comp_cocyclesToSkew_app {S : Type u} [CommRing S]
    (G : CommAlgCat.{u} S ⥤ AddCommGrpCat.{u}) (A : CommAlgCat.{u} S)
    (c : (symmetricCocycles G).obj A) :
    (symmetricCocyclesToCocycles G ≫ cocyclesToSkew G).app A c = 1 :=
  (cocyclesToSkew_app_eq_one_iff G A ((symmetricCocyclesToCocycles G).app A c)).2 c.2

/-- The antisymmetrisation of the Heisenberg cocycle `t^{x₁ y₂}` is the commutator pairing
`t^{x₁ y₂ − x₂ y₁}` of the Heisenberg extension of `ℤ²`.
Catalogue: ht-con-group-schemes-of-cocycles-symmetric-cocycles-and-skew-symmet. -/
theorem cocyclesToSkew_heisenbergCocycle (t : Rˣ) (A : CommAlgCat R) :
    ((cocyclesToSkew (constGroup R (ℤ × ℤ))).app A ⟨heisenbergCocycle t A,
      constFamily_mem_gmMaps (fun x : Fin 2 → ℤ × ℤ => (x 0).1 * (x 1).2) t A,
      isCocycle_heisenbergCocycle t A⟩).1 = commutatorPairing t A := by
  funext B s x
  change unitIn t B ^ ((x 0 : ℤ × ℤ).1 * (x 1 : ℤ × ℤ).2) *
      (unitIn t B ^ ((x (Equiv.swap 0 1 0) : ℤ × ℤ).1 * (x (Equiv.swap 0 1 1) : ℤ × ℤ).2))⁻¹ =
    unitIn t B ^ ((x 0 : ℤ × ℤ).1 * (x 1 : ℤ × ℤ).2 - (x 0 : ℤ × ℤ).2 * (x 1 : ℤ × ℤ).1)
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right, ← zpow_neg, ← zpow_add]
  congr 1; ring

/-- For `G = 0`, evaluation at the point is a bijection `G_m^0(A) ≃ Aˣ`.
Catalogue: ht-not-group-scheme-of-maps-from-g-to-g-m-and-its-coboundary-map. -/
theorem bijective_eval_mapsToGm_punit {S : Type u} [CommRing S] (A : CommAlgCat.{u} S) :
    Function.Bijective (fun l : (mapsToGm (constGroup S PUnit.{u + 1})).obj A =>
      l.1 A (𝟙 A) PUnit.unit) := by
  have key : ∀ (l : (mapsToGm (constGroup S PUnit.{u + 1})).obj A) (B : CommAlgCat.{u} S)
      (s : A ⟶ B) (x : PUnit.{u + 1}),
      l.1 B s x = Units.map (s.hom : A →* B) (l.1 A (𝟙 A) PUnit.unit) :=
    fun l B s x => by
      have := l.2 A B (𝟙 A) s PUnit.unit
      rw [Category.id_comp] at this
      exact this
  refine ⟨fun l l' h => Subtype.ext (funext fun B => funext fun s => funext fun x => ?_),
    fun v => ⟨⟨fun B s _ => Units.map (s.hom : A →* B) v, fun B B' s f x => Units.ext rfl⟩,
      Units.ext rfl⟩⟩
  have h' : l.1 A (𝟙 A) PUnit.unit = l'.1 A (𝟙 A) PUnit.unit := h
  rw [key l, key l', h']

/-- The coboundary of a homomorphism `G → G_m` is the trivial cocycle.
Catalogue: ht-not-group-scheme-of-maps-from-g-to-g-m-and-its-coboundary-map. -/
theorem coboundary_eq_one_of_additive {S : Type u} [CommRing S]
    (G : CommAlgCat.{u} S ⥤ AddCommGrpCat.{u}) (A : CommAlgCat.{u} S) (l : (mapsToGm G).obj A)
    (hl : ∀ (B : CommAlgCat.{u} S) (s : A ⟶ B) (x y : G.obj B),
      l.1 B s (x + y) = l.1 B s x * l.1 B s y) :
    (coboundary G).app A l = 1 :=
  Subtype.ext (funext fun B => funext fun s => funext fun x =>
    show l.1 B s (x 0 + x 1) / (l.1 B s (x 0) * l.1 B s (x 1)) = 1 by rw [hl, div_self'])

/-- The coboundary of `λ(x) = t^{x²}` on `ℤ` is `(x, y) ↦ t^{2xy}` (sign convention of the source).
Catalogue: ht-not-group-scheme-of-maps-from-g-to-g-m-and-its-coboundary-map. -/
theorem coboundary_squareMap (t : Rˣ) (A B : CommAlgCat R) (s : A ⟶ B) (x y : ℤ) :
    ((coboundary (constGroup R ℤ)).app A (squareMap t A)).1 B s ![x, y] =
      unitIn t B ^ (2 * x * y) := by
  show unitIn t B ^ ((x + y) * (x + y)) / (unitIn t B ^ (x * x) * unitIn t B ^ (y * y)) = _
  rw [← zpow_add, div_eq_mul_inv, ← zpow_sub]; congr 1; ring

/-- For the identity factorization of multiplication by `1`, any `ψ₁` is the identity.
Catalogue: ht-con-induced-map-n-on-skew-d-from-an-n-torsion-factorization. -/
theorem skewMap_idFactorization_one {S : Type u} [CommRing S]
    (G : CommAlgCat.{u} S ⥤ AddCommGrpCat.{u}) (d : ℕ)
    (ψ : (idFactorization G 1 fun _ x => (one_smul ℕ x).symm).SkewMap d) (A : CommAlgCat.{u} S)
    (b : (skew G d).obj A) : (ψ.toHom.app A) b = b :=
  Subtype.ext (funext fun B => funext fun s => funext fun x => by
    simpa [idFactorization] using ψ.toHom_apply A b B s x)

/-- On the constant `ℤ/3`, where `4` acts as the identity, `ψ₄` of the factorization `𝟙 ∘ 𝟙` raises
forms to the fourth power.
Catalogue: ht-con-induced-map-n-on-skew-d-from-an-n-torsion-factorization. -/
theorem skewMap_zmod3_four
    (ψ : (idFactorization (constGroup R (ZMod 3)) 4 fun _ x =>
      (by decide : ∀ y : ZMod 3, y = 4 • y) x).SkewMap 1)
    (A : CommAlgCat R) (b : (skew (constGroup R (ZMod 3)) 1).obj A) (B : CommAlgCat R) (s : A ⟶ B)
    (x : Fin 1 → ZMod 3) : ((ψ.toHom.app A) b).1 B s x = b.1 B s x ^ 4 := by
  simpa [idFactorization] using ψ.toHom_apply A b B s x

/-- The `ψ₁` of `skewMap_idFactorization_one` exists: `ψ₁ = 𝟙` satisfies the defining law.
Catalogue: ht-con-induced-map-n-on-skew-d-from-an-n-torsion-factorization. -/
theorem nonempty_skewMap_idFactorization_one {S : Type u} [CommRing S]
    (G : CommAlgCat.{u} S ⥤ AddCommGrpCat.{u}) (d : ℕ) :
    Nonempty ((idFactorization G 1 fun _ x => (one_smul ℕ x).symm).SkewMap d) :=
  ⟨{ toHom := 𝟙 _
     toHom_apply := fun _ b B s x => (pow_one (b.1 B s x)).symm }⟩

/-- The `ψ₄` of `skewMap_zmod3_four` exists: `b ↦ b⁴` satisfies the defining law at `d = 1`.
Catalogue: ht-con-induced-map-n-on-skew-d-from-an-n-torsion-factorization. -/
theorem nonempty_skewMap_zmod3_four :
    Nonempty ((idFactorization (constGroup R (ZMod 3)) 4 fun _ x =>
      (by decide : ∀ y : ZMod 3, y = 4 • y) x).SkewMap 1) :=
  ⟨{ toHom :=
      { app _ := CommGrpCat.ofHom (powMonoidHom 4)
        naturality _ _ g := CommGrpCat.ext fun b => (map_pow ((skew _ 1).map g).hom b 4).symm }
     toHom_apply := fun _ _ _ _ _ => rfl }⟩

/-- `ℤ/3 →𝟙 ℤ/3 →𝟙 ℤ/3` is not a `2`-torsion factorization: `j ∘ q` must be multiplication by `2`,
which is not the identity of `ℤ/3`.
Catalogue: ht-con-induced-map-n-on-skew-d-from-an-n-torsion-factorization. -/
theorem q_ne_id_or_j_ne_id_zmod3_two
    (φ : TorsionFactorization (constGroup R (ZMod 3)) (constGroup R (ZMod 3)) 2) :
    φ.q ≠ 𝟙 _ ∨ φ.j ≠ 𝟙 _ := by
  by_contra h
  push Not at h
  obtain ⟨hq, hj⟩ := h
  have := φ.j_q (CommAlgCat.of R R) (1 : ZMod 3)
  rw [hq, hj] at this
  have h1 : (1 : ZMod 3) = 2 • 1 := this
  exact absurd h1 (by decide)

/-- On the constant `ℤ/2` every `2`-torsion factorization has `q ≠ 0`: the pair `q = 0`, `j = 𝟙`
satisfies `j ∘ q = 2 = 0`, injectivity and closed range, and is excluded only by the local
surjectivity of `q` (the point `1` has no preimage under `0`).
Catalogue: ht-con-induced-map-n-on-skew-d-from-an-n-torsion-factorization. -/
theorem q_ne_zero_zmod2_two
    (φ : TorsionFactorization (constGroup R (ZMod 2)) (constGroup R (ZMod 2)) 2) : φ.q ≠ 0 := by
  intro h
  obtain ⟨B, f, -, -, x, hx⟩ := φ.q_locallySurjective (CommAlgCat.of R R) (1 : ZMod 2)
  rw [h] at hx
  have h1 : (0 : ZMod 2) = 1 := hx
  exact absurd h1 (by decide)

/-- For `n = 0` the factorization is degenerate: `j ∘ q = 0` and `j` injective force `q = 0`.
Catalogue: ht-con-induced-map-n-on-skew-d-from-an-n-torsion-factorization. -/
theorem torsionFactorization_q_eq_zero {S : Type u} [CommRing S]
    {G G₀ : CommAlgCat.{u} S ⥤ AddCommGrpCat.{u}} (φ : TorsionFactorization G G₀ 0) : φ.q = 0 := by
  ext A x
  exact φ.j_injective A (by rw [φ.j_q, zero_smul, NatTrans.app_zero, AddCommGrpCat.hom_zero,
    AddMonoidHom.zero_apply, map_zero])

namespace MuWitness

noncomputable section

open Opposite Polynomial

/-- The group scheme `μ_m : B ↦ {ζ ∈ Bˣ | ζ^m = 1}`, written additively. -/
def mu (S : Type u) [CommRing S] (m : ℕ) : CommAlgCat.{u} S ⥤ AddCommGrpCat.{u} where
  obj B := AddCommGrpCat.of (Additive (rootsOfUnity m B))
  map f := AddCommGrpCat.ofHom
    (MonoidHom.toAdditive (restrictRootsOfUnity (f.hom : _ →+* _) m))
  map_id _ := AddCommGrpCat.ext fun _ => rfl
  map_comp _ _ := AddCommGrpCat.ext fun _ => rfl

/-- The squaring map `q : μ₄ → μ₂`, `ζ ↦ ζ²`. -/
def sqMap (S : Type u) [CommRing S] : mu S 4 ⟶ mu S 2 where
  app B := AddCommGrpCat.ofHom (MonoidHom.toAdditive
    { toFun := fun ζ => ⟨(ζ : Bˣ) ^ 2, by
        rw [mem_rootsOfUnity, ← pow_mul]; exact ζ.2⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp [mul_pow] })
  naturality _ _ f := AddCommGrpCat.ext fun ζ =>
    Subtype.ext (Units.ext (map_pow f.hom _ 2).symm)

/-- The inclusion `j : μ₂ → μ₄`. -/
def incl (S : Type u) [CommRing S] : mu S 2 ⟶ mu S 4 where
  app B := AddCommGrpCat.ofHom (MonoidHom.toAdditive
    (Subgroup.inclusion (rootsOfUnity_le_of_dvd (by norm_num : 2 ∣ 4))))
  naturality _ _ _ := AddCommGrpCat.ext fun _ => rfl

/-- `A[t]/(t² − y)` for a unit `y` of `A`. -/
abbrev sqrtExt {A : Type u} [CommRing A] (y : Aˣ) : Type u := AdjoinRoot (X ^ 2 - C (y : A))

/-- `t² − y` is monic. -/
theorem monic_sqrtPoly {A : Type u} [CommRing A] (y : Aˣ) : (X ^ 2 - C (y : A)).Monic :=
  monic_X_pow_sub_C _ two_ne_zero

/-- The root `t` of `t² − y` squares to `y`. -/
theorem root_sq {A : Type u} [CommRing A] (y : Aˣ) :
    AdjoinRoot.root (X ^ 2 - C (y : A)) ^ 2 = AdjoinRoot.of _ (y : A) := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 - C (y : A))
  simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at h
  exact sub_eq_zero.1 h

/-- `A[t]/(t² − y)` is faithfully flat over `A`: it is free on `1, t`. -/
theorem faithfullyFlat_sqrtExt {A : Type u} [CommRing A] (y : Aˣ) :
    Module.FaithfullyFlat A (sqrtExt y) := by
  have := (monic_sqrtPoly y).free_adjoinRoot
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [Module.FaithfullyFlat.iff_flat_and_lTensor_faithful]
    exact ⟨inferInstance, fun P _ _ hP => absurd (Module.subsingleton A P) (not_subsingleton P)⟩
  · have hd : (X ^ 2 - C (y : A)).natDegree = 2 := natDegree_X_pow_sub_C
    have : Nonempty (Fin (AdjoinRoot.powerBasis' (monic_sqrtPoly y)).dim) := ⟨⟨0, by simp [hd]⟩⟩
    exact Module.FaithfullyFlat.of_linearEquiv _ _
      (AdjoinRoot.powerBasis' (monic_sqrtPoly y)).basis.repr

/-- The square root `t` of a unit `y` in `A[t]/(t² − y)`, as a unit. -/
def sqrtUnit {A : Type u} [CommRing A] (y : Aˣ) : (sqrtExt y)ˣ where
  val := AdjoinRoot.root _
  inv := AdjoinRoot.root _ * AdjoinRoot.of _ ((y⁻¹ : Aˣ) : A)
  val_inv := by rw [← mul_assoc, ← sq, root_sq, ← map_mul, Units.mul_inv, map_one]
  inv_val := by rw [mul_comm, ← mul_assoc, ← sq, root_sq, ← map_mul, Units.mul_inv, map_one]

/-- The `2`-torsion factorization `μ₄ →q μ₂ →j μ₄` of multiplication by `2` on `μ₄`. -/
def muFactorization (S : Type u) [CommRing S] : TorsionFactorization (mu S 4) (mu S 2) 2 where
  q := sqMap S
  j := incl S
  j_q _ _ := Subtype.ext rfl
  q_locallySurjective A y := by
    let y' : Aˣ := (Additive.toMul y : rootsOfUnity 2 A)
    have hy : y' ^ 2 = 1 := (Additive.toMul y).2
    let B : CommAlgCat.{u} S := CommAlgCat.of S (sqrtExt y')
    let f : A ⟶ B := CommAlgCat.ofHom ((Algebra.ofId A (sqrtExt y')).restrictScalars S)
    have hx : sqrtUnit y' ^ 4 = 1 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, show 4 = 2 * 2 from rfl, pow_mul]
      simp only [sqrtUnit, root_sq, ← map_pow, ← Units.val_pow_eq_pow_val, hy, Units.val_one,
        map_one])
    refine ⟨B, f, ?_, ?_, Additive.ofMul ⟨sqrtUnit y', hx⟩, ?_⟩
    · show (algebraMap A (sqrtExt y')).FaithfullyFlat
      rw [RingHom.faithfullyFlat_algebraMap_iff]; exact faithfullyFlat_sqrtExt y'
    · show (algebraMap A (sqrtExt y')).FinitePresentation
      rw [RingHom.finitePresentation_algebraMap]; infer_instance
    · exact Subtype.ext (Units.ext (root_sq y'))
  j_injective _ := Subgroup.inclusion_injective (rootsOfUnity_le_of_dvd (by norm_num))
  range_j_isClosed B x := by
    let v : B := ((Additive.toMul (x.app B (𝟙 B)) : rootsOfUnity 4 B) : Bˣ)
    refine ⟨Ideal.span {v ^ 2 - 1}, Subfunctor.ext (funext fun C => Set.ext fun f => ?_)⟩
    have hxf : x.app C f = (mu S 4).map f (x.app B (𝟙 B)) := by
      simpa using NatTrans.naturality_apply x f (𝟙 B)
    show (∃ y, (incl S).app C y = x.app C f) ↔ ∀ i ∈ Ideal.span {v ^ 2 - 1}, f.hom i = 0
    rw [hxf]
    constructor
    · rintro ⟨y, hy⟩ i hi
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hi
      have h1 : (((Additive.toMul y : rootsOfUnity 2 C) : Cˣ) : C) = f.hom v :=
        congrArg (fun z : Additive (rootsOfUnity 4 C) =>
          (((Additive.toMul z : rootsOfUnity 4 C) : Cˣ) : C)) hy
      have h2 := (mem_rootsOfUnity' 2 _).1 (Additive.toMul y).2
      have h3 : f.hom v ^ 2 = 1 := by rw [← h1]; exact h2
      rw [map_mul, map_sub, map_pow, map_one, h3, sub_self, mul_zero]
    · intro h
      have h2 : f.hom v ^ 2 = 1 := by
        have := h _ (Ideal.subset_span rfl)
        rwa [map_sub, map_pow, map_one, sub_eq_zero] at this
      let w : rootsOfUnity 4 C := Additive.toMul ((mu S 4).map f (x.app B (𝟙 B)))
      exact ⟨Additive.ofMul ⟨(w : Cˣ), (mem_rootsOfUnity' 2 _).2 h2⟩, Subtype.ext rfl⟩

/-- Restriction of forms along `ι : G₀ → G`, `b ↦ b ∘ ι^d`, a map
`Skew_G^(d) → Skew_{G₀}^(d)`. -/
def precompSkew {S : Type u} [CommRing S] {G G₀ : CommAlgCat.{u} S ⥤ AddCommGrpCat.{u}}
    (ι : G₀ ⟶ G) (d : ℕ) : skew G d ⟶ skew G₀ d where
  app A := CommGrpCat.ofHom
    { toFun := fun b => ⟨fun B s y => b.1 B s (fun k => ι.app B (y k)), ⟨fun B B' s f y => by
          have h := b.2.1 B B' s f (fun k => ι.app B (y k))
          rw [← h]
          exact congrArg (b.1 B' (s ≫ f)) (funext fun k => NatTrans.naturality_apply ι f (y k)),
        fun B s y i z w => by
          have h := b.2.2.1 B s (fun k => ι.app B (y k)) i (ι.app B z) (ι.app B w)
          rw [← map_add] at h
          simpa only [← Function.comp_def (ι.app B), Function.comp_update] using h,
        fun B s y i j hij => b.2.2.2 B s (fun k => ι.app B (y k)) i j hij⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  naturality _ _ _ := CommGrpCat.ext fun _ => rfl

/-- A multilinear form takes `n • v` in one slot to the `n`-th power. -/
theorem multilinear_nsmul {S : Type u} [CommRing S] {G : CommAlgCat.{u} S ⥤ AddCommGrpCat.{u}}
    {A : CommAlgCat.{u} S} {d : ℕ} {b : GmFamily (power G d) A} (hb : IsMultilinear G b)
    (B : CommAlgCat.{u} S) (s : A ⟶ B) (x : Fin d → G.obj B) (i : Fin d) (v : G.obj B) (n : ℕ) :
    b B s (Function.update x i (n • v)) = b B s (Function.update x i v) ^ n := by
  induction n with
  | zero =>
    have h := hb B s x i 0 0
    rw [add_zero] at h
    rw [zero_smul, pow_zero]
    exact (mul_eq_left.1 h.symm)
  | succ n ih => rw [succ_nsmul, hb, ih, pow_succ]

/-- For `d = 1`, `ψ_n(b) = b ∘ j`, because `b(j(q(x))) = b(n x) = b(x)^n`. -/
def skewMapOne {S : Type u} [CommRing S] {G G₀ : CommAlgCat.{u} S ⥤ AddCommGrpCat.{u}} {n : ℕ}
    (φ : TorsionFactorization G G₀ n) : φ.SkewMap 1 where
  toHom := precompSkew φ.j 1
  toHom_apply A b B s x := by
    show b.1 B s (fun k => φ.j.app B (φ.q.app B (x k))) = _
    have e : ∀ v : G.obj B, Function.update x 0 v = fun _ => v := fun v =>
      funext fun k => by rw [Subsingleton.elim k 0, Function.update_self]
    have h := multilinear_nsmul b.2.2.1 B s x 0 (x 0) n
    have hx : (fun _ => x 0) = x := funext fun k => by rw [Subsingleton.elim k 0]
    rw [e, e, hx] at h
    simp only [φ.j_q]
    exact (congrArg (b.1 B s) (funext fun k => by rw [Subsingleton.elim k 0])).trans h

end

end MuWitness

end AlgebraicGeometry.FunctorOfPoints.SkewPairingSanity

namespace SkewPairingPrep

open AlgebraicGeometry.FunctorOfPoints AlgebraicGeometry.FunctorOfPoints.SkewPairingSanity

/-- The `2`-torsion factorization `μ₄ →q μ₂ →j μ₄` over `ℤ`: `q(ζ) = ζ²`, `j` the inclusion,
`j ∘ q = 2`. Non-degenerate: `q` is not an isomorphism (its kernel `μ₂` is non-trivial over
`ℤ[i]`), and `μ₄ ≠ 0`.
Catalogue: ht-con-induced-map-n-on-skew-d-from-an-n-torsion-factorization. -/
noncomputable def muFactorizationInt_prepWitness :
    TorsionFactorization (MuWitness.mu ℤ 4) (MuWitness.mu ℤ 2) 2 :=
  MuWitness.muFactorization ℤ

/-- `ψ₂ : Skew_{μ₄}^(1) → Skew_{μ₂}^(1)` of the factorization `μ₄ → μ₂ → μ₄` over `ℤ`: on
characters of `μ₄`, `ψ₂(b) = b|_{μ₂}`, with `ψ₂(b)(ζ²) = b(ζ)²`.
Catalogue: ht-con-induced-map-n-on-skew-d-from-an-n-torsion-factorization. -/
noncomputable def muSkewMapInt_prepWitness : muFactorizationInt_prepWitness.SkewMap 1 :=
  MuWitness.skewMapOne _

end SkewPairingPrep

