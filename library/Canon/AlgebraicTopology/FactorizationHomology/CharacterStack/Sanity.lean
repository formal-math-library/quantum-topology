import Canon.AlgebraicTopology.FactorizationHomology.CharacterStack
import Canon.Lemmas.ComplementaryLemmas.CauchyMatrix
import Canon.Skein.CharacterVariety.RuijsenaarsSchneider
import Canon.Skein.Stated.PoissonLie
import Mathlib.Analysis.Convex.Contractible
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic.Module

noncomputable section

open MvPolynomial CategoryTheory
open scoped TensorProduct

namespace CharacterStackSanity

/-- `2` is invertible in `ℚ`. -/
instance invertibleTwoRat : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero

/-- `E = E₁₂`. -/
abbrev eM : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 1 1
/-- `F = E₂₁`. -/
abbrev fM : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 1 0 1
/-- `H = diag(1, -1)`. -/
abbrev hM : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, -1]
/-- The standard classical r-matrix `½ H ⊗ H + 2 E ⊗ F` of `sl₂ ⊆ gl₂`. -/
abbrev rStd : Matrix (Fin 2) (Fin 2) ℚ ⊗[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
  (1 / 2 : ℚ) • hM ⊗ₜ hM + (2 : ℚ) • eM ⊗ₜ fM

/-- Coordinates on one copy of `Mat₂`. -/
abbrev O₁ : Type := MvPolynomial (Unit × Fin 2 × Fin 2) ℚ

/-- `r = ρ + t`. -/
theorem antisymmPart_add_symmPart {R M : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup M] [Module R M] (r : M ⊗[R] M) :
    TensorProduct.antisymmPart r + TensorProduct.symmPart r = r := by
  rw [TensorProduct.antisymmPart, TensorProduct.symmPart, ← smul_add,
    show r - TensorProduct.comm R M M r + (r + TensorProduct.comm R M M r) = (2 : R) • r by
      rw [two_smul]; abel, smul_smul, invOf_mul_self, one_smul]

/-- `ρ(r) = E ⊗ F - F ⊗ E` for the standard r-matrix. -/
theorem antisymmPart_rStd : TensorProduct.antisymmPart rStd = eM ⊗ₜ fM - fM ⊗ₜ eM := by
  simp only [TensorProduct.antisymmPart, rStd, map_add, map_smul, TensorProduct.comm_tmul,
    invOf_eq_inv]
  module

/-- `t(r) = ½ H ⊗ H + E ⊗ F + F ⊗ E`, the Casimir tensor of the trace form. -/
theorem symmPart_rStd :
    TensorProduct.symmPart rStd = (1 / 2 : ℚ) • hM ⊗ₜ hM + eM ⊗ₜ fM + fM ⊗ₜ eM := by
  simp only [TensorProduct.symmPart, rStd, map_add, map_smul, TensorProduct.comm_tmul,
    invOf_eq_inv]
  module

/-- The flip of the two tensor factors negates the antisymmetric part. -/
theorem comm_antisymmPart {R M : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup M] [Module R M] (r : M ⊗[R] M) :
    TensorProduct.comm R M M (TensorProduct.antisymmPart r) = -TensorProduct.antisymmPart r := by
  have h : TensorProduct.comm R M M (TensorProduct.comm R M M r) = r :=
    (TensorProduct.comm R M M).symm_apply_apply r
  rw [TensorProduct.antisymmPart, map_smul, map_sub, h, ← smul_neg, neg_sub]

/-- The flip of the two tensor factors fixes the symmetric part. -/
theorem comm_symmPart {R M : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup M] [Module R M] (r : M ⊗[R] M) :
    TensorProduct.comm R M M (TensorProduct.symmPart r) = TensorProduct.symmPart r := by
  have h : TensorProduct.comm R M M (TensorProduct.comm R M M r) = r :=
    (TensorProduct.comm R M M).symm_apply_apply r
  rw [TensorProduct.symmPart, map_smul, map_add, h, add_comm]

/-- The splitting is unique: if `r = a + s` with `a` negated and `s` fixed by the flip, then `a`
and `s` are the antisymmetric and the symmetric part of `r`. -/
theorem antisymmPart_symmPart_unique {R M : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup M] [Module R M] (r a s : M ⊗[R] M) (hr : r = a + s)
    (ha : TensorProduct.comm R M M a = -a) (hs : TensorProduct.comm R M M s = s) :
    TensorProduct.antisymmPart r = a ∧ TensorProduct.symmPart r = s := by
  subst hr
  have h2 : ∀ x : M ⊗[R] M, (⅟2 : R) • (x + x) = x := fun x => by
    rw [← two_smul R x, smul_smul, invOf_mul_self, one_smul]
  constructor
  · rw [TensorProduct.antisymmPart, map_add, ha, hs,
      show a + s - (-a + s) = a + a by abel, h2]
  · rw [TensorProduct.symmPart, map_add, ha, hs,
      show a + s + (-a + s) = s + s by abel, h2]

/-- A pure tensor `x ⊗ x` is symmetric: its antisymmetric part vanishes and its symmetric part
is itself. -/
theorem parts_tmul_self {R M : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup M] [Module R M] (x : M) :
    TensorProduct.antisymmPart (x ⊗ₜ[R] x) = 0 ∧
      TensorProduct.symmPart (x ⊗ₜ[R] x) = x ⊗ₜ[R] x := by
  constructor
  · rw [TensorProduct.antisymmPart, TensorProduct.comm_tmul, sub_self, smul_zero]
  · rw [TensorProduct.symmPart, TensorProduct.comm_tmul, ← two_smul R (x ⊗ₜ[R] x), smul_smul,
      invOf_mul_self, one_smul]

/-- Both parts are projections, and each kills the image of the other. -/
theorem parts_idempotent {R M : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup M] [Module R M] (r : M ⊗[R] M) :
    TensorProduct.antisymmPart (TensorProduct.antisymmPart r) = TensorProduct.antisymmPart r ∧
      TensorProduct.symmPart (TensorProduct.symmPart r) = TensorProduct.symmPart r ∧
      TensorProduct.antisymmPart (TensorProduct.symmPart r) = 0 ∧
      TensorProduct.symmPart (TensorProduct.antisymmPart r) = 0 := by
  have h2 : ∀ x : M ⊗[R] M, (⅟2 : R) • (x + x) = x := fun x => by
    rw [← two_smul R x, smul_smul, invOf_mul_self, one_smul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [TensorProduct.antisymmPart, comm_antisymmPart, sub_neg_eq_add, h2]
  · conv_lhs => rw [TensorProduct.symmPart, comm_symmPart, h2]
  · rw [TensorProduct.antisymmPart, comm_symmPart, sub_self, smul_zero]
  · rw [TensorProduct.symmPart, comm_antisymmPart, add_neg_cancel, smul_zero]

/-- Conventions: `E^l X₁₁ = (E X)₁₁ = X₂₁` and `E^r X₁₂ = (X E)₁₂ = X₁₁`. -/
theorem leftRightField_eM :
    Matrix.leftTranslationField () eM (X ((), 0, 0) : O₁) = X ((), 1, 0) ∧
      Matrix.rightTranslationField () eM (X ((), 0, 1) : O₁) = X ((), 0, 0) := by
  constructor <;> simp [Matrix.leftTranslationField, Matrix.rightTranslationField, Fin.sum_univ_two,
    Matrix.single_apply]

/-- Dictionary at `n = 2`, `x = E₁₂`, on `X₁₁`: the usual left-invariant field `X ↦ X E`
(`x^r`) gives `0`, while `x^l`, `X ↦ E X`, gives `X₂₁`. -/
theorem translationFields_eM_X00 :
    Matrix.rightTranslationField () eM (X ((), 0, 0) : O₁) = 0 ∧
      Matrix.leftTranslationField () eM (X ((), 0, 0) : O₁) = X ((), 1, 0) := by
  constructor <;> simp [Matrix.leftTranslationField, Matrix.rightTranslationField, Fin.sum_univ_two,
    Matrix.single_apply]

/-- `x^r` is a Lie algebra map into derivations. -/
theorem rightTranslationField_lie {ι n R : Type*} [DecidableEq ι] [Fintype n] [CommRing R]
    (a : ι) (x y : Matrix n n R) :
    ⁅Matrix.rightTranslationField a x, Matrix.rightTranslationField a y⁆ =
      Matrix.rightTranslationField (R := R) a (x * y - y * x) := by
  refine derivation_ext fun b => ?_
  by_cases h : b.1 = a
  · subst h
    simp only [Matrix.rightTranslationField, LinearMap.coe_mk, AddHom.coe_mk,
      Derivation.commutator_apply, mkDerivation_X, ↓reduceIte, map_sum, Derivation.leibniz,
      derivation_C, smul_eq_mul, mul_zero, Finset.mul_sum, zero_add, Matrix.sub_apply,
      Matrix.mul_apply, C_sub, C_mul, mul_sub, Finset.sum_sub_distrib]
    exact congrArg₂ (· - ·)
      (Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring))
      (Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring))
  · simp [Derivation.commutator_apply, Matrix.rightTranslationField, h]

/-- `x ↦ x^l` is an anti-homomorphism: `[x^l, y^l] = -[x, y]^l`. -/
theorem leftTranslationField_lie {ι n R : Type*} [DecidableEq ι] [Fintype n] [CommRing R]
    (a : ι) (x y : Matrix n n R) :
    ⁅Matrix.leftTranslationField a x, Matrix.leftTranslationField a y⁆ =
      -Matrix.leftTranslationField (R := R) a (x * y - y * x) := by
  refine derivation_ext fun b => ?_
  by_cases h : b.1 = a
  · subst h
    simp only [Matrix.leftTranslationField, LinearMap.coe_mk, AddHom.coe_mk,
      Derivation.commutator_apply, mkDerivation_X, ↓reduceIte, map_sum, Derivation.leibniz,
      smul_eq_mul, Finset.mul_sum, derivation_C, mul_zero, add_zero, Matrix.sub_apply,
      Matrix.mul_apply, C_sub, C_mul, sub_mul, Finset.sum_mul, Finset.sum_sub_distrib,
      Derivation.coe_neg, Pi.neg_apply, neg_sub]
    exact congrArg₂ (· - ·)
      (Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring))
      (Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring))
  · simp [Derivation.commutator_apply, Matrix.leftTranslationField, h]

/-- `x^r` commutes with the left translation `X_a ↦ g X_a`: it is left-invariant. -/
theorem rightTranslationField_comm_leftTranslate {ι n R : Type*} [DecidableEq ι] [Fintype n]
    [CommRing R] (a : ι) (x g : Matrix n n R) (f : MvPolynomial (ι × n × n) R) :
    Matrix.rightTranslationField a x
        (aeval (fun b : ι × n × n => if b.1 = a then ∑ l, C (g b.2.1 l) * X (a, l, b.2.2)
          else X b) f) =
      aeval (fun b : ι × n × n => if b.1 = a then ∑ l, C (g b.2.1 l) * X (a, l, b.2.2)
          else X b) (Matrix.rightTranslationField a x f) := by
  set φ : ι × n × n → MvPolynomial (ι × n × n) R := fun b =>
    if b.1 = a then ∑ l, C (g b.2.1 l) * X (a, l, b.2.2) else X b with hφ
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, Derivation.map_algebraMap, MvPolynomial.derivation_C, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p b hp =>
    have key : Matrix.rightTranslationField a x (φ b) =
        aeval φ (Matrix.rightTranslationField a x (X b)) := by
      by_cases h : b.1 = a
      · subst h
        simp only [Matrix.rightTranslationField, LinearMap.coe_mk, AddHom.coe_mk, hφ, ↓reduceIte,
          map_sum, Derivation.leibniz, mkDerivation_X, smul_eq_mul, Finset.mul_sum, derivation_C,
          mul_zero, add_zero, map_mul, aeval_X, algHom_C, algebraMap_eq, Finset.sum_mul]
        exact Finset.sum_comm.trans
          (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
      · simp [hφ, Matrix.rightTranslationField, h]
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hp, aeval_X, key]

/-- `x^l` commutes with the right translation `X_a ↦ X_a g`: it is right-invariant. -/
theorem leftTranslationField_comm_rightTranslate {ι n R : Type*} [DecidableEq ι] [Fintype n]
    [CommRing R] (a : ι) (x g : Matrix n n R) (f : MvPolynomial (ι × n × n) R) :
    Matrix.leftTranslationField a x
        (aeval (fun b : ι × n × n => if b.1 = a then ∑ l, X (a, b.2.1, l) * C (g l b.2.2)
          else X b) f) =
      aeval (fun b : ι × n × n => if b.1 = a then ∑ l, X (a, b.2.1, l) * C (g l b.2.2)
          else X b) (Matrix.leftTranslationField a x f) := by
  set φ : ι × n × n → MvPolynomial (ι × n × n) R := fun b =>
    if b.1 = a then ∑ l, X (a, b.2.1, l) * C (g l b.2.2) else X b with hφ
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, Derivation.map_algebraMap, MvPolynomial.derivation_C, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p b hp =>
    have key : Matrix.leftTranslationField a x (φ b) =
        aeval φ (Matrix.leftTranslationField a x (X b)) := by
      by_cases h : b.1 = a
      · subst h
        simp only [Matrix.leftTranslationField, LinearMap.coe_mk, AddHom.coe_mk, hφ, ↓reduceIte,
          map_sum, Derivation.leibniz, derivation_C, smul_eq_mul, mul_zero, mkDerivation_X,
          Finset.mul_sum, zero_add, map_mul, algHom_C, algebraMap_eq, aeval_X]
        exact Finset.sum_comm.trans
          (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
      · simp [hφ, Matrix.leftTranslationField, h]
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hp, aeval_X, key]

/-- The action of the classical limit `(x, y) ↦ x^r - y^l`. -/
abbrev act (x y : Matrix (Fin 2) (Fin 2) ℚ) : Derivation ℚ O₁ O₁ :=
  Matrix.reflectionEquationClassicalAction () (x, y)

/-- The simp set unfolding `act` on generators. -/
theorem act_X (x y : Matrix (Fin 2) (Fin 2) ℚ) (i j : Fin 2) : act x y (X ((), i, j)) =
    ∑ l, X ((), i, l) * C (x l j) - ∑ l, C (y i l) * X ((), l, j) := by
  simp [act, Matrix.reflectionEquationClassicalAction, Matrix.leftTranslationField,
    Matrix.rightTranslationField]

/-- The second copy, `x ↦ -x^l`, is a Lie algebra map (a left action): `[E, F]` is preserved. -/
theorem act_snd_bracket : ⁅act 0 eM, act 0 fM⁆ = act 0 (eM * fM - fM * eM) := by
  refine derivation_ext fun ⟨⟨⟩, i, j⟩ => ?_
  fin_cases i <;> fin_cases j <;>
    simp [Derivation.commutator_apply, act_X, Matrix.single_apply]

/-- The first copy, `x ↦ x^r`, is a Lie algebra map. -/
theorem act_fst_bracket : ⁅act eM 0, act fM 0⁆ = act (eM * fM - fM * eM) 0 := by
  refine derivation_ext fun ⟨⟨⟩, i, j⟩ => ?_
  fin_cases i <;> fin_cases j <;>
    simp [Derivation.commutator_apply, act_X, Matrix.single_apply]

/-- The two copies commute. -/
theorem act_fst_snd_commute : ⁅act eM 0, act 0 fM⁆ = 0 := by
  refine derivation_ext fun ⟨⟨⟩, i, j⟩ => ?_
  fin_cases i <;> fin_cases j <;>
    simp [Derivation.commutator_apply, act_X, Matrix.single_apply]

/-- The closed unit disc in `ℝ²`. -/
abbrev Disc : Type := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- The disc is contractible (convex). -/
instance : ContractibleSpace Disc := (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩

/-- `R_G(D²) = Hom(π₁(D², p), G)` is a point. -/
theorem representationVariety_disc (p : Disc) (G : Type*) [Group G] :
    Subsingleton (FundamentalGroup.Concat Disc p →* G) := by
  have : Subsingleton (FundamentalGroup.Concat Disc p) :=
    ⟨fun a b => MulOpposite.unop_injective (Subsingleton.elim _ _)⟩
  exact ⟨fun ρ σ => MonoidHom.ext fun γ => by rw [Subsingleton.elim γ 1, map_one, map_one]⟩

variable {S : Type*} [TopologicalSpace S] {p : S} {G : Type*} [Group G]

/-- `μ_{f·g}(ρ) = μ_f(ρ) μ_g(ρ)` (field order of `π₁`). -/
theorem monodromy_trans (f g : Path p p) (ρ : FundamentalGroup.Concat S p →* G) :
    (f.trans g).monodromy G ρ = f.monodromy G ρ * g.monodromy G ρ := by
  change ρ _ = ρ _ * ρ _
  rw [← FundamentalGroup.Concat.mk_mul_mk, map_mul]

/-- The constant loop has trivial monodromy. -/
theorem monodromy_refl (ρ : FundamentalGroup.Concat S p →* G) :
    (Path.refl p).monodromy G ρ = 1 := by
  change ρ _ = 1
  rw [← FundamentalGroup.Concat.one_eq_mk_refl, map_one]

/-- `μ⁻¹(∅)/G` is empty. -/
theorem multiplicativeReduction_empty {X : Type*} [MulAction (ConjAct G) X]
    (μ : X →[ConjAct G] G) : IsEmpty (MultiplicativeReduction μ ∅) :=
  ⟨fun x => by
    have h := x.back.2
    change ConjClasses.mk (μ x.back) ∈ (∅ : Set (ConjClasses G)) at h
    exact Set.notMem_empty _ h⟩

/-- `x ∈ μ⁻¹({e})` iff `μ x = 1`. -/
theorem momentLevel_one {X : Type*} [MulAction (ConjAct G) X] (μ : X →[ConjAct G] G) (x : X) :
    x ∈ μ.momentLevel {ConjClasses.mk 1} ↔ μ x = 1 := by
  change ConjClasses.mk (μ x) ∈ ({ConjClasses.mk 1} : Set (ConjClasses G)) ↔ _
  rw [Set.mem_singleton_iff, ConjClasses.mk_eq_mk_iff_isConj]
  exact isConj_one_left

/-- For a conjugation-invariant `D ⊆ G`, `μ⁻¹(mk '' D)` has carrier `μ⁻¹(D)`. -/
theorem momentLevel_image_coe {X : Type*} [MulAction (ConjAct G) X] (μ : X →[ConjAct G] G)
    (D : Set G) (hD : ∀ g h, g ∈ D → IsConj g h → h ∈ D) :
    (μ.momentLevel (ConjClasses.mk '' D) : Set X) = μ ⁻¹' D := by
  ext x
  change ConjClasses.mk (μ x) ∈ ConjClasses.mk '' D ↔ μ x ∈ D
  constructor
  · rintro ⟨g, hg, he⟩
    exact hD g _ hg (ConjClasses.mk_eq_mk_iff_isConj.1 he)
  · exact fun hx => ⟨μ x, hx, rfl⟩

/-- `Ch_G(S, ∅)` is empty. -/
theorem boundaryCharacterStack_empty (γ : Path p p) : IsEmpty (BoundaryCharacterStack G γ ∅) :=
  ⟨fun x => by
    have h := x.back.2
    change ConjClasses.mk ((x.back : FundamentalGroup.Concat S p →* G)
      (FundamentalGroup.Concat.mk γ)) ∈ (∅ : Set (ConjClasses G)) at h
    exact Set.notMem_empty _ h⟩

/-- Test, easiest instance: objects of `Ch_G(S, {e})` have trivial boundary monodromy. -/
theorem boundaryCharacterStack_one (γ : Path p p)
    (x : BoundaryCharacterStack G γ {ConjClasses.mk 1}) :
    (x.back : FundamentalGroup.Concat S p →* G) (FundamentalGroup.Concat.mk γ) = 1 :=
  (momentLevel_one _ _).1 x.back.2

open Matrix.GeneralLinearGroup (ruijsenaarsSchneiderClass almostCommuting)

section RuijsenaarsSchneider

variable {n k : Type*} [Fintype n] [DecidableEq n] [Field k]

/-- The conjugacy class of `g` is a Ruijsenaars–Schneider class for `t` exactly when `g` itself
differs from `t` by a matrix of rank at most one. -/
theorem mk_mem_ruijsenaarsSchneider (t : kˣ) (g : GL n k) :
    ConjClasses.mk g ∈ ruijsenaarsSchneiderClass n k t ↔
      ((g : Matrix n n k) - (t : k) • 1).rank ≤ 1 := by
  refine ⟨fun ⟨h, hh, he⟩ => ?_, fun h => ⟨g, h, rfl⟩⟩
  obtain ⟨c, rfl⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 he)
  have hc : ((c * h * c⁻¹ : GL n k) : Matrix n n k) - (t : k) • 1 = (c : Matrix n n k) *
      ((h : Matrix n n k) - (t : k) • 1) * ((c⁻¹ : GL n k) : Matrix n n k) := by
    rw [mul_sub, sub_mul, Units.val_mul, Units.val_mul, mul_smul_comm, mul_one, smul_mul_assoc,
      Units.mul_inv]
  rw [hc]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hh)

/-- The case `t = 1`: the matrices whose difference from the identity has rank at most one. -/
theorem mk_mem_ruijsenaarsSchneider_one (g : GL n k) :
    ConjClasses.mk g ∈ ruijsenaarsSchneiderClass n k 1 ↔ ((g : Matrix n n k) - 1).rank ≤ 1 := by
  rw [mk_mem_ruijsenaarsSchneider, Units.val_one, one_smul]

/-- The commutator of a point of the Ruijsenaars–Schneider phase space for `t`, a pair of
almost-commuting matrices, lies in a class for `t`. -/
theorem commutator_mem_ruijsenaarsSchneider (t : kˣ) {AB : GL n k × GL n k}
    (h : AB ∈ almostCommuting n k t) :
    ConjClasses.mk (AB.1 * AB.2 * AB.1⁻¹ * AB.2⁻¹) ∈ ruijsenaarsSchneiderClass n k t :=
  (mk_mem_ruijsenaarsSchneider t _).2 (le_of_eq h)

/-- Points of the phase space: for distinct positions `x i` with `x i ≠ t x j`, the diagonal matrix
of the positions and the Lax matrix `t x_j / (x_i - t x_j)` almost commute. -/
theorem exists_lax_almostCommuting [Nonempty n] (t : kˣ) {x : n → kˣ} (hx : Function.Injective x)
    (hxt : ∀ i j, x i ≠ t * x j) :
    ∃ D L : GL n k, (D : Matrix n n k) = Matrix.diagonal (fun i => (x i : k)) ∧
      (L : Matrix n n k) = Matrix.of (fun i j => (t * x j : k) / (x i - t * x j)) ∧
        (D, L) ∈ almostCommuting n k t := by
  have hD : IsUnit (Matrix.diagonal fun i => (x i : k)) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (by simp [Matrix.det_diagonal, Finset.prod_ne_zero_iff])
  have hL : IsUnit (Matrix.of fun i j => (t * x j : k) / (x i - t * x j)) :=
    ComplementaryLemmas.isUnit_cauchy (x := fun i => (x i : k)) (y := fun j => (t * x j : k))
      (fun i j h => hx (Units.ext h))
      (fun i j h => hx (Units.ext (mul_left_cancel₀ t.ne_zero h)))
      (fun j => mul_ne_zero t.ne_zero (x j).ne_zero) fun i j h => hxt i j (Units.ext h)
  have h1 : Matrix.diagonal (fun i => (x i : k)) *
        Matrix.of (fun i j => (t * x j : k) / (x i - t * x j)) -
      (t : k) • (Matrix.of (fun i j => (t * x j : k) / (x i - t * x j)) *
        Matrix.diagonal fun i => (x i : k)) =
      Matrix.vecMulVec (fun _ => (t : k)) fun j => (x j : k) := by
    ext i j
    have h0 : (x i : k) - t * x j ≠ 0 := sub_ne_zero.2 fun h => hxt i j (Units.ext h)
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.vecMulVec_apply, Matrix.of_apply, smul_eq_mul]
    field_simp
  obtain ⟨D, hD⟩ := hD
  obtain ⟨L, hL⟩ := hL
  rw [← hD, ← hL] at h1 ⊢
  refine ⟨D, L, rfl, rfl, ?_⟩
  have h2 : ((D * L * D⁻¹ * L⁻¹ : GL n k) : Matrix n n k) - (t : k) • 1 =
      Matrix.vecMulVec (fun _ => (t : k)) (fun j => (x j : k)) *
        ((D⁻¹ * L⁻¹ : GL n k) : Matrix n n k) := by
    have h3 : L * D * (D⁻¹ * L⁻¹) = 1 := by group
    rw [← h1, sub_mul, smul_mul_assoc, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul,
      ← Units.val_mul, h3, Units.val_one, mul_assoc (D * L)]
  change (((D * L * D⁻¹ * L⁻¹ : GL n k) : Matrix n n k) - (t : k) • 1).rank = 1
  rw [h2, Matrix.rank_mul_eq_left_of_isUnit_det _ _
    ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _))]
  exact ComplementaryLemmas.rank_vecMulVec (fun h => t.ne_zero (congrFun h (Classical.arbitrary n)))
    fun h => (x _).ne_zero (congrFun h (Classical.arbitrary n))

/-- In size at least three a class determines the coupling constant: no class for `s` is a class
for `t ≠ s`. So for `t ≠ 1` none of the commutators of the phase space differs from the identity
by a matrix of rank at most one. -/
theorem disjoint_ruijsenaarsSchneider (h3 : 3 ≤ Fintype.card n) {s t : kˣ} (hst : s ≠ t) :
    Disjoint (ruijsenaarsSchneiderClass n k s) (ruijsenaarsSchneiderClass n k t) := by
  rw [Set.disjoint_left]
  refine fun c => c.inductionOn fun g hs ht => ?_
  replace hs := (mk_mem_ruijsenaarsSchneider s g).1 hs
  replace ht := (mk_mem_ruijsenaarsSchneider t g).1 ht
  have h0 : (s : k) - t ≠ 0 := sub_ne_zero.2 fun e => hst (Units.ext e)
  have h1 : (((s : k) - t) • (1 : Matrix n n k)).rank = Fintype.card n :=
    Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (by simp [h0]))
  have h2 : ((s : k) - t) • (1 : Matrix n n k) =
      ((g : Matrix n n k) - (t : k) • 1) + (-1 : k) • ((g : Matrix n n k) - (s : k) • 1) := by
    module
  have h3' := ComplementaryLemmas.rank_add_le ((g : Matrix n n k) - (t : k) • 1)
    ((-1 : k) • ((g : Matrix n n k) - (s : k) • 1))
  rw [← h2, h1, Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.2 one_ne_zero))] at h3'
  omega

end RuijsenaarsSchneider

/-- The identity lies in the Ruijsenaars–Schneider locus for `t = 1`. -/
theorem one_mem_ruijsenaarsSchneider :
    ConjClasses.mk 1 ∈ ruijsenaarsSchneiderClass (Fin 2) ℚ 1 :=
  ⟨1, by simp, rfl⟩

/-- The transvection `1 + E₁₂` lies in the Ruijsenaars–Schneider locus for `t = 1`. -/
theorem transvection_mem_ruijsenaarsSchneider :
    ConjClasses.mk (Matrix.nonsingInvUnit (1 + eM) (by simp [Matrix.det_fin_two])) ∈
      ruijsenaarsSchneiderClass (Fin 2) ℚ 1 := by
  refine (mk_mem_ruijsenaarsSchneider_one _).2 ?_
  change ((1 + eM : Matrix (Fin 2) (Fin 2) ℚ) - 1).rank ≤ 1
  rw [add_sub_cancel_left, show eM = Matrix.vecMulVec (Pi.single 0 1) (Pi.single 1 1) by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply]]
  exact Matrix.rank_vecMulVec_le _ _

/-- Non-instance: `-1 ∈ GL₂(ℚ)` (`rank(-2) = 2`) is not in the Ruijsenaars–Schneider locus for
`t = 1`. -/
theorem neg_one_not_mem_ruijsenaarsSchneider :
    ConjClasses.mk (-1 : GL (Fin 2) ℚ) ∉ ruijsenaarsSchneiderClass (Fin 2) ℚ 1 := by
  rw [mk_mem_ruijsenaarsSchneider_one]
  intro hg
  have hu : IsUnit (((-1 : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) - 1) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simp [Matrix.det_fin_two]
    norm_num
  rw [Matrix.rank_of_isUnit _ hu, Fintype.card_fin] at hg
  omega

end CharacterStackSanity
