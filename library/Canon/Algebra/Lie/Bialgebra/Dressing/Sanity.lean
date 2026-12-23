import Canon.Algebra.Lie.Bialgebra.Dressing
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Matrix.StdBasis

noncomputable section

namespace DressingSanity

open TensorProduct HopfAlgebra LaurentPolynomial CategoryTheory Opposite

/-- The multiplicative group `𝔾_m = Spec ℚ[T, T⁻¹]`.
See more: Ganev–Jordan–Safronov, Example 2.4 (`GL_n`, `n = 1`), pdf p. 12.

Catalogue: qt-def-dressing-action. -/
abbrev Gm : Grp (CommAlgCat.{0} ℚ)ᵒᵖ := Grp.mk (op (CommAlgCat.of ℚ ℚ[T;T⁻¹]))

/-- `O(𝔾_m) = ℚ[T, T⁻¹]`.
See more: Ganev–Jordan–Safronov, Example 2.4, pdf p. 12.

Catalogue: qt-def-dressing-action. -/
abbrev O : Type := FunctionAlgebra ℚ Gm

/-- `Δ Tⁿ = Tⁿ ⊗ Tⁿ` in `O(𝔾_m)`.
See more: Ganev–Jordan–Safronov, Example 2.4, pdf p. 12.

Catalogue: qt-def-dressing-action. -/
theorem comul_T' (n : ℤ) : Coalgebra.comul (R := ℚ) (A := O) (T n) = T n ⊗ₜ T n :=
  comul_T n

/-- `ε Tⁿ = 1` in `O(𝔾_m)`.
See more: Ganev–Jordan–Safronov, Example 2.4, pdf p. 12.

Catalogue: qt-def-dressing-action. -/
theorem counit_T' (n : ℤ) : Coalgebra.counit (R := ℚ) (A := O) (T n) = 1 :=
  counit_T n

/-- Induction on `O(𝔾_m)` over sums of monomials `c Tⁿ`.
See more: Ganev–Jordan–Safronov, Example 2.4, pdf p. 12.

Catalogue: qt-def-dressing-action. -/
theorem O_induction {motive : O → Prop} (f : O)
    (add : ∀ p q, motive p → motive q → motive (p + q))
    (smul : ∀ (c : ℚ) (n : ℤ), motive (c • T n)) : motive f := by
  refine LaurentPolynomial.induction_on' (R := ℚ) f add fun n c => ?_
  have : (LaurentPolynomial.C c * T n : ℚ[T;T⁻¹]) = c • T n := by
    rw [← LaurentPolynomial.smul_eq_C_mul]
  rw [this]; exact smul c n

/-- Linear maps out of `O(𝔾_m)` agree if they agree on the monomials.
See more: Ganev–Jordan–Safronov, Example 2.4, pdf p. 12.

Catalogue: qt-def-dressing-action. -/
theorem O_lhom_ext {M : Type*} [AddCommGroup M] [Module ℚ M] {φ ψ : O →ₗ[ℚ] M}
    (h : ∀ n : ℤ, φ (T n) = ψ (T n)) : φ = ψ := by
  refine LinearMap.ext fun f => ?_
  induction f using O_induction with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | smul c n => rw [map_smul, map_smul, h]

/-- `f ↦ f'(1)`: `Tⁿ ↦ n`.
See more: Ganev–Jordan–Safronov, Example 2.4, pdf p. 12.

Catalogue: qt-def-dressing-action. -/
def derivOne : O →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun n : ℤ => (n : ℚ)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

/-- `(Tⁿ)'(1) = n`.
See more: Ganev–Jordan–Safronov, Example 2.4, pdf p. 12.

Catalogue: qt-def-dressing-action. -/
@[simp] theorem derivOne_T (n : ℤ) : derivOne (T n) = n := by
  show Finsupp.linearCombination ℚ (fun n : ℤ => (n : ℚ)) (Finsupp.single n 1) = n
  simp

/-- `f ↦ f'(1)` is an `ε`-derivation.
See more: Ganev–Jordan–Safronov, Example 2.4, pdf p. 12.

Catalogue: qt-def-dressing-action. -/
theorem derivOne_mul (a b : O) : derivOne (a * b) =
    Coalgebra.counit (R := ℚ) a * derivOne b + derivOne a * Coalgebra.counit (R := ℚ) b := by
  induction a using O_induction with
  | add p q hp hq => simp only [add_mul, map_add, hp, hq]; ring
  | smul c m =>
    induction b using O_induction with
    | add p q hp hq => simp only [mul_add, map_add, hp, hq]; ring
    | smul d n =>
      rw [smul_mul_smul_comm, ← T_add (R := ℚ)]
      simp only [map_smul, derivOne_T, counit_T', smul_eq_mul]
      push_cast; ring

/-- The tangent vector `x = T d/dT` at `1 ∈ 𝔾_m`.
See more: Ganev–Jordan–Safronov, Example 2.4, pdf p. 12.

Catalogue: qt-def-dressing-action. -/
def x : TangentLieAlgebra ℚ Gm := ⟨WithConv.toConv derivOne, derivOne_mul⟩

/-- `x` as a functional is `f ↦ f'(1)`.
See more: Ganev–Jordan–Safronov, Example 2.4, pdf p. 12.

Catalogue: qt-def-dressing-action. -/
@[simp] theorem toDual_x (f : O) : TangentLieAlgebra.toDual ℚ Gm x f = derivOne f := rfl

/-- A tangent vector at `1 ∈ 𝔾_m` is determined by its value on `T`.
See more: Ganev–Jordan–Safronov, Example 2.4, pdf p. 12.

Catalogue: qt-def-dressing-action. -/
theorem tangent_T (X : TangentLieAlgebra ℚ Gm) (n : ℤ) :
    TangentLieAlgebra.toDual ℚ Gm X (T n) = n * TangentLieAlgebra.toDual ℚ Gm X (T 1) := by
  have hD : ∀ a b : O, TangentLieAlgebra.toDual ℚ Gm X (a * b) =
      Coalgebra.counit (R := ℚ) a * TangentLieAlgebra.toDual ℚ Gm X b +
        TangentLieAlgebra.toDual ℚ Gm X a * Coalgebra.counit (R := ℚ) b := X.2
  induction n using Int.induction_on with
  | zero => have := hD 1 1; simp only [mul_one, Bialgebra.counit_one, one_mul] at this
            simp [T_zero]; linarith
  | succ k ih =>
    rw [T_add, hD, counit_T', counit_T', ih]; push_cast; ring
  | pred k ih =>
    have h := hD (T (-(k : ℤ) - 1)) (T 1)
    rw [← T_add, counit_T', counit_T', show -(k : ℤ) - 1 + 1 = -k by ring, ih] at h
    push_cast at h ⊢; linarith

/-- `Lie 𝔾_m = ℚ x`: `X = X(T) x`.
See more: Ganev–Jordan–Safronov, Example 2.4, pdf p. 12.

Catalogue: qt-def-dressing-action. -/
theorem tangent_eq (X : TangentLieAlgebra ℚ Gm) :
    X = TangentLieAlgebra.toDual ℚ Gm X (T 1) • x := by
  have hinj : Function.Injective (TangentLieAlgebra.toDual ℚ Gm) := by
    intro a b h
    exact Subtype.ext (congrArg WithConv.toConv h)
  apply hinj
  rw [map_smul]
  refine O_lhom_ext fun n => ?_
  rw [LinearMap.smul_apply, toDual_x, derivOne_T, tangent_T, smul_eq_mul, mul_comm]

/-- `Lie 𝔾_m` is abelian: `⁅X, Y⁆ = 0`.
See more: Ganev–Jordan–Safronov, Example 2.4, pdf p. 12.

Catalogue: qt-def-dressing-action. -/
theorem lie_eq_zero (X Y : TangentLieAlgebra ℚ Gm) : ⁅X, Y⁆ = 0 := by
  rw [tangent_eq X, tangent_eq Y, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

/-- `ξ(X) = X(T)`, with `ξ(x) = 1`.
See more: Ganev–Jordan–Safronov, Example 2.4, pdf p. 12.

Catalogue: qt-def-dressing-action. -/
def evT : Module.Dual ℚ (TangentLieAlgebra ℚ Gm) :=
  LinearMap.applyₗ (T 1 : O) ∘ₗ TangentLieAlgebra.toDual ℚ Gm

/-- `evT x = 1`.
See more: Ganev–Jordan–Safronov, Example 2.4, pdf p. 12.

Catalogue: qt-def-dressing-action. -/
@[simp] theorem evT_x : evT x = 1 := by
  show derivOne (T 1) = 1
  rw [derivOne_T]
  norm_num

/-- A functional on `Lie 𝔾_m` is `ξ = ξ(x) evT`.
See more: Ganev–Jordan–Safronov, Example 2.4, pdf p. 12.

Catalogue: qt-def-dressing-action. -/
theorem dual_eq (ξ : Module.Dual ℚ (TangentLieAlgebra ℚ Gm)) : ξ = ξ x • evT := by
  ext X
  rw [tangent_eq X]
  simp only [map_smul, LinearMap.smul_apply, evT_x, smul_eq_mul, mul_one]

/-- `c = ½ x ⊗ x`, a nondegenerate invariant symmetric element of `Lie 𝔾_m`.
See more: Ganev–Jordan–Safronov, Example 2.4 (`GL_n`, `n = 1`; `r = ½ E₁₁ ⊗ E₁₁` of
Example 2.2), pdf p. 12.

Catalogue: qt-def-dressing-action. -/
def cGm : TangentLieAlgebra ℚ Gm ⊗[ℚ] TangentLieAlgebra ℚ Gm := (1 / 2 : ℚ) • (x ⊗ₜ x)

/-- `c♯ξ = ½ ξ(x) x`.
See more: Ganev–Jordan–Safronov, Example 2.4, pdf p. 12.

Catalogue: qt-def-dressing-action. -/
theorem sharp_cGm (ξ : Module.Dual ℚ (TangentLieAlgebra ℚ Gm)) :
    TensorProduct.lid ℚ _ (ξ.rTensor _ cGm) = ((1 / 2 : ℚ) * ξ x) • x := by
  simp [cGm, mul_smul]

/-- `c = ½ x ⊗ x` is symmetric, invariant and nondegenerate.
See more: Ganev–Jordan–Safronov, Definition 2.1, pdf p. 11.
Catalogue: qt-def-dressing-action. -/
theorem isInvariantPairing_cGm : LieAlgebra.IsInvariantPairing ℚ cGm := by
  refine ⟨by simp [cGm], fun X => ?_, ⟨fun ξ η h => ?_, fun X => ?_⟩⟩
  · simp [cGm, lie_eq_zero]
  · beta_reduce at h
    rw [sharp_cGm, sharp_cGm] at h
    have hx : evT (((1 / 2 : ℚ) * ξ x) • x) = evT (((1 / 2 : ℚ) * η x) • x) := by rw [h]
    simp only [map_smul, evT_x, smul_eq_mul, mul_one] at hx
    have hxx : ξ x = η x := by linarith
    rw [dual_eq ξ, dual_eq η, hxx]
  · refine ⟨(2 * evT X) • evT, ?_⟩
    beta_reduce
    rw [sharp_cGm, LinearMap.smul_apply, evT_x, smul_eq_mul, mul_one]
    conv_rhs => rw [tangent_eq X]
    congr 1
    simp only [evT, LinearMap.coe_comp, Function.comp_apply, LinearMap.applyₗ_apply_apply]
    ring

/-- `t = 0` is a classical twist for `c = ½ x ⊗ x` on the abelian `Lie 𝔾_m` (`φ = 0`).
See more: Ganev–Jordan–Safronov, Definition 2.1, pdf p. 11.
Catalogue: qt-def-dressing-action. -/
theorem isClassicalTwist_cGm : LieAlgebra.IsClassicalTwist ℚ cGm 0 :=
  ⟨isInvariantPairing_cGm, Submodule.zero_mem _, by
    rw [show cGm = ((1 / 2 : ℚ) • x) ⊗ₜ x from TensorProduct.smul_tmul' _ _ _]
    simp [LieAlgebra.classicalYangBaxter, LieAlgebra.cartanTrivector]⟩

/-- `∂_x Tⁿ = n Tⁿ`.
See more: Ganev–Jordan–Safronov, §2, p. 10, pdf p. 10.

Catalogue: qt-def-dressing-action. -/
theorem rightField_x_T (n : ℤ) : rightInvariantField Gm x (T n) = (n : ℚ) • T n := by
  simp only [rightInvariantField, LinearMap.coe_comp, Function.comp_apply, coactionField,
    LinearMap.mk₂_apply]
  erw [comul_T']
  simp

/-- `∂'_x Tⁿ = n Tⁿ`.
See more: Ganev–Jordan–Safronov, §2, p. 10, pdf p. 10.

Catalogue: qt-def-dressing-action. -/
theorem leftField_x_T (n : ℤ) : leftInvariantField Gm x (T n) = (n : ℚ) • T n := by
  simp only [leftInvariantField, LinearMap.coe_comp, Function.comp_apply, coactionField,
    LinearMap.mk₂_apply, LinearEquiv.coe_coe]
  erw [comul_T']
  simp

/-- At `r = c = ½ x ⊗ x`: `(r₊ξ, r₋ξ) = (½ ξ(x) x, -½ ξ(x) x)`, opposite components, as the
Cartan parts of `G* ⊂ B₊ × B₋` in Example 2.4 (`p₊(b₊) p₋(b₋) = 1`).
See more: Ganev–Jordan–Safronov, Example 2.4.
Catalogue: qt-def-dressing-action. -/
theorem dressingEmbedding_cGm (ξ : Module.Dual ℚ (TangentLieAlgebra ℚ Gm)) :
    dressingEmbedding cGm ξ = (((1 / 2 : ℚ) * ξ x) • x, -(((1 / 2 : ℚ) * ξ x) • x)) := by
  simp [dressingEmbedding_apply, cGm, mul_smul]

/-- At `c = ½ x ⊗ x` the pair at `evT` is off the diagonal: `(r₊ evT, r₋ evT)`
is `(½ x, -½ x)`, off `{(X, X)}` (transversality of `𝔤*` and the diagonal `𝔤`).
See more: Ganev–Jordan–Safronov, §2.1 (unnumbered).
Catalogue: qt-def-dressing-action. -/
theorem dressingEmbedding_cGm_not_diagonal :
    (dressingEmbedding cGm evT).1 ≠ (dressingEmbedding cGm evT).2 := by
  rw [dressingEmbedding_cGm]
  intro h
  have := congrArg evT h
  simp only [map_neg, map_smul, evT_x, smul_eq_mul] at this
  norm_num at this

/-- The bare field at `r = x ⊗ x` (no twist asked): `ξ ↦ ∂_{r₊ξ} - ∂'_{r₋ξ}` sends `Tⁿ` to
`2 n ξ(x) Tⁿ`; the reading `∂_{r₊ξ} + ∂'_{r₋ξ}` would give `0`.
See more: Ganev–Jordan–Safronov, §2.1 (unnumbered).
Catalogue: qt-def-dressing-action. -/
theorem dressingField_tmul_T (ξ : Module.Dual ℚ (TangentLieAlgebra ℚ Gm)) (n : ℤ) :
    dressingField Gm (x ⊗ₜ x) ξ (T n) = (2 * n * ξ x) • T n := by
  rw [dressingField_apply, dressingEmbedding_tmul, LinearMap.sub_apply, map_neg,
    LinearMap.neg_apply, sub_neg_eq_add, map_smul, map_smul, LinearMap.smul_apply,
    LinearMap.smul_apply, rightField_x_T, leftField_x_T, smul_smul, ← add_smul]
  congr 1
  ring

/-- The dressing action of `(𝔾_m, c = ½ x ⊗ x, t = 0)`: `ã(ξ) Tⁿ = n ξ(x) Tⁿ`.
See more: Ganev–Jordan–Safronov, §2.1 and §2.2 (unnumbered).
Catalogue: qt-def-dressing-action. -/
theorem dressingAction_Gm_T (ξ : Module.Dual ℚ (TangentLieAlgebra ℚ Gm)) (n : ℤ) :
    dressingAction Gm cGm 0 isInvariantPairing_cGm isClassicalTwist_cGm ξ (T n) =
      ((n : ℚ) * ξ x) • T n := by
  have e : dressingAction Gm cGm 0 isInvariantPairing_cGm isClassicalTwist_cGm ξ (T n) =
      dressingField Gm (0 + cGm) ξ (T n) := rfl
  rw [e, zero_add, dressingField_apply, dressingEmbedding_cGm]
  simp only [map_smul, map_neg, sub_neg_eq_add, LinearMap.add_apply, LinearMap.smul_apply,
    rightField_x_T, leftField_x_T, smul_smul, ← add_smul]
  congr 1
  ring

/-- A value: `ã(evT) T³ = 3 T³`, not `0` (the sum of the two fields) and not `-3 T³`
(`r = t - c`).
See more: Ganev–Jordan–Safronov, §2.1 and §2.2 (unnumbered).
Catalogue: qt-def-dressing-action. -/
theorem dressingAction_Gm_evT_T3 :
    dressingAction Gm cGm 0 isInvariantPairing_cGm isClassicalTwist_cGm evT (T 3) =
      (3 : ℚ) • T 3 := by
  rw [dressingAction_Gm_T, evT_x]
  norm_num

/-- `ã(evT)` is not zero at this datum over ℚ; over 𝔽₂ it can vanish (see `dressingAction`).
See more: Ganev–Jordan–Safronov, §2.1 (unnumbered).
Catalogue: qt-def-dressing-action. -/
theorem dressingAction_Gm_ne_zero :
    dressingAction Gm cGm 0 isInvariantPairing_cGm isClassicalTwist_cGm evT ≠ 0 := by
  intro h
  have := congrArg (fun D : Derivation ℚ O O => D (T 1)) h
  simp only [dressingAction_Gm_T, evT_x, Derivation.zero_apply] at this
  have h1 := congrArg (Coalgebra.counit (R := ℚ) (A := O)) this
  rw [map_smul, counit_T', map_zero] at h1
  norm_num at h1

/-- The Leibniz rule at work: `ã(evT)(T · T) = T · ã(evT) T + ã(evT) T · T = 2 T²`.
See more: Ganev–Jordan–Safronov, §2.2 (unnumbered).
Catalogue: qt-def-dressing-action. -/
theorem dressingAction_Gm_leibniz :
    dressingAction Gm cGm 0 isInvariantPairing_cGm isClassicalTwist_cGm evT (T 1 * T 1) =
      (2 : ℚ) • T 2 := by
  rw [Derivation.leibniz, dressingAction_Gm_T, evT_x, Int.cast_one, mul_one, one_smul,
    smul_eq_mul, ← T_add, two_smul]
  norm_num

/-- The value at the unit: `ε(ã(ξ) h) = 2 (c♯ξ)(h)`; at `ξ = evT`, `h = T⁵`: `5`.
See more: Ganev–Jordan–Safronov, §2.1 (unnumbered).
Catalogue: qt-def-dressing-action. -/
theorem counit_dressingAction_Gm :
    Coalgebra.counit (R := ℚ)
      (dressingAction Gm cGm 0 isInvariantPairing_cGm isClassicalTwist_cGm evT (T 5)) = 5 := by
  refine (counit_dressingAction Gm cGm 0 _ _ evT (T 5)).trans ?_
  rw [sharp_cGm, evT_x, map_smul, LinearMap.smul_apply, toDual_x,
    derivOne_T, smul_eq_mul]
  norm_num

/-- Free at the unit (`2` is invertible in `ℚ`): `ξ ↦ ε ∘ ã(ξ)` is injective at `𝔾_m`.
See more: Ganev–Jordan–Safronov, §2.1, unnumbered, pdf p. 12.
Catalogue: qt-def-dressing-action. -/
theorem dressingAction_Gm_free :
    Function.Injective fun ξ : Module.Dual ℚ (TangentLieAlgebra ℚ Gm) =>
      Coalgebra.counit (R := ℚ) ∘ₗ
        (dressingAction Gm cGm 0 isInvariantPairing_cGm isClassicalTwist_cGm ξ : O →ₗ[ℚ] O) :=
  dressingAction_free_at_unit Gm cGm 0 _ _ (isUnit_iff_ne_zero.mpr two_ne_zero)

/-- Non-example (degenerate): at `r = 0` the bare field vanishes, so it is not free at the unit;
`c = 0` is not nondegenerate, and `dressingAction` does not accept it.
See more: Ganev–Jordan–Safronov, §2.1, unnumbered, pdf p. 12.
Catalogue: qt-def-dressing-action. -/
theorem dressingField_zero_not_free :
    dressingField Gm 0 evT = 0 ∧ ¬ LieAlgebra.IsInvariantPairing ℚ
      (0 : TangentLieAlgebra ℚ Gm ⊗[ℚ] TangentLieAlgebra ℚ Gm) := by
  refine ⟨by rw [dressingField_zero, LinearMap.zero_apply], fun h => ?_⟩
  obtain ⟨ξ, hξ⟩ := h.2.2.2 x
  have := congrArg evT hξ
  simp at this

/-- The elementary matrix `E_{ij}` of `𝔤𝔩₂(ℚ)` (one in row `i`, column `j`).
See more: Ganev–Jordan–Safronov, Example 2.2, pdf p. 11.
Catalogue: qt-def-dressing-action. -/
abbrev E (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single i j 1

/-- The standard r-matrix of `𝔤𝔩₂` in the form of Example 2.4,
`r_std = ½ (E₀₀ ⊗ E₀₀ + E₁₁ ⊗ E₁₁) + f ⊗ e` with `f = E₁₀` (lower) and `e = E₀₁` (upper).
See more: Ganev–Jordan–Safronov, Example 2.4, pdf p. 12.
Catalogue: qt-def-dressing-action. -/
def rStd : Matrix (Fin 2) (Fin 2) ℚ ⊗[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
  (1 / 2 : ℚ) • (E 0 0 ⊗ₜ E 0 0 + E 1 1 ⊗ₜ E 1 1) + E 1 0 ⊗ₜ E 0 1

/-- At `r_std` of `𝔤𝔩₂`, for every `ξ`: `r₊ξ ∈ 𝔟₊` (upper triangular), `r₋ξ ∈ 𝔟₋` (lower
triangular), and their Cartan parts are opposite, as in the printed
`G* = {(b₊, b₋) ∈ B₊ × B₋ | p₊(b₊) p₋(b₋) = 1}`. Contracting the other slot of `r` for `r₊`
would put `r₊ξ` in `𝔟₋` and fails the first clause.
See more: Ganev–Jordan–Safronov, Example 2.4, pdf p. 12.
Catalogue: qt-def-dressing-action. -/
theorem dressingEmbedding_rStd_borel (ξ : Module.Dual ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :
    (dressingEmbedding rStd ξ).1 1 0 = 0 ∧ (dressingEmbedding rStd ξ).2 0 1 = 0 ∧
      (dressingEmbedding rStd ξ).1 0 0 + (dressingEmbedding rStd ξ).2 0 0 = 0 ∧
      (dressingEmbedding rStd ξ).1 1 1 + (dressingEmbedding rStd ξ).2 1 1 = 0 := by
  simp [dressingEmbedding_apply, rStd]

/-- A value: at `ξ = (M ↦ M₁₀)`, `(r₊ξ, r₋ξ) = (E₀₁, 0)`: the upper root vector, not the lower.
See more: Ganev–Jordan–Safronov, Example 2.4, pdf p. 12.
Catalogue: qt-def-dressing-action. -/
theorem dressingEmbedding_rStd_entry :
    dressingEmbedding rStd (Matrix.entryLinearMap ℚ ℚ (1 : Fin 2) (0 : Fin 2)) = (E 0 1, 0) := by
  simp [dressingEmbedding_apply, rStd]

section Witness

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Lie algebra `𝔤𝔩₂(ℚ)` of `GL₂`: `2 × 2` matrices with the commutator bracket.
See more: Ganev–Jordan–Safronov, Example 2.2, pdf p. 11.
Catalogue: qt-def-dressing-action. -/
abbrev gl2 : Type := Matrix (Fin 2) (Fin 2) ℚ

/-- The bracket of elementary matrices: `⁅E_{ij}, E_{kl}⁆ = δ_{jk} E_{il} - δ_{li} E_{kj}`.
See more: Ganev–Jordan–Safronov, Example 2.2, pdf p. 11.
Catalogue: qt-def-dressing-action. -/
theorem lie_E (i j k l : Fin 2) :
    (⁅E i j, E k l⁆ : gl2) = (if j = k then E i l else 0) - (if l = i then E k j else 0) := by
  rw [Ring.lie_def]
  split_ifs with h1 h2 h2 <;>
    simp [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne, h1, h2]

/-- The linear map behind `classicalYangBaxter` on `𝔤𝔩₂`:
`(a ⊗ b) ⊗ (c ⊗ d) ↦ ⁅a, c⁆ ⊗ b ⊗ d + a ⊗ ⁅b, c⁆ ⊗ d + a ⊗ c ⊗ ⁅b, d⁆`.
See more: Ganev–Jordan–Safronov, Definition 2.1, pdf p. 11.

Catalogue: qt-def-dressing-action. -/
def cybMap : (gl2 ⊗[ℚ] gl2) ⊗[ℚ] (gl2 ⊗[ℚ] gl2) →ₗ[ℚ] gl2 ⊗[ℚ] (gl2 ⊗[ℚ] gl2) :=
  let μ : gl2 ⊗[ℚ] gl2 →ₗ[ℚ] gl2 := (LieModule.toModuleHom ℚ gl2 gl2 : gl2 ⊗[ℚ] gl2 →ₗ[ℚ] gl2)
  let t := (TensorProduct.tensorTensorTensorComm ℚ gl2 gl2 gl2 gl2).toLinearMap
  μ.rTensor (gl2 ⊗[ℚ] gl2) ∘ₗ t +
    (μ.rTensor gl2).lTensor gl2 ∘ₗ
      (TensorProduct.assoc ℚ gl2 gl2 gl2).symm.toLinearMap.lTensor gl2 ∘ₗ
      (TensorProduct.assoc ℚ gl2 gl2 (gl2 ⊗[ℚ] gl2)).toLinearMap +
    (TensorProduct.assoc ℚ gl2 gl2 gl2).toLinearMap ∘ₗ μ.lTensor (gl2 ⊗[ℚ] gl2) ∘ₗ t

/-- `classicalYangBaxter r` is `cybMap (r ⊗ r)`.
See more: Ganev–Jordan–Safronov, Definition 2.1, pdf p. 11.

Catalogue: qt-def-dressing-action. -/
theorem cyb_eq (r : gl2 ⊗[ℚ] gl2) : LieAlgebra.classicalYangBaxter ℚ r = cybMap (r ⊗ₜ r) := rfl

/-- `cybMap` on a pure tensor.
See more: Ganev–Jordan–Safronov, Definition 2.1, pdf p. 11.

Catalogue: qt-def-dressing-action. -/
theorem cybMap_tmul (a b c d : gl2) : cybMap ((a ⊗ₜ b) ⊗ₜ (c ⊗ₜ d)) =
    ⁅a, c⁆ ⊗ₜ (b ⊗ₜ d) + a ⊗ₜ (⁅b, c⁆ ⊗ₜ d) + a ⊗ₜ (c ⊗ₜ ⁅b, d⁆) := by
  simp [cybMap]

/-- The linear map behind `cartanTrivector` on `𝔤𝔩₂`: `(a ⊗ b) ⊗ (c ⊗ d) ↦ ⁅a, c⁆ ⊗ b ⊗ d`.
See more: Ganev–Jordan–Safronov, §2.1, unnumbered, pdf p. 11.

Catalogue: qt-def-dressing-action. -/
def ctMap : (gl2 ⊗[ℚ] gl2) ⊗[ℚ] (gl2 ⊗[ℚ] gl2) →ₗ[ℚ] gl2 ⊗[ℚ] (gl2 ⊗[ℚ] gl2) :=
  (LieModule.toModuleHom ℚ gl2 gl2 : gl2 ⊗[ℚ] gl2 →ₗ[ℚ] gl2).rTensor (gl2 ⊗[ℚ] gl2) ∘ₗ
    (TensorProduct.tensorTensorTensorComm ℚ gl2 gl2 gl2 gl2).toLinearMap

/-- `cartanTrivector c` is `ctMap (c ⊗ c)`.
See more: Ganev–Jordan–Safronov, §2.1, unnumbered, pdf p. 11.

Catalogue: qt-def-dressing-action. -/
theorem ct_eq (c : gl2 ⊗[ℚ] gl2) : LieAlgebra.cartanTrivector ℚ c = ctMap (c ⊗ₜ c) := rfl

/-- `ctMap` on a pure tensor.
See more: Ganev–Jordan–Safronov, §2.1, unnumbered, pdf p. 11.

Catalogue: qt-def-dressing-action. -/
theorem ctMap_tmul (a b c d : gl2) : ctMap ((a ⊗ₜ b) ⊗ₜ (c ⊗ₜ d)) = ⁅a, c⁆ ⊗ₜ (b ⊗ₜ d) := by
  simp [ctMap]

/-- The symmetric part of `r_std` on `𝔤𝔩₂`: `c = ½ Σ_{ij} E_{ij} ⊗ E_{ji}`, half the Casimir
of the trace form (`c` acts on `ℚ² ⊗ ℚ²` as `P/2`).
See more: Ganev–Jordan–Safronov, Example 2.2 and Example 2.4, pdf pp. 11–12.

Catalogue: qt-def-dressing-action. -/
def cStd : gl2 ⊗[ℚ] gl2 :=
  (1 / 2 : ℚ) • (E 0 0 ⊗ₜ E 0 0 + E 1 1 ⊗ₜ E 1 1 + E 1 0 ⊗ₜ E 0 1 + E 0 1 ⊗ₜ E 1 0)

/-- The skew part of `r_std` on `𝔤𝔩₂`: `t = ½ (f ⊗ e - e ⊗ f)`, `f = E₁₀`, `e = E₀₁`.
See more: Ganev–Jordan–Safronov, Example 2.2 and Example 2.4, pdf pp. 11–12.

Catalogue: qt-def-dressing-action. -/
def tStd : gl2 ⊗[ℚ] gl2 := (1 / 2 : ℚ) • (E 1 0 ⊗ₜ E 0 1 - E 0 1 ⊗ₜ E 1 0)

/-- `t + c = r_std`: the printed `r = t + c` at `𝔤𝔩₂` is the `r_std` of Example 2.4.
See more: Ganev–Jordan–Safronov, Definition 2.1 and Example 2.4, pdf pp. 11–12.
Catalogue: qt-def-dressing-action. -/
theorem tStd_add_cStd : tStd + cStd = rStd := by
  simp only [tStd, cStd, rStd]
  module

/-- The classical Yang–Baxter expression of `t` is minus the Cartan trivector of `c`:
`[t, t]/2 = -φ` at `𝔤𝔩₂`.
See more: Ganev–Jordan–Safronov, Definition 2.1, pdf p. 11.
Catalogue: qt-def-dressing-action. -/
theorem classicalYangBaxter_tStd :
    LieAlgebra.classicalYangBaxter ℚ tStd = -LieAlgebra.cartanTrivector ℚ cStd := by
  rw [cyb_eq, ct_eq]
  simp only [tStd, cStd, tmul_add, add_tmul, tmul_sub, sub_tmul, ← smul_tmul', tmul_smul,
    map_add, map_sub, map_smul, cybMap_tmul, ctMap_tmul, lie_E]
  simp only [Fin.isValue, Fin.reduceEq, if_true, if_false, sub_zero, zero_sub, tmul_zero,
    zero_tmul]
  module

/-- `c` is symmetric.
See more: Ganev–Jordan–Safronov, §2.1, unnumbered, pdf p. 11.

Catalogue: qt-def-dressing-action. -/
theorem comm_cStd : TensorProduct.comm ℚ gl2 gl2 cStd = cStd := by
  simp only [cStd, map_smul, map_add, TensorProduct.comm_tmul]
  congr 1
  abel

/-- The bracket of `𝔤𝔩₂` with a pure tensor, in the instances of `gl2 ⊗ gl2`.
See more: Ganev–Jordan–Safronov, §2.1, unnumbered, pdf p. 11.

Catalogue: qt-def-dressing-action. -/
theorem lie_tmul' (x a b : gl2) :
    ⁅x, (a ⊗ₜ[ℚ] b : gl2 ⊗[ℚ] gl2)⁆ = ⁅x, a⁆ ⊗ₜ b + a ⊗ₜ ⁅x, b⁆ :=
  TensorProduct.LieModule.lie_tmul_right x a b

/-- Additivity of the bracket of `𝔤𝔩₂` on `gl2 ⊗ gl2`.
See more: Ganev–Jordan–Safronov, §2.1, unnumbered, pdf p. 11.

Catalogue: qt-def-dressing-action. -/
theorem lie_add' (x : gl2) (m n : gl2 ⊗[ℚ] gl2) : ⁅x, m + n⁆ = ⁅x, m⁆ + ⁅x, n⁆ :=
  lie_add x m n

/-- Homogeneity of the bracket of `𝔤𝔩₂` on `gl2 ⊗ gl2`.
See more: Ganev–Jordan–Safronov, §2.1, unnumbered, pdf p. 11.

Catalogue: qt-def-dressing-action. -/
theorem lie_smul' (x : gl2) (q : ℚ) (m : gl2 ⊗[ℚ] gl2) : ⁅x, q • m⁆ = q • ⁅x, m⁆ :=
  lie_smul q x m

/-- `c` is invariant under each elementary matrix: `⁅E_{ij}, c⁆ = 0`.
See more: Ganev–Jordan–Safronov, §2.1, unnumbered, pdf p. 11.

Catalogue: qt-def-dressing-action. -/
theorem lie_E_cStd (i j : Fin 2) : ⁅E i j, cStd⁆ = 0 := by
  rw [cStd]
  simp only [lie_smul', lie_add', lie_tmul', lie_E]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, if_true, if_false, sub_zero,
      zero_sub, sub_tmul, tmul_sub, tmul_neg, neg_tmul, tmul_zero, zero_tmul] <;>
    module

/-- `c` is `𝔤𝔩₂`-invariant: `⁅x, c⁆ = 0` for every `x`.
See more: Ganev–Jordan–Safronov, §2.1, unnumbered, pdf p. 11.

Catalogue: qt-def-dressing-action. -/
theorem lie_cStd (x : gl2) : ⁅x, cStd⁆ = 0 := by
  rw [← (Matrix.stdBasis ℚ (Fin 2) (Fin 2)).sum_repr x]
  simp only [sum_lie, smul_lie, Fintype.sum_prod_type, Matrix.stdBasis_eq_single, lie_E_cStd,
    smul_zero, Finset.sum_const_zero]

/-- `c♯ξ = ½ (ξ(E₀₀) E₀₀ + ξ(E₁₁) E₁₁ + ξ(E₁₀) E₀₁ + ξ(E₀₁) E₁₀)`.
See more: Ganev–Jordan–Safronov, §2.1, unnumbered, pdf p. 11.

Catalogue: qt-def-dressing-action. -/
theorem sharp_cStd (ξ : Module.Dual ℚ gl2) :
    TensorProduct.lid ℚ gl2 (ξ.rTensor gl2 cStd) =
      (1 / 2 : ℚ) • (ξ (E 0 0) • E 0 0 + ξ (E 1 1) • E 1 1 + ξ (E 1 0) • E 0 1 +
        ξ (E 0 1) • E 1 0) := by
  simp [cStd]

/-- A functional on `𝔤𝔩₂` is determined by its values on the matrix units `E i j`.
See more: Ganev–Jordan–Safronov, Example 2.2, pdf p. 11.

Catalogue: qt-def-dressing-action. -/
theorem gl2_dual_ext (ξ η : Module.Dual ℚ gl2) (h : ∀ i j, ξ (E i j) = η (E i j)) : ξ = η := by
  refine (Matrix.stdBasis ℚ (Fin 2) (Fin 2)).ext fun p => ?_
  rw [Matrix.stdBasis_eq_single]
  exact h p.1 p.2

/-- The source's example, first half: `c` of `r_std` on `𝔤𝔩₂` is a nondegenerate invariant
symmetric element (`c₂₁ = c`, `⁅x, c⁆ = 0`, `c♯` bijective).
See more: Ganev–Jordan–Safronov, §2.1 and Example 2.2, pdf p. 11.
Catalogue: qt-def-dressing-action. -/
theorem isInvariantPairing_cStd : LieAlgebra.IsInvariantPairing ℚ cStd := by
  refine ⟨comm_cStd, lie_cStd, fun ξ η h => ?_, fun X => ?_⟩
  · beta_reduce at h
    rw [sharp_cStd, sharp_cStd] at h
    have h' := congrArg (fun M : gl2 => ((2 : ℚ) • M)) h
    simp only [smul_smul] at h'
    norm_num at h'
    refine gl2_dual_ext ξ η fun i j => ?_
    have := congrFun (congrFun h' j) i
    fin_cases i <;> fin_cases j <;> simpa [Matrix.single_apply] using this
  · refine ⟨(2 : ℚ) • (X 0 0 • Matrix.entryLinearMap ℚ ℚ (0 : Fin 2) (0 : Fin 2) +
      X 1 1 • Matrix.entryLinearMap ℚ ℚ (1 : Fin 2) (1 : Fin 2) +
      X 0 1 • Matrix.entryLinearMap ℚ ℚ (1 : Fin 2) (0 : Fin 2) +
      X 1 0 • Matrix.entryLinearMap ℚ ℚ (0 : Fin 2) (1 : Fin 2)), ?_⟩
    beta_reduce
    rw [sharp_cStd]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- `t` is skew: it lies in the span of the `a ⊗ b - b ⊗ a`.
See more: Ganev–Jordan–Safronov, Definition 2.1, pdf p. 11.

Catalogue: qt-def-dressing-action. -/
theorem tStd_mem_span :
    tStd ∈ Submodule.span ℚ {s : gl2 ⊗[ℚ] gl2 | ∃ a b : gl2, s = a ⊗ₜ b - b ⊗ₜ a} :=
  Submodule.smul_mem _ _ (Submodule.subset_span ⟨E 1 0, E 0 1, rfl⟩)

/-- The source's example, second half: `t` of `r_std` is a classical twist for `c` on
`𝔤𝔩₂`. With `isInvariantPairing_cStd` this is the datum that `dressingAction` asks for, at the
Lie algebra of `GL₂`; it is neither `r = 0` nor `𝔾_m`.
See more: Ganev–Jordan–Safronov, Definition 2.1 and Example 2.2, pdf p. 11.
Catalogue: qt-def-dressing-action. -/
theorem isClassicalTwist_tStd : LieAlgebra.IsClassicalTwist ℚ cStd tStd :=
  ⟨isInvariantPairing_cStd, tStd_mem_span, classicalYangBaxter_tStd⟩

/-- The flipped twist `-t` is also a classical twist for `c` (the equation is quadratic in `t`);
its r-matrix `c - t` is the flip of `r_std`.
See more: Ganev–Jordan–Safronov, Definition 2.1, pdf p. 11.
Catalogue: qt-def-dressing-action. -/
theorem isClassicalTwist_neg_tStd : LieAlgebra.IsClassicalTwist ℚ cStd (-tStd) := by
  refine ⟨isInvariantPairing_cStd, Submodule.neg_mem _ tStd_mem_span, ?_⟩
  have h : (-tStd) ⊗ₜ[ℚ] (-tStd) = tStd ⊗ₜ tStd := by
    rw [neg_tmul, tmul_neg]
    exact neg_neg (tStd ⊗ₜ[ℚ] tStd : (gl2 ⊗[ℚ] gl2) ⊗[ℚ] (gl2 ⊗[ℚ] gl2))
  rw [cyb_eq, h, ← cyb_eq, classicalYangBaxter_tStd]

/-- The values at `e`: at `r = t + c = r_std`, `ξ ↦ r₊ξ - r₋ξ = 2 c♯ξ` is onto `𝔤𝔩₂`. The
tangent directions at `e` of the dressing field fill `𝔤𝔩₂`, which is the tangent space at `e` of
`B₊B₋` and of `B₋B₊` alike (both are open): the value at `e` does not see the side.
See more: Ganev–Jordan–Safronov, §2.1, unnumbered, pdf p. 12.
Catalogue: qt-def-dressing-action. -/
theorem dressingEmbedding_rStd_value_surjective :
    Function.Surjective fun ξ : Module.Dual ℚ gl2 =>
      (dressingEmbedding (tStd + cStd) ξ).1 - (dressingEmbedding (tStd + cStd) ξ).2 := by
  intro X
  obtain ⟨ξ, hξ⟩ := isInvariantPairing_cStd.2.2.2 ((1 / 2 : ℚ) • X)
  refine ⟨ξ, ?_⟩
  beta_reduce at hξ ⊢
  rw [dressingEmbedding_fst_sub_snd comm_cStd tStd_mem_span, hξ, smul_smul]
  norm_num

/-- The side at the source's `r_std = t + c`: at `ξ = (M ↦ M₁₀)` the pair is `(E₀₁, 0)`, the
upper root vector acting by left translation (`B₊` on the left, `B₋` on the right: the orbit
`B₊B₋`). At the flipped twist, `r = c - t`, the pair at `ξ = (M ↦ M₀₁)` is `(E₁₀, 0)`, the lower
root vector on the left: the reading whose orbit is `B₋B₊`.
See more: Ganev–Jordan–Safronov, Example 2.4, pdf p. 12.
Catalogue: qt-def-dressing-action. -/
theorem dressingEmbedding_side :
    dressingEmbedding (tStd + cStd) (Matrix.entryLinearMap ℚ ℚ (1 : Fin 2) (0 : Fin 2)) =
        (E 0 1, 0) ∧
      dressingEmbedding (-tStd + cStd) (Matrix.entryLinearMap ℚ ℚ (0 : Fin 2) (1 : Fin 2)) =
        (E 1 0, 0) := by
  refine ⟨by rw [tStd_add_cStd, dressingEmbedding_rStd_entry], ?_⟩
  simp only [dressingEmbedding_apply, tStd, cStd]
  ext i j <;> fin_cases i <;> fin_cases j <;> norm_num

/-- At `r_std` on `𝔤𝔩₂`, for every `ξ`, the left part `r₊ξ` is upper triangular; at the
flipped twist `c - t` it is not, for `ξ = (M ↦ M₀₁)`: the two sides are told apart.
See more: Ganev–Jordan–Safronov, Example 2.4, pdf p. 12.
Catalogue: qt-def-dressing-action. -/
theorem dressingEmbedding_side_borel :
    (∀ ξ : Module.Dual ℚ gl2, (dressingEmbedding (tStd + cStd) ξ).1 1 0 = 0) ∧
      (dressingEmbedding (-tStd + cStd)
        (Matrix.entryLinearMap ℚ ℚ (0 : Fin 2) (1 : Fin 2))).1 1 0 ≠ 0 := by
  refine ⟨fun ξ => ?_, ?_⟩
  · rw [tStd_add_cStd]
    exact (dressingEmbedding_rStd_borel ξ).1
  · rw [dressingEmbedding_side.2]
    simp

end Witness

end DressingSanity
