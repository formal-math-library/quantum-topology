import Canon.Algebra.Lie.JordanElement
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Lie.AdjointAction.Basic
import Mathlib.Algebra.Lie.Classical
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

open LieAlgebra Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace JordanElementSanity

/-- The test Lie algebra `𝔤𝔩₂(ℚ)`, as endomorphisms of `ℚ²`. -/
abbrev gl2 : Type := Module.End ℚ (Fin 2 → ℚ)

/-- The test Lie algebra `𝔰𝔩₂(ℚ)` of traceless `2 × 2` matrices. -/
abbrev sl2 : Type := SpecialLinear.sl (Fin 2) ℚ

/-- The rotation generator `J = [[0, -1], [1, 0]]` of `𝔰𝔬₂ ⊂ 𝔤𝔩₂(ℚ)`; `J² = -1`. -/
noncomputable abbrev rotJ : gl2 := Matrix.toLin' !![0, -1; 1, 0]

/-- The matrix unit `E₁₂` in `𝔤𝔩₂(ℚ)`. -/
noncomputable abbrev glE : gl2 := Matrix.toLin' (Matrix.single 0 1 1)

/-- The matrix unit `E₂₁` in `𝔤𝔩₂(ℚ)`. -/
noncomputable abbrev glF : gl2 := Matrix.toLin' (Matrix.single 1 0 1)

/-- The element `h = diag(1, -1)` of `𝔰𝔩₂(ℚ)`. -/
abbrev slH : sl2 := SpecialLinear.singleSubSingle 0 1 (1 : ℚ)

/-- The element `e = E₁₂` of `𝔰𝔩₂(ℚ)`. -/
abbrev slE : sl2 := SpecialLinear.single 0 1 (by decide) (1 : ℚ)

/-- Characterisation over a non-closed field: the rotation generator `J` of `𝔤𝔩₂(ℚ)` is a
semisimple element (`J² = -1`, so `ad J` is killed by the squarefree `X (X² + 4)`), although
`ad J` has eigenvalues `±2i ∉ ℚ` and is not diagonalizable over `ℚ`. -/
theorem isSemisimpleElement_rotJ : IsSemisimpleElement ℚ rotJ := by
  have hJ : rotJ.IsSemisimple := by
    refine End.isSemisimple_of_squarefree_aeval_eq_zero
      (Polynomial.separable_X_pow_sub_C (n := 2) (-1 : ℚ) (by norm_num) (by norm_num)).squarefree ?_
    refine LinearMap.ext fun v => funext fun i => ?_
    fin_cases i <;> simp [sq, dotProduct, Fin.sum_univ_two]
  exact ad_isSemisimple_of_isSemisimple hJ

/-- Non-instance: the matrix unit `E₁₂ ∈ 𝔤𝔩₂(ℚ)` is not a semisimple element (`ad E₁₂` is
nilpotent and nonzero). -/
theorem not_isSemisimpleElement_glE : ¬ IsSemisimpleElement ℚ glE := by
  intro hs
  have hn : IsNilpotent (ad ℚ gl2 glE) := by
    refine ad_nilpotent_of_nilpotent ⟨2, LinearMap.ext fun v => funext fun i => ?_⟩
    fin_cases i <;> simp [sq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.single_apply]
  have h0 := congrFun (LinearMap.congr_fun (LinearMap.congr_fun
    (End.eq_zero_of_isNilpotent_isSemisimple hn hs) glF) (Pi.single 0 1)) 0
  simp [Ring.lie_def, Matrix.mulVec, dotProduct, Matrix.single_apply] at h0

/-- `ad 1 = 0` in `𝔤𝔩₂(ℚ)`: the identity is central. -/
lemma ad_one_gl2 : ad ℚ gl2 1 = 0 := by
  ext y : 1
  simp [Ring.lie_def]

/-- Degenerate case: the central element `1 ∈ 𝔤𝔩₂(ℚ)` is a semisimple element (`ad 1 = 0`),
although it is nonzero. -/
theorem isSemisimpleElement_one : IsSemisimpleElement ℚ (1 : gl2) := by
  rw [isSemisimpleElement_iff, ad_one_gl2]
  exact End.isSemisimple_zero

/-- Degenerate case: `0` is a semisimple element of every Lie algebra. -/
theorem isSemisimpleElement_zero (K : Type*) {L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] : IsSemisimpleElement K (0 : L) := by
  rw [isSemisimpleElement_iff, map_zero]
  exact End.isSemisimple_zero

/-- The bracket `⁅h, y⁆` in `𝔰𝔩₂(ℚ)` scales the `(0, 1)` entry by `2` and the `(1, 0)` entry
by `-2`. -/
lemma slH_lie_apply (y : sl2) :
    (⁅slH, y⁆ : sl2).val 0 1 = 2 * y.val 0 1 ∧ (⁅slH, y⁆ : sl2).val 1 0 = -2 * y.val 1 0 := by
  rw [LieSubalgebra.coe_bracket, Ring.lie_def]
  simp [Matrix.mul_apply, Matrix.sub_apply, Matrix.single_apply]
  constructor <;> ring

/-- Iterating: `(ad h)ⁿ` scales the off-diagonal entries by `2ⁿ` and `(-2)ⁿ`. -/
lemma slH_pow_apply (y : sl2) (n : ℕ) :
    (((ad ℚ sl2 slH) ^ n) y).val 0 1 = 2 ^ n * y.val 0 1 ∧
      (((ad ℚ sl2 slH) ^ n) y).val 1 0 = (-2) ^ n * y.val 1 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', End.mul_apply, ad_apply, (slH_lie_apply _).1, (slH_lie_apply _).2, ih.1, ih.2]
    constructor <;> ring

/-- The principal nilpotent `e = E₁₂` is a nilpotent element of `𝔰𝔩₂(ℚ)`. -/
theorem isNilpotentElement_slE : IsNilpotentElement ℚ slE := by
  refine isNilpotent_ad_of_isNilpotent (L := SpecialLinear.sl (Fin 2) ℚ) ⟨2, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Matrix.single_apply]

/-- Non-instance: `h = diag(1, -1)` is not a nilpotent element of `𝔰𝔩₂(ℚ)`:
`(ad h)ⁿ e = 2ⁿ e ≠ 0` for every `n`. -/
theorem not_isNilpotentElement_slH : ¬ IsNilpotentElement ℚ slH := by
  rintro ⟨n, hn⟩
  have h1 := (slH_pow_apply slE n).1
  rw [hn] at h1
  simp at h1
  exact pow_ne_zero n two_ne_zero h1.symm

/-- Degenerate case (the ad-nilpotency convention): the nonzero central element `1 ∈ 𝔤𝔩₂(ℚ)`,
which is not a nilpotent matrix, is a nilpotent element (`ad 1 = 0`). -/
theorem isNilpotentElement_one : IsNilpotentElement ℚ (1 : gl2) := by
  rw [isNilpotentElement_iff, ad_one_gl2]
  exact IsNilpotent.zero

/-- Degenerate case: `0` is a nilpotent element of every Lie algebra. -/
theorem isNilpotentElement_zero (K : Type*) {L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] : IsNilpotentElement K (0 : L) := by
  rw [isNilpotentElement_iff, map_zero]
  exact IsNilpotent.zero

/-- `dim 𝔰𝔩₂ = 3`. -/
lemma finrank_sl2 : finrank ℚ sl2 = 3 := by
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin 2) ℚ ℚ)
  have hr : LinearMap.range (Matrix.traceLinearMap (Fin 2) ℚ ℚ) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun r => ⟨Matrix.diagonal ![r, 0], ?_⟩
    simp [Matrix.trace, Fin.sum_univ_two]
  rw [hr, finrank_top, finrank_self, finrank_matrix, Fintype.card_fin, finrank_self] at h
  change finrank ℚ (LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℚ ℚ)) = 3
  omega

/-- The Engel subalgebra of `h` is the line `ℚ h` (the Cartan subalgebra of diagonal matrices). -/
lemma engel_slH_le (y : sl2) (hy : y ∈ LieSubalgebra.engel ℚ slH) : y = y.val 0 0 • slH := by
  obtain ⟨n, hn⟩ := (LieSubalgebra.mem_engel_iff ℚ slH y).1 hy
  have h01 := (slH_pow_apply y n).1
  have h10 := (slH_pow_apply y n).2
  rw [hn] at h01 h10
  have a : y.val 0 1 = 0 := by simpa using h01.symm
  have b : y.val 1 0 = 0 := by simpa using h10.symm
  have t : y.val 0 0 + y.val 1 1 = 0 := by
    have t0 : Matrix.trace y.val = 0 := y.property
    simpa [Matrix.trace, Fin.sum_univ_two] using t0
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a, b]
  linarith

/-- `rank 𝔰𝔩₂(ℚ) = 1`. -/
theorem rank_sl2 : LieAlgebra.rank ℚ sl2 = 1 := by
  apply le_antisymm
  · refine (rank_le_finrank_engel ℚ slH).trans ?_
    have hle : (LieSubalgebra.engel ℚ slH).toSubmodule ≤ ℚ ∙ slH := fun y hy =>
      Submodule.mem_span_singleton.2 ⟨_, (engel_slH_le y hy).symm⟩
    exact (Submodule.finrank_mono hle).trans ((finrank_span_le_card _).trans (by simp))
  · obtain ⟨x, hx⟩ := exists_isRegular ℚ sl2
    rw [← (isRegular_iff_finrank_engel_eq_rank ℚ x).1 hx]
    change 1 ≤ finrank ℚ (LieSubalgebra.engel ℚ x).toSubmodule
    rw [Submodule.one_le_finrank_iff, Submodule.ne_bot_iff]
    by_cases hx0 : x = 0
    · refine ⟨slH, (LieSubalgebra.mem_engel_iff ℚ x slH).2 ⟨1, by simp [hx0]⟩, ?_⟩
      intro h
      have := congrArg (fun z : sl2 => z.val 0 0) h
      simp at this
    · exact ⟨x, LieSubalgebra.self_mem_engel ℚ x, hx0⟩

/-- In `𝔰𝔩₂(ℚ)` the subprincipal (subregular) nilpotent orbit is `{0}`: `0` is
subprincipal (its orbit has codimension `2 = dim 𝒩` in the nilpotent cone). -/
theorem isSubprincipalNilpotent_zero_sl2 : IsSubprincipalNilpotent ℚ (0 : sl2) := by
  refine ⟨⟨1, by simp⟩, ?_⟩
  rw [rank_sl2, map_zero, LinearMap.ker_zero, finrank_top, finrank_sl2]

/-- Non-instance: the principal nilpotent `e = E₁₂ ∈ 𝔰𝔩₂(ℚ)` is nilpotent but not
subprincipal (its centraliser is the line `ℚ e`, of dimension `1 ≠ rank + 2`). -/
theorem not_isSubprincipalNilpotent_slE :
    IsNilpotentElement ℚ slE ∧ ¬ IsSubprincipalNilpotent ℚ slE := by
  refine ⟨isNilpotentElement_slE, fun ⟨_, hd⟩ => ?_⟩
  have hle : LinearMap.ker (ad ℚ sl2 slE) ≤ ℚ ∙ slE := by
    intro y hy
    rw [LinearMap.mem_ker, ad_apply] at hy
    have hv := congrArg Subtype.val hy
    rw [LieSubalgebra.coe_bracket, Ring.lie_def] at hv
    have c00 := congrFun (congrFun hv 0) 0
    have c01 := congrFun (congrFun hv 0) 1
    simp [Matrix.mul_apply, Matrix.single_apply] at c00 c01
    have t : y.val 0 0 + y.val 1 1 = 0 := by
      have t0 : Matrix.trace y.val = 0 := y.property
      simpa [Matrix.trace, Fin.sum_univ_two] using t0
    refine Submodule.mem_span_singleton.2 ⟨y.val 0 1, Subtype.ext ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  have : finrank ℚ (LinearMap.ker (ad ℚ sl2 slE)) ≤ 1 :=
    (Submodule.finrank_mono hle).trans ((finrank_span_le_card _).trans (by simp))
  omega

end JordanElementSanity
