/-
Smooth families of matrices that move one family of vectors to another.
-/
import Canon.Lemmas.FloerAnalysis.CR.MatrixSmooth
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Moving a family of vectors by invertible matrices

For two nearby vectors `a`, `b` the matrix `1 + (b - a) a* / |a|²` carries `a` to `b` and is
invertible when `a* b ≠ 0`.  Products of such matrices along the segment between two families of
vectors, which never passes through zero and is constant outside a compact set, give a smooth
family of invertible matrices from the identity that carries the first family to the second.

## Main result

* `FloerAnalysis.Orientation.exists_carry_of_segment`.
-/

open Matrix Set
open scoped ContDiff ComplexOrder Topology

noncomputable section

namespace FloerAnalysis.Orientation

variable {n : Type*} [Fintype n] [DecidableEq n] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The rank one change of the identity that carries `a` to `b`. -/
def turnMatrix (a b : n → ℂ) : Matrix n n ℂ :=
  1 + vecMulVec (b - a) ((star a ⬝ᵥ a)⁻¹ • star a)

/-- It carries `a` to `b`. -/
theorem turnMatrix_mulVec {a : n → ℂ} (ha : a ≠ 0) (b : n → ℂ) : turnMatrix a b *ᵥ a = b := by
  have h : star a ⬝ᵥ a ≠ 0 := mt dotProduct_star_self_eq_zero.1 ha
  rw [turnMatrix, add_mulVec, one_mulVec, vecMulVec_mulVec, smul_dotProduct, smul_eq_mul,
    inv_mul_cancel₀ h]
  simp

/-- It is invertible when `a* b` does not vanish. -/
theorem det_turnMatrix_ne_zero {a b : n → ℂ} (ha : a ≠ 0) (h : star a ⬝ᵥ b ≠ 0) :
    (turnMatrix a b).det ≠ 0 := by
  have h0 : star a ⬝ᵥ a ≠ 0 := mt dotProduct_star_self_eq_zero.1 ha
  rw [turnMatrix, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, smul_dotProduct,
    dotProduct_sub, smul_eq_mul, mul_sub, inv_mul_cancel₀ h0, add_sub_cancel]
  exact mul_ne_zero (inv_ne_zero h0) h

/-- A vector is carried to itself by the identity. -/
theorem turnMatrix_self (a : n → ℂ) : turnMatrix a a = 1 := by
  simp [turnMatrix]

omit [DecidableEq n] in
/-- The scalar product of smooth families is smooth. -/
theorem contDiff_star_dotProduct {a b : E → n → ℂ} (ha : ∀ i, ContDiff ℝ ∞ fun x => a x i)
    (hb : ∀ i, ContDiff ℝ ∞ fun x => b x i) : ContDiff ℝ ∞ fun x => star (a x) ⬝ᵥ b x :=
  ContDiff.sum fun i _ => (Complex.conjCLE.contDiff.comp (ha i)).mul (hb i)

/-- It depends smoothly on the two vectors. -/
theorem contDiff_turnMatrix {a b : E → n → ℂ} (ha : ∀ i, ContDiff ℝ ∞ fun x => a x i)
    (hb : ∀ i, ContDiff ℝ ∞ fun x => b x i) (h0 : ∀ x, a x ≠ 0) (i j : n) :
    ContDiff ℝ ∞ fun x => turnMatrix (a x) (b x) i j := by
  simp only [turnMatrix, Matrix.add_apply, vecMulVec_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Pi.star_apply]
  exact contDiff_const.add (((hb i).sub (ha i)).mul
    (((contDiff_star_dotProduct ha ha).inv fun x => mt dotProduct_star_self_eq_zero.1 (h0 x)).mul
      (Complex.conjCLE.contDiff.comp (ha j))))

omit [DecidableEq n] [NormedSpace ℝ E] in
/-- A segment between nonzero families, constant outside a compact set, is cut into equal pieces
whose ends are never orthogonal. -/
theorem exists_subdivision {v w : E → n → ℂ} {K : Set E} (hK : IsCompact K) (hv : Continuous v)
    (hw : Continuous w) (hoff : ∀ x ∉ K, v x = w x)
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, (1 - s) • v x + s • w x ≠ 0) :
    ∃ δ > 0, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, |b - a| < δ → ∀ x,
      star ((1 - a) • v x + a • w x) ⬝ᵥ ((1 - b) • v x + b • w x) ≠ 0 := by
  set V : ℝ → E → n → ℂ := fun s x => (1 - s) • v x + s • w x with hV
  set g : ℝ × ℝ × E → ℂ := fun q => star (V q.1 q.2.2) ⬝ᵥ V q.2.1 q.2.2 with hg
  have hgc : Continuous g := by
    simp only [hg, hV, dotProduct, Pi.star_apply, Pi.add_apply, Pi.smul_apply]
    fun_prop
  set C : Set (ℝ × ℝ × E) := (Icc 0 1 ×ˢ Icc 0 1 ×ˢ K) ∩ g ⁻¹' {0} with hC
  have hCc : IsCompact C := ((isCompact_Icc.prod (isCompact_Icc.prod hK))).inter_right
    (isClosed_singleton.preimage hgc)
  obtain ⟨δ, hδ, hfar⟩ : ∃ δ > 0, ∀ q ∈ C, δ ≤ |q.2.1 - q.1| := by
    rcases C.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    obtain ⟨q, hq, hmin⟩ :=
      hCc.exists_isMinOn h (Continuous.continuousOn (f := fun q : ℝ × ℝ × E => |q.2.1 - q.1|)
        (by fun_prop))
    refine ⟨|q.2.1 - q.1|, abs_pos.2 fun he => hseg q.1 hq.1.1 q.2.2 ?_, fun p hp => hmin hp⟩
    have h0 : g q = 0 := hq.2
    simp only [hg, sub_eq_zero.1 he] at h0
    exact dotProduct_star_self_eq_zero.1 h0
  refine ⟨δ, hδ, fun a ha b hb hab x hx => ?_⟩
  by_cases hxK : x ∈ K
  · exact (hfar (a, b, x) ⟨⟨ha, hb, hxK⟩, hx⟩).not_gt hab
  · have h0 : ∀ c : ℝ, (1 - c) • v x + c • w x = v x := fun c => by
      rw [← hoff x hxK, ← add_smul, sub_add_cancel, one_smul]
    rw [h0, h0] at hx
    exact hseg 0 (left_mem_Icc.2 zero_le_one) x
      (by simpa using dotProduct_star_self_eq_zero.1 hx)

/-- **Carrying one family of vectors to another.**  If the segments between two smooth families
avoid zero and the families agree outside a compact set, a smooth family of invertible matrices,
starting at the identity and equal to it where they agree, carries the first to the second. -/
theorem exists_carry_of_segment {v w : E → n → ℂ} {K : Set E} (hK : IsCompact K)
    (hv : ∀ i, ContDiff ℝ ∞ fun x => v x i) (hw : ∀ i, ContDiff ℝ ∞ fun x => w x i)
    (hoff : ∀ x ∉ K, v x = w x) (hseg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, (1 - s) • v x + s • w x ≠ 0) :
    ∃ T : ℝ × E → Matrix n n ℂ, (∀ i j, ContDiff ℝ ∞ fun q => T q i j) ∧ (∀ q, (T q).det ≠ 0) ∧
      (∀ x, T (0, x) = 1) ∧ (∀ x, T (1, x) *ᵥ v x = w x) ∧
      ∀ s x, v x = w x → T (s, x) = 1 := by
  obtain ⟨δ, hδ, hδ'⟩ := exists_subdivision hK (continuous_pi fun i => (hv i).continuous)
    (continuous_pi fun i => (hw i).continuous) hoff hseg
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  set σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  set a : ℕ → ℝ × E → ℝ := fun i q => σ q.1 * ((i : ℝ) / (N + 1)) with ha
  have hN1 : (0 : ℝ) < N + 1 := by positivity
  have haI : ∀ i ≤ N + 1, ∀ q, a i q ∈ Icc (0 : ℝ) 1 := fun i hi q => by
    have h1 : (i : ℝ) / (N + 1) ≤ 1 := (div_le_one hN1).2 (by exact_mod_cast hi)
    have h0 : (0 : ℝ) ≤ (i : ℝ) / (N + 1) := by positivity
    exact ⟨mul_nonneg (hσ q.1).1 h0, mul_le_one₀ (hσ q.1).2 h0 h1⟩
  have hstep : ∀ i q, |a (i + 1) q - a i q| < δ := fun i q => by
    have h : a (i + 1) q - a i q = σ q.1 * (1 / (N + 1)) := by
      simp only [ha]
      push_cast
      ring
    rw [h, abs_of_nonneg (mul_nonneg (hσ q.1).1 (by positivity))]
    exact (mul_le_of_le_one_left (by positivity) (hσ q.1).2).trans_lt hN
  set V : ℕ → ℝ × E → n → ℂ := fun i q => (1 - a i q) • v q.2 + a i q • w q.2 with hV
  have hVs : ∀ i k, ContDiff ℝ ∞ fun q => V i q k := fun i k => by
    have hσs : ContDiff ℝ ∞ fun q : ℝ × E => a i q :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const
    simp only [hV, Pi.add_apply, Pi.smul_apply]
    exact ((contDiff_const.sub hσs).smul ((hv k).comp contDiff_snd)).add
      (hσs.smul ((hw k).comp contDiff_snd))
  have hV0 : ∀ i ≤ N + 1, ∀ q, V i q ≠ 0 := fun i hi q => hseg _ (haI i hi q) _
  have key : ∀ i ≤ N + 1, ∃ T : ℝ × E → Matrix n n ℂ,
      (∀ j k, ContDiff ℝ ∞ fun q => T q j k) ∧ (∀ q, (T q).det ≠ 0) ∧
        (∀ q, T q *ᵥ V 0 q = V i q) ∧
        ∀ q : ℝ × E, σ q.1 = 0 ∨ v q.2 = w q.2 → T q = 1 := by
    intro i
    induction i with
    | zero =>
      exact fun _ => ⟨fun _ => 1, fun _ _ => contDiff_const, fun _ => by simp,
        fun _ => by simp, fun _ _ => rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨T, hT, hTd, hTV, hT1⟩ := ih (by omega)
      refine ⟨fun q => turnMatrix (V i q) (V (i + 1) q) * T q, fun j k => ?_, fun q => ?_,
        fun q => ?_, fun q hq => ?_⟩
      · simp only [Matrix.mul_apply]
        exact ContDiff.sum fun l _ =>
          (contDiff_turnMatrix (hVs i) (hVs (i + 1)) (hV0 i (by omega)) j l).mul (hT l k)
      · rw [det_mul]
        exact mul_ne_zero (det_turnMatrix_ne_zero (hV0 i (by omega) q)
          (hδ' _ (haI i (by omega) q) _ (haI (i + 1) hi q) (hstep i q) q.2)) (hTd q)
      · rw [← mulVec_mulVec, hTV, turnMatrix_mulVec (hV0 i (by omega) q)]
      · have hc : V (i + 1) q = V i q := by
          rcases hq with h | h
          · simp [hV, ha, h]
          · simp [hV, ← add_smul, h]
        simp [hc, turnMatrix_self, hT1 q hq]
  obtain ⟨T, hT, hTd, hTV, hT1⟩ := key (N + 1) le_rfl
  refine ⟨T, hT, hTd, fun x => hT1 (0, x) (.inl (Real.smoothTransition.zero_of_nonpos le_rfl)),
    fun x => ?_, fun s x h => hT1 (s, x) (.inr h)⟩
  have h0 : V 0 (1, x) = v x := by simp [hV, ha]
  have h1 : V (N + 1) (1, x) = w x := by
    simp [hV, ha, σ, Real.smoothTransition.one_of_one_le le_rfl, div_self hN1.ne']
  rw [← h0, hTV, h1]

end FloerAnalysis.Orientation
