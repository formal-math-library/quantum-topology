/-
Squeezing the fibres of a product with the line.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Squeezes of the fibres of a band

The maps `r ↦ r / √(1 + κ r²)` squeeze the line into the interval of half width `1 / √κ`.  With the
parameter depending on the base point they are open embeddings of a product with the line into
itself, and local diffeomorphisms when the parameter is smooth.

## Main definitions and results

* `FieldTheoryResults.RTDefect.squeeze`: the squeeze.
* `FieldTheoryResults.RTDefect.isOpenEmbedding_squeeze`, `FieldTheoryResults.RTDefect.isLocalDiffeomorph_squeeze`.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.RTDefect

/-- The squeeze of the line with parameter `κ`: the identity for `κ = 0`. -/
def squeeze (κ r : ℝ) : ℝ :=
  r / √(1 + κ * r ^ 2)

/-- The inverse of a squeeze on its range. -/
private def unsqueeze (κ s : ℝ) : ℝ :=
  s / √(1 - κ * s ^ 2)

variable {κ μ r : ℝ}

@[simp]
theorem squeeze_zero_left (r : ℝ) : squeeze 0 r = r := by simp [squeeze]

@[simp]
theorem squeeze_zero_right (κ : ℝ) : squeeze κ 0 = 0 := by simp [squeeze]

private theorem one_add_pos (hκ : 0 ≤ κ) (r : ℝ) : 0 < 1 + κ * r ^ 2 := by positivity

/-- A squeeze keeps positive numbers positive, and only those. -/
theorem squeeze_pos_iff (hκ : 0 ≤ κ) : 0 < squeeze κ r ↔ 0 < r :=
  div_pos_iff_of_pos_right (Real.sqrt_pos.2 (one_add_pos hκ r))

/-- A squeeze keeps negative numbers negative, and only those. -/
theorem squeeze_neg_iff (hκ : 0 ≤ κ) : squeeze κ r < 0 ↔ r < 0 := by
  rw [squeeze, div_lt_iff₀ (Real.sqrt_pos.2 (one_add_pos hκ r)), zero_mul]

private theorem mul_sq_squeeze (hκ : 0 ≤ κ) (r : ℝ) :
    κ * squeeze κ r ^ 2 = κ * r ^ 2 / (1 + κ * r ^ 2) := by
  rw [squeeze, div_pow, Real.sq_sqrt (one_add_pos hκ r).le, mul_div_assoc]

/-- The range of a squeeze. -/
theorem mul_sq_squeeze_lt_one (hκ : 0 ≤ κ) (r : ℝ) : κ * squeeze κ r ^ 2 < 1 := by
  rw [mul_sq_squeeze hκ, div_lt_one (one_add_pos hκ r)]
  linarith

/-- A squeeze by `(δ ^ 2)⁻¹` or more lands strictly between `-δ` and `δ`. -/
theorem abs_squeeze_lt {δ : ℝ} (hδ : 0 < δ) (hκ : (δ ^ 2)⁻¹ ≤ κ) (r : ℝ) :
    |squeeze κ r| < δ := by
  have hκ0 : 0 ≤ κ := (inv_nonneg.2 (sq_nonneg δ)).trans hκ
  refine abs_lt_of_sq_lt_sq ?_ hδ.le
  have h1 := mul_sq_squeeze_lt_one hκ0 r
  have h2 : (δ ^ 2)⁻¹ * squeeze κ r ^ 2 < 1 :=
    (mul_le_mul_of_nonneg_right hκ (sq_nonneg _)).trans_lt h1
  rwa [inv_mul_lt_iff₀ (by positivity), mul_one] at h2

private theorem unsqueeze_squeeze (hκ : 0 ≤ κ) (r : ℝ) : unsqueeze κ (squeeze κ r) = r := by
  have h := one_add_pos hκ r
  have h1 : 1 - κ * squeeze κ r ^ 2 = (1 + κ * r ^ 2)⁻¹ := by
    rw [mul_sq_squeeze hκ]
    field_simp
    ring
  rw [unsqueeze, h1, Real.sqrt_inv, div_inv_eq_mul, squeeze,
    div_mul_cancel₀ _ (Real.sqrt_pos.2 h).ne']

private theorem squeeze_unsqueeze {s : ℝ} (hs : κ * s ^ 2 < 1) :
    squeeze κ (unsqueeze κ s) = s := by
  have h : 0 < 1 - κ * s ^ 2 := by linarith
  have h1 : 1 + κ * unsqueeze κ s ^ 2 = (1 - κ * s ^ 2)⁻¹ := by
    rw [unsqueeze, div_pow, Real.sq_sqrt h.le]
    field_simp
    ring
  rw [squeeze, h1, Real.sqrt_inv, div_inv_eq_mul, unsqueeze,
    div_mul_cancel₀ _ (Real.sqrt_pos.2 h).ne']

/-- A squeeze is injective. -/
theorem injective_squeeze (hκ : 0 ≤ κ) : Injective (squeeze κ) :=
  LeftInverse.injective (unsqueeze_squeeze hκ)

/-- A squeeze has slope one at zero. -/
theorem hasDerivAt_squeeze_zero (κ : ℝ) : HasDerivAt (squeeze κ) 1 0 := by
  have h : HasDerivAt (fun r : ℝ => 1 + κ * r ^ 2) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul κ).const_add (1 : ℝ)
  unfold squeeze
  simpa using HasDerivAt.fun_div (hasDerivAt_id (0 : ℝ)) (HasDerivAt.sqrt h (by simp)) (by simp)

section Band

variable {Y : Type*} [TopologicalSpace Y] {c : Y → ℝ}

/-- Squeezes whose parameter depends continuously on the base point embed the band openly. -/
theorem isOpenEmbedding_squeeze (hc : Continuous c) (h0 : ∀ y, 0 ≤ c y) :
    IsOpenEmbedding fun q : Y × ℝ => (q.1, squeeze (c q.1) q.2) := by
  let T : Set (Y × ℝ) := {q | c q.1 * q.2 ^ 2 < 1}
  have hT : IsOpen T := isOpen_lt (by fun_prop) continuous_const
  let g : Y × ℝ → Y × ℝ := fun q => (q.1, unsqueeze (c q.1) q.2)
  have hg : ContinuousOn g T := continuousOn_fst.prodMk <|
    continuousOn_snd.div (Continuous.continuousOn (by fun_prop)) fun q hq =>
      (Real.sqrt_pos.2 (sub_pos.2 hq)).ne'
  refine .of_continuous_injective_isOpenMap ?_ (fun p q hpq => ?_) fun U hU => ?_
  · exact continuous_fst.prodMk (continuous_snd.div (by fun_prop) fun q =>
      (Real.sqrt_pos.2 (one_add_pos (h0 _) _)).ne')
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hpq
    simp only at h1 h2
    rw [h1] at h2
    exact Prod.ext h1 (injective_squeeze (h0 q.1) h2)
  · convert hg.isOpen_inter_preimage hT hU using 1
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨mul_sq_squeeze_lt_one (h0 _) _, ?_⟩
      show (p.1, unsqueeze _ (squeeze _ p.2)) ∈ U
      rwa [unsqueeze_squeeze (h0 _)]
    · rintro ⟨hqT, hqU⟩
      exact ⟨g q, hqU, Prod.ext rfl (squeeze_unsqueeze hqT)⟩

end Band

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] {c : Y → ℝ}

/-- Squeezes with a smoothly varying parameter are local diffeomorphisms of the band. -/
theorem isLocalDiffeomorph_squeeze (hc : ContMDiff J 𝓘(ℝ) ∞ c) (h0 : ∀ y, 0 ≤ c y) :
    IsLocalDiffeomorph (J.prod 𝓘(ℝ)) (J.prod 𝓘(ℝ)) ∞
      fun q : Y × ℝ => (q.1, squeeze (c q.1) q.2) := by
  have hpair : ContMDiff (J.prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ fun q : Y × ℝ => (c q.1, q.2) :=
    (hc.comp contMDiff_fst).prodMk_space contMDiff_snd
  have hcd : ∀ (σ : ℝ) (v : ℝ × ℝ), 0 < 1 + σ * v.1 * v.2 ^ 2 →
      ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => w.2 / √(1 + σ * w.1 * w.2 ^ 2)) v := fun σ v hv =>
    contDiffAt_snd.div (ContDiffAt.sqrt (by fun_prop) hv.ne') (Real.sqrt_pos.2 hv).ne'
  have hsq : ContMDiff (J.prod 𝓘(ℝ)) (J.prod 𝓘(ℝ)) ∞
      fun q : Y × ℝ => (q.1, squeeze (c q.1) q.2) := fun q =>
    contMDiffAt_fst.prodMk <| ((hcd 1 (c q.1, q.2) (by simpa using one_add_pos (h0 q.1) q.2)
      ).contMDiffAt.comp q (hpair q)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p => by simp [squeeze])
  let T : Set (Y × ℝ) := {q | c q.1 * q.2 ^ 2 < 1}
  let Φ : PartialDiffeomorph (J.prod 𝓘(ℝ)) (J.prod 𝓘(ℝ)) (Y × ℝ) (Y × ℝ) ∞ :=
    { toFun := fun q => (q.1, squeeze (c q.1) q.2)
      invFun := fun q => (q.1, unsqueeze (c q.1) q.2)
      source := univ
      target := T
      map_source' := fun q _ => mul_sq_squeeze_lt_one (h0 _) _
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun q _ => Prod.ext rfl (unsqueeze_squeeze (h0 _) _)
      right_inv' := fun q hq => Prod.ext rfl (squeeze_unsqueeze hq)
      open_source := isOpen_univ
      open_target := isOpen_lt
        (((hc.continuous.comp continuous_fst)).mul (continuous_snd.pow 2)) continuous_const
      contMDiffOn_toFun := hsq.contMDiffOn
      contMDiffOn_invFun := fun q hq => ContMDiffAt.contMDiffWithinAt <|
        contMDiffAt_fst.prodMk <| ((hcd (-1) (c q.1, q.2)
          (by simpa [← sub_eq_add_neg] using sub_pos.2 (show c q.1 * q.2 ^ 2 < 1 from hq))
          ).contMDiffAt.comp q (hpair q)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun p => by simp [unsqueeze, sub_eq_add_neg]) }
  exact fun q => Φ.isLocalDiffeomorphAt _ _ _ (mem_univ q)

end FieldTheoryResults.RTDefect

end
