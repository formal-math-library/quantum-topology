/-
Lemmas only: the boundary links of the simple curves in the model.
-/
import Canon.Lemmas.BareCurves.EdgeCurves
import Canon.Lemmas.BareCurves.Tube.ModelBrane
import Canon.Lemmas.BareCurves.Tube.ModelPush
import Canon.Lemmas.BareCurves.Tube.ModelTurn
import Canon.Lemmas.BareCurves.Tube.RingLinks

/-!
# The boundary links of the simple curves

A simple curve of the model is an annulus or a disc.  Its boundary on the third Lagrangian is the
core of the ring, run backwards.  The other boundary circle of an annulus is a ring around the
middle of the first or the second solid torus.

## Main results

* `BareCurves.isBoundaryLink_edgeLink`: the boundary link.
-/

open Homfly hiding thickening
open Manifold Set SkeinCount TopologicalSpace
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The boundary circles of the simple curves on the three Lagrangians.  The first two Lagrangians
meet such curves only in the fibres `z 0 = 1` and `z 0 = 2`, where their circles lie whatever `x`
is; the third circle lies in the fibre `z 0 = x`. -/
def edgeCurve (x : ℝ) (k : Fin 3) (s : ℝ) : Fin 3 → ℂ :=
  let c := Real.cos (2 * Real.pi * s)
  let d := Real.sin (2 * Real.pi * s)
  ![(![1, (√3 * c : ℝ), (√3 * d : ℝ)] : Fin 3 → ℂ),
    ![2, -Complex.I * (√3 / 2 * c : ℝ), -Complex.I * (√3 / 2 * d : ℝ)],
    ![x, ⟨2 * c, d⟩, ⟨-(2 * d), c⟩]] k

/-- The boundary circles turn with the angle on the first two Lagrangians, and against it on the
third one. -/
theorem hasDerivAt_edgeCurve (x : ℝ) (k : Fin 3) (s : ℝ) : HasDerivAt (edgeCurve x k)
    ((if k = 2 then -(2 * Real.pi) else 2 * Real.pi) •
      ![0, -edgeCurve x k s 2, edgeCurve x k s 1]) s := by
  have hl : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
  have hc := hl.cos.ofReal_comp
  have hd := hl.sin.ofReal_comp
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases k
  · fin_cases i
    · exact (hasDerivAt_const s 1).congr_deriv (by simp)
    · refine ((hc.const_mul (√3 : ℂ)).congr_deriv ?_).congr_of_eventuallyEq
        (.of_forall fun s => ?_)
      · simp [edgeCurve]; ring
      · simp [edgeCurve]
    · refine ((hd.const_mul (√3 : ℂ)).congr_deriv ?_).congr_of_eventuallyEq
        (.of_forall fun s => ?_)
      · simp [edgeCurve]; ring
      · simp [edgeCurve]
  · fin_cases i
    · exact (hasDerivAt_const s 2).congr_deriv (by simp)
    · refine ((hc.const_mul (-Complex.I * (√3 / 2))).congr_deriv ?_).congr_of_eventuallyEq
        (.of_forall fun s => ?_)
      · simp [edgeCurve]; ring
      · simp [edgeCurve]; ring
    · refine ((hd.const_mul (-Complex.I * (√3 / 2))).congr_deriv ?_).congr_of_eventuallyEq
        (.of_forall fun s => ?_)
      · simp [edgeCurve]; ring
      · simp [edgeCurve]; ring
  · fin_cases i
    · exact (hasDerivAt_const s (x : ℂ)).congr_deriv (by simp)
    · refine (((hc.const_mul (2 : ℂ)).add (hd.mul_const Complex.I)).congr_deriv
        ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
      · apply Complex.ext <;> simp [edgeCurve, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring
      · apply Complex.ext <;> simp [edgeCurve, -Complex.ofReal_cos, -Complex.ofReal_sin]
    · refine (((hd.const_mul (-2 : ℂ)).add (hc.mul_const Complex.I)).congr_deriv
        ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
      · apply Complex.ext <;> simp [edgeCurve, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring
      · apply Complex.ext <;> simp [edgeCurve, -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- The boundary link of a simple curve in the fibre `z 0 = x`, in the three rings. -/
def edgeLink (x : ℝ) : Fin 3 → ClosedLink Annulus.region :=
  ![if x = 1 then ⟨_, isSurfaceTangle_ringCurve (R := √3) (a := 4) (by positivity) (by norm_num) 1⟩
    else .empty _,
    if x = 2 then ⟨_, isSurfaceTangle_ringCurve (R := √3 / 2) (a := 1) (by positivity) one_pos 1⟩
    else .empty _, coreBack (Real.log x)]

theorem edgeLink_cases (x : ℝ) (k : Fin 3) :
    (k = 0 ∧ x = 1 ∧ edgeLink x k = ⟨_, isSurfaceTangle_ringCurve (R := √3) (a := 4) (by positivity)
      (by norm_num) 1⟩) ∨
    (k = 1 ∧ x = 2 ∧ edgeLink x k = ⟨_, isSurfaceTangle_ringCurve (R := √3 / 2) (a := 1)
      (by positivity) one_pos 1⟩) ∨
    (k = 2 ∧ edgeLink x k = coreBack (Real.log x)) ∨
    (k = 0 ∧ x ≠ 1 ∨ k = 1 ∧ x ≠ 2) ∧ edgeLink x k = .empty _ := by
  fin_cases k
  · by_cases h : x = 1 <;> simp [edgeLink, h]
  · by_cases h : x = 2 <;> simp [edgeLink, h]
  · simp [edgeLink]

/-- The points of a ring. -/
private theorem shadow_ringCurve (R φ : ℝ) :
    ‖shadow (ringCurve R φ)‖ ∈ Ioo 1 2 ∧ shadow (ringCurve R φ) = ‖shadow (ringCurve R φ)‖ ∧
      2 * ‖shadow (ringCurve R φ)‖ - 3 = R * Real.sin φ / √(1 + (R * Real.sin φ) ^ 2) := by
  have h (x : ℝ) : |x / √(1 + x ^ 2)| < 1 := by
    have h0 : 0 < √(1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
    rw [abs_div, abs_of_pos h0, div_lt_one h0]
    exact Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)
  obtain ⟨h1, h2⟩ := abs_lt.1 (h (R * Real.sin φ))
  have h3 : shadow (ringCurve R φ) =
      ((3 + R * Real.sin φ / √(1 + (R * Real.sin φ) ^ 2)) / 2 : ℝ) := rfl
  have h4 : ‖shadow (ringCurve R φ)‖ =
      (3 + R * Real.sin φ / √(1 + (R * Real.sin φ) ^ 2)) / 2 := by
    rw [h3, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [h4]
  exact ⟨⟨by linarith, by linarith⟩, h3, by ring⟩

/-- The vector field on the rings. -/
private theorem modelField_ringCurve {t R φ ρ c : ℝ} {k : Fin 3} (hk : k = 0 ∧ ρ = 1 ∧ c = 4 ∨
      k = 1 ∧ ρ = modelSlope t 2 ∧ c = 1) (hR : 3 ≤ R ^ 2 / ρ ^ 2) {m : thickening modelRegion}
    (hm : m.1 = modelPart k (ringCurve R φ)) :
    (show R3 from modelField t m) = modelPart k !₂[0, c, 1] := by
  obtain ⟨h1, h2, h3⟩ := shadow_ringCurve R φ
  have h4 (l : ℝ) (hl : 0 < l) (h : m.1 = scale l (ringCurve R φ)) :
      shadow m.1 = ‖shadow m.1‖ ∧ ‖shadow m.1‖ = l * ‖shadow (ringCurve R φ)‖ := by
    have h5 : ‖shadow m.1‖ = l * ‖shadow (ringCurve R φ)‖ := by
      rw [h, shadow_scale, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
    exact ⟨by rw [h5, h, shadow_scale, Complex.ofReal_mul, ← h2], h5⟩
  have h6 : m.1 2 = R * Real.cos φ := by rw [hm]; rfl
  have h7 : (R * Real.cos φ) ^ 2 + (R * Real.sin φ) ^ 2 = R ^ 2 := by
    linear_combination R ^ 2 * Real.sin_sq_add_cos_sq φ
  have h8 (h : shadow m.1 = ‖shadow m.1‖) (h0 : 0 < ‖shadow m.1‖) (h9 : ‖shadow m.1‖ < 3)
      (hx : (if ‖shadow m.1‖ < 3 / 4 then 8 * ‖shadow m.1‖ - 3 else 2 * ‖shadow m.1‖ - 3) =
        R * Real.sin φ / √(1 + (R * Real.sin φ) ^ 2))
      (hρ : (if ‖shadow m.1‖ < 3 / 4 then 1 else modelSlope t 2) = ρ) :
      (show R3 from modelField t m) = !₂[0, 1, 1] := by
    rw [modelField_apply h9 hx hρ, sq_div_one_sub_sq, h6, h7,
      Real.smoothTransition.one_of_one_le (by linarith), h]
    ext i
    fin_cases i <;> simp [vertical, h0.ne']
  rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · obtain ⟨h, h5⟩ := h4 (1 / 4) (by norm_num) (by rw [hm, modelPart_eq]; rfl)
    rw [h8 h (by rw [h5]; linarith [h1.1]) (by rw [h5]; linarith [h1.2])
      (by rw [if_pos (by rw [h5]; linarith [h1.2]), h5, ← h3]; ring)
      (if_pos (by rw [h5]; linarith [h1.2]))]
    ext i
    fin_cases i <;> simp [modelPart]
  · obtain ⟨h, h5⟩ := h4 1 one_pos (by rw [hm, modelPart_eq]; rfl)
    rw [one_mul] at h5
    rw [h8 h (by rw [h5]; linarith [h1.1]) (by rw [h5]; linarith [h1.2])
      (by rw [if_neg (by rw [h5]; linarith [h1.1]), h5, ← h3])
      (if_neg (by rw [h5]; linarith [h1.1]))]
    ext i
    fin_cases i <;> simp [modelPart]

/-- The rings in the first two solid tori. -/
private theorem modelBrane_ringCurve {R φ : ℝ} {m : thickening modelRegion} :
    (m.1 = modelPart 0 (ringCurve R φ) →
      (modelBrane m).1 = ![(1 : ℂ), (R * Real.cos φ : ℝ), (R * Real.sin φ : ℝ)]) ∧
    (m.1 = modelPart 1 (ringCurve R φ) → (modelBrane m).1 =
      ![(2 : ℂ), -Complex.I * (R * Real.cos φ : ℝ), -Complex.I * (R * Real.sin φ : ℝ)]) := by
  obtain ⟨h1, h2, h3⟩ := shadow_ringCurve R φ
  have h4 : shadow (ringCurve R φ) / ‖shadow (ringCurve R φ)‖ = 1 := by
    have h0 : ‖shadow (ringCurve R φ)‖ ≠ 0 := by linarith [h1.1]
    rw [h2]
    simp [h0]
  have h5 : ringCurve R φ 2 = R * Real.cos φ := rfl
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · rw [modelBrane_modelPart_zero h1 hm, h3, div_sqrt_div_sqrt, h4, h5, map_one]
  · rw [modelBrane_modelPart_one h1 hm, h3, div_sqrt_div_sqrt, h4, h5, mul_one]

/-- The core of the third ring. -/
private theorem modelBrane_coreCurve {x : ℝ} (hx : 0 < x) {t s : ℝ} {m : thickening modelRegion}
    (hm : m.1 = modelPart 2 (coreCurve (-1) (Real.log x) s)) :
    (modelBrane m).1 = edgeCurve x 2 s ∧ (show R3 from modelField t m) = vertical := by
  have h1 : shadow m.1 =
      6 * ⟨Real.cos (2 * Real.pi * s), -Real.sin (2 * Real.pi * s)⟩ := by
    rw [hm]
    apply Complex.ext <;> simp [shadow, modelPart, coreCurve] <;> ring
  have h2 : ‖(⟨Real.cos (2 * Real.pi * s), -Real.sin (2 * Real.pi * s)⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk]
    simp [← sq]
  have h3 : ‖shadow m.1‖ = 6 := by rw [h1, norm_mul, h2]; simp
  have h4 : m.1 2 = Real.log x := by rw [hm]; rfl
  have h5 : (6 / 2 - 3 : ℝ) = 0 := by norm_num
  constructor
  · simp only [modelBrane]
    rw [if_neg (by rw [h3]; norm_num), if_neg (by rw [h3]; norm_num), h3, h4, Real.exp_log hx, h1]
    ext i
    fin_cases i
    · rfl
    · apply Complex.ext <;> simp [edgeCurve, h5, -Complex.ofReal_cos, -Complex.ofReal_sin]
    · apply Complex.ext <;> simp [edgeCurve, h5, -Complex.ofReal_cos, -Complex.ofReal_sin]
  · exact if_neg (by rw [h3]; norm_num)

/-- The boundary link runs through the boundary circles on the Lagrangian, with the vector field. -/
theorem exists_edgeCurve_eq {t x : ℝ} (ht : t = 0 ∨ t = 1) (hx : x ∈ modelPoints t) (k : Fin 3)
    (i : Fin (edgeLink x k).1.2.1) (s : ℝ) : ∃ m : thickening modelRegion,
      (modelBrane m).1 = edgeCurve x k s ∧ modelPart k (((edgeLink x k).1.2.2.2 i).1 s) = m ∧
        modelPart k (((edgeLink x k).1.2.2.2 i).2 s) = modelField t m := by
  have h0 : 0 < x := by
    rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨h, -⟩
    exacts [one_pos, two_pos, h]
  refine ⟨⟨_, isEmbeddingFamily_modelPart.mapsTo k ((edgeLink x k).2.2.2.2.2.2.2.1 i s)⟩,
    ?_, rfl, ?_⟩ <;>
  rcases edgeLink_cases x k with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, h⟩ | ⟨-, h⟩
  · generalize edgeLink 1 0 = D at *
    subst h
    exact modelBrane_ringCurve.1 rfl
  · generalize edgeLink 2 1 = D at *
    subst h
    refine (modelBrane_ringCurve.2 rfl).trans ?_
    ext i
    fin_cases i <;> simp [edgeCurve]
  · generalize edgeLink x 2 = D at *
    subst h
    exact (modelBrane_coreCurve (t := t) h0 rfl).1
  · generalize edgeLink x k = D at *
    subst h
    exact i.elim0
  · generalize edgeLink 1 0 = D at *
    subst h
    exact (modelField_ringCurve (.inl ⟨rfl, rfl, rfl⟩) (by norm_num) rfl).symm
  · generalize edgeLink 2 1 = D at *
    subst h
    refine (modelField_ringCurve (.inr ⟨rfl, rfl, rfl⟩) ?_ rfl).symm
    rcases modelPoints_cases ht hx with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, -, h, -⟩
    · norm_num at h
    · rw [h, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    · exact absurd rfl h
  · generalize edgeLink x 2 = D at *
    subst h
    refine Eq.trans ?_ (modelBrane_coreCurve h0 rfl).2.symm
    ext i
    fin_cases i <;> simp [modelPart, coreBack, vertical]
  · generalize edgeLink x k = D at *
    subst h
    exact i.elim0

/-- A point of the unit circle has an angle. -/
private theorem exists_cos_sin {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ s : ℝ, a = Real.cos (2 * Real.pi * s) ∧ b = Real.sin (2 * Real.pi * s) := by
  have h1 : ‖(⟨a, b⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, h, Real.sqrt_one]
  refine ⟨Complex.arg ⟨a, b⟩ / (2 * Real.pi), ?_, ?_⟩ <;>
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
  · have h2 := Complex.norm_mul_cos_arg ⟨a, b⟩
    rw [h1, one_mul] at h2
    exact h2.symm
  · have h2 := Complex.norm_mul_sin_arg ⟨a, b⟩
    rw [h1, one_mul] at h2
    exact h2.symm

/-- The equations of the curve in real coordinates. -/
private theorem mem_modelPiece_iff {x ρ : ℝ} (hρ : 0 < ρ) {z : modelSpace} : z ∈ modelPiece x ρ ↔
    z.1 0 = x ∧
      ((z.1 1).re ^ 2 + (z.1 2).re ^ 2 - (ρ⁻¹ * (z.1 1).im) ^ 2 - (ρ⁻¹ * (z.1 2).im) ^ 2 =
        4 - (ρ ^ 2)⁻¹ ∧ (z.1 1).re * (z.1 1).im + (z.1 2).re * (z.1 2).im = 0) ∧
      ((z.1 1).re - ρ⁻¹ * (z.1 2).im) ^ 2 + (ρ⁻¹ * (z.1 1).im + (z.1 2).re) ^ 2 ≤
        |4 - (ρ ^ 2)⁻¹| ∧
      ((z.1 1).re + ρ⁻¹ * (z.1 2).im) ^ 2 + (ρ⁻¹ * (z.1 1).im - (z.1 2).re) ^ 2 ≤
        (2 + ρ⁻¹) ^ 2 := by
  have h (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  refine and_congr_right fun _ => and_congr ?_ (and_congr ?_ ?_)
  · rw [Complex.ext_iff]
    simp only [sq]
    simp
    refine and_congr ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
      ⟨fun h => ?_, fun h => by linear_combination 2 * ρ⁻¹ * h⟩
    refine (mul_eq_zero.1 (?_ : 2 * ρ⁻¹ * _ = 0)).resolve_left (by positivity)
    linear_combination h
  · rw [h]
    simp [← sub_eq_add_neg]
  · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), h]
    simp

/-- The boundary circles lie on the curve. -/
private theorem mem_modelPiece_of_eq {t x : ℝ} (ht : t = 0 ∨ t = 1) (hx : x ∈ modelPoints t)
    {k : Fin 3} (i : Fin (edgeLink x k).1.2.1) {s : ℝ} {z : modelSpace}
    (h : z.1 = edgeCurve x k s) : z ∈ modelPiece x (modelSlope t x) := by
  have h3 := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rcases edgeLink_cases x k with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, h⟩
  · have h4 : modelSlope t 1 = 1 := by
      rcases modelPoints_cases ht hx with ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h, -⟩
      exacts [h, by norm_num at h, absurd rfl h]
    rw [h4, mem_modelPiece_iff one_pos, h]
    simp [edgeCurve, -Complex.ofReal_cos, -Complex.ofReal_sin]
    have h5 : (√3 * Real.cos (2 * Real.pi * s)) ^ 2 +
        (√3 * Real.sin (2 * Real.pi * s)) ^ 2 = 3 := by
      linear_combination (Real.cos (2 * Real.pi * s) ^ 2 + Real.sin (2 * Real.pi * s) ^ 2) * hs +
        3 * h3
    rw [h5]
    norm_num
  · have h4 : modelSlope t 2 = 1 / 4 := by
      rcases modelPoints_cases ht hx with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, -, h, -⟩
      exacts [by norm_num at h, h, absurd rfl h]
    rw [h4, mem_modelPiece_iff (by norm_num), h]
    simp [edgeCurve, -Complex.ofReal_cos, -Complex.ofReal_sin]
    have h5 : (4 * (√3 / 2 * Real.sin (2 * Real.pi * s))) ^ 2 +
        (4 * (√3 / 2 * Real.cos (2 * Real.pi * s))) ^ 2 = 12 := by
      linear_combination 12 * h3 +
        4 * (Real.cos (2 * Real.pi * s) ^ 2 + Real.sin (2 * Real.pi * s) ^ 2) * hs
    rw [h5]
    exact ⟨by linarith, by norm_num, by norm_num⟩
  · rw [mem_modelPiece_iff (modelSlope_pos t x), h]
    simp [edgeCurve, -Complex.ofReal_cos, -Complex.ofReal_sin]
    have h4 : 0 < (modelSlope t x)⁻¹ := inv_pos.2 (modelSlope_pos t x)
    rw [← inv_pow]
    generalize (modelSlope t x)⁻¹ = l at *
    refine ⟨⟨by linear_combination (4 - l ^ 2) * h3, by ring⟩, ?_, le_of_eq ?_⟩
    · have h5 : |2 - l| ≤ 2 + l := abs_le.2 ⟨by linarith, by linarith⟩
      have h6 : |4 - l ^ 2| = |2 - l| * (2 + l) := by
        rw [← abs_of_pos (show 0 < 2 + l by linarith), ← abs_mul]
        congr 1
        ring
      calc _ = |2 - l| ^ 2 := by rw [sq_abs]; linear_combination (2 - l) ^ 2 * h3
        _ ≤ _ := by rw [h6, sq]; exact mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
    · linear_combination (2 + l) ^ 2 * h3
  · rw [h] at i
    exact i.elim0

/-- The points of the curve on the Lagrangian lie on the boundary circles. -/
private theorem exists_eq_edgeCurve {t x : ℝ} (ht : t = 0 ∨ t = 1) (hx : x ∈ modelPoints t)
    {z : modelSpace} (hz : z ∈ modelPiece x (modelSlope t x)) (hz' : z ∈ range modelBrane) :
    ∃ k s, z.1 = edgeCurve x k s ∧ 0 < (edgeLink x k).1.2.1 := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √3 := by positivity
  obtain ⟨h1, ⟨h2, h3⟩, -⟩ := (mem_modelPiece_iff (modelSlope_pos t x)).1 hz
  have hx0 : 0 < x := by
    rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨h, -⟩
    exacts [one_pos, two_pos, h]
  rcases mem_range_modelBrane.1 hz' with ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ | ⟨-, -, h4, h5⟩
  · obtain rfl : x = 1 := by
      rwa [h1, Complex.norm_real, Real.norm_of_nonneg hx0.le] at h4
    have h7 : modelSlope t 1 = 1 := by
      rcases modelPoints_cases ht hx with ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h, -⟩
      exacts [h, by norm_num at h, absurd rfl h]
    rw [h7, h5, h6] at h2
    obtain ⟨s, h8, h9⟩ := exists_cos_sin (a := (z.1 1).re / √3) (b := (z.1 2).re / √3) (by
      rw [div_pow, div_pow, hs]
      linarith)
    rw [div_eq_iff h0.ne'] at h8 h9
    refine ⟨0, s, ?_, by rw [show edgeLink 1 0 = _ from if_pos rfl]; exact one_pos⟩
    ext i
    fin_cases i
    · simpa [edgeCurve] using h1
    · apply Complex.ext
      · simp [edgeCurve, h8, mul_comm, -Complex.ofReal_cos]
      · simp [edgeCurve, h5, -Complex.ofReal_cos]
    · apply Complex.ext
      · simp [edgeCurve, h9, mul_comm, -Complex.ofReal_sin]
      · simp [edgeCurve, h6, -Complex.ofReal_sin]
  · obtain rfl : x = 2 := by
      rwa [h1, Complex.norm_real, Real.norm_of_nonneg hx0.le] at h4
    have h7 : modelSlope t 2 = 1 / 4 := by
      rcases modelPoints_cases ht hx with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, -, h, -⟩
      exacts [by norm_num at h, h, absurd rfl h]
    rw [h7, h5, h6] at h2
    obtain ⟨s, h8, h9⟩ := exists_cos_sin (a := -(2 * (z.1 1).im) / √3)
      (b := -(2 * (z.1 2).im) / √3) (by
        rw [div_pow, div_pow, hs]
        linarith)
    rw [div_eq_iff h0.ne'] at h8 h9
    refine ⟨1, s, ?_, by rw [show edgeLink 2 1 = _ from if_pos rfl]; exact one_pos⟩
    ext i
    fin_cases i
    · simpa [edgeCurve] using h1
    · apply Complex.ext
      · simp [edgeCurve, h5, -Complex.ofReal_cos]
      · simp [edgeCurve, -Complex.ofReal_cos]
        linarith
    · apply Complex.ext
      · simp [edgeCurve, h6, -Complex.ofReal_sin]
      · simp [edgeCurve, -Complex.ofReal_sin]
        linarith
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h4 h5
    obtain ⟨s, h8, h9⟩ := exists_cos_sin (a := (z.1 1).re / 2) (b := -(z.1 2).re / 2) (by linarith)
    have h10 := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    have h11 : (z.1 1).re = 2 * Real.cos (2 * Real.pi * s) := by linarith
    have h12 : (z.1 2).re = -(2 * Real.sin (2 * Real.pi * s)) := by linarith
    rw [h11, h12] at h3 h5
    refine ⟨2, s, ?_, by simp [edgeLink, coreBack]⟩
    ext i
    fin_cases i
    · simpa [edgeCurve] using h1
    · refine Complex.ext h11 (?_ : (z.1 1).im = Real.sin (2 * Real.pi * s))
      linear_combination Real.cos (2 * Real.pi * s) / 2 * h3 + Real.sin (2 * Real.pi * s) / 2 * h5 -
        (z.1 1).im * h10
    · refine Complex.ext h12 (?_ : (z.1 2).im = Real.cos (2 * Real.pi * s))
      linear_combination Real.cos (2 * Real.pi * s) / 2 * h5 - Real.sin (2 * Real.pi * s) / 2 * h3 -
        (z.1 2).im * h10

/-- The boundary circles are embedded and disjoint. -/
private theorem edgeCurve_injOn {x : ℝ} {k k' : Fin 3} {s s' : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    (hs' : s' ∈ Ico (0 : ℝ) 1) (h : edgeCurve x k s = edgeCurve x k' s') : k = k' ∧ s = s' := by
  suffices k = k' ∧ Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * s') ∧
      Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * s') from
    ⟨this.1, eq_of_cos_eq_of_sin_eq hs hs' this.2.1 this.2.2⟩
  have h0 := congrFun h 0
  have h1 := Complex.ext_iff.1 (congrFun h 1)
  have h2 := Complex.ext_iff.1 (congrFun h 2)
  have h3 := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  have h4 := Real.sin_sq_add_cos_sq (2 * Real.pi * s')
  fin_cases k <;> fin_cases k' <;>
    simp [edgeCurve, -Complex.ofReal_cos, -Complex.ofReal_sin] at h0 h1 h2 ⊢
  · exact ⟨h1, h2⟩
  · rw [← h1.2, ← h2.2] at h4
    norm_num at h4
  · exact ⟨h1, h2⟩
  · rw [h1.1, h2.1] at h4
    norm_num at h4
  · rw [h1.2, h2.2] at h3
    norm_num at h3
  · rw [h1.1, h2.1] at h3
    norm_num at h3
  · exact h1

/-- The boundary circles are smooth. -/
private theorem contDiff_edgeCurve (x : ℝ) (k : Fin 3) : ContDiff ℝ ∞ (edgeCurve x k) := by
  have hl : ContDiff ℝ ∞ fun s : ℝ => 2 * Real.pi * s := contDiff_const.mul contDiff_id
  have hc := Real.contDiff_cos.comp hl
  have hd := Real.contDiff_sin.comp hl
  have h {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
      ContDiff ℝ ∞ fun s => (⟨a s, b s⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.contDiff.comp (ha.prodMk hb)
  refine contDiff_pi.2 fun i => ?_
  fin_cases k <;> fin_cases i
  · exact contDiff_const
  · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hc)
  · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hd)
  · exact contDiff_const
  · exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hc))
  · exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hd))
  · exact contDiff_const
  · exact h (contDiff_const.mul hc) hd
  · exact h (contDiff_const.mul hd).neg hc

/-- Each ring has at most one boundary circle. -/
private theorem subsingleton_edgeLink (x : ℝ) (k : Fin 3) :
    Subsingleton (Fin (edgeLink x k).1.2.1) := by
  rcases edgeLink_cases x k with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
  · exact inferInstanceAs (Subsingleton (Fin 1))
  · exact inferInstanceAs (Subsingleton (Fin 1))
  · exact inferInstanceAs (Subsingleton (Fin 1))
  · exact inferInstanceAs (Subsingleton (Fin 0))

/-- Only the third boundary circle lies on the third Lagrangian. -/
private theorem isOnMeridian_edgeCurve (x : ℝ) (k : Fin 3) (s : ℝ) :
    IsOnMeridian 2 1 ![edgeCurve x k s 1, edgeCurve x k s 2] ↔ k = 2 := by
  have h := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  fin_cases k <;> simp [IsOnMeridian, edgeCurve, -Complex.ofReal_cos, -Complex.ofReal_sin]
  exact ⟨by linear_combination 4 * h, by linear_combination 2 * h⟩

/-- **The boundary link of a simple curve.** -/
theorem isBoundaryLink_edgeLink {t x : ℝ} (ht : t = 0 ∨ t = 1) (hx : x ∈ modelPoints t)
    {v : BareMap (range modelBrane)} (hv : v.IsHolomorphic fun _ => modelStructure t)
    (hv' : IsClean (Fin 3 → ℂ) v) (hvx : range v.toFun = modelPiece x (modelSlope t x)) :
    IsBoundaryLink modelBrane (modelField t) v.toFun
      (isEmbeddingFamily_modelPart.push (edgeLink x)) := by
  have hvm (p) : v.toFun p ∈ modelPiece x (modelSlope t x) := hvx ▸ mem_range_self p
  refine isBoundaryLink_of_forall (L := isEmbeddingFamily_modelPart.push (edgeLink x))
    (z := fun j => edgeCurve x (finSigmaFinEquiv.symm j).1) hv' (fun j => contDiff_edgeCurve x _)
    (fun j s => ?_) (fun j j' s hs s' hs' h => ?_) (fun j s => ?_) (fun j s => ?_) (fun p hp => ?_)
    fun j s p hp h => ?_
  · simp only [edgeCurve, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · obtain ⟨h1, h2⟩ := edgeCurve_injOn hs hs' h
    refine ⟨finSigmaFinEquiv.symm.injective ?_, h2⟩
    generalize finSigmaFinEquiv.symm j = a at *
    generalize finSigmaFinEquiv.symm j' = b at *
    obtain ⟨k, a⟩ := a
    obtain ⟨k', b⟩ := b
    obtain rfl : k = k' := h1
    rw [(subsingleton_edgeLink x k).elim a b]
  · obtain ⟨m, h1, h2, h3⟩ := exists_edgeCurve_eq ht hx _ (finSigmaFinEquiv.symm j).2 s
    exact ⟨m, h1, h2, Eq.trans (DFunLike.congr_fun (scale _).fderiv _) h3⟩
  · obtain ⟨m, h1, -⟩ := exists_edgeCurve_eq ht hx _ (finSigmaFinEquiv.symm j).2 s
    obtain ⟨p, hp⟩ := hvx.symm.subset (mem_modelPiece_of_eq ht hx (finSigmaFinEquiv.symm j).2 h1)
    exact ⟨p, by rw [hp, h1]⟩
  · obtain ⟨k, s, h1, h2⟩ := exists_eq_edgeCurve ht hx (hvm p) (v.mapsTo_boundary hp)
    refine ⟨finSigmaFinEquiv ⟨k, ⟨0, h2⟩⟩, s, ?_⟩
    rw [Equiv.symm_apply_apply, h1]
  · obtain ⟨c, hc, h1⟩ := exists_curveDeriv_model ht hx hv hv' hvm hp
    rw [h, isOnMeridian_edgeCurve] at hc
    rw [h1, h, (hasDerivAt_edgeCurve x _ s).deriv]
    refine ⟨(if (finSigmaFinEquiv.symm j).1 = 2 then -(2 * Real.pi) else 2 * Real.pi) / c, ?_, ?_⟩
    · rcases hc with ⟨hc, h2⟩ | ⟨hc, h2⟩
      · rw [if_neg h2]
        positivity
      · rw [if_pos h2]
        exact div_pos_of_neg_of_neg (neg_lt_zero.2 Real.two_pi_pos) hc
    · rw [smul_smul, div_mul_cancel₀ _ (hc.elim (fun h => h.1.ne') fun h => h.1.ne)]

end BareCurves
