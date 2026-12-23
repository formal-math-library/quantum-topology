/-
Lemmas only: the links in the standard tube as links in the model.
-/
import Canon.Lemmas.BareCurves.LinkSum
import Canon.Lemmas.BareCurves.Tube.ModelArea
import Canon.Lemmas.BareCurves.Tube.ModelProduct
import Canon.Lemmas.BareCurves.Tube.Squeeze
import Canon.Lemmas.BareCurves.Tube.Tori
import Canon.Lemmas.BareCurves.Value.OpenPart

/-!
# The standard tube in the model, and links

The standard tube is an open part of the model.  In the coordinates of the solid tori its embedding
squeezes them in themselves.

## Main results

* `BareCurves.isEmbeddingFamily_tubeModel`: the embedding of the solid tori.
* `BareCurves.exists_isBoundaryLink_push`: the boundary links of curves in the tube.
-/

open Homfly hiding thickening
open Function Manifold Set SkeinCount Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The thickened ring between the radii `r` and `2 r`, squeezed in itself. -/
def squeezeRing (r l : ℝ) (p : R3) : R3 :=
  scale r (squeeze l (scale r⁻¹ p))

/-- The embedding of the solid tori of the standard tube, where the slope is `ρ`, in those of the
model. -/
def tubeModel (ρ : ℝ) (p : R3) : R3 :=
  if ‖shadow p‖ < 3 / 4 then squeezeRing (1 / 4) 1 p else squeezeRing 1 ρ p

/-- Embeddings of thickened surfaces in each other. -/
private theorem isEmbeddingFamily_comp {F F' F'' : Set ℂ} {e e' : R3 → R3}
    (he : IsEmbeddingFamily (fun _ : Fin 1 => F) F' fun _ => e)
    (he' : IsEmbeddingFamily (fun _ : Fin 1 => F') F'' fun _ => e') :
    IsEmbeddingFamily (fun _ : Fin 1 => F) F'' fun _ p => e' (e p) where
  contDiffOn _ := (he'.contDiffOn 0).comp (he.contDiffOn 0) (he.mapsTo 0)
  preservesAt _ p hp := (he'.preservesAt 0 _ (he.mapsTo 0 hp)).comp (he.preservesAt 0 p hp)
    (he'.differentiableAt 0 (he.mapsTo 0 hp)).mdifferentiableAt
    (he.differentiableAt 0 hp).mdifferentiableAt
  eq_imp _ _ p hp q hq h := ⟨Subsingleton.elim _ _, (he.eq_imp 0 0 p hp q hq
    (he'.eq_imp 0 0 _ (he.mapsTo 0 hp) _ (he.mapsTo 0 hq) h).2).2⟩
  mapsTo _ := (he'.mapsTo 0).comp (he.mapsTo 0)

theorem isEmbeddingFamily_squeezeRing {r l : ℝ} (hr : 0 < r) (hl : 0 < l) :
    IsEmbeddingFamily (fun _ : Fin 1 => openRing r) (openRing r) fun _ => squeezeRing r l :=
  isEmbeddingFamily_comp (e := fun p => squeeze l (scale r⁻¹ p)) (isEmbeddingFamily_comp
    (isEmbeddingFamily_scale_inv hr) (isEmbeddingFamily_squeeze hl)) (isEmbeddingFamily_openRing hr)

private theorem mem_thickening_openRing {r : ℝ} {p : R3} :
    p ∈ Homfly.thickening (openRing r) ↔ shadow p ∈ openRing r := by
  change shadow p ∈ interior (openRing r) ↔ _
  rw [(isOpen_openRing r).interior_eq]

/-- The two formulas for the embedding. -/
private theorem eventuallyEq_tubeModel (ρ : ℝ) {p : R3} (hp : p ∈ Homfly.thickening tubeRegion) :
    (p ∈ Homfly.thickening (openRing (1 / 4)) ∧ tubeModel ρ =ᶠ[𝓝 p] squeezeRing (1 / 4) 1) ∨
      (p ∈ Homfly.thickening (openRing 1) ∧ tubeModel ρ =ᶠ[𝓝 p] squeezeRing 1 ρ) := by
  have hc : Continuous fun q : R3 => ‖shadow q‖ := (contDiff_shadow (n := 0)).continuous.norm
  have h : shadow p ∈ openRing (1 / 4) ∪ openRing 1 := tubeRegion_eq ▸ interior_subset hp
  refine h.imp (fun h => ⟨mem_thickening_openRing.2 h, ?_⟩)
    fun h => ⟨mem_thickening_openRing.2 h, ?_⟩
  · filter_upwards [hc.continuousAt.eventually_lt_const
      (show ‖shadow p‖ < 3 / 4 by linarith [h.2])] with q hq
    exact if_pos hq
  · filter_upwards [hc.continuousAt.eventually_const_lt
      (show 3 / 4 < ‖shadow p‖ by linarith [h.1])] with q hq
    exact if_neg hq.not_gt

/-- **The solid tori** of the standard tube in those of the model. -/
theorem isEmbeddingFamily_tubeModel {ρ : ℝ} (hρ : 0 < ρ) :
    IsEmbeddingFamily (fun _ : Fin 1 => tubeRegion) modelRegion fun _ => tubeModel ρ := by
  have h0 := isEmbeddingFamily_squeezeRing (r := 1 / 4) (by norm_num) one_pos
  have h1 := isEmbeddingFamily_squeezeRing one_pos hρ
  refine ⟨fun _ p hp => ?_, fun _ p hp => ?_, fun i j p hp q hq h => ?_, fun _ p hp => ?_⟩
  · rcases eventuallyEq_tubeModel ρ hp with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact ((h0.contDiffAt 0 h2).congr_of_eventuallyEq h3).contDiffWithinAt
    · exact ((h1.contDiffAt 0 h2).congr_of_eventuallyEq h3).contDiffWithinAt
  · rcases eventuallyEq_tubeModel ρ hp with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact (h0.preservesAt 0 p h2).congr_of_eventuallyEq h3.symm
    · exact (h1.preservesAt 0 p h2).congr_of_eventuallyEq h3.symm
  · refine ⟨Subsingleton.elim _ _, ?_⟩
    rcases eventuallyEq_tubeModel ρ hp with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
      rcases eventuallyEq_tubeModel ρ hq with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;>
      rw [h3.eq_of_nhds, h5.eq_of_nhds] at h
    · exact (h0.eq_imp 0 0 p h2 q h4 h).2
    · exact absurd (mem_thickening_openRing.1 (h1.mapsTo 0 h4))
        (disjoint_left.1 (disjoint_openRing (by norm_num))
          (mem_thickening_openRing.1 (h ▸ h0.mapsTo 0 h2)))
    · exact absurd (mem_thickening_openRing.1 (h ▸ h1.mapsTo 0 h2))
        (disjoint_left.1 (disjoint_openRing (by norm_num))
          (mem_thickening_openRing.1 (h0.mapsTo 0 h4)))
    · exact (h1.eq_imp 0 0 p h2 q h4 h).2
  · have h2 {r : ℝ} (hr : openRing r ⊆ modelRegion) {q : R3}
        (hq : q ∈ Homfly.thickening (openRing r)) : q ∈ Homfly.thickening modelRegion :=
      interior_mono hr hq
    rcases eventuallyEq_tubeModel ρ hp with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h4.eq_of_nhds]
    · exact h2 (by rw [modelRegion_eq]; exact subset_union_left) (h0.mapsTo 0 h3)
    · exact h2 (by rw [modelRegion_eq]; exact subset_union_left.trans subset_union_right)
        (h1.mapsTo 0 h3)

/-- The inverse of the function `x ↦ x / √(1 + x ^ 2)`. -/
theorem div_sqrt_div_sqrt (x : ℝ) :
    x / √(1 + x ^ 2) / √(1 - (x / √(1 + x ^ 2)) ^ 2) = x := by
  have h0 : 0 < 1 + x ^ 2 := by positivity
  have h1 : 1 - (x / √(1 + x ^ 2)) ^ 2 = (√(1 + x ^ 2))⁻¹ ^ 2 := by
    rw [div_pow, inv_pow, Real.sq_sqrt h0.le]
    field_simp
    ring
  have h2 : 0 < √(1 + x ^ 2) := Real.sqrt_pos.2 h0
  rw [h1, Real.sqrt_sq (inv_pos.2 h2).le, div_div, mul_inv_cancel₀ h2.ne', div_one]

/-- The first solid torus of the model. -/
theorem modelBrane_modelPart_zero {m : thickening modelRegion} {q : R3}
    (hq : ‖shadow q‖ ∈ Ioo 1 2) (hm : m.1 = modelPart 0 q) : (modelBrane m).1 =
      ![conj (shadow q / ‖shadow q‖), q 2,
        ((2 * ‖shadow q‖ - 3) / √(1 - (2 * ‖shadow q‖ - 3) ^ 2) : ℝ)] := by
  have h1 : shadow m.1 = (1 / 4 : ℝ) * shadow q := by
    rw [hm, modelPart_eq]
    exact shadow_scale _ q
  have h2 : ‖shadow m.1‖ = 1 / 4 * ‖shadow q‖ := by
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have h3 : m.1 2 = q 2 := by rw [hm]; rfl
  have h4 : shadow m.1 / ‖shadow m.1‖ = shadow q / ‖shadow q‖ := by
    rw [h2, h1, Complex.ofReal_mul, mul_div_mul_left _ _ (by norm_num)]
  have h5 : 8 * ‖shadow m.1‖ - 3 = 2 * ‖shadow q‖ - 3 := by rw [h2]; ring
  simp only [modelBrane]
  rw [if_pos (by rw [h2]; linarith [hq.2]), h3, h4, h5]

/-- The second solid torus of the model. -/
theorem modelBrane_modelPart_one {m : thickening modelRegion} {q : R3}
    (hq : ‖shadow q‖ ∈ Ioo 1 2) (hm : m.1 = modelPart 1 q) : (modelBrane m).1 =
      ![2 * (shadow q / ‖shadow q‖), -Complex.I * q 2,
        -Complex.I * ((2 * ‖shadow q‖ - 3) / √(1 - (2 * ‖shadow q‖ - 3) ^ 2) : ℝ)] := by
  have h1 : shadow m.1 = shadow q := by
    rw [hm, modelPart_eq]
    exact (shadow_scale _ q).trans (by simp)
  have h3 : m.1 2 = q 2 := by rw [hm]; rfl
  simp only [modelBrane]
  rw [h1, if_neg (by linarith [hq.1]), if_pos (by linarith [hq.2]), h3]

/-- The first solid torus of the standard tube. -/
private theorem tubeBrane_tubePart_zero {m : thickening tubeRegion} {q : R3}
    (hq : ‖shadow q‖ ∈ Ioo 1 2) (hm : m.1 = tubePart 0 q) : (tubeBrane m).1 =
      ![conj (shadow q / ‖shadow q‖), (q 2 / √(1 + q 2 ^ 2) : ℝ), (2 * ‖shadow q‖ - 3 : ℝ)] := by
  have h1 : shadow m.1 = (1 / 4 : ℝ) * shadow q := by
    rw [hm, tubePart_eq]
    exact shadow_scale _ q
  have h2 : ‖shadow m.1‖ = 1 / 4 * ‖shadow q‖ := by
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have h3 : m.1 2 = q 2 := by rw [hm]; rfl
  have h4 : conj (shadow m.1) / ‖shadow m.1‖ = conj (shadow q / ‖shadow q‖) := by
    rw [h2, h1, map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_ofReal, Complex.ofReal_mul,
      mul_div_mul_left _ _ (by norm_num)]
  have h5 : 8 * ‖shadow m.1‖ - 3 = 2 * ‖shadow q‖ - 3 := by rw [h2]; ring
  simp only [tubeBrane]
  rw [if_pos (by rw [h2]; linarith [hq.2]), h3, h4, h5]

/-- The second solid torus of the standard tube. -/
private theorem tubeBrane_tubePart_one {m : thickening tubeRegion} {q : R3}
    (hq : ‖shadow q‖ ∈ Ioo 1 2) (hm : m.1 = tubePart 1 q) : (tubeBrane m).1 =
      ![2 * (shadow q / ‖shadow q‖), -Complex.I * (q 2 / √(1 + q 2 ^ 2) : ℝ),
        -Complex.I * (2 * ‖shadow q‖ - 3 : ℝ)] := by
  have h1 : m.1 = q := hm
  simp only [tubeBrane]
  rw [h1, if_neg (by linarith [hq.1]), mul_div_assoc]

/-- The radius and the angle, while the annulus is squeezed. -/
private theorem shadow_squeeze (l : ℝ) {q : R3} (hq : ‖shadow q‖ ∈ Ioo 1 2) :
    ‖shadow (squeeze l q)‖ ∈ Ioo 1 2 ∧
      2 * ‖shadow (squeeze l q)‖ - 3 =
        l * (2 * ‖shadow q‖ - 3) / √(1 + (l * (2 * ‖shadow q‖ - 3)) ^ 2) ∧
      shadow (squeeze l q) / ‖shadow (squeeze l q)‖ = shadow q / ‖shadow q‖ := by
  set x := l * (2 * ‖shadow q‖ - 3)
  have h0 : 0 < ‖shadow q‖ := by linarith [hq.1]
  have hx : x / √(1 + x ^ 2) ∈ Ioo (-1 : ℝ) 1 := by
    have h0 : 0 < √(1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
    rw [mem_Ioo, ← abs_lt, abs_div, abs_of_pos h0, div_lt_one h0]
    exact Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)
  have h1 : shadow (squeeze l q) = ((3 + x / √(1 + x ^ 2)) / (2 * ‖shadow q‖) : ℝ) * shadow q := by
    apply Complex.ext
    · rw [Complex.re_ofReal_mul]
      rfl
    · rw [Complex.im_ofReal_mul]
      rfl
  have h2 : 0 < (3 + x / √(1 + x ^ 2)) / (2 * ‖shadow q‖) :=
    div_pos (by linarith [hx.1]) (by linarith)
  have h3 : ‖shadow (squeeze l q)‖ = (3 + x / √(1 + x ^ 2)) / 2 := by
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg h2.le]
    field_simp
  refine ⟨?_, by rw [h3]; ring, ?_⟩
  · rw [h3]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg h2.le, Complex.ofReal_mul,
      mul_div_mul_left _ _ (by exact_mod_cast h2.ne')]

private theorem squeeze_apply_two (l : ℝ) (q : R3) :
    squeeze l q 2 = l * (q 2 / √(1 + q 2 ^ 2)) := by
  simp [squeeze, mul_div_assoc]

/-- The embedding of the standard tube on the first solid torus. -/
private theorem modelTube_tubeBrane_zero {ρ : ℝ} {m : thickening tubeRegion}
    {m' : thickening modelRegion} {q : R3} (hq : ‖shadow q‖ ∈ Ioo 1 2) (hm : m.1 = tubePart 0 q)
    (hm' : m'.1 = modelPart 0 (squeeze 1 q)) : modelTube ρ (tubeBrane m) = modelBrane m' := by
  obtain ⟨h1, h2, h3⟩ := shadow_squeeze 1 hq
  refine Subtype.ext ?_
  rw [modelBrane_modelPart_zero h1 hm', h2, h3, squeeze_apply_two, div_sqrt_div_sqrt]
  simp only [modelTube]
  rw [tubeBrane_tubePart_zero hq hm]
  simp

/-- The embedding of the standard tube on the second solid torus. -/
private theorem modelTube_tubeBrane_one {ρ : ℝ} {m : thickening tubeRegion}
    {m' : thickening modelRegion} {q : R3} (hq : ‖shadow q‖ ∈ Ioo 1 2) (hm : m.1 = tubePart 1 q)
    (hm' : m'.1 = modelPart 1 (squeeze ρ q)) : modelTube ρ (tubeBrane m) = modelBrane m' := by
  obtain ⟨h1, h2, h3⟩ := shadow_squeeze ρ hq
  refine Subtype.ext ?_
  rw [modelBrane_modelPart_one h1 hm', h2, h3, squeeze_apply_two, div_sqrt_div_sqrt]
  simp only [modelTube]
  rw [tubeBrane_tubePart_one hq hm]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  simp [mul_comm Complex.I]
  ring

/-- **The embedding of the solid tori** of the standard tube in those of the model. -/
theorem modelBrane_tubeModel {ρ : ℝ} {m : thickening tubeRegion} {m' : thickening modelRegion}
    (h : m'.1 = tubeModel ρ m.1) : modelTube ρ (tubeBrane m) = modelBrane m' := by
  have hs {r : ℝ} (hr : 0 < r) {p : R3} (hp : p ∈ Homfly.thickening (openRing r)) :
      ‖shadow (scale r⁻¹ p)‖ ∈ Ioo 1 2 := by
    have h1 := mem_thickening_openRing.1 hp
    rw [shadow_scale, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hr).le,
      inv_mul_eq_div]
    exact ⟨(one_lt_div hr).2 h1.1, (div_lt_iff₀ hr).2 h1.2⟩
  rcases eventuallyEq_tubeModel ρ m.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine modelTube_tubeBrane_zero (hs (by norm_num) h1) ?_ ?_
    · rw [tubePart_eq]
      exact (scale_scale (by norm_num) _).symm
    · rw [h, h2.eq_of_nhds, modelPart_eq]
      rfl
  · refine modelTube_tubeBrane_one (hs one_pos h1) ?_ ?_
    · rw [tubePart_eq]
      exact (scale_scale (by norm_num) _).symm
    · rw [h, h2.eq_of_nhds, modelPart_eq]
      rfl

/-- An embedding that keeps the vertical direction carries links with vertical frames to links with
vertical frames. -/
theorem isSurfaceTangle_vertical {F F' : Set ℂ} {e : R3 → R3}
    (he : IsEmbeddingFamily (fun _ : Fin 1 => F) F' fun _ => e)
    (hv : ∀ p ∈ Homfly.thickening F, ∃ c : ℝ, 0 < c ∧ fderiv ℝ e p vertical = c • vertical)
    {D : ClosedLink F} (hD : ∀ j t, (D.1.2.2.2 j).2 t = vertical) :
    IsSurfaceTangle F' ∅ ∅ ⟨0, D.1.2.1, Fin.elim0,
        fun j => (fun t => e ((D.1.2.2.2 j).1 t), fun _ => vertical)⟩ ∧
      FramedCurves.points ⟨0, D.1.2.1, Fin.elim0,
        fun j => (fun t => e ((D.1.2.2.2 j).1 t), fun _ => vertical)⟩ =
          pushPoints e '' D.1.points := by
  have h1 (j) := D.2.2.1 j
  have h2 (j t) : (D.1.2.2.2 j).1 t ∈ Homfly.thickening F := D.2.2.2.2.2.2.2.1 j t
  have hd (j t) : deriv (fun t => e ((D.1.2.2.2 j).1 t)) t =
      fderiv ℝ e ((D.1.2.2.2 j).1 t) (deriv (D.1.2.2.2 j).1 t) :=
    he.deriv_comp 0 ((h1 j).1.differentiable (by simp) t) (h2 j t)
  have h : IsSurfaceTangle F' ∅ ∅ ⟨0, D.1.2.1, Fin.elim0,
      fun j => (fun t => e ((D.1.2.2.2 j).1 t), fun _ => vertical)⟩ := by
    refine ⟨fun i => i.elim0, fun j => ⟨he.contDiff_comp 0 (h1 j).1 (h2 j), contDiff_const,
      fun t => congrArg e ((h1 j).2.2.1 t), fun _ => rfl, fun t => ⟨fun h => ?_, fun a h => ?_⟩⟩,
      fun i => i.elim0, fun j j' t ht t' ht' h => ?_, fun i => i.elim0, fun i => i.elim0,
      fun j t => he.mapsTo 0 (h2 j t), by simp, by simp, fun i => i.elim0⟩
    · refine ((h1 j).2.2.2.2 t).1 (he.fderiv_injective 0 (h2 j t) ?_)
      rw [← hd, map_zero]
      exact h
    · obtain ⟨c, hc, hv⟩ := hv _ (h2 j t)
      refine ((h1 j).2.2.2.2 t).2 (c * a) (he.fderiv_injective 0 (h2 j t) ?_)
      rw [hD, hv, map_smul, ← hd, mul_smul]
      exact congrArg (c • ·) h
    · exact D.2.2.2.2.1 j j' t ht t' ht' (he.eq_imp 0 0 _ (h2 j t) _ (h2 j' t') h).2
  refine ⟨h, ?_⟩
  ext q
  rw [h.mem_points_iff, mem_image]
  simp only [D.2.mem_points_iff, hd, hD]
  constructor
  · rintro ⟨j, t, a, f, b, ha, hf, rfl⟩
    obtain ⟨c, hc, hv⟩ := hv _ (h2 j t)
    refine ⟨_, ⟨j, t, a, f / c, b, ha, div_pos hf hc, rfl⟩, ?_⟩
    simp only [pushPoints, map_add, map_smul, hv, smul_smul, div_mul_cancel₀ _ hc.ne']
  · rintro ⟨_, ⟨j, t, a, f, b, ha, hf, rfl⟩, rfl⟩
    obtain ⟨c, hc, hv⟩ := hv _ (h2 j t)
    refine ⟨j, t, a, f * c, b, ha, mul_pos hf hc, ?_⟩
    simp only [pushPoints, map_add, map_smul, hv, smul_smul]

private theorem fderiv_squeezeRing_vertical {r l : ℝ} (hr : 0 < r) (hl : 0 < l) {p : R3}
    (hp : p ∈ Homfly.thickening (openRing r)) :
    ∃ c : ℝ, 0 < c ∧ fderiv ℝ (squeezeRing r l) p vertical = c • vertical := by
  have hv (c : ℝ) : scale c vertical = vertical := by
    ext k
    fin_cases k <;> simp [scale_apply, vertical]
  have hs (q : R3) (s : ℝ) : squeeze l (q + s • vertical) = squeeze l q +
      (l * ((q 2 + s) / √(1 + (q 2 + s) ^ 2)) - l * (q 2 / √(1 + q 2 ^ 2))) • vertical := by
    have h : shadow (q + s • !₂[0, 0, 1]) = shadow q := by
      apply Complex.ext <;> simp [shadow]
    ext k
    fin_cases k <;> simp [squeeze, h, vertical, mul_div_assoc]
  have h1 (s : ℝ) : squeezeRing r l (p + s • vertical) = squeezeRing r l p +
      (l * ((p 2 + s) / √(1 + (p 2 + s) ^ 2)) - l * (p 2 / √(1 + p 2 ^ 2))) • vertical := by
    rw [squeezeRing, map_add, map_smul, hv, hs, map_add, map_smul, hv]
    rfl
  have h2 : HasDerivAt (fun s : ℝ => squeezeRing r l (p + s • vertical))
      ((l * ((1 + p 2 ^ 2) * √(1 + p 2 ^ 2))⁻¹) • vertical) 0 := by
    simp only [h1]
    refine HasDerivAt.const_add _ (HasDerivAt.smul_const (HasDerivAt.sub_const _
      (HasDerivAt.const_mul l ?_)) vertical)
    simpa using (hasDerivAt_div_sqrt (p 2 + 0)).comp_const_add (p 2) 0
  have h3 : HasDerivAt (fun s : ℝ => p + s • vertical) vertical 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vertical).const_add p
  have h4 := (isEmbeddingFamily_squeezeRing hr hl).differentiableAt 0 hp
  exact ⟨l * ((1 + p 2 ^ 2) * √(1 + p 2 ^ 2))⁻¹, by positivity,
    (h4.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h3 (by simp)).unique h2⟩

private theorem fderiv_tubeModel_vertical {ρ : ℝ} (hρ : 0 < ρ) {p : R3}
    (hp : p ∈ Homfly.thickening tubeRegion) :
    ∃ c : ℝ, 0 < c ∧ fderiv ℝ (tubeModel ρ) p vertical = c • vertical := by
  rcases eventuallyEq_tubeModel ρ hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2.fderiv_eq]
  · exact fderiv_squeezeRing_vertical (by norm_num) one_pos h1
  · exact fderiv_squeezeRing_vertical one_pos hρ h1

theorem sq_div_one_sub_sq (x : ℝ) :
    (x / √(1 + x ^ 2)) ^ 2 / (1 - (x / √(1 + x ^ 2)) ^ 2) = x ^ 2 := by
  have h0 : 1 + x ^ 2 ≠ 0 := by positivity
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

private theorem sq_add_le {l y : ℝ} (hl : 0 < l) (hy : y ∈ Ioo (-1 : ℝ) 1) (h : ℝ) :
    ((l * (h / √(1 + h ^ 2))) ^ 2 + (l * y / √(1 + (l * y) ^ 2)) ^ 2 /
      (1 - (l * y / √(1 + (l * y) ^ 2)) ^ 2)) / l ^ 2 - 2 ≤ 0 := by
  have h1 : (h / √(1 + h ^ 2)) ^ 2 = h ^ 2 / (1 + h ^ 2) := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
  have h3 : h ^ 2 / (1 + h ^ 2) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have h4 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
  rw [sq_div_one_sub_sq, mul_pow, h1, mul_pow, ← mul_add, mul_div_cancel_left₀ _ (by positivity)]
  linarith

/-- The vector field on the first two solid tori. -/
theorem modelField_apply {t x ρ : ℝ} {m : thickening modelRegion} (h : ‖shadow m.1‖ < 3)
    (hx : (if ‖shadow m.1‖ < 3 / 4 then 8 * ‖shadow m.1‖ - 3 else 2 * ‖shadow m.1‖ - 3) = x)
    (hρ : (if ‖shadow m.1‖ < 3 / 4 then 1 else modelSlope t 2) = ρ) :
    (show R3 from modelField t m) =
      vertical + Real.smoothTransition ((m.1 2 ^ 2 + x ^ 2 / (1 - x ^ 2)) / ρ ^ 2 - 2) •
        !₂[-(shadow m.1).im / ‖shadow m.1‖, (shadow m.1).re / ‖shadow m.1‖, 0] := by
  subst hx hρ
  exact if_pos h

/-- The vector field is vertical on the standard tube. -/
private theorem modelField_tubeModel {t : ℝ} {m : thickening modelRegion} {p : R3}
    (hp : p ∈ Homfly.thickening tubeRegion) (hm : m.1 = tubeModel (modelSlope t 2) p) :
    modelField t m = vertical := by
  have key {r l : ℝ} (hr : 0 < r) (hl : 0 < l) {p : R3} (hp : p ∈ Homfly.thickening (openRing r)) :
      ∃ x, 2 * (r⁻¹ * ‖shadow (squeezeRing r l p)‖) - 3 = x ∧
        (squeezeRing r l p 2 ^ 2 + x ^ 2 / (1 - x ^ 2)) / l ^ 2 - 2 ≤ 0 := by
    have h1 := mem_thickening_openRing.1 hp
    have h2 : ‖shadow (scale r⁻¹ p)‖ ∈ Ioo 1 2 := by
      rw [shadow_scale, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hr).le,
        inv_mul_eq_div]
      exact ⟨(one_lt_div hr).2 h1.1, (div_lt_iff₀ hr).2 h1.2⟩
    obtain ⟨h3, h4, -⟩ := shadow_squeeze l h2
    have h5 : squeezeRing r l p 2 = l * (p 2 / √(1 + p 2 ^ 2)) :=
      squeeze_apply_two l (scale r⁻¹ p)
    refine ⟨_, ?_, h5 ▸ sq_add_le hl (y := 2 * ‖shadow (scale r⁻¹ p)‖ - 3)
      ⟨by linarith [h2.1], by linarith [h2.2]⟩ (p 2)⟩
    rw [squeezeRing, shadow_scale, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      inv_mul_cancel_left₀ hr.ne', h4]
  rcases eventuallyEq_tubeModel (modelSlope t 2) hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨x, hx, h3⟩ := key (r := 1 / 4) (l := 1) (by norm_num) one_pos h1
    rw [← h2.eq_of_nhds, ← hm] at hx h3
    have h4 : shadow m.1 ∈ openRing (1 / 4) := by
      rw [hm, h2.eq_of_nhds]
      exact mem_thickening_openRing.1
        ((isEmbeddingFamily_squeezeRing (by norm_num) one_pos).mapsTo 0 h1)
    have h5 : 8 * ‖shadow m.1‖ - 3 = x := by rw [← hx]; ring
    refine (modelField_apply (by linarith [h4.2]) ((if_pos (by linarith [h4.2])).trans h5)
      (if_pos (by linarith [h4.2]))).trans ?_
    rw [Real.smoothTransition.zero_of_nonpos h3, zero_smul, add_zero]
  · obtain ⟨x, hx, h3⟩ := key (r := 1) one_pos (modelSlope_pos t 2) h1
    rw [← h2.eq_of_nhds, ← hm] at hx h3
    have h4 : shadow m.1 ∈ openRing 1 := by
      rw [hm, h2.eq_of_nhds]
      exact mem_thickening_openRing.1
        ((isEmbeddingFamily_squeezeRing one_pos (modelSlope_pos t 2)).mapsTo 0 h1)
    have h5 : 2 * ‖shadow m.1‖ - 3 = x := by rw [← hx]; ring
    refine (modelField_apply (by linarith [h4.2]) ((if_neg (by linarith [h4.1])).trans h5)
      (if_neg (by linarith [h4.1]))).trans ?_
    rw [Real.smoothTransition.zero_of_nonpos h3, zero_smul, add_zero]

/-- Two links in the solid tori of the standard tube, in those of the model. -/
theorem image_pushPoints_tubeModel {ρ : ℝ} (hρ : 0 < ρ) (D : Fin 2 → ClosedLink Annulus.region) :
    pushPoints (tubeModel ρ) '' (pushUnion tubePart fun j => (D j).1).points =
      pushPoints (modelPart 0) '' (pushPoints (squeeze 1) '' (D 0).1.points) ∪
        pushPoints (modelPart 1) '' (pushPoints (squeeze ρ) '' (D 1).1.points) := by
  have key (j : Fin 2) (k : Fin 3) {l : ℝ} (hl : 0 < l)
      (h : EqOn (tubeModel ρ ∘ tubePart j) (modelPart k ∘ squeeze l)
        (Homfly.thickening Annulus.region)) (q) (hq : q ∈ (D j).1.points) :
      pushPoints (tubeModel ρ) (pushPoints (tubePart j) q) =
        pushPoints (modelPart k) (pushPoints (squeeze l) q) := by
    have h1 := IsEmbeddingFamily.fst_mem_thickening (D j).2 hq
    rw [← pushPoints_comp, ← pushPoints_comp, pushPoints_congr (isOpen_thickening _) h h1]
    · exact isEmbeddingFamily_modelPart.differentiableAt k
        ((isEmbeddingFamily_squeeze hl).mapsTo 0 h1)
    · exact (isEmbeddingFamily_squeeze hl).differentiableAt 0 h1
    · exact (isEmbeddingFamily_tubeModel hρ).differentiableAt 0
        (isEmbeddingFamily_tubePart.mapsTo j h1)
    · exact isEmbeddingFamily_tubePart.differentiableAt j h1
  rw [isEmbeddingFamily_tubePart.points_pushUnion fun j => (D j).2, image_iUnion]
  ext q
  rw [mem_iUnion, Fin.exists_fin_two, mem_union, image_image, image_image, image_image, image_image,
    image_congr (key 0 0 one_pos fun p hp => ?_), image_congr (key 1 1 hρ fun p hp => ?_)]
  · have h1 : ‖shadow p‖ ∈ Ioo 1 2 := Annulus.mem_thickening_region.1 hp
    have h2 : ¬‖shadow (tubePart 1 p)‖ < 3 / 4 := by
      rw [show tubePart 1 p = p from rfl]
      linarith [h1.1]
    rw [comp_apply, comp_apply, tubeModel, if_neg h2, modelPart_eq, tubePart_eq]
    exact congrArg (fun q => scale 1 (squeeze ρ q)) (scale_scale (by norm_num) p)
  · have h1 : ‖shadow p‖ ∈ Ioo 1 2 := Annulus.mem_thickening_region.1 hp
    have h2 : ‖shadow (tubePart 0 p)‖ < 3 / 4 := by
      rw [tubePart_eq, shadow_scale, norm_mul, Complex.norm_real]
      norm_num
      linarith [h1.2]
    rw [comp_apply, comp_apply, tubeModel, if_pos h2, modelPart_eq, tubePart_eq]
    exact congrArg (fun q => scale (1 / 4) (squeeze 1 q)) (scale_scale (by norm_num) p)

variable {closes : C(Circle, OrientedFrameBundle (thickeningOrientation modelRegion)) → Prop}
  {closes' : C(Circle, OrientedFrameBundle (thickeningOrientation tubeRegion)) → Prop}
  {σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) modelSpace} {σ' : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) tube}
  {t : ℝ} {ψ : thickening tubeRegion → thickening modelRegion}

/-- **The boundary link of a curve in the tube**, as a curve in the model. -/
theorem exists_isBoundaryLink_push (h : IsOpenPart closes' σ' (productStructure 1 1) tubeBrane
      closes σ (modelStructure t) modelBrane (modelTube (modelSlope t 2)) ψ)
    {u : BareMap (range tubeBrane)} {D : ClosedLink tubeRegion}
    (hD : IsBoundaryLink tubeBrane (fun _ => vertical) u.toFun D) :
    ∃ L : ClosedLink modelRegion,
      L.1.points = pushPoints (tubeModel (modelSlope t 2)) '' D.1.points ∧
      IsBoundaryLink modelBrane (modelField t) (h.push u).toFun L := by
  have hρ := modelSlope_pos t 2
  obtain ⟨γ, h1, h2, h3, h4⟩ := hD
  have h5 (j s) : (D.1.2.2.2 j).2 s = vertical := by
    obtain ⟨m, -, -, hm⟩ := h4 j s
    exact hm
  obtain ⟨hL, hp⟩ := isSurfaceTangle_vertical (isEmbeddingFamily_tubeModel hρ)
    (fun p hp => fderiv_tubeModel_vertical hρ hp) h5
  refine ⟨⟨_, hL⟩, hp, γ, h1, h2, h3, fun j s => ?_⟩
  obtain ⟨m, hm1, hm2, -⟩ := h4 j s
  have hm : tubeModel (modelSlope t 2) m.1 ∈ thickening modelRegion :=
    (isEmbeddingFamily_tubeModel hρ).mapsTo 0 m.2
  refine ⟨⟨_, hm⟩, ?_, congrArg (tubeModel (modelSlope t 2)) hm2,
    (modelField_tubeModel m.2 rfl).symm⟩
  rw [← modelBrane_tubeModel (m := m) (ρ := modelSlope t 2) rfl]
  exact congrArg (modelTube (modelSlope t 2)) hm1

end BareCurves
