import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Geodesic simplices in the hyperbolic plane

A point `z = x + iy` of the upper half plane is the positive definite binary quadratic form
`(1/y, x/y, |z|²/y)` of discriminant one. The geodesic simplex on points `z₀, …, zₙ` sends the
barycentric coordinates `t` to the point of the form `∑ tᵢ Q(zᵢ)`. It is continuous in `t`, has the
vertices `zᵢ`, is natural for maps of vertices (so the faces of a filled simplex are the filled
faces), commutes with `SL(2, ℝ)`, and its edges are geodesic segments.
-/

open scoped UpperHalfPlane MatrixGroups
open UpperHalfPlane Matrix

noncomputable section

namespace ComplementaryLemmas.GeodesicSimplex

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The first coefficient `∑ tᵢ / yᵢ` of the form `∑ tᵢ Q(zᵢ)`. -/
def coeffA (z : ι → ℍ) (t : ι → ℝ) : ℝ := ∑ i, t i / (z i).im

/-- The middle coefficient `∑ tᵢ xᵢ / yᵢ` of the form `∑ tᵢ Q(zᵢ)`. -/
def coeffB (z : ι → ℍ) (t : ι → ℝ) : ℝ := ∑ i, t i / (z i).im * (z i).re

/-- The last coefficient `∑ tᵢ |zᵢ|² / yᵢ` of the form `∑ tᵢ Q(zᵢ)`. -/
def coeffC (z : ι → ℍ) (t : ι → ℝ) : ℝ := ∑ i, t i / (z i).im * ((z i).re ^ 2 + (z i).im ^ 2)

/-- The discriminant `ac - b²` of the form `∑ tᵢ Q(zᵢ)`. -/
def disc (z : ι → ℍ) (t : ι → ℝ) : ℝ := coeffA z t * coeffC z t - coeffB z t ^ 2

/-- The first coefficient is positive for barycentric coordinates. -/
theorem coeffA_pos (z : ι → ℍ) {t : ι → ℝ} (ht : t ∈ stdSimplex ℝ ι) : 0 < coeffA z t := by
  obtain ⟨i, hi⟩ : ∃ i, t i ≠ 0 := by
    by_contra! h
    simpa [h] using ht.2
  exact Finset.sum_pos' (fun j _ => div_nonneg (ht.1 j) (z j).im_pos.le)
    ⟨i, Finset.mem_univ i, div_pos (lt_of_le_of_ne (ht.1 i) hi.symm) (z i).im_pos⟩

/-- The discriminant is positive for barycentric coordinates: a convex combination of positive
definite forms is positive definite. -/
theorem disc_pos (z : ι → ℍ) {t : ι → ℝ} (ht : t ∈ stdSimplex ℝ ι) : 0 < disc z t := by
  have hw (i : ι) : 0 ≤ t i / (z i).im := div_nonneg (ht.1 i) (z i).im_pos.le
  have hcs : coeffB z t ^ 2 ≤ coeffA z t * ∑ i, t i / (z i).im * (z i).re ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => hw i)
      (fun i _ => mul_nonneg (hw i) (sq_nonneg _)) fun i _ => le_of_eq (by ring)
  obtain ⟨i, hi⟩ : ∃ i, t i ≠ 0 := by
    by_contra! h
    simpa [h] using ht.2
  have hp : 0 < ∑ i, t i / (z i).im * (z i).im ^ 2 :=
    Finset.sum_pos' (fun j _ => mul_nonneg (hw j) (sq_nonneg _)) ⟨i, Finset.mem_univ i,
      mul_pos (div_pos (lt_of_le_of_ne (ht.1 i) hi.symm) (z i).im_pos) (pow_pos (z i).im_pos 2)⟩
  have hc : coeffC z t = (∑ i, t i / (z i).im * (z i).re ^ 2) +
      ∑ i, t i / (z i).im * (z i).im ^ 2 := by
    simp only [coeffC, mul_add, Finset.sum_add_distrib]
  have := mul_pos (coeffA_pos z ht) hp
  rw [disc, hc, mul_add]
  linarith

/-- The point with barycentric coordinates `t` of the geodesic simplex with vertices `zᵢ`. -/
def point (z : ι → ℍ) (t : stdSimplex ℝ ι) : ℍ where
  coe := ⟨coeffB z t / coeffA z t, √(disc z t) / coeffA z t⟩
  coe_im_pos := div_pos (Real.sqrt_pos.2 (disc_pos z t.2)) (coeffA_pos z t.2)

/-- The real part of a point of the simplex. -/
theorem point_re (z : ι → ℍ) (t : stdSimplex ℝ ι) :
    (point z t).re = coeffB z t / coeffA z t := rfl

/-- The imaginary part of a point of the simplex. -/
theorem point_im (z : ι → ℍ) (t : stdSimplex ℝ ι) :
    (point z t).im = √(disc z t) / coeffA z t := rfl

/-- The point depends continuously on its barycentric coordinates. -/
theorem continuous_point (z : ι → ℍ) : Continuous (point z) := by
  have ht (i : ι) : Continuous fun t : stdSimplex ℝ ι => t i :=
    (continuous_apply i).comp continuous_subtype_val
  have hA : Continuous fun t : stdSimplex ℝ ι => coeffA z t :=
    continuous_finsetSum _ fun i _ => (ht i).div_const _
  have hB : Continuous fun t : stdSimplex ℝ ι => coeffB z t :=
    continuous_finsetSum _ fun i _ => ((ht i).div_const _).mul_const _
  have hC : Continuous fun t : stdSimplex ℝ ι => coeffC z t :=
    continuous_finsetSum _ fun i _ => ((ht i).div_const _).mul_const _
  have hD : Continuous fun t : stdSimplex ℝ ι => disc z t := (hA.mul hC).sub (hB.pow 2)
  have h0 (t : stdSimplex ℝ ι) : coeffA z t ≠ 0 := (coeffA_pos z t.2).ne'
  have h : Continuous fun t : stdSimplex ℝ ι =>
      ((coeffB z t / coeffA z t : ℝ) : ℂ) + ((√(disc z t) / coeffA z t : ℝ) : ℂ) * Complex.I :=
    (Complex.continuous_ofReal.comp (hB.div hA h0)).add
      ((Complex.continuous_ofReal.comp (hD.sqrt.div hA h0)).mul continuous_const)
  exact UpperHalfPlane.isEmbedding_coe.continuous_iff.2
    (h.congr fun t => Complex.re_add_im (point z t : ℂ))

/-- The vertices of the simplex. -/
theorem point_single [DecidableEq ι] (z : ι → ℍ) (i : ι) :
    point z ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩ = z i := by
  have hy := (z i).im_pos
  have hA : coeffA z (Pi.single i 1) = 1 / (z i).im := by
    simp [coeffA, Pi.single_apply, ite_div, Finset.sum_ite_eq']
  have hB : coeffB z (Pi.single i 1) = 1 / (z i).im * (z i).re := by
    simp [coeffB, Pi.single_apply, ite_div, ite_mul, Finset.sum_ite_eq']
  have hC : coeffC z (Pi.single i 1) = 1 / (z i).im * ((z i).re ^ 2 + (z i).im ^ 2) := by
    simp [coeffC, Pi.single_apply, ite_div, ite_mul, Finset.sum_ite_eq']
  have hD : disc z (Pi.single i 1) = 1 := by
    rw [disc, hA, hB, hC]; field_simp; ring
  refine UpperHalfPlane.ext_re_im ?_ ?_
  · change coeffB z (Pi.single i 1) / coeffA z (Pi.single i 1) = _
    rw [hA, hB]
    field_simp
  · change √(disc z (Pi.single i 1)) / coeffA z (Pi.single i 1) = _
    rw [hA, hD, Real.sqrt_one]
    field_simp

/-- A sum over the barycentric coordinates pushed forward along a map of vertices. -/
theorem sum_linearMap (f : ι → κ) (t : ι → ℝ) (g : κ → ℝ) :
    ∑ j, FunOnFinite.linearMap ℝ ℝ f t j * g j = ∑ i, t i * g (f i) := by
  classical
  have h (j : κ) : FunOnFinite.linearMap ℝ ℝ f t j = ∑ i with f i = j, t i :=
    FunOnFinite.map_apply_apply f t j
  simp only [h, Finset.sum_mul]
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := f) (f := fun i => t i * g (f i))]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => by
    rw [(Finset.mem_filter.1 hi).2]

/-- The simplex is natural for maps of vertices: for an injective `f` this says that a face of the
filled simplex is the filled face. -/
theorem point_map (f : ι → κ) (z : κ → ℍ) (t : stdSimplex ℝ ι) :
    point z (stdSimplex.map f t) = point (z ∘ f) t := by
  have hA : coeffA z (stdSimplex.map f t) = coeffA (z ∘ f) t := by
    have := sum_linearMap f t fun j => 1 / (z j).im
    simpa [coeffA, div_eq_mul_inv] using this
  have hB : coeffB z (stdSimplex.map f t) = coeffB (z ∘ f) t := by
    have := sum_linearMap f t fun j => 1 / (z j).im * (z j).re
    simpa [coeffB, div_eq_mul_inv, mul_assoc] using this
  have hC : coeffC z (stdSimplex.map f t) = coeffC (z ∘ f) t := by
    have := sum_linearMap f t fun j => 1 / (z j).im * ((z j).re ^ 2 + (z j).im ^ 2)
    simpa [coeffC, div_eq_mul_inv, mul_assoc] using this
  refine UpperHalfPlane.ext_re_im ?_ ?_
  · rw [point_re, point_re, hA, hB]
  · rw [point_im, point_im, disc, disc, hA, hB, hC]

/-- The real and imaginary parts of `g • z` for `g ∈ SL(2, ℝ)`. -/
theorem smul_re_im (g : SL(2, ℝ)) (z : ℍ) :
    let N := (g 1 0 * z.re + g 1 1) ^ 2 + (g 1 0 * z.im) ^ 2
    0 < N ∧ (g • z).im = z.im / N ∧
      (g • z).re = ((g 0 0 * z.re + g 0 1) * (g 1 0 * z.re + g 1 1) +
        g 0 0 * g 1 0 * z.im ^ 2) / N := by
  intro N
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.2
  have hy := z.im_pos
  have hN : 0 < N := by
    by_cases hc : g 1 0 = 0
    · have hd : g 1 1 ≠ 0 := by
        rintro hd
        rw [hc, hd] at hdet
        simp at hdet
      simp only [N, hc, zero_mul, zero_add]
      positivity
    · have : 0 < (g 1 0 * z.im) ^ 2 := by positivity
      positivity
  have h := UpperHalfPlane.coe_specialLinearGroup_apply g z
  have hn : Complex.normSq ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) = N := by
    simp [Complex.normSq_apply, N]
    ring
  refine ⟨hN, ?_, ?_⟩
  · have := congrArg Complex.im h
    simp only [Algebra.algebraMap_self, RingHom.id_apply, Complex.div_im, hn] at this
    rw [← UpperHalfPlane.coe_im, this]
    simp
    field_simp
    linear_combination hdet
  · have := congrArg Complex.re h
    simp only [Algebra.algebraMap_self, RingHom.id_apply, Complex.div_re, hn] at this
    rw [← UpperHalfPlane.coe_re, this]
    simp
    field_simp

/-- The form of `g • z`: its coefficients are linear in those of the form of `z`. -/
theorem form_smul (g : SL(2, ℝ)) (z : ℍ) :
    1 / (g • z).im = g 1 0 ^ 2 * ((z.re ^ 2 + z.im ^ 2) / z.im) +
        2 * (g 1 0 * g 1 1) * (z.re / z.im) + g 1 1 ^ 2 * (1 / z.im) ∧
      (g • z).re / (g • z).im = g 0 0 * g 1 0 * ((z.re ^ 2 + z.im ^ 2) / z.im) +
        (g 0 0 * g 1 1 + g 0 1 * g 1 0) * (z.re / z.im) + g 0 1 * g 1 1 * (1 / z.im) ∧
      ((g • z).re ^ 2 + (g • z).im ^ 2) / (g • z).im =
        g 0 0 ^ 2 * ((z.re ^ 2 + z.im ^ 2) / z.im) +
        2 * (g 0 0 * g 0 1) * (z.re / z.im) + g 0 1 ^ 2 * (1 / z.im) := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.2
  obtain ⟨hN, him, hre⟩ := smul_re_im g z
  have hy := z.im_pos.ne'
  have hN' := hN.ne'
  rw [him, hre]
  refine ⟨by field_simp; ring, ?_, ?_⟩
  · rw [div_div_div_cancel_right₀ hN']
    field_simp
    ring
  · generalize hM : (g 1 0 * z.re + g 1 1) ^ 2 + (g 1 0 * z.im) ^ 2 = N at *
    have key : ((g 0 0 * z.re + g 0 1) * (g 1 0 * z.re + g 1 1) + g 0 0 * g 1 0 * z.im ^ 2) ^ 2 +
        z.im ^ 2 = N * ((g 0 0 * z.re + g 0 1) ^ 2 + (g 0 0 * z.im) ^ 2) := by
      rw [← hM]
      linear_combination -(z.im ^ 2) * (g 0 0 * g 1 1 - g 0 1 * g 1 0 + 1) * hdet
    field_simp
    linear_combination key

/-- The form of a point of the simplex is `∑ tᵢ Q(zᵢ)` divided by the root of its discriminant. -/
theorem form_point (z : ι → ℍ) (t : stdSimplex ℝ ι) :
    1 / (point z t).im = coeffA z t / √(disc z t) ∧
      (point z t).re / (point z t).im = coeffB z t / √(disc z t) ∧
      ((point z t).re ^ 2 + (point z t).im ^ 2) / (point z t).im = coeffC z t / √(disc z t) := by
  have hA0 : coeffA z t ≠ 0 := (coeffA_pos z t.2).ne'
  have hD0 : 0 < disc z t := disc_pos z t.2
  have hs : √(disc z t) ^ 2 = coeffA z t * coeffC z t - coeffB z t ^ 2 := Real.sq_sqrt hD0.le
  have hsq := (Real.sqrt_pos.2 hD0).ne'
  rw [point_re, point_im]
  refine ⟨by field_simp, by field_simp, ?_⟩
  rw [div_pow, div_pow, hs]
  field_simp
  ring

/-- The simplex commutes with `SL(2, ℝ)`: the filling of the moved points is the moved filling. -/
theorem point_smul (g : SL(2, ℝ)) (z : ι → ℍ) (t : stdSimplex ℝ ι) :
    point (fun i => g • z i) t = g • point z t := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.2
  have hA : coeffA (fun i => g • z i) t =
      g 1 0 ^ 2 * coeffC z t + 2 * (g 1 0 * g 1 1) * coeffB z t + g 1 1 ^ 2 * coeffA z t := by
    simp only [coeffA, coeffB, coeffC, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination t i * (form_smul g (z i)).1
  have hB : coeffB (fun i => g • z i) t =
      g 0 0 * g 1 0 * coeffC z t + (g 0 0 * g 1 1 + g 0 1 * g 1 0) * coeffB z t +
        g 0 1 * g 1 1 * coeffA z t := by
    simp only [coeffA, coeffB, coeffC, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination t i * (form_smul g (z i)).2.1
  have hC : coeffC (fun i => g • z i) t =
      g 0 0 ^ 2 * coeffC z t + 2 * (g 0 0 * g 0 1) * coeffB z t + g 0 1 ^ 2 * coeffA z t := by
    simp only [coeffA, coeffB, coeffC, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination t i * (form_smul g (z i)).2.2
  have hD : disc (fun i => g • z i) t = disc z t := by
    rw [disc, hA, hB, hC, disc]
    linear_combination (coeffA z t * coeffC z t - coeffB z t ^ 2) *
      (g 0 0 * g 1 1 - g 0 1 * g 1 0 + 1) * hdet
  have hsq := (Real.sqrt_pos.2 (disc_pos z t.2)).ne'
  obtain ⟨h1, h2, -⟩ := form_smul g (point z t)
  obtain ⟨k3, k2, k1⟩ := form_point z t
  have f1 := point_re (fun i => g • z i) t
  have f2 := point_im (fun i => g • z i) t
  rw [k1, k2, k3] at h1 h2
  have him : 1 / (g • point z t).im = 1 / (point (fun i => g • z i) t).im := by
    rw [h1, f2, hD, hA]
    field_simp
  have him' : (g • point z t).im = (point (fun i => g • z i) t).im := by
    simpa using him
  refine UpperHalfPlane.ext_re_im ?_ him'.symm
  have hre : (g • point z t).re / (g • point z t).im =
      (point (fun i => g • z i) t).re / (point (fun i => g • z i) t).im := by
    have hA' : coeffA (fun i => g • z i) t ≠ 0 := (coeffA_pos _ t.2).ne'
    rw [h2, f1, f2, hD, div_div_div_cancel_right₀ hA', hB]
    field_simp
  rw [him'] at hre
  exact ((div_left_inj' (point (fun i => g • z i) t).im_pos.ne').1 hre).symm

/-- The geodesic simplex filling the points `z₀, …, zₙ`, as a singular simplex of `ℍ`. -/
def filling (n : ℕ) (z : Fin (n + 1) → ℍ) : C(stdSimplex ℝ (Fin (n + 1)), ℍ) :=
  ⟨point z, continuous_point z⟩

/-- The hyperbolic distance of two points from their forms. -/
theorem two_mul_cosh_dist (z w : ℍ) : 2 * Real.cosh (dist z w) =
    (z.re ^ 2 + z.im ^ 2) / z.im * (1 / w.im) - 2 * (z.re / z.im * (w.re / w.im)) +
      1 / z.im * ((w.re ^ 2 + w.im ^ 2) / w.im) := by
  have hz := z.im_pos.ne'
  have hw := w.im_pos.ne'
  rw [UpperHalfPlane.cosh_dist, Complex.dist_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  field_simp
  ring

/-- The distance from a point `w` to a point of the simplex, from those to the vertices. -/
theorem sqrt_disc_mul_cosh_dist (w : ℍ) (z : ι → ℍ) (t : stdSimplex ℝ ι) :
    √(disc z t) * Real.cosh (dist w (point z t)) = ∑ i, t i * Real.cosh (dist w (z i)) := by
  have hsq : √(disc z t) ≠ 0 := (Real.sqrt_pos.2 (disc_pos z t.2)).ne'
  obtain ⟨k3, k2, k1⟩ := form_point z t
  have h := two_mul_cosh_dist w (point z t)
  rw [k1, k2, k3] at h
  have hsum : 2 * ∑ i, t i * Real.cosh (dist w (z i)) =
      (w.re ^ 2 + w.im ^ 2) / w.im * coeffA z t - 2 * (w.re / w.im * coeffB z t) +
        1 / w.im * coeffC z t := by
    simp only [coeffA, coeffB, coeffC, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination t i * two_mul_cosh_dist w (z i)
  have h' : 2 * (√(disc z t) * Real.cosh (dist w (point z t))) =
      2 * ∑ i, t i * Real.cosh (dist w (z i)) := by
    rw [hsum, mul_left_comm, h]
    field_simp
  linarith

/-- The edges of the simplex are geodesic segments. -/
theorem dist_add_dist_edge (z : Fin 2 → ℍ) (t : stdSimplex ℝ (Fin 2)) :
    dist (z 0) (point z t) + dist (point z t) (z 1) = dist (z 0) (z 1) := by
  have hN0 : 0 < √(disc z t) := Real.sqrt_pos.2 (disc_pos z t.2)
  have h0 := sqrt_disc_mul_cosh_dist (z 0) z t
  have h1 := sqrt_disc_mul_cosh_dist (z 1) z t
  have hp := sqrt_disc_mul_cosh_dist (point z t) z t
  have hs : 0 ≤ t 0 := t.2.1 0
  have hu : 0 ≤ t 1 := t.2.1 1
  rw [Fin.sum_univ_two] at h0 h1 hp
  rw [dist_self, Real.cosh_zero, mul_one] at h0 h1 hp
  rw [dist_comm (z 1) (z 0)] at h1
  rw [dist_comm (z 1)] at h1
  rw [dist_comm (point z t) (z 0)] at hp
  set N := √(disc z t)
  set d := dist (z 0) (z 1)
  set d0 := dist (z 0) (point z t)
  set d1 := dist (point z t) (z 1)
  have hd : 0 ≤ Real.sinh d := Real.sinh_nonneg_iff.2 dist_nonneg
  have hd0 : 0 ≤ Real.sinh d0 := Real.sinh_nonneg_iff.2 dist_nonneg
  have hd1 : 0 ≤ Real.sinh d1 := Real.sinh_nonneg_iff.2 dist_nonneg
  have hN : N ^ 2 = t 0 ^ 2 + t 1 ^ 2 + 2 * t 0 * t 1 * Real.cosh d := by
    linear_combination N * hp + t 0 * h0 + t 1 * h1
  have e0 : N * Real.sinh d0 = t 1 * Real.sinh d := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, mul_pow, Real.sinh_sq, Real.sinh_sq]
    linear_combination (N * Real.cosh d0 + (t 0 + t 1 * Real.cosh d)) * h0 - hN
  have e1 : N * Real.sinh d1 = t 0 * Real.sinh d := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, mul_pow, Real.sinh_sq, Real.sinh_sq]
    linear_combination (N * Real.cosh d1 + (t 0 * Real.cosh d + t 1)) * h1 - hN
  have hc : N ^ 2 * Real.cosh (d0 + d1) = N ^ 2 * Real.cosh d := by
    rw [Real.cosh_add]
    linear_combination N * Real.cosh d1 * h0 + (t 0 + t 1 * Real.cosh d) * h1 +
      N * Real.sinh d1 * e0 + t 1 * Real.sinh d * e1 + t 0 * t 1 * Real.sinh_sq d -
      Real.cosh d * hN
  have := mul_left_cancel₀ (pow_pos hN0 2).ne' hc
  exact Real.cosh_strictMonoOn.injOn (Set.mem_Ici.2 (add_nonneg dist_nonneg dist_nonneg))
    (Set.mem_Ici.2 dist_nonneg) this

end ComplementaryLemmas.GeodesicSimplex
