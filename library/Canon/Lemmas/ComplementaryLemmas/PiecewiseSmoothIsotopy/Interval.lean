/-
A smooth isotopy of the interval that moves points near its ends.
-/
import Canon.Lemmas.ComplementaryLemmas.PiecewiseSmoothIsotopy.Square
import Canon.Topology.PiecewiseLinear.PiecewiseDifferentiable
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# A smooth isotopy of the interval over a triangulated square

The maps `x ↦ x + t x (1 - x) / 2` of the interval `[0, 1]`, for `0 ≤ t ≤ 1`, are a smooth isotopy
that starts at the identity and moves every interior point, also those close to the ends. The unit
square cut into two triangles is a triangulation of space-time `[0, 1] × [0, 1]` over which the
isotopy is a piecewise smooth immersion, smooth up to the boundary.

* `ComplementaryLemmas.PiecewiseSmoothIsotopy.push`: the isotopy.
* `ComplementaryLemmas.PiecewiseSmoothIsotopy.exists_homeomorph_push`: its stages are homeomorphisms.
* `ComplementaryLemmas.PiecewiseSmoothIsotopy.exists_triangulation_push`: the triangulation.
* `ComplementaryLemmas.PiecewiseSmoothIsotopy.isPiecewiseSmoothImmersion_strip`: a test for piecewise
  smooth immersions of a polyhedron in the strip `ℝ × [0, 1]`.
-/

open Set Geometry Topology WithLp
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.PiecewiseSmoothIsotopy

/-- A map of a polyhedron to the strip `ℝ × [0, 1]` is a piecewise smooth immersion if its two
coordinates are restrictions of smooth functions whose derivatives have no common zero among the
directions of a face, other than the zero vector. -/
theorem isPiecewiseSmoothImmersion_strip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : SimplicialComplex ℝ E} {φ : K.space → ℝ × Icc (0 : ℝ) 1} {F₁ F₂ : E → ℝ}
    (h₁ : ContDiff ℝ ∞ F₁) (h₂ : ContDiff ℝ ∞ F₂) (hφ₁ : ∀ p, (φ p).1 = F₁ p)
    (hφ₂ : ∀ p, ((φ p).2 : ℝ) = F₂ p)
    (hd : ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set E), ∀ v ∈ vectorSpan ℝ (s : Set E),
      fderiv ℝ F₁ x v = 0 → fderiv ℝ F₂ x v = 0 → v = 0) :
    K.IsPiecewiseSmoothImmersion (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) φ := by
  intro s hs x hx
  have hd1 : DifferentiableAt ℝ F₁ x := h₁.differentiable (by simp) x
  have hd2 : DifferentiableAt ℝ F₂ x := h₂.differentiable (by simp) x
  -- the reading in a chart of the interval that is `c + e * z` on its source
  have key : ∀ (c e : ℝ) (U : Set E), e ≠ 0 → U ∈ 𝓝 (x : E) →
      (∀ y : K.space, (y : E) ∈ U → (φ y).2 ∈ (chartAt (EuclideanHalfSpace 1) (φ x).2).source) →
      (∀ z : Icc (0 : ℝ) 1, extChartAt (𝓡∂ 1) (φ x).2 z = toLp 2 fun _ => c + e * z) →
      ∃ g : E → ℝ × EuclideanSpace ℝ (Fin 1), ∃ U ∈ 𝓝 (x : E), ContDiffOn ℝ ∞ g U ∧
        (∀ y : K.space, (y : E) ∈ U ∩ convexHull ℝ (s : Set E) →
          φ y ∈ (extChartAt (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (φ x)).source ∧
            g y = extChartAt (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (φ x) (φ y)) ∧
        ∀ v ∈ vectorSpan ℝ (s : Set E), fderiv ℝ g x v = 0 → v = 0 := by
    intro c e U he hU hsrc hchart
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 1 => ℝ).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
    have hL : ∀ r, L r = toLp 2 fun _ => r := fun r => rfl
    refine ⟨fun y => (F₁ y, L (c + e * F₂ y)), U, hU, ?_, ?_, ?_⟩
    · exact (h₁.prodMk (L.contDiff.comp (contDiff_const.add (contDiff_const.mul h₂)))).contDiffOn
    · intro y hy
      rw [extChartAt_prod]
      refine ⟨⟨?_, ?_⟩, Prod.ext ?_ ?_⟩
      · rw [extChartAt_source, chartAt_self_eq]
        exact mem_univ _
      · rw [extChartAt_source]
        exact hsrc y hy.1
      · change F₁ y = chartAt ℝ (φ x).1 (φ y).1
        rw [chartAt_self_eq]
        exact (hφ₁ y).symm
      · change L (c + e * F₂ y) = extChartAt (𝓡∂ 1) (φ x).2 (φ y).2
        rw [hchart, hL, hφ₂]
    · intro v hv h0
      have hg : HasFDerivAt (fun y => (F₁ y, L (c + e * F₂ y)))
          ((fderiv ℝ F₁ x).prod (L ∘L (e • fderiv ℝ F₂ x))) (x : E) :=
        hd1.hasFDerivAt.prodMk (L.hasFDerivAt.comp (x : E)
          ((hd2.hasFDerivAt.const_mul e).const_add c))
      rw [hg.fderiv] at h0
      have h01 : fderiv ℝ F₁ x v = 0 := congrArg Prod.fst h0
      have h02 : L (e * fderiv ℝ F₂ x v) = 0 := congrArg Prod.snd h0
      have h03 : e * fderiv ℝ F₂ x v = 0 := congrFun (congrArg ofLp h02) 0
      exact hd s hs x hx v hv h01 ((mul_eq_zero.1 h03).resolve_left he)
  by_cases hlt : ((φ x).2 : ℝ) < 1
  · refine key 0 1 {y | F₂ y < 1} one_ne_zero ?_ ?_ ?_
    · exact (isOpen_lt h₂.continuous continuous_const).mem_nhds (by rwa [mem_ofPred_eq, ← hφ₂])
    · intro y hy
      rw [Icc_chartedSpaceChartAt_of_le_top hlt]
      change ((φ y).2 : ℝ) < 1
      rw [hφ₂]; exact hy
    · intro z
      rw [extChartAt, Icc_chartedSpaceChartAt_of_le_top hlt]
      change toLp 2 (fun _ => (z : ℝ) - 0) = toLp 2 fun _ => 0 + 1 * (z : ℝ)
      simp only [sub_zero, one_mul, zero_add]
  · refine key 1 (-1) {y | 0 < F₂ y} (by norm_num) ?_ ?_ ?_
    · refine (isOpen_lt continuous_const h₂.continuous).mem_nhds ?_
      rw [mem_ofPred_eq, ← hφ₂]; linarith
    · intro y hy
      rw [Icc_chartedSpaceChartAt_of_top_le (not_lt.1 hlt)]
      change 0 < ((φ y).2 : ℝ)
      rw [hφ₂]; exact hy
    · intro z
      rw [extChartAt, Icc_chartedSpaceChartAt_of_top_le (not_lt.1 hlt)]
      change toLp 2 (fun _ => 1 - (z : ℝ)) = toLp 2 fun _ => 1 + -1 * (z : ℝ)
      simp only [neg_mul, one_mul, sub_eq_add_neg]

/-- The isotopy `(t, x) ↦ x + t x (1 - x) / 2` of the interval `[0, 1]`. -/
def push : C(unitInterval × Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) where
  toFun p := ⟨p.2 + p.1 * p.2 * (1 - p.2) / 2, by
    obtain ⟨⟨t, ht0, ht1⟩, ⟨x, hx0, hx1⟩⟩ := p
    have h1 : 0 ≤ t * x * (1 - x) := mul_nonneg (mul_nonneg ht0 hx0) (sub_nonneg.2 hx1)
    have h2 : t * x * (1 - x) ≤ 1 * 1 * (1 - x) :=
      mul_le_mul_of_nonneg_right (mul_le_mul ht1 hx1 hx0 zero_le_one) (sub_nonneg.2 hx1)
    constructor <;> simp only <;> linarith⟩
  continuous_toFun := by fun_prop

/-- The isotopy starts at the identity. -/
theorem push_zero (x : Icc (0 : ℝ) 1) : push (0, x) = x :=
  Subtype.ext (by simp [push])

/-- Every stage of the isotopy is a homeomorphism of the interval. -/
theorem exists_homeomorph_push (t : unitInterval) :
    ∃ e : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1, ∀ x, e x = push (t, x) := by
  have hc : Continuous fun x => push (t, x) := by fun_prop
  have hm : StrictMono fun x => push (t, x) := by
    rintro ⟨x, hx0, hx1⟩ ⟨y, hy0, hy1⟩ h
    replace h : x < y := h
    obtain ⟨t, ht0, ht1⟩ := t
    change x + t * x * (1 - x) / 2 < y + t * y * (1 - y) / 2
    have h1 : 0 < (y - x) * (1 + t * (1 - x - y) / 2) := mul_pos (sub_pos.2 h) (by nlinarith)
    nlinarith
  have hs : Function.Surjective fun x => push (t, x) := fun c =>
    mem_range_of_exists_le_of_exists_ge hc
      ⟨⟨0, by simp⟩, Subtype.coe_le_coe.1 (by simpa [push] using c.2.1)⟩
      ⟨⟨1, by simp⟩, Subtype.coe_le_coe.1 (by simpa [push] using c.2.2)⟩
  exact ⟨(hm.orderIsoOfSurjective _ hs).toHomeomorph, fun x => rfl⟩

/-- A polyhedron in the plane that lies in the unit square, read in the strip `ℝ × [0, 1]`. -/
def toStrip {X : Set (EuclideanSpace ℝ (Fin 2))} (hX : ∀ p ∈ X, p 1 ∈ Icc (0 : ℝ) 1) (p : X) :
    ℝ × Icc (0 : ℝ) 1 :=
  (p.1 0, ⟨p.1 1, hX p p.2⟩)

/-- The track of the isotopy on a polyhedron in the unit square. -/
def track {X : Set (EuclideanSpace ℝ (Fin 2))} (hX : ∀ p ∈ X, p 1 ∈ Icc (0 : ℝ) 1) (p : X) :
    ℝ × Icc (0 : ℝ) 1 :=
  ((toStrip hX p).1, push (projIcc (0 : ℝ) 1 zero_le_one (toStrip hX p).1, (toStrip hX p).2))

/-- The coordinates of the plane are smooth. -/
theorem contDiff_coord (i : Fin 2) : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) => p i := by
  fun_prop

/-- A coordinate of the plane as a linear form. -/
def coord (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i

/-- A coordinate of the plane is its own derivative. -/
theorem hasFDerivAt_coord (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) => p i) (coord i) x :=
  (coord i).hasFDerivAt

/-- The inclusion of a polyhedron of the plane into the strip is a piecewise smooth immersion. -/
theorem isPiecewiseSmoothImmersion_toStrip {K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))}
    (hK : ∀ p ∈ K.space, p 1 ∈ Icc (0 : ℝ) 1) :
    K.IsPiecewiseSmoothImmersion (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (toStrip hK) := by
  refine isPiecewiseSmoothImmersion_strip (contDiff_coord 0) (contDiff_coord 1) (fun p => rfl)
    (fun p => rfl) fun s hs x hx v hv h0 h1 => ?_
  rw [(hasFDerivAt_coord 0 x).fderiv] at h0
  rw [(hasFDerivAt_coord 1 x).fderiv] at h1
  ext i
  fin_cases i
  exacts [h0, h1]

/-- The track of the isotopy over a polyhedron in the unit square is a piecewise smooth
immersion. -/
theorem isPiecewiseSmoothImmersion_track {K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))}
    (hK0 : ∀ p ∈ K.space, p 0 ∈ Icc (0 : ℝ) 1) (hK : ∀ p ∈ K.space, p 1 ∈ Icc (0 : ℝ) 1) :
    K.IsPiecewiseSmoothImmersion (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (track hK) := by
  refine isPiecewiseSmoothImmersion_strip (F₂ := fun p => p 1 + p 0 * p 1 * (1 - p 1) * 2⁻¹)
    (contDiff_coord 0) (by fun_prop) (fun p => rfl) (fun p => ?_) fun s hs x hx v hv h0 h1 => ?_
  · change p.1 1 + (projIcc (0 : ℝ) 1 zero_le_one (p.1 0) : ℝ) * p.1 1 * (1 - p.1 1) / 2 = _
    rw [projIcc_of_mem _ (hK0 p p.2), div_eq_mul_inv]
  · have hx' : x ∈ K.space := SimplicialComplex.mem_space_iff.2 ⟨s, hs, hx⟩
    obtain ⟨hx0, hx0'⟩ := hK0 x hx'
    obtain ⟨hx1, hx1'⟩ := hK x hx'
    have h := (hasFDerivAt_coord 1 x).add ((((hasFDerivAt_coord 0 x).mul
      (hasFDerivAt_coord 1 x)).mul ((hasFDerivAt_coord 1 x).const_sub 1)).mul_const (2⁻¹ : ℝ))
    rw [(hasFDerivAt_coord 0 x).fderiv] at h0
    replace h0 : v 0 = 0 := h0
    have hd : fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) =>
        p 1 + p 0 * p 1 * (1 - p 1) * 2⁻¹) x v =
        v 1 + 2⁻¹ * (x 0 * x 1 * -v 1 + (1 - x 1) * (x 0 * v 1 + x 1 * v 0)) :=
      congrArg (· v) h.fderiv
    rw [hd, h0] at h1
    have h2 : v 1 * (1 + x 0 * (1 - 2 * x 1) / 2) = 0 := by linear_combination h1
    have h3 : 0 < 1 + x 0 * (1 - 2 * x 1) / 2 := by nlinarith
    ext i
    fin_cases i
    exacts [h0, (mul_eq_zero.1 h2).resolve_right h3.ne']

/-- Space-time `[0, 1] × [0, 1]` has a finite triangulation, smooth up to the boundary, over which
the track of the isotopy is a piecewise smooth immersion. -/
theorem exists_triangulation_push :
    ∃ (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))) (ψ : K.space → ℝ × Icc (0 : ℝ) 1),
      K.faces.Finite ∧ Function.Injective ψ ∧ (∀ p, (ψ p).1 ∈ Icc (0 : ℝ) 1) ∧
        K.IsPiecewiseSmoothImmersion (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) ψ ∧
        K.IsPiecewiseSmoothImmersion (𝓘(ℝ, ℝ).prod (𝓡∂ 1))
          (fun p => ((ψ p).1, push (projIcc (0 : ℝ) 1 zero_le_one (ψ p).1, (ψ p).2))) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (t, x) ∈ range ψ := by
  have h0 : ∀ p ∈ square.space, p 0 ∈ Icc (0 : ℝ) 1 := fun p hp => (mem_space_square.1 hp).1
  have h1 : ∀ p ∈ square.space, p 1 ∈ Icc (0 : ℝ) 1 := fun p hp => (mem_space_square.1 hp).2
  refine ⟨square, toStrip h1, finite_faces_square, fun p q h => Subtype.ext ?_, fun p => h0 p p.2,
    isPiecewiseSmoothImmersion_toStrip h1, isPiecewiseSmoothImmersion_track h0 h1, ?_⟩
  · ext i
    fin_cases i
    exacts [congrArg Prod.fst h, congrArg Subtype.val (congrArg Prod.snd h)]
  · intro t ht x
    exact ⟨⟨!₂[t, x], mem_space_square.2 ⟨ht, x.2⟩⟩, rfl⟩

end ComplementaryLemmas.PiecewiseSmoothIsotopy
