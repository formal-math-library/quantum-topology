/-
The triangulated Fermat surface as a smooth oriented surface with an action of `ℤ/N`.
-/
import Canon.Lemmas.CassonGordon.CyclicSurface.Transition
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.Sign
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.LinearAlgebra.Complex.Orientation
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# The Fermat surface as a manifold

The chart at a point is the chart around the vertex of first colour with positive weight, so the
translations carry charts at points to charts at points, where they are rotations.

## Main results

* `Knot.CassonGordon.CyclicSurface.instChartedSpace`: the atlas, whose changes are analytic.
* `Knot.CassonGordon.CyclicSurface.orientation`: the complex orientation.
* `Knot.CassonGordon.CyclicSurface.preserves_translate`: translations preserve it.
-/

open Set Function Filter Module
open scoped Manifold Topology ContDiff

noncomputable section

/-- A complex analytic function has derivative of nonnegative real determinant. -/
theorem AnalyticAt.det_fderiv_real_nonneg {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) :
    0 ≤ (fderiv ℝ f z).det := by
  rw [(h.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  show 0 ≤ LinearMap.det ((fderiv ℂ f z : ℂ →ₗ[ℂ] ℂ).restrictScalars ℝ)
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  exact Complex.normSq_nonneg _

namespace Knot.CassonGordon.CyclicSurface

variable {N : ℕ} [NeZero N] [Fact (1 < N)]

/-- The first colour with positive weight. -/
def colour (p : CyclicSurface N) : Fin 3 :=
  if 0 < p.weight 0 then 0 else if 0 < p.weight 1 then 1 else 2

omit [Fact (1 < N)] in
/-- The weight of the first colour with positive weight is positive. -/
theorem weight_colour_pos (p : CyclicSurface N) : 0 < p.weight (colour p) := by
  obtain ⟨⟨t, l⟩, rfl⟩ := surjective_point p
  simp only [colour, weight_point]
  split_ifs with h0 h1
  · exact h0
  · exact h1
  · have h := l.2.2
    rw [Fin.sum_univ_three] at h
    linarith [not_lt.1 h0, not_lt.1 h1]

omit [Fact (1 < N)] in
/-- Every point is in the star of a vertex of its colour. -/
theorem exists_mem_star_colour (p : CyclicSurface N) : ∃ x, p ∈ star (colour p) x := by
  have h := weight_colour_pos p
  by_contra hn
  push Not at hn
  exact absurd h (not_lt.2 (Finset.sum_nonpos fun x _ => le_of_not_gt (hn x)))

/-- The vertex of first colour in whose star a point lies. -/
def centre (p : CyclicSurface N) : ZMod N :=
  (exists_mem_star_colour p).choose

omit [Fact (1 < N)] in
/-- A point is in the star of its vertex. -/
theorem mem_star_centre (p : CyclicSurface N) : p ∈ star (colour p) (centre p) :=
  (exists_mem_star_colour p).choose_spec

/-- The atlas of the stars of the vertices. -/
instance instChartedSpace : ChartedSpace ℂ (CyclicSurface N) where
  atlas := range fun q : Fin 3 × ZMod N => chart q.1 q.2
  chartAt p := chart (colour p) (centre p)
  mem_chart_source p := by
    rw [chart_source]
    exact mem_star_centre p
  chart_mem_atlas p := ⟨(colour p, centre p), rfl⟩

/-- The preferred chart at a point. -/
theorem chartAt_eq (p : CyclicSurface N) : chartAt ℂ p = chart (colour p) (centre p) := rfl

/-- The surface is smooth. -/
instance instIsManifold : IsManifold 𝓘(ℝ, ℂ) ∞ (CyclicSurface N) := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨⟨k, x⟩, rfl⟩ ⟨⟨k', x'⟩, rfl⟩ z hz
  simp only [mfld_simps] at hz ⊢
  exact ((analyticAt_chart_comp_symm k k' x x'
    (by simpa only [mfld_simps] using hz)).contDiffAt.restrict_scalars ℝ).contDiffWithinAt

/-- The change of coordinates between preferred charts has positive determinant. -/
theorem det_tangentCoordChange_pos {p q z : CyclicSurface N} (hp : z ∈ (chartAt ℂ p).source)
    (hq : z ∈ (chartAt ℂ q).source) : 0 < (tangentCoordChange 𝓘(ℝ, ℂ) p q z).det := by
  refine lt_of_le_of_ne ?_ (Ne.symm (right_ne_zero_of_mul_eq_one
    (Manifold.det_tangentCoordChange_mul_det hp hq)))
  rw [tangentCoordChange_def]
  simp only [mfld_simps, fderivWithin_univ]
  refine (analyticAt_chart_comp_symm (colour p) (colour q) (centre p) (centre q) ?_)
    |>.det_fderiv_real_nonneg
  rw [← chartAt_eq, ← chartAt_eq, OpenPartialHomeomorph.trans_source]
  exact ⟨(chartAt ℂ p).map_source hp, by
    show (chartAt ℂ p).symm (chartAt ℂ p z) ∈ (chartAt ℂ q).source
    rwa [(chartAt ℂ p).left_inv hp]⟩

/-- The basis `(1, i)` of the complex line, indexed by its real dimension. -/
abbrev lineBasis : Basis (Fin (finrank ℝ ℂ)) ℝ ℂ :=
  Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)

/-- The orientation of the complex line in which the basis `(1, i)` is positive. -/
abbrev lineOrientation : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ)) :=
  lineBasis.orientation

/-- The orientation of the complex line is the standard one. -/
theorem lineOrientation_eq :
    lineOrientation = _root_.Orientation.reindex ℝ ℂ
      (finCongr Complex.finrank_real_complex.symm) Complex.orientation :=
  Basis.orientation_reindex _ _

/-- The complex orientation exists. -/
theorem exists_orientation :
    ∃ o : Manifold.Orientation 𝓘(ℝ, ℂ) (CyclicSurface N), ∀ p, o.toFun p = lineOrientation := by
  obtain ⟨o, ho⟩ := Manifold.Orientation.exists_of_sign (I := 𝓘(ℝ, ℂ)) (M := CyclicSurface N)
    lineOrientation (fun _ => 1) fun p₀ => by
      filter_upwards [(chartAt ℂ p₀).open_source.mem_nhds (mem_chart_source ℂ p₀)] with p hp
      simpa using det_tangentCoordChange_pos (mem_chart_source ℂ p) hp
  exact ⟨o, fun p => (ho p).trans (if_pos one_pos)⟩

/-- **The complex orientation.** -/
def orientation : Manifold.Orientation 𝓘(ℝ, ℂ) (CyclicSurface N) :=
  exists_orientation.choose

/-- The complex orientation reads as the orientation of `ℂ` in every preferred chart. -/
theorem orientation_apply (p : CyclicSurface N) : orientation.toFun p = lineOrientation :=
  exists_orientation.choose_spec p

omit [Fact (1 < N)] in
/-- The weights are invariant under translation. -/
theorem weight_translate (u w : ZMod N) (p : CyclicSurface N) (k : Fin 3) :
    (translate u w p).weight k = p.weight k :=
  Equiv.sum_comp (Equiv.subRight (![u, w, -u - w] k)) (p.1 k)

omit [Fact (1 < N)] in
/-- The colour is invariant under translation. -/
theorem colour_translate (u w : ZMod N) (p : CyclicSurface N) :
    colour (translate u w p) = colour p := by
  simp only [colour, weight_translate]

/-- The centre moves with the translation. -/
theorem centre_translate (u w : ZMod N) (p : CyclicSurface N) :
    centre (translate u w p) = centre p + ![u, w, -u - w] (colour p) := by
  by_contra h
  have h1 := mem_star_centre (translate u w p)
  rw [colour_translate] at h1
  exact Set.disjoint_left.1 (disjoint_star (colour p) h) h1
    (chart_translate _ _ u w (mem_star_centre p)).1

/-- The chart at a translated point of a translated point is the coordinate times a root of
unity. -/
theorem chartAt_translate (u w : ZMod N) (p : CyclicSurface N) {q : CyclicSurface N}
    (hq : q ∈ (chartAt ℂ p).source) :
    chartAt ℂ (translate u w p) (translate u w q) =
      rootPower (![u, w, -u - w] (colour p + 2)) * chartAt ℂ p q := by
  rw [chartAt_eq, chartAt_eq, colour_translate, centre_translate]
  rw [chartAt_eq, chart_source] at hq
  exact (chart_translate _ _ u w hq).2

/-- A translation read in the preferred charts is a rotation. -/
theorem writtenInExtChartAt_translate (u w : ZMod N) (p : CyclicSurface N) :
    writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) p (translate u w) =ᶠ[𝓝 (chartAt ℂ p p)]
      fun z => rootPower (![u, w, -u - w] (colour p + 2)) * z := by
  filter_upwards [(chartAt ℂ p).open_target.mem_nhds
    ((chartAt ℂ p).map_source (mem_chart_source ℂ p))] with z hz
  simp only [writtenInExtChartAt, mfld_simps, comp_apply]
  rw [chartAt_translate u w p ((chartAt ℂ p).map_target hz), (chartAt ℂ p).right_inv hz]

/-- **Translations are smooth.** -/
theorem contMDiff_translate (u w : ZMod N) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (translate (N := N) u w) := fun p => by
  refine contMDiffAt_iff.2 ⟨(translate u w).continuous.continuousAt, ?_⟩
  have h : ContDiff ℝ ∞ fun z => rootPower (![u, w, -u - w] (colour p + 2)) * z :=
    contDiff_const.mul contDiff_id
  simp only [mfld_simps]
  refine (h.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
  simpa only [writtenInExtChartAt, mfld_simps] using writtenInExtChartAt_translate u w p

/-- **Translations preserve the orientation.** -/
theorem preserves_translate (u w : ZMod N) :
    (orientation (N := N)).Preserves orientation (translate u w) := fun p => by
  set c := rootPower (![u, w, -u - w] (colour p + 2)) with hc
  have hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (translate u w) p = fderiv ℝ (fun z => c * z)
      (chartAt ℂ p p) := by
    rw [((contMDiff_translate u w p).mdifferentiableAt (by simp)).mfderiv]
    simp only [mfld_simps, fderivWithin_univ]
    exact (writtenInExtChartAt_translate u w p).fderiv_eq
  refine Manifold.Orientation.preservesAt_of_det_mfderiv_pos
    (orientation_apply p) (orientation_apply _) hd ?_
  have hc0 : c ≠ 0 := Circle.coe_ne_zero _
  have h1 : fderiv ℝ (fun z => c * z) (chartAt ℂ p p) = c • ContinuousLinearMap.id ℝ ℂ :=
    ((hasFDerivAt_id (chartAt ℂ p p)).const_mul c).fderiv
  rw [h1]
  have h2 : ((c • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
      (c • LinearMap.id (R := ℂ) (M := ℂ)).restrictScalars ℝ := rfl
  rw [h2, LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  simpa using Complex.normSq_pos.2 hc0

/-- The action of `ℤ/N` is smooth and preserves the orientation. -/
theorem preserves_rotate (j : ZMod N) :
    (orientation (N := N)).Preserves orientation (rotate j) :=
  preserves_translate _ _

/-- The action of `ℤ/N` is smooth. -/
theorem contMDiff_rotate (j : ZMod N) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (rotate (N := N) j) :=
  contMDiff_translate _ _

end Knot.CassonGordon.CyclicSurface
