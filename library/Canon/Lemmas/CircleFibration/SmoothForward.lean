/-
A smooth bundle projection to the circle turns forward.
-/
import Canon.Lemmas.CircleFibration.AngularSpeed
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A smooth bundle projection to the circle turns forward

A curve through a point along which a map to the circle turns at unit speed gives a vector of
angular speed one, tangent to the boundary at boundary points.  In a smooth local product such a
curve moves the base point and fixes the point of the fibre, so a smooth fibre bundle projection
to the circle turns forward everywhere: its pulled back one-form has no zero.

## Main results

* `Circle.angularSpeed_of_unit_curve`
* `Circle.exists_forward_vector_of_trivialization`
-/

open scoped Topology Manifold ContDiff
open Set Filter Bundle

namespace Circle

attribute [local instance] finrank_real_complex_fact'

variable {n : ℕ} [NeZero n] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace n) W] [IsManifold (𝓡∂ n) ∞ W]

omit [IsManifold (𝓡∂ n) ∞ W] in
/-- The velocity of a curve along which a map to the circle turns at unit speed has angular speed
one, and is tangent to the boundary at a boundary point. -/
theorem angularSpeed_of_unit_curve {g : W → Circle}
    (hg : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) 1 fun y => (g y : ℂ)) {x : W} {c : ℝ → W} (hc0 : c 0 = x)
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ n) c 0)
    (hturn : ∀ᶠ t in 𝓝 (0 : ℝ), g (c t) = Circle.exp t * g x) :
    ∃ X : EuclideanSpace ℝ (Fin n),
      ((𝓡∂ n).IsBoundaryPoint x → X 0 = 0) ∧ angularSpeed (𝓡∂ n) g x X = 1 := by
  subst hc0
  refine ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡∂ n) c 0 (1 : ℝ), fun hb => ?_, ?_⟩
  · set ψ := extChartAt (𝓡∂ n) (c 0) with hψ
    set D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ n) c 0 with hD
    have h2 : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ, ℝ) (𝓡∂ n) 0 c) D
        (range (𝓘(ℝ, ℝ) : ℝ → ℝ)) (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ) 0) := hc.hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ,
      Function.comp_id, id_eq] at h2
    have h1 : HasDerivAt (ψ ∘ c) (D 1) 0 := h2.hasDerivAt
    have h3 : HasDerivAt (fun t => (ψ (c t)) 0)
        ((D 1) 0) 0 :=
      (EuclideanSpace.proj (0 : Fin n) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 h1
    have hmin : IsLocalMin (fun t => (ψ (c t)) 0) 0 := Filter.Eventually.of_forall fun t => by
      show (ψ (c 0)) 0 ≤ (ψ (c t)) 0
      rw [Manifold.extChartAt_apply_zero_of_isBoundaryPoint hb]
      exact Manifold.zero_le_extChartAt_apply_zero (c 0) (c t)
    exact hmin.hasDerivAt_eq_zero h3
  · have hd : ∀ {f : W → ℝ}, ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) 1 f → HasDerivAt (fun t => f (c t))
        (realDifferential (𝓡∂ n) f (c 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ n) c 0 (1 : ℝ))) 0 := by
      intro f hf
      have h := ((hf (c 0)).mdifferentiableAt one_ne_zero).hasMFDerivAt.comp 0 hc.hasMFDerivAt
      rw [hasMFDerivAt_iff_hasFDerivAt] at h
      have h' : HasFDerivAt (fun t => f (c t)) ((realDifferential (𝓡∂ n) f (c 0)).comp
          (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ n) c 0)) 0 := h
      exact h'.hasDerivAt
    have ha := (hd (contMDiff_re hg)).unique
      ((((Real.hasDerivAt_cos 0).mul_const (g (c 0) : ℂ).re).sub
      ((Real.hasDerivAt_sin 0).mul_const (g (c 0) : ℂ).im)).congr_of_eventuallyEq
      (hturn.mono fun t ht => by
        simp [ht, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]))
    have hb := (hd (contMDiff_im hg)).unique
      ((((Real.hasDerivAt_cos 0).mul_const (g (c 0) : ℂ).im).add
      ((Real.hasDerivAt_sin 0).mul_const (g (c 0) : ℂ).re)).congr_of_eventuallyEq
      (hturn.mono fun t ht => by
        simp [ht, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]))
    have hn : (g (c 0) : ℂ).re * (g (c 0) : ℂ).re + (g (c 0) : ℂ).im * (g (c 0) : ℂ).im = 1 := by
      rw [← Complex.normSq_apply]; exact normSq_coe _
    show (g (c 0) : ℂ).re * _ - (g (c 0) : ℂ).im * _ = _
    erw [ha, hb]
    simp only [Real.sin_zero, Real.cos_zero, neg_zero, zero_mul, one_mul, zero_add, zero_sub]
    linarith

omit [IsManifold (𝓡∂ n) ∞ W] in
/-- A map that is a product projection, smoothly in both directions, near a point has a forward
vector there. -/
theorem exists_forward_vector_of_trivialization {F : Type*} [TopologicalSpace F]
    {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [ChartedSpace H' F] {g : W → Circle}
    (hg : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ)) (e : Trivialization F g) {x : W}
    (hx : g x ∈ e.baseSet)
    (he : ContMDiffOn ((𝓡 1).prod J) (𝓡∂ n) ∞ e.toOpenPartialHomeomorph.symm e.target) :
    ∃ X : EuclideanSpace ℝ (Fin n),
      ((𝓡∂ n).IsBoundaryPoint x → X 0 = 0) ∧ 0 < angularSpeed (𝓡∂ n) g x X := by
  have hxs : x ∈ e.source := e.mem_source.2 hx
  set p : ℝ → Circle × F := fun t => (Circle.exp t * g x, (e x).2) with hp
  have hp0 : p 0 = e x := Prod.ext (by simp [hp, e.coe_fst hxs]) rfl
  have hps : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod J) ∞ p :=
    ((contMDiff_mul_right (a := g x)).comp (contMDiff_circleExp.of_le le_top)).prodMk
      contMDiff_const
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), p t ∈ e.target :=
    hps.continuous.continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds (hp0 ▸ e.toOpenPartialHomeomorph.map_source hxs))
  have hturn : ∀ᶠ t in 𝓝 (0 : ℝ),
      g (e.toOpenPartialHomeomorph.symm (p t)) = Circle.exp t * g x := hev.mono fun t ht => by
    rw [← e.coe_fst (e.toOpenPartialHomeomorph.map_target ht)]
    exact congrArg Prod.fst (e.toOpenPartialHomeomorph.right_inv ht)
  obtain ⟨X, hX0, hX⟩ := angularSpeed_of_unit_curve (hg.of_le (by simp))
    (c := fun t => e.toOpenPartialHomeomorph.symm (p t))
    (by show e.toOpenPartialHomeomorph.symm (p 0) = x
        rw [hp0]; exact e.toOpenPartialHomeomorph.left_inv hxs)
    ((((he _ hev.self_of_nhds).contMDiffAt (e.open_target.mem_nhds hev.self_of_nhds)).comp 0
      (hps 0)).mdifferentiableAt (by simp)) hturn
  exact ⟨X, hX0, hX ▸ one_pos⟩

omit [IsManifold (𝓡∂ n) ∞ W] in
/-- A map with smooth local products over every point of the circle is smooth. -/
theorem contMDiff_of_trivializations {g : W → Circle} {E' H' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    (h : ∀ b : Circle, ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace H' F)
      (e : Trivialization F g), b ∈ e.baseSet ∧
        ContMDiffOn (𝓡∂ n) ((𝓡 1).prod J) ∞ e e.source) :
    ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ) := by
  intro x
  obtain ⟨F, _, _, e, hb, he⟩ := h (g x)
  have hx : x ∈ e.source := e.mem_source.2 hb
  have h1 : ContMDiffAt (𝓡∂ n) (𝓡 1) ∞ (fun y => (e y).1) x :=
    ((he x hx).contMDiffAt (e.open_source.mem_nhds hx)).fst
  have h2 : ContMDiffAt (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ (fun y => ((e y).1 : ℂ)) x :=
    (contMDiff_coe_sphere (n := 1) (e x).1).comp x h1
  exact h2.congr_of_eventuallyEq (Filter.mem_of_superset (e.open_source.mem_nhds hx)
    fun y hy => congrArg Subtype.val (e.coe_fst hy).symm)

end Circle
