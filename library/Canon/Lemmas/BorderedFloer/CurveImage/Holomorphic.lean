/-
The homeomorphism between two sources of one curve is biholomorphic inside, and keeps the index.
-/
import Canon.Lemmas.BorderedFloer.CurveImage.Source
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Canon.Lemmas.SingularHomology.EulerOpenUnion

/-!
# The sources of one curve are biholomorphic

A map of sources matching the projections to the strip is holomorphic inside: off the critical
points of the projection it is a branch of the inverse, and those are isolated.  With the
homeomorphism of sources, this makes the source of an image unique as a Riemann surface, and
the domain and the index are functions of the image.

## Main results

* `BorderedFloer.AnalyticBorderedDiagram.IsEmbeddedCurve.exists_biholomorphic_of_image_eq`.
* `BorderedFloer.AnalyticBorderedDiagram.isDomain_iff_of_homeomorph`.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer BorderedRiemannSurface EuclideanHalfSpace

noncomputable section

namespace BorderedFloer.AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {X X' : Type}
  [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X'] {J J' : H.StructureFamily}
  {x y x' y' : H.Generator} {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {Pm Pp E : Set X} {u : X → H.Surface} {v : X → ℂ}
  {Pm' Pp' E' : Set X'} {u' : X' → H.Surface} {v' : X' → ℂ}

namespace IsEmbeddedCurve

/-- The derivative of the projection to the strip vanishes at no other point near a given one. -/
theorem eventually_deriv_ne_zero (h' : H.IsEmbeddedCurve J' x' y' ρs' Pm' Pp' E' u' v')
    {e' : OpenPartialHomeomorph X' (EuclideanHalfSpace 2)}
    (he' : e' ∈ atlas (EuclideanHalfSpace 2) X') {w : ℂ} (hw : w ∈ insideTarget e') :
    ∀ᶠ z in 𝓝[≠] w, deriv (v' ∘ insideParam e') z ≠ 0 := by
  have := h'.source.2
  have ho := isOpen_insideTarget e'
  have hW := h'.differentiableOn_inside e' he'
  refine ((hW.analyticAt (ho.mem_nhds hw)).deriv.eventually_eq_zero_or_eventually_ne_zero
    ).resolve_left fun h0 => ?_
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem h0 (ho.mem_nhds hw))
  have hconst : ∀ z ∈ Metric.ball w δ, (v' ∘ insideParam e') z = (v' ∘ insideParam e') w :=
    fun z hz => Metric.isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball w δ).isPreconnected (hW.mono fun a ha => (hb ha).2)
      (fun a ha => (hb ha).1) hz (Metric.mem_ball_self hδ)
  refine h'.not_eventually_const (insideParam e' w) (v' (insideParam e' w)) ?_
  rw [← map_insideParam_nhds hw, eventually_map]
  exact mem_of_superset (Metric.ball_mem_nhds w hδ) fun z hz _ => hconst z hz

/-- A homeomorphism of sources matching the projections to the strip and carrying the interior
into the interior is holomorphic there. -/
theorem differentiableOn_of_comp_eq (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v)
    (h' : H.IsEmbeddedCurve J' x' y' ρs' Pm' Pp' E' u' v') {Φ : X ≃ₜ X'}
    (hi : MapsTo Φ ((𝓡∂ 2).interior X) ((𝓡∂ 2).interior X'))
    (hv : ∀ r ∈ (𝓡∂ 2).interior X, v' (Φ r) = v r)
    {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X)
    {e' : OpenPartialHomeomorph X' (EuclideanHalfSpace 2)}
    (he' : e' ∈ atlas (EuclideanHalfSpace 2) X') :
    DifferentiableOn ℂ (fun z => toComplex (e' (Φ (insideParam e z))))
      {z ∈ insideTarget e | Φ (insideParam e z) ∈ e'.source} := by
  have := h.source.2
  have := h'.source.2
  set G := fun z => toComplex (e' (Φ (insideParam e z)))
  set O := {z ∈ insideTarget e | Φ (insideParam e z) ∈ e'.source}
  have hc : ContinuousOn (fun z => Φ (insideParam e z)) (insideTarget e) := fun z hz =>
    (Φ.continuous.continuousAt.comp (continuousAt_insideParam hz.2)).continuousWithinAt
  have hO : IsOpen O := hc.isOpen_inter_preimage (isOpen_insideTarget e) e'.open_source
  have hGc : ∀ z ∈ O, ContinuousAt G z := fun z hz =>
    continuous_toComplex.continuousAt.comp ((e'.continuousAt hz.2).comp
      (f := fun z => Φ (insideParam e z))
      (hc.continuousAt ((isOpen_insideTarget e).mem_nhds hz.1)))
  have hGm : ∀ z ∈ O, G z ∈ insideTarget e' := fun z hz =>
    toComplex_mem_insideTarget he' hz.2 (hi (insideParam_mem_interior he hz.1))
  have hWG : ∀ z ∈ O, (v' ∘ insideParam e') (G z) = (v ∘ insideParam e) z := fun z hz => by
    simp only [Function.comp_apply, G, insideParam_toComplex hz.2,
      hv _ (insideParam_mem_interior he hz.1)]
  have hreg : ∀ z ∈ O, deriv (v' ∘ insideParam e') (G z) ≠ 0 → DifferentiableAt ℂ G z := by
    intro z hz hne
    have hs := ((h'.differentiableOn_inside e' he').analyticAt
      ((isOpen_insideTarget e').mem_nhds (hGm z hz))).hasStrictDerivAt
    set inv := hs.localInverse _ _ _ hne
    have h1 : ∀ᶠ a in 𝓝 z, G a = inv ((v ∘ insideParam e) a) := by
      filter_upwards [hO.mem_nhds hz, (hGc z hz).eventually (hs.eventually_left_inverse hne)]
        with a ha ha'
      rw [← hWG a ha]
      exact ha'.symm
    refine DifferentiableAt.congr_of_eventuallyEq ?_ h1
    refine DifferentiableAt.comp z ?_
      ((h.differentiableOn_inside e he).differentiableAt ((isOpen_insideTarget e).mem_nhds hz.1))
    rw [← hWG z hz]
    exact (hs.to_localInverse hne).hasDerivAt.differentiableAt
  intro z₀ hz₀
  refine DifferentiableAt.differentiableWithinAt
    (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      (hGc z₀ hz₀)).differentiableAt
  have hev := h'.eventually_deriv_ne_zero he' (hGm z₀ hz₀)
  rw [eventually_nhdsWithin_iff] at hev ⊢
  filter_upwards [hO.mem_nhds hz₀, (hGc z₀ hz₀).eventually hev] with z hz hz' hne
  refine hreg z hz (hz' fun he0 => hne ?_)
  have h1 := Φ.injective (e'.injOn hz.2 hz₀.2 (toComplex_injective he0))
  have h2 := congrArg (fun p => toComplex (e p)) h1
  simpa [toComplex_insideParam hz.1, toComplex_insideParam hz₀.1] using h2

/-- The homeomorphism between two sources of one curve keeps the interior. -/
theorem mapsTo_interior (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v)
    (h' : H.IsEmbeddedCurve J' x' y' ρs' Pm' Pp' E' u' v') {Φ : X ≃ₜ X'}
    (hP : Φ '' (Pm ∪ Pp ∪ E) = Pm' ∪ Pp' ∪ E') (hv : ∀ r ∉ Pm ∪ Pp ∪ E, v' (Φ r) = v r) :
    MapsTo Φ ((𝓡∂ 2).interior X) ((𝓡∂ 2).interior X') := fun r hr => by
  have hrP := h.notMem_of_mem_interior hr
  have hrP' : Φ r ∉ Pm' ∪ Pp' ∪ E' := by
    rw [← hP, Φ.injective.mem_set_image]
    exact hrP
  rw [h'.mem_interior_iff hrP', hv r hrP]
  exact h.re_mem_Ioo hr

/-- **The source of an image is unique as a Riemann surface.**  Two curves with the same image
differ by a homeomorphism of the sources that matches the projections and punctures, preserves
the interior and is biholomorphic there. -/
theorem exists_biholomorphic_of_image_eq (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v)
    (h' : H.IsEmbeddedCurve J' x' y' ρs' Pm' Pp' E' u' v')
    (hC : (fun q => (u q, v q)) '' (Pm ∪ Pp ∪ E)ᶜ =
      (fun q => (u' q, v' q)) '' (Pm' ∪ Pp' ∪ E')ᶜ) :
    ∃ Φ : X ≃ₜ X', Φ '' Pm = Pm' ∧ Φ '' Pp = Pp' ∧ Φ '' E = E' ∧ (∀ q, u' (Φ q) = u q) ∧
      (∀ q ∉ Pm ∪ Pp ∪ E, v' (Φ q) = v q) ∧
      MapsTo Φ ((𝓡∂ 2).interior X) ((𝓡∂ 2).interior X') ∧
      ∀ e ∈ atlas (EuclideanHalfSpace 2) X, ∀ e' ∈ atlas (EuclideanHalfSpace 2) X',
        DifferentiableOn ℂ (fun z => toComplex (e' (Φ (insideParam e z))))
          {z ∈ insideTarget e | Φ (insideParam e z) ∈ e'.source} := by
  obtain ⟨Φ, hm, hp, hE, hu, hv⟩ := h.exists_homeomorph_of_image_eq h' hC
  have hi := h.mapsTo_interior h' (by rw [image_union, image_union, hm, hp, hE]) hv
  exact ⟨Φ, hm, hp, hE, hu, hv, hi, fun e he e' he' => h.differentiableOn_of_comp_eq h' hi
    (fun r hr => hv r (h.notMem_of_mem_interior hr)) he he'⟩

end IsEmbeddedCurve

omit [ChartedSpace (EuclideanHalfSpace 2) X] [ChartedSpace (EuclideanHalfSpace 2) X'] in
/-- The domain does not depend on the parametrisation of the source. -/
theorem isDomain_iff_of_homeomorph (Φ : X ≃ₜ X') (hu : ∀ q, u' (Φ q) = u q)
    (n : H.Surface → ℤ) : H.IsDomain u n ↔ H.IsDomain u' n := by
  have hcard : ∀ a, (u ⁻¹' {a}).ncard = (u' ⁻¹' {a}).ncard := fun a => by
    rw [show u ⁻¹' {a} = Φ ⁻¹' (u' ⁻¹' {a}) by ext q; simp [hu q]]
    exact ncard_preimage_of_injective_subset_range Φ.injective
      (by simp [Φ.surjective.range_eq])
  simp only [IsDomain, hcard]

/-- Whether the image of a curve lies among the curves of a class can be read from any of its
parametrisations. -/
theorem IsEmbeddedCurve.image_mem_curves_iff (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v)
    (n : H.Surface → ℤ) :
    (fun q => (u q, v q)) '' (Pm ∪ Pp ∪ E)ᶜ ∈ H.curves J x y n ρs ↔ H.IsDomain u n := by
  refine ⟨?_, fun hn => ⟨X, _, _, Pm, Pp, E, u, v, h, hn, rfl⟩⟩
  rintro ⟨X', _, _, Pm', Pp', E', u', v', h', hn, hC⟩
  obtain ⟨Φ, -, -, -, hu, -⟩ := h.exists_homeomorph_of_image_eq h' hC
  exact (isDomain_iff_of_homeomorph Φ hu n).2 hn

end BorderedFloer.AnalyticBorderedDiagram

end
