/-
A lift of a holomorphic map through a map to the strip is holomorphic.
-/
import Canon.Lemmas.BorderedFloer.Strips.Source.Data
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Holomorphy of lifts

An injective continuous lift, defined on an open set, of a holomorphic map through a map to the
strip is holomorphic inside: where the map to the strip is injective it is the inverse of a
coordinate composed with
the map, and the other points are finitely many and removable.

## Main results

* `StripCover.IsStripMap.differentiableAt_lift`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace StripCover.IsStripMap

open EuclideanHalfSpace DiscBranchedCover

variable {X' : Type*} [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X']
  [BorderedRiemannSurface X'] [CompactSpace X'] {v' : X' → ℂ} {P' Q' : Set X'}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X]

/-- **Lifts are holomorphic inside.** -/
theorem differentiableAt_lift (hv' : IsStripMap v' P' Q') {f : X → ℂ}
    (hf : ∀ e ∈ atlas (EuclideanHalfSpace 2) X,
      DifferentiableOn ℂ (f ∘ e.symm ∘ ofComplex) {z | 0 < z.im ∧ ofComplex z ∈ e.target})
    {Φ : X → X'} {O : Set X} (hO : IsOpen O) (hΦ : ContinuousOn Φ O) (hinj : InjOn Φ O)
    (hb : ∀ p ∈ O, p ∉ (𝓡∂ 2).boundary X → Φ p ∉ (𝓡∂ 2).boundary X' ∧ v' (Φ p) = f p)
    {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X)
    {e' : OpenPartialHomeomorph X' (EuclideanHalfSpace 2)}
    (he' : e' ∈ atlas (EuclideanHalfSpace 2) X') {z : ℂ} (hz : 0 < z.im)
    (ht : ofComplex z ∈ e.target) (hzO : param e z ∈ O) (hs : Φ (param e z) ∈ e'.source) :
    DifferentiableAt ℂ (fun a => coord e' (Φ (param e a))) z := by
  set F : ℂ → ℂ := fun a => coord e' (Φ (param e a))
  set W : Set ℂ := {a | 0 < a.im} ∩
    (ofComplex ⁻¹' e.target ∩ param e ⁻¹' (O ∩ Φ ⁻¹' e'.source))
  have hWo : IsOpen W := (isOpen_lt continuous_const Complex.continuous_im).inter
    ((continuousOn_param e).isOpen_inter_preimage (isOpen_preimage_target e)
      (hΦ.isOpen_inter_preimage hO e'.open_source))
  have hzW : z ∈ W := ⟨hz, ht, hzO, hs⟩
  have hFc : ContinuousOn F W := (continuousOn_coord e').comp
    (hΦ.comp ((continuousOn_param e).mono fun a ha => ha.2.1) fun a ha => ha.2.2.1)
    fun a ha => ha.2.2.2
  have hin : ∀ a ∈ W, param e a ∉ (𝓡∂ 2).boundary X := fun a ha h => by
    have h1 := (coord_im_eq_zero_iff he (param_mem_source e ⟨le_of_lt ha.1, ha.2.1⟩)).2 h
    rw [coord_param e ⟨le_of_lt ha.1, ha.2.1⟩] at h1
    exact (show (0 : ℝ) < a.im from ha.1).ne' h1
  have hgood : ∀ a ∈ W, (∃ U ∈ 𝓝 (Φ (param e a)), InjOn v' U) → DifferentiableAt ℂ F a := by
    rintro a ha ⟨U, hU, hUinj⟩
    have hFa : coord e' (Φ (param e a)) ∈ half e' := coord_mem_half e' ha.2.2.2
    have hpos : 0 < (F a).im := hFa.1.lt_of_ne' fun h =>
      (hb _ ha.2.2.1 (hin a ha)).1 ((coord_im_eq_zero_iff he' ha.2.2.2).1 h)
    have hd := hv'.deriv_ne_zero_of_injOn he' hpos hFa.2 (U := U)
      (by show U ∈ 𝓝 (param e' (coord e' (Φ (param e a))))
          rwa [param_coord e' (q := Φ (param e a)) ha.2.2.2]) hUinj
    have hgA : AnalyticAt ℂ (fun b => v' (param e' b)) (F a) :=
      (hv'.holomorphic e' he').analyticAt (((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_preimage_target e')).mem_nhds ⟨hpos, hFa.2⟩)
    have hstrict := hgA.hasStrictDerivAt
    set T := (hstrict.hasStrictFDerivAt_equiv hd).toOpenPartialHomeomorph
      (fun b => v' (param e' b))
    have hTcoe : (T : ℂ → ℂ) = fun b => v' (param e' b) :=
      (hstrict.hasStrictFDerivAt_equiv hd).toOpenPartialHomeomorph_coe
    have hTmem : F a ∈ T.source :=
      (hstrict.hasStrictFDerivAt_equiv hd).mem_toOpenPartialHomeomorph_source
    have hcAt : ContinuousAt F a := hFc.continuousAt (hWo.mem_nhds ha)
    have hev : F =ᶠ[𝓝 a] fun b => T.symm (f (param e b)) := by
      filter_upwards [hcAt.eventually (T.open_source.mem_nhds hTmem),
        hWo.mem_nhds ha] with b hb1 hb2
      have hTF : T (F b) = f (param e b) := by
        rw [hTcoe]
        show v' (param e' (coord e' (Φ (param e b)))) = _
        rw [param_coord e' (q := Φ (param e b)) hb2.2.2.2]
        exact (hb _ hb2.2.2.1 (hin b hb2)).2
      rw [← hTF, T.left_inv hb1]
    have hTval : f (param e a) = T (F a) := by
      rw [hTcoe]
      show _ = v' (param e' (coord e' (Φ (param e a))))
      rw [param_coord e' (q := Φ (param e a)) ha.2.2.2]
      exact ((hb _ ha.2.2.1 (hin a ha)).2).symm
    have hinv : HasDerivAt T.symm (deriv (fun b => v' (param e' b)) (F a))⁻¹ (f (param e a)) := by
      rw [hTval]
      refine T.hasDerivAt_symm (T.map_source hTmem) hd ?_
      rw [T.left_inv hTmem, hTcoe]
      exact hgA.differentiableAt.hasDerivAt
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    refine hinv.differentiableAt.comp a ((hf e he).differentiableAt ?_)
    exact ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_preimage_target e)).mem_nhds ⟨ha.1, ha.2.1⟩
  -- the other coordinates are isolated
  set B := {y | y ∉ (𝓡∂ 2).boundary X' ∧ ∀ U ∈ 𝓝 y, ¬ InjOn v' U}
  have hBW : (W ∩ (fun a => Φ (param e a)) ⁻¹' B).Finite := by
    refine Finite.of_finite_image (f := fun a => Φ (param e a))
      (hv'.finite_not_injOn.subset ?_) ?_
    · rintro _ ⟨a, ha, rfl⟩
      exact ha.2
    · intro a ha b hb' hab
      have h1 := congrArg (coord e) (hinj ha.1.2.2.1 hb'.1.2.2.1 hab)
      rwa [coord_param e ⟨le_of_lt ha.1.1, ha.1.2.1⟩, coord_param e ⟨le_of_lt hb'.1.1, hb'.1.2.1⟩]
        at h1
  refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
    (hFc.continuousAt (hWo.mem_nhds hzW))).differentiableAt
  have hev : ∀ᶠ a in 𝓝[≠] z, a ∈ W ∧ a ∉ W ∩ (fun a => Φ (param e a)) ⁻¹' B :=
    (eventually_nhdsWithin_of_eventually_nhds (hWo.mem_nhds hzW)).and <| by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        ((hBW.sdiff (t := {z})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl),
        self_mem_nhdsWithin] with a ha hne h
      exact ha ⟨h, hne⟩
  filter_upwards [hev] with a ha
  refine hgood a ha.1 (by_contra fun hcon =>
    ha.2 ⟨ha.1, (hb _ ha.1.2.2.1 (hin a ha.1)).1, fun U hU hI => ?_⟩)
  exact hcon ⟨U, hU, hI⟩

end StripCover.IsStripMap
