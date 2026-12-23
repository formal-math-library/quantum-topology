/-
A curve carried to another source by a homeomorphism.
-/
import Canon.Lemmas.BorderedFloer.CurveLocalDegree
import Canon.Lemmas.RiemannSurface.Similarity.Composition
import Canon.Lemmas.BorderedFloer.Strips.Source.Lift

/-!
# Chords on another source

A partial homeomorphism of sources over the strip is biholomorphic in coordinates and carries
chords to chords.

## Main results

* `BorderedFloer.Strips.HasChord.comp_openPartialHomeomorph`: the chords are carried along.
* `BorderedFloer.Strips.exists_localChange`: a partial homeomorphism over the strip in coordinates.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer StripCover DiscBranchedCover EuclideanHalfSpace

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X X' : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X']

/-- The chord at a point is that at its image under a partial homeomorphism respecting the
boundary. -/
theorem HasChord.comp_openPartialHomeomorph {u' : X' → H.Surface} {u : X → H.Surface}
    (Φ : OpenPartialHomeomorph X X')
    (hb : ∀ r ∈ Φ.source, Φ r ∈ (𝓡∂ 2).boundary X' ↔ r ∈ (𝓡∂ 2).boundary X)
    (hu : EqOn u (u' ∘ Φ) Φ.source) {q : X} (hq : q ∈ Φ.source)
    {c : Fin (4 * k) × Fin (4 * k)} (h : H.HasChord u' (Φ q) c) : H.HasChord u q c := by
  obtain ⟨hc, U, hU, θ, hθc, hθ, hθb⟩ := h
  have hpre : MapsTo Φ ((Φ.source ∩ Φ ⁻¹' U) \ {q}) (U \ {Φ q}) := fun r hr =>
    ⟨hr.1.2, fun h => hr.2 (Φ.injOn hr.1.1 hq h)⟩
  refine ⟨hc, Φ.source ∩ Φ ⁻¹' U, inter_mem (Φ.open_source.mem_nhds hq)
    ((Φ.continuousAt hq).preimage_mem_nhds hU), θ ∘ Φ,
    hθc.comp (Φ.continuousOn.mono fun r hr => hr.1.1) hpre, fun r hr => ?_, fun U' hU' a ha => ?_⟩
  · rw [hu hr.1.1]
    exact hθ (Φ r) (hpre hr)
  obtain ⟨r', ⟨⟨⟨hr1, hr2⟩, hr3⟩, hr4⟩, hr5⟩ := hθb (Φ '' (Φ.source ∩ U'))
    (by rw [← Φ.map_nhds_eq hq]; exact image_mem_map (inter_mem (Φ.open_source.mem_nhds hq) hU'))
    a ha
  obtain ⟨r, ⟨hrs, hrU'⟩, rfl⟩ := hr1
  exact ⟨r, ⟨⟨⟨hrU', hrs, hr2⟩, (hb r hrs).1 hr3⟩, fun h => hr4 (congrArg Φ h)⟩, hr5⟩

variable {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
  {Pm' Pp' E' : Set X'} {u' : X' → H.Surface} {v : X → ℂ} {v' : X' → ℂ}

/-- Near a point inside a partial homeomorphism over the strip is, in coordinates, a holomorphic
change
with non-zero derivative. -/
theorem exists_localChange [BorderedRiemannSurface X] [CompactSpace X] [BorderedRiemannSurface X']
    [CompactSpace X'] (hv : IsStripMap v Pm Pp) (hv' : IsStripMap v' Pm' Pp')
    (Φ : OpenPartialHomeomorph X X')
    (hb : ∀ r ∈ Φ.source, Φ r ∈ (𝓡∂ 2).boundary X' ↔ r ∈ (𝓡∂ 2).boundary X)
    (hval : ∀ r ∈ Φ.source, r ∉ (𝓡∂ 2).boundary X → v' (Φ r) = v r)
    {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X) {z : ℂ} (hz : 0 < z.im)
    (hzt : ofComplex z ∈ e.target) (hzs₀ : param e z ∈ Φ.source) :
    ∃ e' ∈ atlas (EuclideanHalfSpace 2) X', ∃ (G : ℂ → ℂ) (t : Set ℂ), IsOpen t ∧ z ∈ t ∧
      DifferentiableOn ℂ G t ∧ deriv G z ≠ 0 ∧ ∀ a ∈ t,
        (0 < a.im ∧ ofComplex a ∈ e.target ∧ param e a ∈ Φ.source) ∧
        (0 < (G a).im ∧ ofComplex (G a) ∈ e'.target) ∧ Φ (param e a) = param e' (G a) := by
  set e' := chartAt (EuclideanHalfSpace 2) (Φ (param e z))
  have he' : e' ∈ atlas (EuclideanHalfSpace 2) X' := chart_mem_atlas _ _
  set G := fun a => coord e' (Φ (param e a))
  set t := {a : ℂ | 0 < a.im} ∩
    (ofComplex ⁻¹' e.target ∩ param e ⁻¹' (Φ.source ∩ Φ ⁻¹' e'.source))
  have ht : IsOpen t := (isOpen_lt continuous_const Complex.continuous_im).inter
    ((continuousOn_param e).isOpen_inter_preimage (isOpen_preimage_target e)
      (Φ.isOpen_inter_preimage e'.open_source))
  have hzs : z ∈ t := ⟨hz, hzt, hzs₀, mem_chart_source _ _⟩
  have hint : ∀ a ∈ t, param e a ∉ (𝓡∂ 2).boundary X := fun a ha h => by
    have h1 := (coord_im_eq_zero_iff he (param_mem_source e ⟨le_of_lt ha.1, ha.2.1⟩)).2 h
    rw [coord_param e ⟨le_of_lt ha.1, ha.2.1⟩] at h1
    exact (show (0 : ℝ) < a.im from ha.1).ne' h1
  have hGm : ∀ a ∈ t, 0 < (G a).im ∧ ofComplex (G a) ∈ e'.target := fun a ha =>
    ⟨(coord_im_nonneg e' _).lt_of_ne' fun h => hint a ha
      ((hb _ ha.2.2.1).1 ((coord_im_eq_zero_iff he' ha.2.2.2).1 h)),
      (coord_mem_half e' ha.2.2.2).2⟩
  have hGd : ∀ a ∈ t, DifferentiableAt ℂ G a := fun a ha =>
    hv'.differentiableAt_lift hv.holomorphic Φ.open_source Φ.continuousOn Φ.injOn
      (fun p hps hp => ⟨fun h => hp ((hb p hps).1 h), hval p hps hp⟩) he he' ha.1 ha.2.1 ha.2.2.1
      ha.2.2.2
  -- the inverse is holomorphic as well
  have hpG : param e' (G z) = Φ (param e z) := param_coord e' hzs.2.2.2
  have hF : DifferentiableAt ℂ (fun b => coord e (Φ.symm (param e' b))) (G z) := by
    refine hv.differentiableAt_lift hv'.holomorphic Φ.open_target Φ.continuousOn_symm
      Φ.symm.injOn (fun p hps hp => ?_) he' he (hGm z hzs).1 (hGm z hzs).2 ?_ ?_
    · have hps' : Φ.symm p ∈ Φ.source := Φ.map_target hps
      have hp' : Φ.symm p ∉ (𝓡∂ 2).boundary X := fun h => hp (by
        simpa [Φ.right_inv hps] using (hb _ hps').2 h)
      exact ⟨hp', by rw [← hval _ hps' hp', Φ.right_inv hps]⟩
    · rw [hpG]
      exact Φ.map_source hzs₀
    · rw [hpG, Φ.left_inv hzs₀]
      exact param_mem_source e ⟨hz.le, hzt⟩
  refine ⟨e', he', G, t, ht, hzs, fun a ha => (hGd a ha).differentiableWithinAt, fun h0 => ?_,
    fun a ha => ⟨⟨ha.1, ha.2.1, ha.2.2.1⟩, hGm a ha, (param_coord e' ha.2.2.2).symm⟩⟩
  have hev : ((fun b => coord e (Φ.symm (param e' b))) ∘ G) =ᶠ[𝓝 z] id := by
    filter_upwards [ht.mem_nhds hzs] with a ha
    show coord e (Φ.symm (param e' (coord e' (Φ (param e a))))) = a
    rw [param_coord e' (q := Φ (param e a)) ha.2.2.2, Φ.left_inv ha.2.2.1,
      coord_param e ⟨le_of_lt ha.1, ha.2.1⟩]
  have h1 := (hF.hasDerivAt.comp z (hGd z hzs).hasDerivAt).congr_of_eventuallyEq hev.symm
  rw [h0, mul_zero] at h1
  exact one_ne_zero ((hasDerivAt_id z).unique h1)

end BorderedFloer.Strips
