import Canon.Export.Skein.ShadowDiagram
import Canon.Lemmas.Export.Skein.BracketWitness.EightDiagram
import Canon.Lemmas.Export.Skein.FramingDeformation
import Canon.Lemmas.Skein.VerticalArcParam
import Canon.Lemmas.Surface.SmoothMulticurve

/-!
# Diagrams, counts and circles of four links over the half-plane

The empty link, the flat and the twisted circle and the lifted figure eight: each has a regular
projection with a diagram and a count of half twists, any count equals the given one, and the
circles of their resolutions are counted.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Export.BracketWitness

open Skein Skein.Fibred Skein.SurfaceDiagram Diagram Real

section Translation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation I M} {p : M → F}

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- Vertical coordinates and fibre charts are the same. -/
theorem verticalChart_iff_fibreChart {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} : IsVerticalChart o p e ψ ↔ IsFibreChart o p e ψ :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩,
    fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Band germs with regular shadows which are regular give regular projections and counts. -/
theorem presented_of_germ (hp : IsSmoothlyFibred o p) {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) {L : FramedLink I M} (hL : (L : Set M) = bandSet b)
    (hg : IsRegularGerm o p b) {h : ℤ} (hh : IsHalfTwistNumber o p b h) :
    IsRegularProjection o p L b ∧ IsFramingHalfTwists o p b h := by
  have hv : IsVerticallyFibred o p := by
    simpa only [IsVerticallyFibred, IsSmoothlyFibred, IsFibred, verticalChart_iff_fibreChart]
      using hp
  have hs : HasRegularShadows o p fun i t => b i (t, 0) := by
    simpa only [HasRegularShadows, IsRegularOver, verticalChart_iff_fibreChart, mem_univ,
      forall_const] using hg.2.1
  obtain ⟨V, σ, hV, hσ, hsum⟩ := hh
  refine ⟨⟨hv, hb, hL, hs⟩, hv, fun _ => b, isFramingDeformation_of_isGermFamily
    ⟨fun i => (hb.1 i).comp (contMDiff_iff_contDiff.2 contDiff_snd), fun _ _ => hb.isBandGerm⟩,
    rfl, fun _ _ _ _ => rfl, hs,
    fun e ψ h i s => hg.2.2 e ψ (verticalChart_iff_fibreChart.1 h) i s, V, σ, fun x => ?_,
    fun x hx e ψ h => hσ x hx e ψ (verticalChart_iff_fibreChart.1 h), hsum⟩
  simpa only [IsVerticalPoint, IsVerticalAt, verticalChart_iff_fibreChart] using hV x

/-- A shadow diagram of a regular projection is the diagram of the link. -/
theorem linkDiagram_of_shadow {L : FramedLink I M} {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hr : IsRegularProjection o p L b) {D : SurfaceDiagram (∅ : Set F)}
    (hD : IsShadowDiagram o p (fun i t => b i (t, 0)) D) :
    IsLinkDiagramOver o p (fun i t => b i (t, 0)) D :=
  ⟨hr.1, isCoreSystem_of_isBandFamily hr.2.1, hr.2.2.2, hD.1,
    fun e ψ h => hD.2 e ψ (verticalChart_iff_fibreChart.1 h)⟩

/-- The diagram of a link is a shadow diagram. -/
theorem shadow_of_linkDiagram {n : ℕ} {c : Fin n → ℝ → M} {D : SurfaceDiagram (∅ : Set F)}
    (hD : IsLinkDiagramOver o p c D) : IsShadowDiagram o p c D :=
  ⟨hD.2.2.2.1, fun e ψ h => hD.2.2.2.2 e ψ (verticalChart_iff_fibreChart.2 h)⟩

end Translation

variable [T2Space (EuclideanHalfSpace 2)]

/-- A count of half twists of a band over a curve in the disc of radius `2` is unique. -/
theorem count_eq {c v : ℝ → Space} {w : ℝ}
    (hc : ∀ θ, ‖Reidemeister.shadowL (c θ)‖ ≤ 2) {a h : ℤ}
    (hg : IsRegularGerm spaceOrientation proj (bands c v w) ∧
      IsHalfTwistNumber spaceOrientation proj (bands c v w) a)
    (hh : IsFramingHalfTwists spaceOrientation proj (bands c v w) h) : h = a := by
  obtain ⟨-, G, hG, h0, hfix, -, hs, V, σ, hV, hσ, hsum⟩ := hh
  refine deformation_eq hc hg (hG.isGermFamily (by rw [h0]; exact hg.1.1.2.1)) h0 hfix
    (fun e ψ h i s => hs e ψ (verticalChart_iff_fibreChart.2 h) i s)
    ⟨V, σ, fun x => ?_, fun x hx e ψ h => hσ x hx e ψ (verticalChart_iff_fibreChart.2 h), hsum⟩
  simpa only [IsVerticalPoint, IsVerticalAt, verticalChart_iff_fibreChart] using hV x

omit [T2Space (EuclideanHalfSpace 2)] in
/-- A count of half twists of no bands is zero. -/
theorem count_empty {b : Fin 0 → ℝ × ℝ → Space} {h : ℤ}
    (hh : IsFramingHalfTwists spaceOrientation proj b h) : h = 0 := by
  obtain ⟨-, G, -, -, -, -, -, V, σ, -, -, hsum⟩ := hh
  have : IsEmpty (Fin 0 × ℝ) := inferInstance
  rw [hsum, Finset.eq_empty_of_isEmpty V, Finset.sum_empty]

/-- On the half-plane no circle of a diagram without crossings survives. -/
theorem nonTrivial_empty {D : SurfaceDiagram (∅ : Set (EuclideanHalfSpace 2))}
    (hD : D.crossings = ∅) :
    {x ∈ D.carrier | ¬ Surface.BoundsSmoothDisk (connectedComponentIn D.carrier x)} = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ hx => hx.2 (boundsSmoothDisk_component hD hx.1)

/-- A connected diagram without crossings on the half-plane is one circle bounding a disc. -/
theorem ncard_discs_one {D : SurfaceDiagram (∅ : Set (EuclideanHalfSpace 2))}
    (hD : D.crossings = ∅) (hc : IsPreconnected D.carrier) (hne : D.carrier.Nonempty) :
    {C | (∃ x ∈ D.carrier, connectedComponentIn D.carrier x = C) ∧
      Surface.BoundsSmoothDisk C}.ncard = 1 := by
  obtain ⟨x, hx⟩ := hne
  refine ncard_eq_one.2 ⟨D.carrier, Subset.antisymm ?_ ?_⟩
  · rintro C ⟨⟨y, hy, rfl⟩, -⟩
    exact hc.connectedComponentIn hy
  · rintro C rfl
    exact ⟨⟨x, hx, hc.connectedComponentIn hx⟩,
      hc.connectedComponentIn hx ▸ boundsSmoothDisk_component hD hx⟩

/-- The diagram of a band round the circle has no crossing and one circle. -/
theorem circle_diagram {v : ℝ → Space} {w : ℝ}
    (hb : IsBandFamily 𝓘(ℝ, Space) (bands circleCurve v w))
    {D : SurfaceDiagram (∅ : Set (EuclideanHalfSpace 2))}
    (hD : IsShadowDiagram spaceOrientation proj (fun i s => bands circleCurve v w i (s, 0)) D) :
    D.crossings = ∅ ∧ {C | (∃ x ∈ D.carrier, connectedComponentIn D.carrier x = C) ∧
      Surface.BoundsSmoothDisk C}.ncard = 1 := by
  have h0 : crossingSet proj (fun i s => bands circleCurve v w i (s, 0)) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro y ⟨i, j, s, s', h1, h2, hne⟩
    have h' := congrArg logChart (h1.trans h2.symm)
    simp only [logChart_proj_eq, bands_core, circleCurve, shadowL_vec] at h'
    obtain ⟨k, hk⟩ := exists_sub_eq
      (by simpa using congrArg (fun x : Plane => x 0) h')
      (by simpa using congrArg (fun x : Plane => x 1) h')
    refine hne ⟨Subsingleton.elim i j, -k, ?_⟩
    apply mul_left_cancel₀ (show 2 * π ≠ 0 by positivity)
    push_cast
    linarith
  have hcr := hD.crossings_eq_empty isSmoothlyFibred_proj (isCoreSystem_of_isBandFamily hb)
    (isRegularOver_circle hb) h0
  have hcar : D.carrier = range fun s => proj (bands circleCurve v w 0 (s, 0)) := by
    rw [hD.1]
    ext y
    exact ⟨fun ⟨i, s, h⟩ => ⟨s, by rw [← h, Subsingleton.elim i 0]⟩, fun ⟨s, h⟩ => ⟨0, s, h⟩⟩
  refine ⟨hcr, ncard_discs_one hcr ?_ (hcar ▸ range_nonempty _)⟩
  rw [hcar]
  refine isPreconnected_range (contMDiff_proj.continuous.comp ?_)
  simp only [bands_core]
  exact contDiff_data.1.continuous.comp (by fun_prop)

/-- The two resolutions of the figure eight in its crossing chart. -/
theorem exists_eight_resolution {w : ℝ}
    (hb : IsBandFamily 𝓘(ℝ, Space) (bands eightCurve eightNormal w))
    {D : SurfaceDiagram (∅ : Set (EuclideanHalfSpace 2))}
    (hD : IsShadowDiagram spaceOrientation proj
      (fun i s => bands eightCurve eightNormal w i (s, 0)) D) (b : Bool) :
    ∃ D' : SurfaceDiagram (∅ : Set (EuclideanHalfSpace 2)), D'.crossings = ∅ ∧
      (∀ q ∈ crossChart.source,
        q ∈ D'.carrier ↔ crossChart q ∈ if b then smoothingA else smoothingB) ∧
      ∀ q ∉ crossChart.source, q ∈ D'.carrier ↔ q ∈ D.carrier := by
  obtain ⟨D', h, hc⟩ := Export.exists_isResolution (s := {node}) (e := fun _ => crossChart)
    (P := fun _ => if b then smoothingA else smoothingB) (D := D)
    (fun _ _ => by split_ifs; exacts [isPicture_smoothingA, isPicture_smoothingB])
    (fun x hx => by rw [Finset.mem_singleton.1 hx]; exact eight_isCrossingChart hb hD) (by simp)
  exact ⟨D', by rw [hc, eight_crossings hb hD]; simp,
    fun q hq => (h.1 node (Finset.mem_singleton_self _) q hq).1,
    fun q hq => (h.2 q fun _ _ => hq).1⟩

/-- The flat circle, presented, with a diagram and count `0`. -/
theorem exists_flat_data : ∃ (w : ℝ) (L : FramedLink 𝓘(ℝ, Space) Space)
    (D : SurfaceDiagram (∅ : Set (EuclideanHalfSpace 2))),
    IsRegularProjection spaceOrientation proj L (bands circleCurve radial w) ∧
    IsLinkDiagramOver spaceOrientation proj (fun i t => bands circleCurve radial w i (t, 0)) D ∧
    IsFramingHalfTwists spaceOrientation proj (bands circleCurve radial w) 0 ∧
    0 < w ∧ D.crossings = ∅ ∧
    {C | (∃ x ∈ D.carrier, connectedComponentIn D.carrier x = C) ∧
      Surface.BoundsSmoothDisk C}.ncard = 1 := by
  obtain ⟨w, hw, hb, L, hL⟩ := exists_flatBands
  obtain ⟨D, hD⟩ := exists_isShadowDiagram isSmoothlyFibred_proj (isCoreSystem_of_isBandFamily hb)
    (isRegularOver_circle hb)
  obtain ⟨hr, hh⟩ := presented_of_germ isSmoothlyFibred_proj hb hL (flat_germ hw hb).1
    (flat_germ hw hb).2
  exact ⟨w, L, D, hr, linkDiagram_of_shadow hr hD, hh, hw, circle_diagram hb hD⟩

/-- The circle with one left-handed full twist, presented, with a diagram and count `-2`. -/
theorem exists_twisted_data : ∃ (w : ℝ) (L : FramedLink 𝓘(ℝ, Space) Space)
    (D : SurfaceDiagram (∅ : Set (EuclideanHalfSpace 2))),
    IsRegularProjection spaceOrientation proj L (bands circleCurve turning w) ∧
    IsLinkDiagramOver spaceOrientation proj (fun i t => bands circleCurve turning w i (t, 0)) D ∧
    IsFramingHalfTwists spaceOrientation proj (bands circleCurve turning w) (-2) ∧
    0 < w ∧ D.crossings = ∅ ∧
    {C | (∃ x ∈ D.carrier, connectedComponentIn D.carrier x = C) ∧
      Surface.BoundsSmoothDisk C}.ncard = 1 := by
  obtain ⟨w, hw, hb, L, hL⟩ := exists_twistedBands
  obtain ⟨D, hD⟩ := exists_isShadowDiagram isSmoothlyFibred_proj (isCoreSystem_of_isBandFamily hb)
    (isRegularOver_circle hb)
  obtain ⟨hr, hh⟩ := presented_of_germ isSmoothlyFibred_proj hb hL (twisted_germ hw hb).1
    (twisted_germ hw hb).2
  exact ⟨w, L, D, hr, linkDiagram_of_shadow hr hD, hh, hw, circle_diagram hb hD⟩

/-- The lifted figure eight, presented, with a diagram and count `0`. -/
theorem exists_eight_data : ∃ (w : ℝ) (L : FramedLink 𝓘(ℝ, Space) Space)
    (D : SurfaceDiagram (∅ : Set (EuclideanHalfSpace 2))),
    IsRegularProjection spaceOrientation proj L (bands eightCurve eightNormal w) ∧
    IsLinkDiagramOver spaceOrientation proj
      (fun i t => bands eightCurve eightNormal w i (t, 0)) D ∧
    IsFramingHalfTwists spaceOrientation proj (bands eightCurve eightNormal w) 0 ∧
    0 < w ∧ D.crossings = {node} := by
  obtain ⟨w, hw, hb, L, hL⟩ := exists_eightBands
  obtain ⟨D, hD⟩ := exists_isShadowDiagram isSmoothlyFibred_proj (isCoreSystem_of_isBandFamily hb)
    (isRegularOver_eight hb)
  obtain ⟨hr, hh⟩ := presented_of_germ isSmoothlyFibred_proj hb hL (eight_germ hw hb).1
    (eight_germ hw hb).2
  exact ⟨w, L, D, hr, linkDiagram_of_shadow hr hD, hh, hw, eight_crossings hb hD⟩

omit [T2Space (EuclideanHalfSpace 2)] in
/-- The state sum of the figure eight: `A δ² + A⁻¹ δ = -A³ δ`. -/
theorem eight_state_sum {R : Type*} [CommRing R] (A : Rˣ) :
    (A : R) * (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2 +
        ((A⁻¹ : Rˣ) : R) * (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) =
      -(A : R) ^ 3 * (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) := by
  have h : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  linear_combination (((A⁻¹ : Rˣ) : R) * ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) * h

end Export.BracketWitness
