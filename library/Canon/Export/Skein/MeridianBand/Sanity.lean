import Canon.Export.Skein.MeridianBand
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Skein.MeridianBand
import Canon.Lemmas.Skein.MeridianOperator.BandPath
import Canon.Lemmas.Skein.MeridianOperator.Existence
import Canon.Lemmas.Export.Skein.MeridianBandShift
import Canon.Skein.LocalizedSkein

/-!
# Tests of adjoining a meridian

* Every framed link outside a tube has a meridian adjoined, with one component more; the great
  circle of the 3-sphere is an example.
* A framed link is not obtained from itself in this way.
* The new points are on the boundary torus, among them a whole meridian circle, and the old link
  stays.
* An endomorphism adds a meridian exactly when it does so in this sense.
-/

noncomputable section

namespace Export.MeridianBandSanity

open scoped Manifold ContDiff
open Metric Set

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A framed link outside a tube has a meridian adjoined, with one component more. -/
theorem exists_isMeridianAdjoined (T : Knot.Tube K) (L : Skein.FramedLink (𝓡 3) K.complement)
    (hL : Disjoint (Subtype.val '' (L : Set K.complement)) T.closedTube) :
    ∃ U : Skein.FramedLink (𝓡 3) K.complement,
      IsMeridianAdjoined T 0 L U ∧ U.numComponentsB = L.numComponentsB + 1 := by
  have hπ : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
  obtain ⟨U, hU, hn⟩ := Skein.FramedLink.exists_union_meridianBand T 0 one_pos hπ L hL
  refine ⟨U, ⟨0, 1, one_pos, hπ, hL.mono_right ?_, ?_⟩, hn⟩
  · exact fun x hx => mem_iUnion.2 ⟨0, hx⟩
  · rw [zero_sub, zero_add]
    exact hU

/-- **An example**: the great circle with a meridian adjoined to the empty link. -/
theorem exists_isMeridianAdjoined_greatCircle :
    ∃ (T : Knot.Tube Knot.SphereTube.greatCircle)
      (L U : Skein.FramedLink (𝓡 3) Knot.SphereTube.greatCircle.complement),
      (L : Set Knot.SphereTube.greatCircle.complement) = ∅ ∧ IsMeridianAdjoined T 0 L U ∧
        U.numComponentsB = L.numComponentsB + 1 := by
  obtain ⟨T, hT⟩ := Skein.FramedLink.exists_tube_disjoint
    (∅ : Skein.FramedLink (𝓡 3) Knot.SphereTube.greatCircle.complement)
  obtain ⟨U, hU⟩ := exists_isMeridianAdjoined T ∅ hT
  exact ⟨T, ∅, U, Skein.FramedLink.coe_empty, hU⟩

/-- The old link stays and the new points are on the boundary torus. -/
theorem subset_and_subset_boundaryTorus {T : Knot.Tube K}
    {L U : Skein.FramedLink (𝓡 3) K.complement} (h : IsMeridianAdjoined T 0 L U) :
    Subtype.val '' (L : Set K.complement) ⊆ Subtype.val '' (U : Set K.complement) ∧
      Subtype.val '' (U : Set K.complement) ⊆
        Subtype.val '' (L : Set K.complement) ∪ T.boundaryTorus 0 := by
  obtain ⟨θ, δ, -, -, -, hU⟩ := h
  rw [hU]
  exact ⟨subset_union_left, union_subset_union_right _
    (image_mono (prod_mono (subset_univ _) subset_rfl))⟩

/-- A whole meridian circle is adjoined, and it is disjoint from the old link. -/
theorem exists_circle_subset {T : Knot.Tube K} {L U : Skein.FramedLink (𝓡 3) K.complement}
    (h : IsMeridianAdjoined T 0 L U) : ∃ θ : ℝ,
      T 0 '' ({θ} ×ˢ sphere (0 : ℂ) 1) ⊆
        Subtype.val '' (U : Set K.complement) \ Subtype.val '' (L : Set K.complement) := by
  obtain ⟨θ, δ, hδ, -, hd, hU⟩ := h
  refine ⟨θ, ?_⟩
  rintro x ⟨⟨t, w⟩, ⟨rfl, hw⟩, rfl⟩
  refine ⟨?_, fun hx => disjoint_left.1 hd hx
    ⟨(t, w), ⟨mem_univ _, sphere_subset_closedBall hw⟩, rfl⟩⟩
  rw [hU]
  exact Or.inr ⟨(t, w), ⟨⟨by linarith, by linarith⟩, hw⟩, rfl⟩

/-- **A failure**: a framed link is not itself with a meridian adjoined. -/
theorem not_isMeridianAdjoined_self (T : Knot.Tube K)
    (L : Skein.FramedLink (𝓡 3) K.complement) : ¬ IsMeridianAdjoined T 0 L L := fun h => by
  obtain ⟨θ, hθ⟩ := exists_circle_subset h
  have := hθ ⟨(θ, 1), ⟨rfl, by simp⟩, rfl⟩
  exact this.2 this.1

/-- An endomorphism of the skein module adds a meridian exactly when it sends every class to the
class with a meridian adjoined. -/
theorem isMeridianOperator_iff_forall {o : Manifold.Orientation (𝓡 3) K.complement} {R : Type*}
    [CommRing R] {A : Rˣ} (μ : Module.End R (Skein.SkeinModule o R A)) :
    Skein.IsMeridianOperator K o A μ ↔ ∀ (T : Knot.Tube K) L U, IsMeridianAdjoined T 0 L U →
      μ (Skein.SkeinModule.mk o R A L) = Skein.SkeinModule.mk o R A U := by
  refine ⟨fun h T L U => ?_, fun h T δ L L' hδ hδπ hd hU => h T L L' ?_⟩
  · rintro ⟨θ, δ, hδ, hδπ, hd, hU⟩
    exact Export.Skein.apply_mk_of_meridianBand h T θ δ L U hδ hδπ
      (hd.mono_right (iUnion_subset fun i => by rw [Subsingleton.elim i 0])) hU
  · refine ⟨0, δ, hδ, hδπ, hd.mono_right (fun x hx => mem_iUnion.2 ⟨0, hx⟩), ?_⟩
    rw [zero_sub, zero_add]
    exact hU

end Export.MeridianBandSanity

end
