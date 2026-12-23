/-
Curves of a bordered diagram under homeomorphisms of their decorated sources.
-/
import Canon.BorderedFloer.HolomorphicCurves
import Canon.Lemmas.BorderedFloer.CurveImage.Holomorphic
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph

/-!
# Curves and the topological type of their source

A homeomorphism of decorated sources that respects the punctures, their labels and their chords
carries the curves with one source to those with the other, for the complex structure pulled back
along it.  So a moduli space depends only on the topological type of its source.

## Main results

* `Homeomorph.borderedRiemannSurface_pullback`: the pulled back complex structure.
* `BorderedFloer.AnalyticBorderedDiagram.IsCurve.comp_homeomorph`: the pulled back curve.
* `BorderedFloer.AnalyticBorderedDiagram.sourceModuliSpace_eq_of_homeomorph`: the moduli spaces
  agree.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer EuclideanHalfSpace

noncomputable section

/-- Charts pulled back along a homeomorphism make a Riemann surface with boundary. -/
theorem Homeomorph.borderedRiemannSurface_pullback {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X]
    (Φ : Y ≃ₜ X) : @BorderedRiemannSurface Y _ Φ.chartedSpacePullback := by
  let _ := Φ.chartedSpacePullback (H := EuclideanHalfSpace 2)
  refine { toIsManifold := Φ.isManifold_pullback (𝓡∂ 2) ∞, toT2Space := Φ.symm.t2Space,
           isHolomorphicInside := ?_ }
  rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩
  convert BorderedRiemannSurface.isHolomorphicInside c hc c' hc' using 1
  · funext z
    simp
  · ext z
    simp

namespace BorderedFloer.AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- A limiting chord pulled back along a homeomorphism. -/
theorem HasChord.comp_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 2) X] (Φ : Y ≃ₜ X) {u : X → H.Surface} {q : Y}
    {c : Fin (4 * k) × Fin (4 * k)} (h : H.HasChord u (Φ q) c) :
    letI := Φ.chartedSpacePullback (H := EuclideanHalfSpace 2)
    H.HasChord (u ∘ Φ) q c := by
  let _ := Φ.chartedSpacePullback (H := EuclideanHalfSpace 2)
  obtain ⟨hc, U, hU, θ, hθ, h1, h2⟩ := h
  refine ⟨hc, Φ ⁻¹' U, Φ.continuous.continuousAt.preimage_mem_nhds hU, θ ∘ Φ,
    hθ.comp Φ.continuous.continuousOn fun r hr => ⟨hr.1, fun e => hr.2 (Φ.injective e)⟩,
    fun r hr => h1 _ ⟨hr.1, fun e => hr.2 (Φ.injective e)⟩, fun U' hU' a ha => ?_⟩
  obtain ⟨r, ⟨⟨⟨hr', hrU⟩, hb⟩, hrq⟩, hra⟩ := h2 (Φ.symm ⁻¹' U')
    (Φ.symm.continuous.continuousAt.preimage_mem_nhds (by rwa [Φ.symm_apply_apply])) a ha
  refine ⟨Φ.symm r, ⟨⟨⟨hr', by rwa [mem_preimage, Φ.apply_symm_apply]⟩, ?_⟩, fun e => hrq ?_⟩, ?_⟩
  · show (𝓡∂ 2).IsBoundaryPoint (Φ (Φ.symm r))
    rwa [Φ.apply_symm_apply]
  · rw [mem_singleton_iff, ← mem_singleton_iff.1 e, Φ.apply_symm_apply]
  · rwa [Function.comp_apply, Φ.apply_symm_apply]

variable {J : H.admissibleStructures} {S S' : DecoratedSource k}

/-- **The pulled back curve.** -/
theorem IsCurve.comp_homeomorph [ChartedSpace (EuclideanHalfSpace 2) S.Surface]
    {u : S.Surface → H.Surface} {v : S.Surface → ℂ} (h : H.IsCurve J S u v)
    (Φ : S'.Surface ≃ₜ S.Surface) (hm : Φ ⁻¹' S.minus = S'.minus) (hp : Φ ⁻¹' S.plus = S'.plus)
    (he : Φ ⁻¹' S.east = S'.east)
    (hc : ∀ (q : S'.east) (r : S.east), Φ q = r → S'.chord q = S.chord r) :
    letI := Φ.chartedSpacePullback (H := EuclideanHalfSpace 2)
    H.IsCurve J S' (u ∘ Φ) (v ∘ Φ) := by
  let _ := Φ.chartedSpacePullback (H := EuclideanHalfSpace 2)
  have := h.source.1
  have hP : ∀ q, q ∈ S'.minus ∪ S'.plus ↔ Φ q ∈ S.minus ∪ S.plus := fun q => by
    rw [← hm, ← hp]; rfl
  have hPE : ∀ q, q ∈ S'.minus ∪ S'.plus ∪ S'.east ↔ Φ q ∈ S.minus ∪ S.plus ∪ S.east := fun q => by
    rw [← hm, ← hp, ← he]; rfl
  have huniq : ∀ {p : S.Surface → Prop}, (∃! q, p q) → ∃! q, p (Φ q) := fun ⟨q, hq, hu⟩ =>
    ⟨Φ.symm q, by simpa using hq, fun r hr => by rw [← hu _ hr, Φ.symm_apply_apply]⟩
  have hnear : ∀ q, Tendsto Φ (𝓝[≠] q) (𝓝[≠] (Φ q)) := fun q =>
    tendsto_nhdsWithin_iff.2 ⟨Φ.continuous.continuousAt.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun r hr e => hr (Φ.injective e)⟩
  exact {
    source := ⟨Φ.borderedRiemannSurface_pullback, fun q hq => h.source.2 ((hPE q).1 hq)⟩
    holomorphic := by
      refine ⟨fun q hq => ?_, ?_⟩
      · obtain ⟨h1, h2⟩ := h.holomorphic.1 _ fun e => hq ((hPE q).2 e)
        have hΦ := Φ.contMDiff_pullback (𝓡∂ 2) ∞ q
        exact ⟨h1.comp q hΦ, h2.comp q hΦ⟩
      · rintro _ ⟨c, hc, rfl⟩ U W z hz ht
        have key : ∀ {T : Type} (f : S.Surface → T),
            (f ∘ Φ) ∘ (Φ.toOpenPartialHomeomorph.trans c).symm ∘ ofComplex =
              f ∘ c.symm ∘ ofComplex := fun f => funext fun w => by simp
        have hU : U = u ∘ c.symm ∘ ofComplex := key u
        have hW : W = v ∘ c.symm ∘ ofComplex := key v
        rw [hU, hW]
        exact h.holomorphic.2 c hc z hz (by simpa using ht)
    strip := fun q hq => h.strip _ fun e => hq ((hP q).2 e)
    boundary := fun q hq => h.boundary _ ⟨hq.1, fun e => hq.2 ((hPE q).2 e)⟩
    continuous := ⟨h.continuous.1.comp Φ.continuous, fun q hq =>
      (h.continuous.2 _ (by rwa [← he] at hq)).comp Φ.continuous.continuousAt⟩
    eq_puncture_iff := fun q => (h.eq_puncture_iff _).trans (by rw [← he]; rfl)
    branchedCover := by
      refine ⟨fun q c => ?_, ?_⟩
      · obtain ⟨r, ⟨hr, hrP⟩, hrc⟩ := h.branchedCover.1 (Φ q) c
        have hr' := Φ.symm.continuous.mapsTo_connectedComponent _ hr
        rw [Φ.symm_apply_apply] at hr'
        refine ⟨Φ.symm r, ⟨hr', fun e => hrP ?_⟩, ?_⟩
        · simpa using (hP _).1 e
        · simpa using hrc
      · obtain ⟨B, hB, hw⟩ := h.branchedCover.2
        refine ⟨B, hB, fun w hw1 hw2 => ?_⟩
        rw [← hw w hw1 hw2, ← ncard_preimage_of_injective_subset_range Φ.injective
          fun q _ => Φ.surjective q]
        exact congrArg ncard (ext fun q => and_congr_left' (not_congr (hP q)))
    tendsto := ⟨fun q hq => (h.tendsto.1 _ (by rwa [← hm] at hq)).comp (hnear q),
      fun q hq => (h.tendsto.2 _ (by rwa [← hp] at hq)).comp (hnear q)⟩
    hasChord := fun q => by
      have hq : Φ q ∈ S.east := he.symm.subset q.2
      rw [hc q ⟨_, hq⟩ rfl]
      exact (h.hasChord ⟨_, hq⟩).comp_homeomorph Φ
    avoids := fun q => h.avoids _
    monotone := fun t => by
      simp only [hP]
      exact ⟨fun j => huniq ((h.monotone t).1 j), fun i => huniq ((h.monotone t).2 i)⟩ }

/-- **The topological type of the source.**  Sources of the same topological type, with the same
labels, chords and ordered partition, have the same moduli space. -/
theorem sourceModuliSpace_eq_of_homeomorph {S S' : DecoratedSource k}
    {x y : H.GeneralizedGenerator} {n : H.Surface → ℤ}
    (Φ : S'.Surface ≃ₜ S.Surface) (hm : Φ ⁻¹' S.minus = S'.minus) (hp : Φ ⁻¹' S.plus = S'.plus)
    (he : Φ ⁻¹' S.east = S'.east)
    (hc : ∀ (q : S'.east) (r : S.east), Φ q = r → S'.chord q = S.chord r) {m : ℕ}
    {P : S.east → Fin m} {P' : S'.east → Fin m}
    (hP : ∀ (q : S'.east) (r : S.east), Φ q = r → P' q = P r) :
    H.sourceModuliSpace J x y n S P = H.sourceModuliSpace J x y n S' P' := by
  have key : ∀ {S S' : DecoratedSource k} (Φ : S'.Surface ≃ₜ S.Surface),
      Φ ⁻¹' S.minus = S'.minus → Φ ⁻¹' S.plus = S'.plus → Φ ⁻¹' S.east = S'.east →
      (∀ (q : S'.east) (r : S.east), Φ q = r → S'.chord q = S.chord r) →
      ∀ {P : S.east → Fin m} {P' : S'.east → Fin m},
        (∀ (q : S'.east) (r : S.east), Φ q = r → P' q = P r) →
          H.sourceModuliSpace J x y n S P ⊆ H.sourceModuliSpace J x y n S' P' := by
    rintro S S' Φ hm hp he hc P P' hP _ ⟨hsurj, _, u, v, h, hx, hy, hn, hPv, rfl⟩
    have hE : ∀ q : S'.east, Φ q ∈ S.east := fun q => he.symm.subset q.2
    have hbij : ∀ {A : Set S.Surface}, BijOn Φ (Φ ⁻¹' A) A := fun {A} =>
      ⟨fun q hq => hq, Φ.injective.injOn, fun r hr => ⟨Φ.symm r, by simpa using hr, by simp⟩⟩
    have himg : ∀ A : Set S.Surface, Φ.symm '' A = Φ ⁻¹' A := Φ.symm.image_eq_preimage_symm
    refine ⟨fun i => ?_, Φ.chartedSpacePullback, u ∘ Φ, v ∘ Φ, h.comp_homeomorph Φ hm hp he hc,
      hx.comp (hm ▸ hbij), hy.comp (hp ▸ hbij),
      (isDomain_iff_of_homeomorph Φ (fun _ => rfl) n).2 hn, fun q r => ?_,
      Quot.sound ⟨Φ.symm, 0, ⟨?_, ?_, ?_⟩, fun q r e => hc r q ?_, fun q => ?_, fun q _ => ?_⟩⟩
    · obtain ⟨r, hr⟩ := hsurj i
      have hr' : Φ.symm r ∈ S'.east := by
        rw [← he, mem_preimage, Φ.apply_symm_apply]
        exact r.2
      exact ⟨⟨_, hr'⟩, (hP _ r (Φ.apply_symm_apply r)).trans hr⟩
    · rw [hP q ⟨_, hE q⟩ rfl, hP r ⟨_, hE r⟩ rfl]
      exact hPv _ _
    · exact (himg _).trans hm
    · exact (himg _).trans hp
    · exact (himg _).trans he
    · rw [← e, Φ.apply_symm_apply]
    · exact congrArg u (Φ.apply_symm_apply q)
    · simp
  have hsymm : ∀ {A : Set S.Surface} {A' : Set S'.Surface}, Φ ⁻¹' A = A' → Φ.symm ⁻¹' A' = A := by
    rintro A _ rfl
    ext q
    simp
  exact Subset.antisymm (key Φ hm hp he hc hP) (key Φ.symm (hsymm hm) (hsymm hp) (hsymm he)
    (fun q r e => (hc r q (by rw [← e, Φ.apply_symm_apply])).symm)
    fun q r e => (hP r q (by rw [← e, Φ.apply_symm_apply])).symm)

end BorderedFloer.AnalyticBorderedDiagram
