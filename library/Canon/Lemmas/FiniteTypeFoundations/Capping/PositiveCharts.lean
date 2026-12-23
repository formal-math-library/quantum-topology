/-
Positive charts of an embedded cobordism.
-/
import Canon.FiniteTypeFoundations.Cobordism.Basic
import Canon.Bordism.Basic
import Canon.Lemmas.FiniteTypeFoundations.Capping.LocalSign
import Canon.Lemmas.FiniteTypeFoundations.Topology.SeamHomology

/-!
# Positive charts of an embedded cobordism

An embedding of a cobordism which makes one chart carrying the classes positive makes all such
charts positive, the interior being connected; so it is positive for one orientation at most.

## Main results

* `FiniteTypeFoundations.Cobordism.hasLocalSign_of_carries`: one positive chart decides.
* `FiniteTypeFoundations.hasLocalSign_neg_one_of_neg`: reversing the orientation changes signs.
-/

open AlgebraicTopology Set Topology TopManifold Filter DoubleModels
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

open FiniteTypeFoundations.LocalDegree

/-- Around every interior point a cobordism has a connected chart which carries the classes. -/
theorem Cobordism.exists_positive_chart {g f : ℕ} (M : Cobordism g f) {z : M.carrier}
    (hz : z ∈ manifoldInterior 3 M.carrier) :
    ∃ (B : Set Space) (k : Space → M.carrier), IsOpen B ∧ IsPreconnected B ∧ ContinuousOn k B ∧
      InjOn k B ∧ MapsTo k B (manifoldInterior 3 M.carrier) ∧ z ∈ k '' B ∧
      ∀ v ∈ B, Carries spaceClass (localClass M.orientation) k v := by
  have hM := M.isTopologicalManifold
  have := hM.t2Space
  have := regularSpace_of_manifold hM
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3)),
      z ∈ Φ.source := by
    rcases hM.exists_chart z with h | ⟨Φ, hΦ, h0⟩
    · exact h
    · exact absurd ⟨Φ, hΦ, h0⟩ hz
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 Φ.open_target _ (Φ.map_source hΦ)
  let B : Set Space := Metric.ball (Φ z) r
  have hB : IsOpen B := Metric.isOpen_ball
  have hc : ContinuousOn Φ.symm B := Φ.continuousOn_symm.mono hsub
  have hi : InjOn Φ.symm B := Φ.symm.injOn.mono hsub
  obtain ⟨hemb, hint⟩ := isOpenEmbedding_interior_of_injective hM (X := B) (fun v => by
    have : Nonempty B := ⟨v⟩
    exact ⟨hB.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, trivial⟩)
    hc.domRestrict hi.injective
  have hmaps : MapsTo Φ.symm B (manifoldInterior 3 M.carrier) := fun v hv => hint ⟨v, hv⟩
  have hzB : Φ z ∈ B := Metric.mem_ball_self hr
  rcases carries_or_carries_neg (isFamilyOn_spaceClass.mono hB (subset_univ _))
      (isFamilyOn_localClass M.orientation hM) (convex_ball _ r).isPreconnected hemb hmaps with
    h | h
  · exact ⟨B, Φ.symm, hB, (convex_ball _ r).isPreconnected, hc, hi, hmaps,
      ⟨Φ z, hzB, Φ.left_inv hΦ⟩, h⟩
  · refine ⟨reflect 3 ⁻¹' B, Φ.symm ∘ reflect 3, hB.preimage (continuous_reflect 3), ?_,
      hc.comp (continuous_reflect 3).continuousOn fun v hv => hv,
      fun a ha b hb e => reflect_injective 3 (hi ha hb e), fun v hv => hmaps hv,
      ⟨reflect 3 (Φ z), by rwa [mem_preimage, reflect_reflect], ?_⟩, fun v hv => ?_⟩
    · have e : reflect 3 ⁻¹' B = reflect 3 '' B := by
        ext v
        exact ⟨fun hv => ⟨_, hv, reflect_reflect 3 v⟩,
          fun ⟨w, hw, e⟩ => by rw [mem_preimage, ← e, reflect_reflect]; exact hw⟩
      rw [e]
      exact (convex_ball _ r).isPreconnected.image _ (continuous_reflect 3).continuousOn
    · rw [Function.comp_apply, reflect_reflect]
      exact Φ.left_inv hΦ
    · have hn := (h _ hv).neg
      rw [neg_neg] at hn
      exact (carries_spaceClass_reflect v).comp hn

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) 1 N] {o : Manifold.Orientation (𝓡 3) N}

/-- Two charts which carry the classes at one interior point have the same sign there in a
manifold into which the cobordism is mapped. -/
theorem Cobordism.hasLocalSign_congr {g f : ℕ} (M : Cobordism g f) (i : C(M.carrier, N))
    {U₁ U₂ : Set Space} {k₁ k₂ : Space → M.carrier} {q₁ q₂ : Space} (hU₁ : IsOpen U₁)
    (hc₁ : ContinuousOn k₁ U₁) (hi₁ : InjOn k₁ U₁) (hq₁ : q₁ ∈ U₁) (hU₂ : IsOpen U₂)
    (hc₂ : ContinuousOn k₂ U₂) (hi₂ : InjOn k₂ U₂) (hq₂ : q₂ ∈ U₂) (he : k₁ q₁ = k₂ q₂)
    (h₁ : Carries spaceClass (localClass M.orientation) k₁ q₁)
    (h₂ : Carries spaceClass (localClass M.orientation) k₂ q₂)
    (hs : o.HasLocalSign (i ∘ k₂) q₂ 1) : o.HasLocalSign (i ∘ k₁) q₁ 1 := by
  have hM := M.isTopologicalManifold
  have := hM.t2Space
  have := regularSpace_of_manifold hM
  obtain ⟨hemb, hint⟩ := isOpenEmbedding_interior_of_injective hM (X := U₂) (fun v => by
    have : Nonempty U₂ := ⟨v⟩
    exact ⟨hU₂.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, trivial⟩)
    hc₂.domRestrict hi₂.injective
  obtain ⟨W, T, hW, hq₁W, hTc, hTi, -, hTq, heq⟩ :=
    exists_transition hU₁ hc₁ hi₁ hq₁ hemb hq₂ he
  have hT : IsOrientationPreservingAt T q₁ :=
    isOrientationPreservingAt_of_carries_comp hW hTc hTi hq₁W
      ((isFamilyOn_localClass M.orientation hM).ne_neg (he.symm ▸ hint ⟨q₂, hq₂⟩))
      (hTq.symm ▸ h₂) h₁ heq
  exact (hasLocalSign_comp (f := i ∘ k₂) (hTq.symm ▸ hs) hT).congr
    (heq.mono fun v hv => congrArg i hv)

/-- **One positive chart decides**: if an embedding of a cobordism makes one chart positive which
carries the classes, it makes all of them positive. -/
theorem Cobordism.hasLocalSign_of_carries {g f : ℕ} (M : Cobordism g f) {i : C(M.carrier, N)}
    (hi : Function.Injective i) {U₀ : Set Space} {k₀ : Space → M.carrier} {q₀ : Space}
    (hU₀ : IsOpen U₀) (hc₀ : ContinuousOn k₀ U₀) (hi₀ : InjOn k₀ U₀) (hq₀ : q₀ ∈ U₀)
    (hm₀ : k₀ q₀ ∈ manifoldInterior 3 M.carrier)
    (h₀ : Carries spaceClass (localClass M.orientation) k₀ q₀)
    (hs₀ : o.HasLocalSign (i ∘ k₀) q₀ 1) {U : Set Space} {k : Space → M.carrier} {q : Space}
    (hU : IsOpen U) (hc : ContinuousOn k U) (hik : InjOn k U) (hq : q ∈ U)
    (hm : k q ∈ manifoldInterior 3 M.carrier)
    (h : Carries spaceClass (localClass M.orientation) k q) :
    o.HasLocalSign (i ∘ k) q 1 := by
  have := M.compactSpace
  have := M.connectedSpace
  let Good : M.carrier → Prop := fun p => ∀ (U : Set Space) (k : Space → M.carrier) (q : Space),
    IsOpen U → ContinuousOn k U → InjOn k U → q ∈ U → k q = p →
      Carries spaceClass (localClass M.orientation) k q → o.HasLocalSign (i ∘ k) q 1
  have hloc : ∀ z ∈ manifoldInterior 3 M.carrier, ∀ᶠ z' in 𝓝 z, Good z ↔ Good z' := by
    intro z hz
    obtain ⟨B, j, hB, hBc, hjc, hji, hjm, ⟨v, hv, rfl⟩, hcar⟩ := M.exists_positive_chart hz
    have hopen : IsOpen (j '' B) := by
      rw [← range_domRestrict]
      exact (isOpenEmbedding_interior_of_injective M.isTopologicalManifold (X := B) (fun w => by
        have : Nonempty B := ⟨w⟩
        exact ⟨hB.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, trivial⟩)
        hjc.domRestrict hji.injective).1.isOpen_range
    have hgood : ∀ a ∈ B, ∀ b ∈ B, Good (j a) → Good (j b) := by
      intro a ha b hb hga U' k' q' hU' hc' hi' hq' he' h'
      refine M.hasLocalSign_congr i hU' hc' hi' hq' hB hjc hji hb he' h' (hcar b hb) ?_
      exact (hga B j a hB hjc hji ha rfl (hcar a ha)).of_isPreconnected (by norm_num) hB
        (i.continuous.comp_continuousOn hjc) (hi.comp_injOn hji) hBc Subset.rfl ha hb
    filter_upwards [hopen.mem_nhds ⟨v, hv, rfl⟩] with _ ⟨b, hb, hbe⟩
    rw [← hbe]
    exact ⟨hgood v hv b hb, hgood b hb v hv⟩
  let I : Set M.carrier := manifoldInterior 3 M.carrier
  have hIc : IsPreconnected I := by
    have e : I = (boundary 3 M.carrier)ᶜ :=
      Set.ext fun x => ⟨fun hx => hx, fun hx => fun {_} => hx⟩
    rw [e]
    exact isPreconnected_compl_boundary M.isTopologicalManifold
  have : PreconnectedSpace I := Subtype.preconnectedSpace hIc
  have hlc : IsLocallyConstant fun p : I => Good p :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun p => by
      rw [nhds_subtype_eq_comap]
      exact ((hloc p p.2).comap Subtype.val).mono fun z hz => propext hz.symm
  have hgood₀ : Good (k₀ q₀) := fun U' k' q' hU' hc' hi' hq' he' h' =>
    M.hasLocalSign_congr i hU' hc' hi' hq' hU₀ hc₀ hi₀ hq₀ he' h' h₀ hs₀
  exact (hlc.apply_eq_of_preconnectedSpace ⟨k₀ q₀, hm₀⟩ ⟨k q, hm⟩).mp hgood₀
    U k q hU hc hik hq rfl h

/-- **Reversing the orientation of the target changes the sign.** -/
theorem hasLocalSign_neg_one_of_neg {f : Space → N} {y : Space}
    (h : (-o).HasLocalSign f y 1) : o.HasLocalSign f y (-1) := by
  obtain ⟨A, hA, hop⟩ := h
  refine ⟨A, Or.inr ⟨rfl, ?_⟩, hop⟩
  rcases hA with ⟨-, hA⟩ | ⟨h₁, -⟩
  · exact hA
  · norm_num at h₁

end FiniteTypeFoundations

end
