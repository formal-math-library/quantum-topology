/-
The curves near one that moves freely at its defects do so at theirs.
-/
import Canon.Lemmas.BareCurves.ChartVelocities
import Canon.Lemmas.BareCurves.Position.Compact
import Canon.Lemmas.BareCurves.Position.CompactNodes

/-!
# Curves that move freely at their defects

The defects of the curves near a given one are near its own, and so are the nodes.  So if a curve
moves freely at its defects, all curves near it do so at theirs.

## Main results

* `BareCurves.IsChart.eventually_forall_hasVelocities`: defects of the curves of a chart.
* `BareCurves.IsChart.eventually_hasVelocities_nodes`: their nodes.
-/

open Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}

namespace IsMapFamily

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {J : V → EndoField E X} {U : Set V} {w : V → S → X} {z₀ : V} (h : IsMapFamily J i U w)
  (hz : z₀ ∈ U)

include h hz

/-- If a map of a family moves freely at its defects, the maps near it do so at theirs. -/
theorem eventually_forall_hasVelocities [FiniteDimensional ℝ V] {k : ℕ}
    (hk : ∀ j < k, defects (E := E) i (w z₀) j = ∅)
    (hv : ∀ Q ∈ defects (E := E) i (w z₀) k, HasVelocities (E := E) i w z₀ Q) :
    ∀ᶠ z in 𝓝 z₀, ∀ Q ∈ defects (E := E) i (w z) k, HasVelocities (E := E) i w z Q := by
  have hE : FiniteDimensional ℝ E := .of_finrank_pos (by simp [h.finrank_eq])
  obtain ⟨T, hT, hT'⟩ := exists_isCompact_defects (h.const hz) hk
  have h1 (m : ℕ) (B : Set (Fin m)) : ∀ᶠ z in 𝓝 z₀, ∀ P ∈ T m B,
      range P ∈ defects (E := E) i (w z) k → HasVelocities (E := E) i w z (range P) := by
    refine ((hT m B).1.eventually_forall_of_forall_eventually (x₀ := z₀)
      (P := fun z P => P ∈ T m B → range P ∈ defects (E := E) i (w z) k →
        HasVelocities (E := E) i w z (range P)) fun P₀ hP₀ => ?_).mono fun _ hz P hP => hz P hP hP
    have hB (P) (hP : P ∈ T m B) (l) : P l ∈ (𝓡∂ 2).boundary S ↔ P₀ l ∈ (𝓡∂ 2).boundary S :=
      (((hT m B).2 P hP).2 l).trans (((hT m B).2 P₀ hP₀).2 l).symm
    by_cases h0 : range P₀ ∈ defects (E := E) i (w z₀) k
    · exact (eventually_hasVelocities_range h.finrank_eq h.isSmoothEmbedding h.isOpen hz
        h.contMDiffOn h.mapsTo ((hT m B).2 P₀ hP₀).1 (hv _ h0)).mono
          fun x hx hxT _ => hx fun l => (hB _ hxT l).2
    · obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1
        (eventually_range_mem_defects (h.const hz) ((hT m B).2 P₀ hP₀).1 k)
      have h2 := h.eventually_of_nearMaps hz (P := fun v => ∀ P, pb P → Injective P →
        (∀ l, P l ∈ (𝓡∂ 2).boundary S ↔ P₀ l ∈ (𝓡∂ 2).boundary S) →
          range P ∈ defects (E := E) i v k → range P₀ ∈ defects (E := E) i (w z₀) k)
            (ha.mono fun v hv P hP => hab hv hP)
      exact (h2.prod_nhds hb).mono fun x hx hxT hxd =>
        (h0 (hx.1 _ hx.2 ((hT m B).2 _ hxT).1 (hB _ hxT) hxd)).elim
  filter_upwards [hT' V J U w h z₀ hz rfl, (finite_le_nat 3).eventually_all.2 fun m _ =>
    eventually_all.2 fun B => h1 m B] with z h2 h3 Q hQ
  obtain ⟨m, hm, B, P, hP, rfl⟩ := h2 Q hQ
  exact h3 m hm B P hP hQ

/-- If a map of a family without defects moves freely at its nodes, the maps near it do so at
theirs. -/
theorem eventually_hasVelocities_nodes (hk : ∀ k, defects (E := E) i (w z₀) k = ∅)
    (hv : HasVelocities (E := E) i w z₀ (nodes i (w z₀))) :
    ∀ᶠ z in 𝓝 z₀, HasVelocities (E := E) i w z (nodes i (w z)) := by
  have hE : FiniteDimensional ℝ E := .of_finrank_pos (by simp [h.finrank_eq])
  obtain ⟨m, e, he, hen, h1⟩ := exists_range_eq_nodes (h.const hz) hk
  obtain ⟨N, hN, O, hO, hNO⟩ := mem_nhds_prod_iff.1 (eventually_hasVelocities_range h.finrank_eq
    h.isSmoothEmbedding h.isOpen hz h.contMDiffOn h.mapsTo he (hen ▸ hv))
  filter_upwards [hN, h.eventually_of_nearMaps hz (P := fun v => ∃ P ∈ O,
    (∀ l, P l ∈ (𝓡∂ 2).boundary S ↔ e l ∈ (𝓡∂ 2).boundary S) ∧ nodes i v ⊆ range P) (h1 O hO)]
    with z hzN ⟨P, hP, hPS, h2⟩ ξ c hξ hc
  obtain ⟨a, η, hη, hηb, h3⟩ := hNO (mk_mem_prod hzN hP) (fun l => (hPS l).2) ξ c hξ hc
  exact ⟨a, η, hη, hηb, fun p hp => h3 p (h2 hp)⟩

end IsMapFamily

namespace IsChart

variable [FiniteDimensional ℝ E] [IsManifold (𝓡 3) ∞ M] {P : Type} [NormedAddCommGroup P]
  [NormedSpace ℝ P] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : BareMap (range i)}
  {J' : P → u.carrier → EndoField E X} {r : ℝ} {y : V → P} {v : V → BareMap (range i)}
  {θ : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier} (h : IsChart i u J' r y v θ)
  {J : V → EndoField E X} (hw : IsMapFamily J i (ball 0 r) fun z p => (v z).toFun (θ z p))

include h hw

omit [T2Space X] in
private theorem hasVelocities_zero {Q : Set u.carrier} (hm : MovesFreely i J' 0 u.toFun Q) :
    HasVelocities (E := E) i (fun z p => (v z).toFun (θ z p)) 0 Q := by
  obtain ⟨h1, h2, h3⟩ := h.apply_zero
  exact (h.hasVelocities_iff (mem_ball_self h.pos) hw.isSmoothEmbedding).2
    (MovesFreely.of_comp h2 (by simpa [h1, h3] using hm))

/-- **If a curve moves freely at its defects**, the curves near it do so at theirs. -/
theorem eventually_forall_hasVelocities [FiniteDimensional ℝ V] {k : ℕ}
    (hk : ∀ j < k, defects (E := E) i u.toFun j = ∅)
    (hm : ∀ Q ∈ defects (E := E) i u.toFun k, MovesFreely i J' 0 u.toFun Q) :
    ∀ᶠ z in 𝓝 0, ∀ Q ∈ defects (E := E) i (fun p => (v z).toFun (θ z p)) k,
      HasVelocities (E := E) i (fun z p => (v z).toFun (θ z p)) z Q := by
  have h0 : (fun p => (v 0).toFun (θ 0 p)) = u.toFun := h.apply_zero.2.2
  exact hw.eventually_forall_hasVelocities (mem_ball_self h.pos) (by simpa [h0] using hk)
    fun Q hQ => h.hasVelocities_zero hw (hm Q (by simpa [h0] using hQ))

/-- **If a curve without defects moves freely at its nodes**, the curves near it do so at theirs. -/
theorem eventually_hasVelocities_nodes (hk : ∀ k, defects (E := E) i u.toFun k = ∅)
    (hm : MovesFreely i J' 0 u.toFun (nodes i u.toFun)) :
    ∀ᶠ z in 𝓝 0, HasVelocities (E := E) i (fun z p => (v z).toFun (θ z p)) z
      (nodes i fun p => (v z).toFun (θ z p)) := by
  have h0 : (fun p => (v 0).toFun (θ 0 p)) = u.toFun := h.apply_zero.2.2
  exact hw.eventually_hasVelocities_nodes (mem_ball_self h.pos) (by simpa [h0] using hk)
    (h.hasVelocities_zero hw (by simpa [h0] using hm))

end IsChart

end BareCurves
