/-
Lemmas only: the topology of maps of one Euler characteristic.
-/
import Canon.Lemmas.BareCurves.Exact.Simple

/-!
# Maps near a given one of the same Euler characteristic

## Main results

* `BareCurves.eventually_nearLevel_iff`: open sets of maps.
* `BareCurves.eventually_of_nearLevel`: nearly holomorphic maps near a given one.
* `BareCurves.IsMapContinuous.eventually_nearLevel`: continuous functions of maps.
* `BareCurves.Labels.IsDiscreteAt.eventually_forall_eq`: labels with finitely many values are
  locally constant.
-/

open AlgebraicTopology Manifold SkeinCount Topology
open scoped ContDiff

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type} [NormedAddCommGroup T]
  {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J : T → EndoField E X} {L : Set X} {t : T} {u : BareMap L}
  {p : T × BareMap L → Prop}

/-- Properties of the maps near `u` hold on an open set of maps. -/
theorem eventually_nearLevel_iff : (∀ᶠ q in nearLevel σ J t u, p q) ↔
    ∃ G, IsMapOpen σ J G ∧ (t, u) ∈ G ∧ ∀ q ∈ G, p q := by
  let := levelTopology σ J L
  exact mem_nhds_iff.trans
    ⟨fun ⟨G, h, hG, hu⟩ => ⟨G, hG, hu, h⟩, fun ⟨G, hG, hu, h⟩ => ⟨G, h, hG, hu⟩⟩

theorem self_of_nearLevel (h : ∀ᶠ q in nearLevel σ J t u, p q) : p (t, u) :=
  let ⟨_, _, hu, h⟩ := eventually_nearLevel_iff.1 h
  h _ hu

/-- Properties of the maps near `u` hold for the nearly holomorphic maps that tend to `u`, if these
have at least the Euler characteristic of `u`. -/
theorem eventually_of_nearLevel (h : ∀ᶠ q in nearLevel σ J t u, p q) (P : Finset u.carrier) :
    ∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) u P,
      eulerCharacteristic u.carrier ≤ eulerCharacteristic q.2.1.carrier → p (q.1, q.2.1) := by
  obtain ⟨G, hG, hu, h⟩ := eventually_nearLevel_iff.1 h
  exact (hG _ hu P).mono fun q hq hχ => h _ (hq hχ)

/-- Continuous functions of maps are continuous on the maps of one Euler characteristic. -/
theorem IsMapContinuous.eventually_nearLevel {Y : Type*} [TopologicalSpace Y]
    {f : T → BareMap L → Y} (hf : IsMapContinuous σ J L f) {p : Y → Prop}
    (h : ∀ᶠ y in 𝓝 (f t u), p y) : ∀ᶠ q in nearLevel σ J t u, p (f q.1 q.2) := by
  obtain ⟨U, hU, hUo, hu⟩ := eventually_nhds_iff.1 h
  exact eventually_nearLevel_iff.2 ⟨{q | f q.1 q.2 ∈ U}, fun q hq P =>
    ((hf q.1 q.2 P).eventually (hUo.mem_nhds hq)).mono fun _ h _ => h, hu, fun q hq => hU _ hq⟩

/-- Labels with finitely many values over a window are locally constant there. -/
theorem Labels.IsDiscreteAt.eventually_forall_eq {N n : ℕ} {a : Labels σ J L n (Fin N → ℝ)}
    {W : Fin N → Set X} {j : Fin N} (h : a.IsDiscreteAt W t u j) (hW : IsOpen (W j)) :
    ∀ᶠ q in nearLevel σ J t u, ∀ k p, q.2.toFun p ∈ W j →
      ∀ᶠ p' in 𝓝 p, a.label q.1 q.2 k p' j = a.label q.1 q.2 k p j := by
  obtain ⟨F, hF, h⟩ := h
  filter_upwards [h] with q hq k p hp
  have hc : Continuous fun p => a.label q.1 q.2 k p j :=
    (continuous_apply j).comp (a.contMDiff q.1 q.2 k).continuous
  have h1 : (F \ {a.label q.1 q.2 k p j})ᶜ ∈ 𝓝 (a.label q.1 q.2 k p j) :=
    hF.sdiff.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  filter_upwards [hc.continuousAt.eventually_mem h1,
    (hW.preimage q.2.continuous_toFun).mem_nhds hp] with p' h2 h3
  by_contra h4
  exact h2 ⟨hq k p' h3, h4⟩

end BareCurves
