/-
Lifts through a map of a compact space that is one-to-one over most of a domain.
-/
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.CuttingMap
import Mathlib.Topology.ExtendFrom

/-!
# Lifts along a cut

Let `G` be a map of a compact space and `g` a map of a domain into the image of `G`.  Over a part
`D` of the domain that is dense in it and near every point connected, let the lift be unique, and
elsewhere let there be finitely many.  Then `g` has a continuous lift: near a point the lifts over
`D` stay in one of disjoint neighbourhoods of the points over it.

## Main results

* `BorderedFloer.Gluing.exists_continuousOn_lift`: the lift.
* `BorderedFloer.Gluing.exists_continuousOn_lift_of_convex`: the case of a convex domain.
-/

open Set Filter Topology

noncomputable section

namespace BorderedFloer.Gluing

variable {E X Y : Type*} [TopologicalSpace E] [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
  [T2Space Y]

/-- **A lift along a cut.** -/
theorem exists_continuousOn_lift [RegularSpace Y] [Nonempty Y] {C D : Set E} {K : Set Y} {G : Y → X}
    {g : E → X} (hK : IsCompact K) (hG : ContinuousOn G K) (hg : ContinuousOn g C)
    (hgK : MapsTo g C (G '' K)) (hDC : D ⊆ C) (hCD : C ⊆ closure D)
    (hloc : ∀ x ∈ C, ∀ V ∈ 𝓝 x, ∃ N ∈ 𝓝 x, N ⊆ V ∧ IsPreconnected (N ∩ D))
    (huniq : ∀ x ∈ D, ∀ y ∈ K, ∀ y' ∈ K, G y = g x → G y' = g x → y = y')
    (hfin : ∀ x ∈ C, {y ∈ K | G y = g x}.Finite) :
    ∃ L : E → Y, ContinuousOn L C ∧ MapsTo L C K ∧ ∀ x ∈ C, G (L x) = g x := by
  classical
  have hL : ∀ x, ∃ y, x ∈ C → y ∈ K ∧ G y = g x := fun x => by
    by_cases hx : x ∈ C
    · obtain ⟨y, hy⟩ := hgK hx
      exact ⟨y, fun _ => hy⟩
    · exact ⟨Classical.arbitrary Y, fun h => absurd h hx⟩
  choose L₀ hL₀ using hL
  have hcont : ContinuousOn L₀ D := fun x hx =>
    Canon.tendsto_of_unique_fibre hK
      (eventually_nhdsWithin_of_forall fun z hz => (hL₀ z (hDC hz)).1) hG
      (((hg.mono hDC) x hx).congr' (eventually_nhdsWithin_of_forall fun z hz =>
        (hL₀ z (hDC hz)).2.symm) |>.trans (by rw [(hL₀ x (hDC hx)).2]))
      fun z hz e => huniq x hx z hz _ (hL₀ x (hDC hx)).1 (e.trans (hL₀ x (hDC hx)).2)
        (hL₀ x (hDC hx)).2
  -- at every point of the domain the lifts over the dense part converge
  have hlim : ∀ x ∈ C, ∃ y, y ∈ K ∧ G y = g x ∧ Tendsto L₀ (𝓝[D] x) (𝓝 y) := by
    intro x hx
    obtain ⟨O, hO, hOd⟩ := (hfin x hx).t2_separation
    set W : Set Y := ⋃ y ∈ {y ∈ K | G y = g x}, O y with hW
    have hWo : IsOpen W := isOpen_biUnion fun y _ => (hO y).2
    have hKW : IsCompact (G '' (K \ W)) :=
      (hK.diff hWo).image_of_continuousOn (hG.mono sdiff_subset)
    have hxW : g x ∈ (G '' (K \ W))ᶜ := by
      rintro ⟨y, ⟨hy, hyW⟩, he⟩
      exact hyW (mem_biUnion (show y ∈ {y ∈ K | G y = g x} from ⟨hy, he⟩) (hO y).1)
    obtain ⟨V, hV, hVC⟩ : ∃ V ∈ 𝓝 x, ∀ z ∈ V ∩ C, g z ∈ (G '' (K \ W))ᶜ := by
      obtain ⟨V, hV, hVC⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
        ((hg x hx).preimage_mem_nhdsWithin (hKW.isClosed.isOpen_compl.mem_nhds hxW))
      exact ⟨V, hV, hVC⟩
    obtain ⟨N, hN, hNV, hNc⟩ := hloc x hx V hV
    have hsub : L₀ '' (N ∩ D) ⊆ W := by
      rintro _ ⟨z, hz, rfl⟩
      by_contra hzW
      exact hVC z ⟨hNV hz.1, hDC hz.2⟩
        ⟨L₀ z, ⟨(hL₀ z (hDC hz.2)).1, hzW⟩, (hL₀ z (hDC hz.2)).2⟩
    obtain ⟨z₀, hz₀⟩ : (N ∩ D).Nonempty := mem_closure_iff_nhds.1 (hCD hx) N hN
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hsub ⟨z₀, hz₀, rfl⟩)
    set W' : Set Y := ⋃ y' ∈ {y' | y' ∈ K ∧ G y' = g x ∧ y' ≠ y}, O y'
    have hone : L₀ '' (N ∩ D) ⊆ O y := by
      refine (hNc.image L₀ (hcont.mono inter_subset_right)).subset_left_of_subset_union (hO y).2
        (v := W') (isOpen_biUnion fun y' _ => (hO y').2) ?_ ?_
        ⟨_, ⟨z₀, hz₀, rfl⟩, hzy⟩
      · refine disjoint_left.2 fun w hw hw' => ?_
        obtain ⟨y', ⟨hy', he', hne⟩, hwy⟩ := mem_iUnion₂.1 hw'
        exact disjoint_left.1 (hOd hy ⟨hy', he'⟩ hne.symm) hw hwy
      · intro w hw
        obtain ⟨y', hy', hwy⟩ := mem_iUnion₂.1 (hsub hw)
        rcases eq_or_ne y' y with rfl | hne
        · exact .inl hwy
        · exact .inr (mem_biUnion (show y' ∈ {y' | y' ∈ K ∧ G y' = g x ∧ y' ≠ y} from
            ⟨hy'.1, hy'.2, hne⟩) hwy)
    refine ⟨y, hy.1, hy.2, ?_⟩
    refine Canon.tendsto_of_unique_fibre (hK.inter_right (isClosed_closure (s := O y))) ?_
      (hG.mono inter_subset_left) ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds hN, self_mem_nhdsWithin] with z hzN hzD
      exact ⟨(hL₀ z (hDC hzD)).1, subset_closure (hone ⟨z, ⟨hzN, hzD⟩, rfl⟩)⟩
    · rw [hy.2]
      exact ((hg x hx).mono_left (nhdsWithin_mono x hDC)).congr'
        (eventually_nhdsWithin_of_forall fun z hz => (hL₀ z (hDC hz)).2.symm)
    · rintro z ⟨hzK, hzO⟩ he
      by_contra hne
      obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hzO (O z) (hO z).2 (hO z).1
      exact disjoint_left.1 (hOd ⟨hzK, he.trans hy.2⟩ hy hne) hw hw'
  refine ⟨extendFrom D L₀, continuousOn_extendFrom hCD fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · obtain ⟨y, -, -, h⟩ := hlim x hx
    exact ⟨y, h⟩
  all_goals
    obtain ⟨y, hy, he, h⟩ := hlim x hx
    rw [extendFrom_eq (hCD hx) h]
    first | exact hy | exact he

/-- Lifts along a cut over a convex domain. -/
theorem exists_continuousOn_lift_of_convex {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [RegularSpace Y] [Nonempty Y] {C D : Set V} (hD : Convex ℝ D) {K : Set Y} {G : Y → X}
    {g : V → X}
    (hK : IsCompact K) (hG : ContinuousOn G K) (hg : ContinuousOn g C)
    (hgK : MapsTo g C (G '' K)) (hDC : D ⊆ C) (hCD : C ⊆ closure D)
    (huniq : ∀ x ∈ D, ∀ y ∈ K, ∀ y' ∈ K, G y = g x → G y' = g x → y = y')
    (hfin : ∀ x ∈ C, {y ∈ K | G y = g x}.Finite) :
    ∃ L : V → Y, ContinuousOn L C ∧ MapsTo L C K ∧ ∀ x ∈ C, G (L x) = g x := by
  refine exists_continuousOn_lift hK hG hg hgK hDC hCD (fun x _ W hW => ?_) huniq hfin
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 hW
  exact ⟨Metric.ball x ε, Metric.ball_mem_nhds x hε, hεW,
    ((convex_ball x ε).inter hD).isPreconnected⟩

end BorderedFloer.Gluing
