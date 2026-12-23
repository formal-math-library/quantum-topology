/-
Limits of homeomorphisms that nearly commute with maps that have totally disconnected fibres.
-/
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Separation.Profinite

/-!
# Limits of homeomorphisms over maps with totally disconnected fibres

Let `v` and `u` be maps of compact spaces with totally disconnected fibres.  Homeomorphisms `φ n`
for which `u ∘ φ n` tends to `v` have a limit `e`, a homeomorphism with `u ∘ e = v`.

## Main results

* `BareCurves.exists_continuous_limit`: the same for continuous maps.
* `BareCurves.exists_homeomorph_of_eventually_dist_lt`: the limit is a homeomorphism.
-/

open Filter Metric Set Topology

namespace BareCurves

/-- A point of a totally disconnected compact set has a neighbourhood in the set that is closed. -/
private theorem exists_isOpen_of_isTotallyDisconnected {T : Type*} [TopologicalSpace T] [T2Space T]
    {F W : Set T} (hF : IsCompact F) (hF' : IsTotallyDisconnected F) (hW : IsOpen W) {t : T}
    (htF : t ∈ F) (htW : t ∈ W) : ∃ W₁ W₂, IsOpen W₁ ∧ IsOpen W₂ ∧ t ∈ W₁ ∧ F ⊆ W₁ ∩ W ∪ W₂ ∧
      Disjoint W₁ W₂ := by
  have := isCompact_iff_compactSpace.1 hF
  have := totallyDisconnectedSpace_subtype_iff.2 hF'
  obtain ⟨A, hA, htA, hAW⟩ := compact_exists_isClopen_in_isOpen (x := (⟨t, htF⟩ : F))
    (hW.preimage continuous_subtype_val) htW
  obtain ⟨W₁, W₂, h₁, h₂, h₃, h₄, h⟩ := SeparatedNhds.of_isCompact_isCompact
    (hA.1.isCompact.image continuous_subtype_val)
    (hA.compl.1.isCompact.image continuous_subtype_val)
    ((disjoint_image_iff Subtype.val_injective).2 disjoint_compl_right)
  refine ⟨W₁, W₂, h₁, h₂, h₃ ⟨_, htA, rfl⟩, fun s hs => ?_, h⟩
  by_cases hsA : (⟨s, hs⟩ : F) ∈ A
  · exact .inl ⟨h₃ ⟨_, hsA, rfl⟩, hAW hsA⟩
  · exact .inr (h₄ ⟨_, hsA, rfl⟩)

variable {S T Y ι : Type*} [TopologicalSpace S] [LocallyConnectedSpace S] [TopologicalSpace T]
  [CompactSpace T] [T2Space T] [MetricSpace Y] {v : S → Y} {u : T → Y} (l : Ultrafilter ι)

/-- **Limits of continuous maps** `φ n` for which `u ∘ φ n` tends to `v`. -/
theorem exists_continuous_limit (hv : Continuous v) (hu : Continuous u)
    (hf : ∀ y, IsTotallyDisconnected (u ⁻¹' {y})) {φ : ι → S → T} (hφ : ∀ n, Continuous (φ n))
    (h : ∀ ε > 0, ∀ᶠ n in l, ∀ p, dist (v p) (u (φ n p)) < ε) :
    ∃ e : S → T, Continuous e ∧ (∀ p, u (e p) = v p) ∧
      ∀ p, Tendsto (fun x : ι × S => φ x.1 x.2) (l ×ˢ 𝓝 p) (𝓝 (e p)) := by
  have h1 (p : S) : ∃ t : T, Tendsto (fun n => φ n p) l (𝓝 t) := by
    obtain ⟨t, -, ht⟩ := isCompact_univ.ultrafilter_le_nhds (l.map fun n => φ n p) (by simp)
    exact ⟨t, ht⟩
  choose e he using h1
  have hue (p : S) : u (e p) = v p := by
    refine tendsto_nhds_unique ((hu.tendsto _).comp (he p)) (Metric.tendsto_nhds.2 fun ε hε => ?_)
    filter_upwards [h ε hε] with n hn
    rw [dist_comm]
    exact hn p
  have key (p : S) : Tendsto (fun x : ι × S => φ x.1 x.2) (l ×ˢ 𝓝 p) (𝓝 (e p)) := by
    refine tendsto_nhds.2 fun W hW hpW => ?_
    obtain ⟨W₁, W₂, hW₁, hW₂, h1, h2, h12⟩ := exists_isOpen_of_isTotallyDisconnected
      (isClosed_singleton.preimage hu).isCompact (hf (v p)) hW (hue p) hpW
    have hC : IsClosed ((W₁ ∩ W) ∪ W₂)ᶜ := ((hW₁.inter hW).union hW₂).isClosed_compl
    have hvC : v p ∉ u '' ((W₁ ∩ W) ∪ W₂)ᶜ := by
      rintro ⟨t, ht, htp⟩
      exact ht (h2 htp)
    obtain ⟨δ, hδ, hδC⟩ := Metric.isOpen_iff.1 (hC.isCompact.image hu).isClosed.isOpen_compl _ hvC
    obtain ⟨D, hD, hpD, hDc, hDv⟩ : ∃ D : Set S, D ∈ 𝓝 p ∧ p ∈ D ∧ IsPreconnected D ∧
        ∀ q ∈ D, dist (v q) (v p) < δ / 2 := by
      obtain ⟨D, ⟨hD, hpD, hDc⟩, hDv⟩ := (LocallyConnectedSpace.open_connected_basis p).mem_iff.1
        (hv.continuousAt (Metric.ball_mem_nhds (v p) (half_pos hδ)))
      exact ⟨D, hD.mem_nhds hpD, hpD, hDc.isPreconnected, fun q hq => hDv hq⟩
    have h3 : ∀ᶠ n in l, φ n p ∈ W₁ ∩ W :=
      (he p).eventually ((hW₁.inter hW).mem_nhds ⟨h1, hpW⟩)
    filter_upwards [prod_mem_prod (h3.and (h (δ / 2) (half_pos hδ))) hD] with x hx
    have h4 : φ x.1 '' D ⊆ (W₁ ∩ W) ∪ W₂ := by
      rintro _ ⟨q, hq, rfl⟩
      refine not_not.1 fun h5 => hδC ?_ ⟨φ x.1 q, h5, rfl⟩
      have h6 := dist_triangle_left (u (φ x.1 q)) (v p) (v q)
      exact Metric.mem_ball.2 (h6.trans_lt (by linarith [hx.1.2 q, hDv q hq]))
    have h5 := (hDc.image _ (hφ x.1).continuousOn).subset_left_of_subset_union (hW₁.inter hW) hW₂
      (h12.mono_left inter_subset_left) h4 ⟨_, mem_image_of_mem _ hpD, hx.1.1⟩
    exact (h5 (mem_image_of_mem _ hx.2)).2
  refine ⟨e, continuous_iff_continuousAt.2 fun p => ?_, hue, key⟩
  refine (closed_nhds_basis (e p)).tendsto_right_iff.2 fun N hN => ?_
  obtain ⟨A, hA, D, hD, hAD⟩ := mem_prod_iff.1 ((key p) hN.1)
  filter_upwards [hD] with q hq
  exact hN.2.mem_of_tendsto (he q) (mem_of_superset hA fun n hn =>
    hAD (a := (n, q)) ⟨hn, hq⟩)

/-- **Limits of homeomorphisms** `φ n` for which `u ∘ φ n` tends to `v`. -/
theorem exists_homeomorph_of_eventually_dist_lt [CompactSpace S] [T2Space S]
    [LocallyConnectedSpace T] (hv : Continuous v)
    (hu : Continuous u) (hfv : ∀ y, IsTotallyDisconnected (v ⁻¹' {y}))
    (hfu : ∀ y, IsTotallyDisconnected (u ⁻¹' {y}))
    (φ : ι → S ≃ₜ T) (h : ∀ ε > 0, ∀ᶠ n in l, ∀ p, dist (v p) (u (φ n p)) < ε) :
    ∃ e : S ≃ₜ T, (∀ p, u (e p) = v p) ∧
      (∀ p, Tendsto (fun x : ι × S => φ x.1 x.2) (l ×ˢ 𝓝 p) (𝓝 (e p))) ∧
      ∀ t, Tendsto (fun x : ι × T => (φ x.1).symm x.2) (l ×ˢ 𝓝 t) (𝓝 (e.symm t)) := by
  obtain ⟨e, he, hue, hl⟩ := exists_continuous_limit l hv hu hfu (fun n => (φ n).continuous) h
  obtain ⟨e', he', -, hl'⟩ := exists_continuous_limit l hu hv hfv (fun n => (φ n).symm.continuous)
    fun ε hε => (h ε hε).mono fun n hn t => by
      rw [dist_comm]
      simpa using hn ((φ n).symm t)
  refine ⟨⟨⟨e, e', fun p => ?_, fun t => ?_⟩, he, he'⟩, hue, hl, hl'⟩
  · refine tendsto_nhds_unique ((hl' (e p)).comp (tendsto_id.prodMk
      ((hl p).comp (tendsto_id.prodMk tendsto_const_nhds)))) ?_
    simp [Function.comp_def]
  · refine tendsto_nhds_unique ((hl (e' t)).comp (tendsto_id.prodMk
      ((hl' t).comp (tendsto_id.prodMk tendsto_const_nhds)))) ?_
    simp [Function.comp_def]

end BareCurves
