/-
The carrying isotopies of the model which reads star charts back into boxes.
-/
import Canon.Bridge.Proofs.Clasper.Model.BackReadNode

/-!
# The model back from the star charts has carrying isotopies

## Main results

* `Clasper.ModelBridge.exists_isCarrying_backModel`: the readings near hairpins give the carrying
  isotopies of `Clasper.ModelBridge.backModel`.
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Clasper.ModelBridge

open Canon.UnknotTube (V contDiff_coord)
open Canon.Clasper (Constituent hairpin framingPlane)

/-- Near a hairpin at a constituent its plane is read in that plane. -/
theorem eventually_isReadPlane (k : Constituent) {r : V} (hr : r ∈ hairpin) :
    ∀ᶠ p in 𝓝[framingPlane] r, IsReadPlane k p := by
  by_cases hk : k = .node
  swap
  · exact eventually_isReadPlane_of_ne_node hk hr
  subst hk
  rcases le_or_gt (r 0) 0 with h | h
  · exact eventually_isReadPlane_node_centre hr h
  · have hy : |r 1| = 1 := abs_eq_one_of_mem hr (by linarith)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((contDiff_coord 0).continuous.continuousAt.preimage_mem_nhds (lt_mem_nhds h)),
      mem_nhdsWithin_of_mem_nhds ((contDiff_coord 1).continuous.abs.continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (show 1 / 2 < |r 1| by rw [hy]; norm_num)
          (show |r 1| < 8 / 5 by rw [hy]; norm_num)))] with p hf hp hp'
    exact isReadPlane_node_side hf (le_of_lt hp) hp'.2.le hp'.1.le

/-- Up to `4` each hairpin is covered by readings in the body. -/
theorem inner_onto (k : Constituent) (j : Fin k.numEnds) {r : V} (hr : r ∈ hairpin)
    (h4 : r 0 ≤ 4) :
    ∃ p ∈ kindMap k '' (k.turn j '' hairpin), p ∈ backBody k ∧ kindBack k p = k.turn j r := by
  by_cases hk : k = .node
  · subst hk
    refine inner_onto_node (fun r hr hu => ?_) j hr h4
    rcases lt_or_ge (r 0) 0 with h | h
    · obtain ⟨hb, he⟩ := nodeBack_hairpin_centre hr h.le
      exact ⟨hb, by rw [he], by rw [he]; exact hr.2.2, fun _ => by rw [he]⟩
    · exact nodeBack_hairpin_side hr h hu
  · exact inner_onto_of_ne_node hk j hr h4

/-- **The model back from the star charts has carrying isotopies**, for maps there which are the
maps of the box models. -/
theorem exists_isCarrying_backModel {S : ForthModel} (hS : S.chart = kindMap)
    (hE : S.edge = edgeMap) :
    ∃ ψ : Constituent → SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ), backModel.IsCarrying ψ :=
  S.exists_isCarrying backModel
    (fun k j d β hd _ hp =>
      readsIn_hairpin hS hE (fun k _ hr => eventually_isReadPlane k hr) k j d β hd hp)
    (fun k j d β hd _ hr =>
      body_onto hS hE (fun k j _ hr h => inner_onto k j hr h) k j d β hd hr)
    (fun k j d β hd _ hr =>
      end_onto hS hE (fun k j _ hr h => inner_onto k j hr h) k j d β hd hr)
    (fun k j d β hd _ hp =>
      eventually_readsIn_framingPlane hS hE (fun k _ hr => eventually_isReadPlane k hr)
        k j d β hd hp)

end Clasper.ModelBridge
