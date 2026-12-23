/-
Places and links of a stage are locally finite.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.HandleAddition.Punctures
import Canon.Bridge.Proofs.Manifold3.Lifted.StageSkeleton

/-!
# The web of a stage

With finitely many faces and adjacencies up to the deck group, a compact set of the universal cover
meets finitely many places and links of a stage.  So the web of places and links is closed, near an
interior point of a link it is that link alone, and the regions off it are open in the lifted
boundary.

## Main results

* `Manifold3.Pattern.Stage.finite_place_meets`, `Manifold3.Pattern.Stage.finite_link_meets`.
* `Manifold3.Pattern.Stage.isClosed_web`: the web is closed.
* `Manifold3.Pattern.Stage.eventually_mem_web_iff`: the web near an interior point of a link.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology Filter TopManifold
open scoped Pointwise

namespace Manifold3.Pattern.Stage

open Canon

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {p : W → X} {G : Type} [Group G]
  {F : Type} [MulAction G F] {D : SimpleGraph F} {m : Marking X} (st : Stage m p G D)
  (hp : IsUniversalCover p) [T2Space X] [LocallyPathConnectedSpace W]

include hp

/-- A moved compact set meets another for finitely many elements only. -/
theorem finite_smul_meets {A K : Set W} (hA : IsCompact A)
    (hK : IsCompact K) : {g : G | (st.deck g • A ∩ K).Nonempty}.Finite := by
  have := hp.simplyConnectedSpace
  refine ((CyclicSurgery.finite_setOf_deck_meets hp.isCoveringMap (hA.union hK)).preimage
    st.deck.injective.injOn).subset ?_
  rintro g ⟨_, ⟨a, ha, rfl⟩, hgK⟩
  exact ⟨a, .inl ha, .inr hgK⟩

/-- **Finitely many places meet a compact set.** -/
theorem finite_place_meets (hsides : IsClosed m.sides) [LocallyConnectedSpace m.sides] {K : Set W}
    (hK : IsCompact K) : {u | (st.place u ∩ K).Nonempty}.Finite := by
  obtain ⟨E, hE⟩ := st.isSurfacePattern.finite_faces
  set S := {u | (st.place u ∩ K).Nonempty}
  set Ps := connectedComponentIn (p ⁻¹' m.sides) '' (K ∩ p ⁻¹' m.sides)
  have hinj : InjOn st.place univ := fun u _ v _ h => by_contra fun hne => by
    obtain ⟨z, hz⟩ := st.place_nonempty u
    exact (st.disjoint_place u v hne).notMem_of_mem_left hz (h ▸ hz)
  have hpts : ∀ u₀ ∈ (E : Set F), {g : G | ∃ w, st.place u₀ = {w} ∧ st.deck g • w ∈ K}.Finite :=
    fun u₀ _ => by
    by_cases h : ∃ w, st.place u₀ = {w}
    · obtain ⟨w, hw⟩ := h
      refine (st.finite_smul_meets hp (isCompact_singleton (x := w)) hK).subset ?_
      rintro g ⟨w', hw', hg⟩
      obtain rfl : w = w' := singleton_eq_singleton_iff.1 (hw.symm.trans hw')
      exact ⟨_, smul_mem_smul_set (mem_singleton w), hg⟩
    · exact finite_empty.subset fun g ⟨w, hw, _⟩ => h ⟨w, hw⟩
  refine (((hp.finite_components hsides hK).preimage (hinj.mono (subset_univ _))).union
    (E.finite_toSet.biUnion fun u₀ h₀ => (hpts u₀ h₀).image (· • u₀))).subset ?_
  intro u hu
  obtain ⟨z, hz, hzK⟩ := hu
  rcases st.place_cases u with ⟨w, hw⟩ | ⟨w, hw, hu'⟩
  · obtain ⟨g, hg⟩ := hE u
    refine .inr (mem_iUnion₂.2 ⟨g • u, hg, g⁻¹, ⟨st.deck g • w, ?_, ?_⟩, inv_smul_smul g u⟩)
    · rw [st.place_smul, hw, smul_set_singleton]
    · rw [map_inv, inv_smul_smul]
      rw [hw, mem_singleton_iff] at hz
      exact hz ▸ hzK
  · have hzw : z ∈ connectedComponentIn (p ⁻¹' m.sides) w := hu' ▸ hz
    exact .inl ⟨z, ⟨hzK, connectedComponentIn_subset _ _ hzw⟩,
      (hu'.trans (connectedComponentIn_eq hzw)).symm⟩

/-- **Finitely many links meet a compact set.** -/
theorem finite_link_meets {K : Set W} (hK : IsCompact K) :
    {d : F × F | D.Adj d.1 d.2 ∧ (st.link d.1 d.2 ∩ K).Nonempty}.Finite := by
  obtain ⟨E, hE⟩ := st.isSurfacePattern.finite_adj
  refine ((E.finite_toSet.inter_of_left {d | D.Adj d.1 d.2}).biUnion fun d hd =>
    (st.finite_smul_meets hp (st.isCompact_link d.1 d.2 hd.2) hK).image (· • d)).subset ?_
  rintro ⟨u, v⟩ ⟨huv, z, hz, hzK⟩
  obtain ⟨g, hg⟩ := hE u v huv
  refine mem_iUnion₂.2 ⟨(g • u, g • v), ⟨hg, st.isSurfacePattern.invariant g huv⟩, g⁻¹,
    ⟨z, ?_, hzK⟩, inv_smul_smul g (u, v)⟩
  rw [← st.link_smul, inv_smul_smul, inv_smul_smul]
  exact hz

variable [T2Space W] [LocallyCompactSpace W] (hsides : IsClosed m.sides)
  [LocallyConnectedSpace m.sides]
include hsides

omit [T2Space W] in
/-- Near a point, the web is what finitely many places and links leave there. -/
theorem exists_nhds_web (z : W) :
    ∃ K ∈ 𝓝 z, ∃ P : Set F, ∃ L : Set (F × F), P.Finite ∧ L.Finite ∧ (∀ d ∈ L, D.Adj d.1 d.2) ∧
      web D st.place st.link univ ∩ K =
        ((⋃ u ∈ P, st.place u) ∪ ⋃ d ∈ L, st.link d.1 d.2) ∩ K := by
  obtain ⟨K, hK, hKz⟩ := exists_compact_mem_nhds z
  refine ⟨K, hKz, _, _, st.finite_place_meets hp hsides hK, st.finite_link_meets hp hK,
    fun d hd => hd.1, ?_⟩
  ext y
  simp only [web, mem_inter_iff, mem_union, mem_iUnion, mem_univ, exists_prop, true_and,
    mem_ofPred_eq, Prod.exists]
  refine and_congr_left fun hy => ⟨?_, ?_⟩
  · rintro (⟨u, hu⟩ | ⟨u, v, h, hl⟩)
    · exact .inl ⟨u, ⟨y, hu, hy⟩, hu⟩
    · exact .inr ⟨u, v, ⟨h, y, hl, hy⟩, hl⟩
  · rintro (⟨u, -, hu⟩ | ⟨u, v, ⟨h, -⟩, hl⟩)
    · exact .inl ⟨u, hu⟩
    · exact .inr ⟨u, v, h, hl⟩

/-- **The web is closed.** -/
theorem isClosed_web : IsClosed (web D st.place st.link univ) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  obtain ⟨K, hKz, P, L, hP, hL, hLadj, heq⟩ := st.exists_nhds_web hp hsides z
  have hcl : IsClosed ((⋃ u ∈ P, st.place u) ∪ ⋃ d ∈ L, st.link d.1 d.2) :=
    (hP.isClosed_biUnion fun u _ => st.isClosed_place hp hsides u).union
      (hL.isClosed_biUnion fun d hd => st.isClosed_link d.1 d.2 (hLadj d hd))
  have : z ∈ closure (((⋃ u ∈ P, st.place u) ∪ ⋃ d ∈ L, st.link d.1 d.2) ∩ K) :=
    heq ▸ mem_closure_iff_nhds.2 fun O hO => by
      obtain ⟨y, ⟨hyO, hyK⟩, hy⟩ := mem_closure_iff_nhds.1 hz _ (inter_mem hO hKz)
      exact ⟨y, hyO, hy, hyK⟩
  exact (Set.ext_iff.1 heq z).2 ⟨closure_minimal inter_subset_left hcl this, mem_of_mem_nhds hKz⟩ |>.1

/-- **Near an interior point of a link the web is that link.** -/
theorem eventually_mem_web_iff {u v : F} (h : D.Adj u v) {z : W}
    (hz : z ∈ st.link u v \ (st.place u ∪ st.place v)) :
    ∀ᶠ y in 𝓝 z, (y ∈ web D st.place st.link univ ↔ y ∈ st.link u v) := by
  obtain ⟨K, hKz, P, L, hP, hL, hLadj, heq⟩ := st.exists_nhds_web hp hsides z
  set L' := {d ∈ L | s(d.1, d.2) ≠ s(u, v)}
  set C := (⋃ w ∈ P, st.place w) ∪ ⋃ d ∈ L', st.link d.1 d.2
  have hC : IsClosed C :=
    (hP.isClosed_biUnion fun w _ => st.isClosed_place hp hsides w).union
      ((hL.sep _).isClosed_biUnion fun d hd => st.isClosed_link d.1 d.2 (hLadj d hd.1))
  have hno : ∀ w, z ∉ st.place w := fun w hw => disjoint_left.1 (st.disjoint_link_place u v w h) hz hw
  have hzC : z ∉ C := by
    rintro (hc | hc)
    · obtain ⟨w, -, hw⟩ := mem_iUnion₂.1 hc
      exact hno w hw
    · obtain ⟨d, ⟨hd, hne⟩, hl⟩ := mem_iUnion₂.1 hc
      exact disjoint_left.1 (st.disjoint_link d.1 d.2 u v (hLadj d hd) h hne)
        ⟨hl, fun hp' => hp'.elim (hno _) (hno _)⟩ hz
  filter_upwards [hKz, hC.isOpen_compl.mem_nhds hzC] with y hyK hyC
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · rcases ((Set.ext_iff.1 heq y).1 ⟨hy, hyK⟩).1 with hy' | hy'
    · exact absurd (Or.inl hy') hyC
    · obtain ⟨d, hd, hl⟩ := mem_iUnion₂.1 hy'
      by_cases he : s(d.1, d.2) = s(u, v)
      · rcases Sym2.eq_iff.1 he with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
        · exact e₁ ▸ e₂ ▸ hl
        · rw [st.link_comm]
          exact e₁ ▸ e₂ ▸ hl
      · exact absurd (Or.inr (mem_biUnion (show d ∈ L' from ⟨hd, he⟩) hl)) hyC
  · exact .inr (by
      simp only [mem_iUnion]
      exact ⟨u, mem_univ u, v, mem_univ v, h, hy⟩)

end Manifold3.Pattern.Stage

end
