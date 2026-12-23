import Canon.BordismPresentation.StringNet.Evaluation
import Canon.Lemmas.BordismPresentation.StringNet.Cells.Cone
import Canon.Lemmas.BordismPresentation.StringNet.Cells.RimOrder
import Canon.Lemmas.BordismPresentation.StringNet.Normal.RimList

/-!
# The legs of a graph in a disc

The legs that the evaluation of coloured graphs speaks of, points listed counterclockwise from any
place of the rim with their outgoing colours, are those of the values on convex pieces.

## Main results

* `BordismPresentation.StringNets.hasLegs_iff`: the two descriptions of the legs agree.
* `BordismPresentation.StringNets.exists_hasLegs`: points and colours come from one list of legs.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Function Topology
open _root_.BordismPresentation.StringNet

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid (modelWithCornersSelf ℝ ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}

/-- **The two descriptions of the legs agree.** -/
theorem hasLegs_iff (G : ColouredGraph C σ U) {L : List (Leg C)} :
    G.HasLegs h (L.map Leg.point) (L.map Leg.colour) ↔
      HasLegs G.toGraphData h unitSquare L := by
  unfold ColouredGraph.HasLegs
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  constructor
  · rintro ⟨⟨t, ht, htI, hr⟩, hex, hleg⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_, hr.nodup_iff.1 ((List.nodup_map_iff_inj_on ht.nodup).2
      fun x hx y hy e => rim_injOn (htI x hx) (htI y hy) e), fun z hz => ?_, fun z hz hs => ?_,
      fun z hz v e => ?_⟩
    · obtain ⟨s, hs, e⟩ := List.mem_map.1 (hr.mem_iff.2 (List.mem_map_of_mem hx))
      exact e ▸ rim_mem_frontier (Ico_subset_Icc_self (htI s hs))
    · obtain ⟨e, hc, τ, hτ, he, hev⟩ := hleg x hx
      exact ⟨e, τ, hτ, he, hc, hev⟩
    · rw [interior_unitSquare] at hz
      have hrim : IsCcwList z id (t.map rim) := List.triplewise_map.2 <|
        List.triplewise_iff_getElem.2 fun i j k hij hjk hk => ccw_rim hz
          (htI _ (List.getElem_mem _)).1 (List.pairwise_iff_getElem.1 ht _ _ _ _ hij)
          (List.pairwise_iff_getElem.1 ht _ _ _ _ hjk) (htI _ (List.getElem_mem _)).2
      exact List.triplewise_map.1 (hrim.isRotated hr)
    · simpa using hex z hz hs
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (hex z hz (.inl ⟨v, e⟩))
      obtain ⟨e', -, τ, hτ, he, -⟩ := hleg x hx
      exact (G.edge_mem e' τ hτ).2 ⟨v, e.trans he.symm⟩
  · intro H
    refine ⟨?_, fun z hz hs => by simpa using H.exists_leg z hz hs, fun x hx => ?_⟩
    · obtain ⟨L', hL', hr⟩ := H.exists_isRimList
      have hmem : ∀ x ∈ L', x.point ∈ rim '' Ico 0 1 := fun x hx =>
        exists_rim_eq (frontier_unitSquare_subset (H.mem_frontier x (hr.mem_iff.2 hx)))
      refine ⟨L'.map fun x => invFunOn rim (Ico 0 1) x.point, ?_, fun t ht => ?_, ?_⟩
      · refine List.pairwise_map.2 (hL'.imp fun {x y} hxy => ?_)
        obtain ⟨a, b, ha, hab, hb, ea, eb⟩ := hxy
        rw [← ea, ← eb, rim_injOn.leftInvOn_invFunOn ⟨ha, hab.trans hb⟩,
          rim_injOn.leftInvOn_invFunOn ⟨ha.trans hab.le, hb⟩]
        exact hab
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
        exact invFunOn_mem (hmem x hx)
      · rw [List.map_map, show L'.map (rim ∘ _) = L'.map Leg.point from
          List.map_congr_left fun x hx => invFunOn_eq (hmem x hx)]
        exact (hr.map _).symm
    · obtain ⟨e, τ, hτ, he, hc, hev⟩ := H.isLegAt x hx
      exact ⟨e, hc, τ, hτ, he, hev⟩

/-- Points and colours of the legs come from one list of legs. -/
theorem exists_hasLegs (G : ColouredGraph C σ U) {p : List ℂ} {V : List (C × Bool)}
    (H : G.HasLegs h p V) :
    ∃ L : List (Leg C), L.map Leg.point = p ∧ L.map Leg.colour = V ∧
      HasLegs G.toGraphData h unitSquare L := by
  have e := H.2.2.length_eq
  obtain ⟨L, rfl, rfl⟩ : ∃ L : List (Leg C), L.map Leg.point = p ∧ L.map Leg.colour = V :=
    ⟨(p.zip V).map fun x => ⟨x.1, x.2⟩, by simpa [Function.comp_def] using List.map_fst_zip e.le,
      by simpa [Function.comp_def] using List.map_snd_zip e.ge⟩
  exact ⟨L, rfl, rfl, (hasLegs_iff G).1 H⟩

end BordismPresentation.StringNets
