import Canon.Bridge.Proofs.ShadowStateSum.RowSum
import Canon.Bridge.Proofs.ShadowStateSum.Rows.Data
import Canon.Bridge.Proofs.ShadowStateSum.Value.RegionMap

/-!
# The regions as classes of the pairs of two strands

A pair of two strands of the row of a triangulated shadow joins triangles of one region, those at
edges that are not singular join all triangles of a region.

## Main results

* `Canon.ShadowRow.region_doublePair`: a pair joins triangles of one region.
* `Canon.ShadowRow.eqvGen_doublePair`: the pairs join linked triangles.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex Canon.GluingSpines HandleCalculus.LineField

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) (F : T.GermFrame) [Nonempty (Triangle T)]
  (hK : IsSpineComplex T) (n : Triangle T → ℤ)

/-- The pair of the triangles beside an edge of the row. -/
theorem doublePair_rowData_edge (e : RegularEdge T) :
    (rowData ε F hK n).doublePair (.edge e) =
      (toTriangle {e.1.1, e.1.2, prevPoint ε e.1.1 e.1.2},
        toTriangle {e.1.1, e.1.2, nextPoint ε e.1.1 e.1.2}) :=
  rfl

/-- **A pair of two strands joins triangles of one class**, for classes that agree across the edges
that are not singular. -/
theorem region_doublePair {Q : Type*} {region : Finset E → Q}
    (hbeside : ∀ v y a b, IsRegularEdge T v y → T.IsOrderedFace ![v, y, a] →
      T.IsOrderedFace ![v, y, b] → region {v, y, a} = region {v, y, b}) (c : TwoJoint ε F) :
    region ((rowData ε F hK n).doublePair c).1.1 =
      region ((rowData ε F hK n).doublePair c).2.1 := by
  classical
  -- along a walk through edges that are not singular
  have walk : ∀ (v : E) (p : ℕ → E) (m : ℕ),
      (∀ i ≤ m, ε.toFun ![v, p i, p (i + 1)] = 1) →
      (∀ i, 1 ≤ i → i ≤ m → IsRegularEdge T v (p i)) →
      region {v, p m, p (m + 1)} = region {v, p 0, p 1} := by
    intro v p m h₁ h₂
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← ih (fun i hi => h₁ i (by omega)) fun i hi hi' => h₂ i hi (by omega),
        Finset.pair_comm (p m)]
      obtain ⟨hvp, hvq, hpq, hf⟩ :=
        isOrderedFace_triple.1 (isOrderedFace_of_eq_one ε (h₁ m (by omega)))
      exact hbeside v _ _ _ (h₂ _ (by omega) le_rfl) (isOrderedFace_of_eq_one ε (h₁ _ le_rfl))
        (isOrderedFace_triple.2 ⟨hvq, hvp, hpq.symm, by rwa [Finset.pair_comm (p (m + 1))]⟩)
  rcases c with e | ⟨s, i⟩ | ⟨v, i⟩
  · obtain ⟨⟨v, y⟩, h, hlt⟩ := e
    rw [doublePair_rowData_edge]
    dsimp only
    have hn := isOrderedFace_of_eq_one ε (toFun_nextPoint ε hK h)
    obtain ⟨h₁, h₂, h₃, h₄⟩ :=
      isOrderedFace_triple.1 (isOrderedFace_of_eq_one ε (toFun_prevPoint ε hK h))
    have hp : T.IsOrderedFace ![v, y, prevPoint ε v y] :=
      isOrderedFace_triple.2 ⟨h₂, h₁, h₃.symm, by rwa [Finset.pair_comm y]⟩
    rw [val_toTriangle hp, val_toTriangle hn]
    exact hbeside v y _ _ h hp hn
  · let p := chainPoint ε s.1.1.1.1 s.1.1.1.2 (sectorStart ε F s)
    have hle : ∀ j ≤ (i : ℕ) + 2, j ≤ sectorLength ε s.1.1.1.1 (sectorStart ε F s) :=
      fun j hj => hj.trans (by omega)
    have hspec := fun j (hj : j ≤ (i : ℕ) + 2) =>
      chainPoint_spec ε hK s.1.1.2 s.2.1 (hle j hj)
    show region (chainTriangle ε _ _ _ 0).1 = region (chainTriangle ε _ _ _ ((i : ℕ) + 2)).1
    rw [chainTriangle, val_toTriangle (isOrderedFace_of_eq_one ε (hspec 0 (Nat.zero_le _)).1),
      chainTriangle, val_toTriangle (isOrderedFace_of_eq_one ε (hspec _ le_rfl).1)]
    exact (walk _ p _ (fun j hj => (hspec j hj).1) fun j h hj => (hspec j hj).2 h).symm
  · let p := chainPoint ε v.1 (discStart T v.1) (nextPoint ε v.1 (discStart T v.1))
    have hstep : ∀ j, ε.toFun ![v.1, p j, p (j + 1)] = 1 := fun j => by
      simp only [p, chainPoint_disc, Function.iterate_succ_apply']
      exact toFun_nextPoint ε hK (isRegularEdge_iterate_discStart ε hK v.2.1 v.2.2 j)
    show region (chainTriangle ε v.1 _ _ 0).1 =
      region (chainTriangle ε v.1 _ _ ((i : ℕ) + 2)).1
    rw [chainTriangle, val_toTriangle (isOrderedFace_of_eq_one ε (hstep 0)),
      chainTriangle, val_toTriangle (isOrderedFace_of_eq_one ε (hstep _))]
    exact (walk _ p _ (fun j _ => hstep j) fun j _ _ => disc_node ε hK v j).symm

/-- **The pairs join linked triangles.** -/
theorem eqvGen_doublePair {s t : Triangle T} (h : Linked hK s.1 t.1) :
    Relation.EqvGen (fun a a' => ∃ c, (rowData ε F hK n).doublePair c = (a, a')) s t := by
  classical
  obtain ⟨t, ht⟩ := t
  dsimp only at h
  induction h with
  | refl => exact .refl _
  | @tail p q _ hpq ih =>
    obtain ⟨e, he, hec, hd, hp, hq⟩ := hpq
    obtain ⟨hpf, hep⟩ := (mem_trianglesAt _).1 hp
    refine .trans _ _ _ (ih hpf) ?_
    obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.1 hec
    have hns : ¬T.IsSingularEdge u w := fun hs => by
      have h3 := hs.2
      rw [trianglesAt_pair_eq hK.finite, Set.encard_coe_eq_coe_finsetCard, hd] at h3
      norm_num at h3
    obtain ⟨v, y, hr, hlt, hpair⟩ : ∃ v y, IsRegularEdge T v y ∧ WellOrderingRel v y ∧
        ({v, y} : Finset E) = {u, w} := by
      rcases trichotomous_of WellOrderingRel u w with hl | hl | hl
      · exact ⟨u, w, ⟨huw, he, hns⟩, hl, rfl⟩
      · exact absurd hl huw
      · exact ⟨w, u, IsRegularEdge.swap ⟨huw, he, hns⟩, hl, Finset.pair_comm _ _⟩
    have third : ∀ {r : Finset E}, r ∈ trianglesAt hK.finite ({u, w} : Finset E) →
        ∃ hr' : r ∈ T.faces ∧ r.card = 3,
          (⟨r, hr'⟩ : Triangle T) = ((rowData ε F hK n).doublePair (.edge ⟨(v, y), hr, hlt⟩)).1 ∨
            (⟨r, hr'⟩ : Triangle T) =
              ((rowData ε F hK n).doublePair (.edge ⟨(v, y), hr, hlt⟩)).2 := by
      intro r hr'
      obtain ⟨hrf, her⟩ := (mem_trianglesAt _).1 hr'
      refine ⟨hrf, ?_⟩
      rw [← hpair] at her
      obtain ⟨z, hzr, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show ({v, y} : Finset E).card < r.card by rw [Finset.card_pair hr.1, hrf.2]; norm_num)
      obtain ⟨hzv, hzy⟩ : z ≠ v ∧ z ≠ y := by simpa using hz
      have hset : ({v, y, z} : Finset E) = r := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset (her (by simp)) (Finset.insert_subset (her (by simp))
          (Finset.singleton_subset_iff.2 hzr)))
        (by rw [hrf.2, Finset.card_eq_three.2 ⟨v, y, z, hr.1, hzv.symm, hzy.symm, rfl⟩])
      have hface : T.IsOrderedFace ![v, y, z] :=
        isOrderedFace_triple.2 ⟨hr.1, hzv.symm, hzy.symm, hset.symm ▸ hrf.1⟩
      rw [doublePair_rowData_edge]
      rcases eq_next_or_prev ε hK hr hface with hz' | hz'
      · exact .inr (Subtype.ext (by
          subst hz'
          exact hset.symm.trans (val_toTriangle hface).symm))
      · exact .inl (Subtype.ext (by
          subst hz'
          exact hset.symm.trans (val_toTriangle hface).symm))
    obtain ⟨_, h₁⟩ := third hp
    obtain ⟨_, h₂⟩ := third hq
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · rw [h₁, h₂]; exact .refl _
    · rw [h₁, h₂]; exact .rel _ _ ⟨_, rfl⟩
    · rw [h₁, h₂]; exact .symm _ _ (.rel _ _ ⟨_, rfl⟩)
    · rw [h₁, h₂]; exact .refl _

end Canon.ShadowRow

end
