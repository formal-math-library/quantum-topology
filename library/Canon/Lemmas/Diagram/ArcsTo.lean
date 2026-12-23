/-
The arcs between two sets of crossings of a knot diagram.
-/
import Canon.Lemmas.Diagram.Ring

/-!
# Arcs from one set of crossings to another one

The arcs that lead out of a set of crossings of a knot diagram lead to its other crossings.  Hence
the arcs that lead out of two sets, of their union and of their difference are known from each other
and from the arcs between the two sets.

## Main definition

* `Diagram.PD.arcsTo`: the number of arcs from one set of crossings to another one.

## Main results

* `Diagram.PD.numOut_union_add`, `Diagram.PD.numOut_sdiff_add`: the numbers of arcs that lead out of
  unions and differences.
-/

namespace Diagram

namespace PD

variable {D : PD} {S T U V W X : Set D.Crossing}

/-- The number of arcs from one set of crossings to another one. -/
noncomputable def arcsTo (D : PD) (S T : Set D.Crossing) : ℕ :=
  {d : D.Dart | d.1 ∈ S ∧ (D.edge d).1 ∈ T}.ncard

/-- The arcs may be followed in the other direction. -/
theorem arcsTo_comm (S T : Set D.Crossing) : D.arcsTo S T = D.arcsTo T S := by
  rw [arcsTo, ← Set.ncard_image_of_injective _ D.edgePerm.injective]
  refine congrArg Set.ncard (Set.ext fun d => ⟨?_, fun h => ⟨D.edge d, ?_, D.edge_edge d⟩⟩)
  · rintro ⟨e, h, rfl⟩
    exact ⟨h.2, (D.edge_edge e).symm ▸ h.1⟩
  · exact ⟨h.2, (D.edge_edge d).symm ▸ h.1⟩

/-- The arcs from two disjoint sets of crossings are counted one after the other. -/
theorem arcsTo_union (h : Disjoint S T) : D.arcsTo (S ∪ T) U = D.arcsTo S U + D.arcsTo T U := by
  rw [arcsTo, arcsTo, arcsTo, ← Set.ncard_union_eq]
  · congr 1
    ext d
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    tauto
  · exact Set.disjoint_left.2 fun d hd hd' => Set.disjoint_left.1 h hd.1 hd'.1

/-- The arcs that lead out of a set of crossings lead to the other crossings. -/
theorem numOut_eq_arcsTo (S : Set D.Crossing) : D.numOut S = D.arcsTo S Sᶜ := rfl

/-- The arcs that lead out of two disjoint sets of crossings together. -/
theorem numOut_union_add (h : Disjoint S T) :
    D.numOut (S ∪ T) + 2 * D.arcsTo S T = D.numOut S + D.numOut T := by
  have h1 : ∀ {S T : Set D.Crossing}, Disjoint S T →
      D.numOut S = D.arcsTo S T + D.arcsTo S (S ∪ T)ᶜ := by
    intro S T h
    have e : Sᶜ = T ∪ (S ∪ T)ᶜ := by
      ext c
      have h1 : c ∈ S → c ∉ T := fun h1 h2 => Set.disjoint_left.1 h h1 h2
      simp only [Set.mem_compl_iff, Set.mem_union]
      tauto
    rw [numOut_eq_arcsTo, arcsTo_comm S, e, arcsTo_union (disjoint_compl_right.mono_left
      Set.subset_union_right), arcsTo_comm T, arcsTo_comm _ S]
  have h2 := arcsTo_union (D := D) (U := (S ∪ T)ᶜ) h
  rw [← numOut_eq_arcsTo] at h2
  have h3 := h1 h
  have h4 := h1 h.symm
  rw [Set.union_comm, arcsTo_comm] at h4
  omega

/-- The arcs that lead out of the rest of a part. -/
theorem numOut_sdiff_add (h : U ⊆ X) :
    D.numOut (X \ U) + 2 * D.arcsTo U Xᶜ = D.numOut X + D.numOut U := by
  rw [← numOut_compl (X \ U), ← numOut_compl X, Set.compl_sdiff,
    numOut_union_add (Set.disjoint_compl_right_iff_subset.2 h), add_comm]

/-- The arcs that lead out of what is left of a part without one or two others. -/
theorem numOut_sdiff_add_numOut_sdiff (hV : V ⊆ X) (hW : W ⊆ X) (h : Disjoint V W) :
    D.numOut (X \ V) + D.numOut (X \ W) + D.numOut (V ∪ W) =
      D.numOut X + D.numOut (X \ (V ∪ W)) + (D.numOut V + D.numOut W) := by
  have h1 := numOut_sdiff_add (D := D) hV
  have h2 := numOut_sdiff_add (D := D) hW
  have h3 := numOut_sdiff_add (D := D) (Set.union_subset hV hW)
  rw [arcsTo_union h] at h3
  omega

/-- The arcs from a single crossing. -/
theorem arcsTo_singleton (c : D.Crossing) (S : Set D.Crossing) :
    D.arcsTo {c} S = D.numTo c S := by
  refine (congrArg Set.ncard (Set.ext fun d => ⟨?_, ?_⟩)).trans
    (Set.ncard_image_of_injective _ (Prod.mk_right_injective c))
  · obtain ⟨a, i⟩ := d
    rintro ⟨rfl, h⟩
    exact ⟨i, h, rfl⟩
  · rintro ⟨i, h, rfl⟩
    exact ⟨rfl, h⟩

/-- The arcs from a crossing to a set, counted from any of its darts on. -/
theorem numTo_eq (c : D.Crossing) (S : Set D.Crossing) (i : ZMod 4)
    [DecidablePred (· ∈ S)] :
    D.numTo c S = ∑ t : Fin 4, if (D.edge (c, i + (t : ℕ))).1 ∈ S then 1 else 0 := by
  have h : D.numTo c S = (Finset.univ.filter fun i : ZMod 4 => (D.edge (c, i)).1 ∈ S).card := by
    rw [PD.numTo, ← Set.ncard_coe_finset]
    simp
  rw [h, Finset.card_filter, ← Equiv.sum_comp (Equiv.addLeft i)]
  exact Finset.sum_congr rfl fun t _ => congrArg
    (fun z : ZMod 4 => if (D.edge (c, i + z)).1 ∈ S then 1 else 0) (ZMod.natCast_zmod_val t).symm

end PD

end Diagram
