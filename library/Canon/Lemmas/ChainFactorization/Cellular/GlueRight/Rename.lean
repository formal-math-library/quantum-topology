/-
Renaming the slots of the second cell of a composite.
-/
import Canon.Lemmas.ChainFactorization.Cellular.GlueRelationLeft

/-!
# Renaming the slots of the second cell

Renaming the slots of the second cell renames the odd slots of every term, and keeps the composite
as a chain.

* `ChainFactorization.CellList.glueSum_rename`: the composite does not change.
-/

universe w u

namespace ChainFactorization

namespace CellList

variable (K : Type w) [CommRing K] {L : Type u} (d : ℤ) {α β γ : OpenClosedBoundary L}

/-- **Renaming the slots of the second cell** keeps the composite. -/
theorem glueSum_rename {l : CellList α β} (hl : l.IsNodal) {r : CellList β γ}
    (hr : r.IsNodal) (f : Equiv.Perm ℕ) :
    glueSum K d l r = glueSum K d l (r.map (CellItem.mapSlots f)) := by
  obtain ⟨τ, hτ, hfix⟩ := exists_perm_extending (f := (2 * · + 1))
    (fun a b h => by simpa using h) f
  have heven : ∀ a, τ (2 * a) = 2 * a := fun a => hfix _ fun b => by omega
  set r' : CellList β γ := r.map (CellItem.mapSlots f) with hr'def
  have hr' : r'.IsNodal := hr.map_slots f
  have hpair : pairList ([] : CellList α β) r' =
      (pairList ([] : CellList α β) r).map (CellItem.mapSlots τ) := by
    simp only [pairList, List.map_nil, List.append_nil, hr'def, List.map_map]
    refine List.map_congr_left fun x _ => ?_
    cases x <;> simp [CellItem.mapSlots, CellItem.mapIndex, Function.comp_def, hτ]
  have hV : pairWord l = fun c => (pairWord l c).map (Prod.map τ id) := funext fun c => by
    refine ((List.map_congr_left fun z hz => ?_).trans (List.map_id _)).symm
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hz
    exact Prod.ext (heven p.1) rfl
  have hslot : inSlot r' = fun o => (inSlot r o).map f := funext fun o =>
    inSlot_map r _ f (fun x => by cases x <;> rfl) o
  rw [glueSum_eq K d hl hr, glueSum_eq K d hl hr']
  congr 1
  conv_rhs => rw [hV, glueRight_map d τ hpair, signedSum_map_snd]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  congr 1
  have hterm := isNodal_glueTerms hl hr d (mem_glueTerms d hl hr ht)
  refine (chainClass_eq_of_relation K d hterm (CellRelation.rename _ τ)).trans ?_
  rw [Int.cast_one]
  refine (one_smul K (α := SurfaceChains K d α γ) _).trans (congrArg (chainClass K d) ?_)
  rw [List.map_append, List.map_filterMap, List.map_filterMap, List.filterMap_map, hslot]
  congr 1
  · exact List.filterMap_congr fun y _ => (lowerItem_mapSlots _ y).symm
  · exact List.filterMap_congr fun x _ => ((glueLeftItem_map hτ heven x).2).symm

end CellList

end ChainFactorization
