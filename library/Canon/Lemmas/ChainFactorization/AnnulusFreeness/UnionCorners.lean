/-
The units of a union of word indices.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.CornerUnits
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.GenUnion
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.UnitUnion

/-!
# The units of a union

The units of concatenated words are those of the two families, first the first, and their
idempotents are the unions with identities, with the intervals renamed.

* `ChainFactorization.CellList.unitUnion`: the numbering of the units.
* `ChainFactorization.CellList.map_unitUnion_finRange`: it keeps the order.
* `ChainFactorization.CellList.chainClass_idem_union_left`,
  `ChainFactorization.CellList.chainClass_idem_union_right`: the idempotents.
-/

universe w u

namespace ChainFactorization.CellList

variable {L : Type u} {β β' : OpenClosedBoundary L} (w : Fin β.numClosed → List L)
  (w' : Fin β'.numClosed → List L)

/-- The corner after one, in an equal word. -/
theorem nextCorner_cast {n m : ℕ} (h : n = m) (k : Fin n) :
    nextCorner (Fin.cast h k) = Fin.cast h (nextCorner k) := by
  subst h; rfl

open Classical in
/-- The corners carrying units in an equal word. -/
theorem filter_unitCorner_eq {l l' : List L} (h : l = l') :
    (List.finRange l'.length).filter (fun k =>
        decide (k.val ≠ 0 ∧ l'.get (prevCorner k) = l'.get k)) =
      ((List.finRange l.length).filter (fun k =>
        decide (k.val ≠ 0 ∧ l.get (prevCorner k) = l.get k))).map
          (Fin.cast (congrArg List.length h)) := by
  subst h
  exact (List.map_id _).symm

/-- The units of concatenated words are those of both families. -/
theorem unitCorners_unionWords :
    unitCorners (unionWords w w') =
      (unitCorners w).map (fun z => cornerUnion w w' (.inl z)) ++
        (unitCorners w').map fun z => cornerUnion w w' (.inr z) := by
  unfold unitCorners
  rw [List.map_flatMap, List.map_flatMap]
  refine (flatMap_finRange_add (n := β.numClosed) (m := β'.numClosed) _).trans ?_
  refine congrArg₂ (· ++ ·) (List.flatMap_congr fun c _ => ?_) (List.flatMap_congr fun c _ => ?_)
  · refine (congrArg (List.map _) (filter_unitCorner_eq (Fin.append_left w w' c).symm)).trans ?_
    rw [List.map_map, List.map_map]
    rfl
  · refine (congrArg (List.map _) (filter_unitCorner_eq (Fin.append_right w w' c).symm)).trans ?_
    rw [List.map_map, List.map_map]
    rfl

theorem length_unitCorners_union :
    (unitCorners w).length + (unitCorners w').length = (unitCorners (unionWords w w')).length := by
  rw [unitCorners_unionWords, List.length_append, List.length_map, List.length_map]

/-- The number of a unit of either family among those of the union. -/
noncomputable def unitUnion (x : Fin (unitCorners w).length ⊕ Fin (unitCorners w').length) :
    Fin (unitCorners (unionWords w w')).length :=
  Fin.cast (length_unitCorners_union w w') (finSumFinEquiv x)

/-- The numbering keeps the order. -/
theorem map_unitUnion_finRange :
    ((List.finRange (unitCorners w).length).map Sum.inl ++
      (List.finRange (unitCorners w').length).map Sum.inr).map (unitUnion w w') =
        List.finRange (unitCorners (unionWords w w')).length := by
  refine List.ext_getElem (by simp [length_unitCorners_union]) fun i h₁ h₂ => ?_
  refine Fin.ext ?_
  rw [List.getElem_map, List.getElem_append]
  simp at h₁
  split
  · simp [unitUnion]
  · next h =>
    simp at h
    simp [unitUnion]
    omega

theorem get_unitUnion_inl (j : Fin (unitCorners w).length) :
    (unitCorners (unionWords w w')).get (unitUnion w w' (.inl j)) =
      cornerUnion w w' (.inl ((unitCorners w).get j)) := by
  simp [unitUnion, unitCorners_unionWords]

theorem get_unitUnion_inr (j : Fin (unitCorners w').length) :
    (unitCorners (unionWords w w')).get (unitUnion w w' (.inr j)) =
      cornerUnion w w' (.inr ((unitCorners w').get j)) := by
  simp [unitUnion, unitCorners_unionWords]

theorem unitSlot_unitUnion_inl (j : Fin (unitCorners w).length) :
    unitSlot (unionWords w w') (unitUnion w w' (.inl j)) =
      intervalUnion w w' (Fin.castAdd _ (unitSlot w j)) ∧
    mergeSlot (unionWords w w') (unitUnion w w' (.inl j)) =
      intervalUnion w w' (Fin.castAdd _ (mergeSlot w j)) := by
  unfold unitSlot mergeSlot
  rw [get_unitUnion_inl]
  generalize (unitCorners w).get j = z
  obtain ⟨c, k⟩ := z
  exact ⟨(intervalUnion_corner_left w w' c k).symm,
    ((intervalUnion_corner_left w w' c _).trans
      (congrArg (fun k => cutSlot (β.union β') (unionWords w w') (.inr ⟨Fin.castAdd _ c, k⟩))
        (nextCorner_cast _ k).symm)).symm⟩

theorem unitSlot_unitUnion_inr (j : Fin (unitCorners w').length) :
    unitSlot (unionWords w w') (unitUnion w w' (.inr j)) =
      intervalUnion w w' (Fin.natAdd _ (unitSlot w' j)) ∧
    mergeSlot (unionWords w w') (unitUnion w w' (.inr j)) =
      intervalUnion w w' (Fin.natAdd _ (mergeSlot w' j)) := by
  unfold unitSlot mergeSlot
  rw [get_unitUnion_inr]
  generalize (unitCorners w').get j = z
  obtain ⟨c, k⟩ := z
  exact ⟨(intervalUnion_corner_right w w' c k).symm,
    ((intervalUnion_corner_right w w' c _).trans
      (congrArg (fun k => cutSlot (β.union β') (unionWords w w') (.inr ⟨Fin.natAdd _ c, k⟩))
        (nextCorner_cast _ k).symm)).symm⟩

variable {K : Type w} [CommRing K] {d : ℤ}

/-- The idempotent of a unit of a generator, as a list. -/
noncomputable abbrev unitIdemCell (w : Fin β.numClosed → List L) (j : Fin (unitCorners w).length) :
    CellList (cutBoundary β w) (cutBoundary β w) :=
  openGlue (mergeCell (cutBoundary β w) (unitSlot w j) (mergeSlot w j) (mergeSlot_ne_unitSlot w j))
    (unitCell (cutBoundary β w) (unitSlot w j))

theorem chainClass_unitIdemCell (j : Fin (unitCorners w).length) :
    chainClass K d (unitIdemCell w j) =
      chainClass K d (idemCell (unitSlot w j) (mergeSlot w j)) :=
  chainClass_openGlue_mergeCell_unitCell rfl _ (unitSlot_src_eq_tgt j) (mergeSlot_src j)

/-- **The idempotent of a unit of the first family.** -/
theorem chainClass_idem_union_left (j : Fin (unitCorners w).length) :
    chainClass K d (((unitIdemCell w j).disjointUnion
        (relabelling (cutBoundary β' w') (cutBoundary β' w') (Equiv.refl _) (Equiv.refl _))).reindex
          (cutUnion w w') (cutUnion w w')) =
      chainClass K d (unitIdemCell (unionWords w w') (unitUnion w w' (.inl j))) := by
  obtain ⟨h₁, h₂⟩ := unitSlot_unitUnion_inl w w' j
  rw [chainClass_unitIdemCell, h₁, h₂]
  have e := congrArg (fun x => unionChains K d _ _ _ _ x (chainClass K d
    (relabelling (cutBoundary β' w') (cutBoundary β' w') (Equiv.refl _) (Equiv.refl _))))
      (chainClass_unitIdemCell (K := K) (d := d) w j)
  simp only [unionChains_chainClass] at e
  have e' := chainClass_reindex_congr (cutUnion w w') (cutUnion w w')
    (e.trans (chains_one_smul _).symm)
  rw [chains_one_smul] at e'
  rw [e', chainClass_idemCell_union rfl]
  rfl

/-- **The idempotent of a unit of the second family.** -/
theorem chainClass_idem_union_right (j : Fin (unitCorners w').length) :
    chainClass K d (((relabelling (cutBoundary β w) (cutBoundary β w) (Equiv.refl _)
        (Equiv.refl _)).disjointUnion (unitIdemCell w' j)).reindex
          (cutUnion w w') (cutUnion w w')) =
      chainClass K d (unitIdemCell (unionWords w w') (unitUnion w w' (.inr j))) := by
  obtain ⟨h₁, h₂⟩ := unitSlot_unitUnion_inr w w' j
  rw [chainClass_unitIdemCell, h₁, h₂]
  have e := congrArg (fun x => unionChains K d _ _ _ _ (chainClass K d
    (relabelling (cutBoundary β w) (cutBoundary β w) (Equiv.refl _) (Equiv.refl _))) x)
      (chainClass_unitIdemCell (K := K) (d := d) w' j)
  simp only [unionChains_chainClass] at e
  have e' := chainClass_reindex_congr (cutUnion w w') (cutUnion w w')
    (e.trans (chains_one_smul _).symm)
  rw [chains_one_smul] at e'
  rw [e', chainClass_idemCell_union' rfl]
  rfl

end ChainFactorization.CellList
