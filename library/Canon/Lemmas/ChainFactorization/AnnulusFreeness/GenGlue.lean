/-
Composing with a generator.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.GraftRelation
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.UnitInsert

/-!
# Composing with a generator

A composite with the generator of the words `w` is the cell grafted onto the standard annuli, so
the generators generate in the form in which cells are cut and grafted, and units at corners other
than the first kill them.

* `ChainFactorization.chainClass_openGlue_genCell`: composing is grafting.
* `ChainFactorization.chainClass_openGlue_genCell_eq_zero`: units kill the generators.
-/

universe w u

namespace ChainFactorization

open CellList

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ} {α β : OpenClosedBoundary L}
  {w : Fin β.numClosed → List L}

/-- The annuli of a generator become the standard annuli of a grafted cell. -/
theorem filterMap_glueRightItem_genAnnuli :
    (genAnnuli w).filterMap (glueRightItem (α := α)) = graftAnnuli w := by
  simp [genAnnuli, graftAnnuli, graftSlot, glueRightItem, List.filterMap_map,
    List.filterMap_flatMap, List.flatMap_eq_nil_iff.2, Function.comp_def, List.map_map, Prod.map]

/-- **Composing with a generator is grafting.** -/
theorem chainClass_openGlue_genCell (hw : ∀ c, w c ≠ []) {φ : CellList α (cutBoundary β w)}
    (hφ : φ.IsNodal) :
    chainClass K d (openGlue φ (genCell w)) = chainClass K d (graft w φ) ∧
      (graft w φ).IsNodal := by
  have hr := isNodal_genCell w hw
  obtain ⟨e, hs⟩ := chainClass_openGlue_strips (K := K) (d := d) (X := genAnnuli w)
    (S := genStrips w) rfl hφ hr
  have hkeys : ((genStrips w).map (·.1)).Nodup := by
    simp only [genStrips, List.map_map]
    exact (List.nodup_finRange _).map fun a b h => Sum.inl.inj ((cutSlot β w).injective h)
  have hroute : φ.filterMap (routeItem (routeTable (fun _ => none) (genStrips w))
      (inSlot (genAnnuli w ++ (genStrips w).flatMap stripItems))) = φ.map (graftItem w) := by
    rw [← List.filterMap_eq_map]
    refine List.filterMap_congr fun x _ => ?_
    cases x with
    | annulus c v => exact c.elim0
    | openOut i a =>
      obtain ⟨z, rfl⟩ := (cutSlot β w).surjective i
      cases z with
      | inl o =>
        have := routeTable_of_mem hkeys (z := (cutSlot β w (.inl o), o, _, _))
          (List.mem_map.2 ⟨o, List.mem_finRange o, rfl⟩)
        simp [routeItem, this, graftItem]
      | inr z =>
        have hn : cutSlot β w (.inr z) ∉ (genStrips w).map (·.1) := by
          simp [genStrips]
        have hslot := hr.inSlot_eq (o := cutSlot β w (.inr z))
          (a := (cutSlot β w (.inr z)).val) (List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.2 ⟨z.1, List.mem_finRange _,
              List.mem_map.2 ⟨z.2, List.mem_finRange _, rfl⟩⟩)))
        rw [genCell] at hslot
        simp [routeItem, routeTable_of_notMem hkeys hn, glueLeftItem, hslot, graftItem, graftSlot]
    | _ => rfl
  rw [hroute, filterMap_glueRightItem_genAnnuli] at e hs
  exact ⟨e, hs⟩

/-- **Units at corners other than the first kill the generators.** -/
theorem chainClass_openGlue_genCell_eq_zero (hw : ∀ c, w c ≠ []) {c : Fin β.numClosed}
    {k : Fin (w c).length} (hk : k.val ≠ 0)
    (hkeq : (w c).get (prevCorner k) = (w c).get k) :
    chainClass K d (openGlue (unitCell (cutBoundary β w) (cutSlot β w (.inr ⟨c, k⟩)))
      (genCell w)) = 0 := by
  have hu := isNodal_unitCell (T := cutBoundary β w) (cutSlot β w (.inr ⟨c, k⟩)) rfl
    (by simpa using hkeq)
  rw [(chainClass_openGlue_genCell (K := K) (d := d) hw hu).1,
    ← graftChain_chainClass K rfl hw hu, ← LinearMap.mem_ker]
  exact unitCells_le_ker K rfl hw (Submodule.subset_span ⟨[], _, 0, _, c, k, hk, rfl⟩)

end ChainFactorization
