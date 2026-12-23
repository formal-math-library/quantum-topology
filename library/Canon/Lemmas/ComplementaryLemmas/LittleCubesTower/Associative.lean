import Canon.Lemmas.ComplementaryLemmas.LittleCubesTower.InertEdges
import Canon.Lemmas.FurtherTheory.CubeNerve.LittleIntervals
import Canon.Lemmas.InfinityCat.CoherentFullCoCartesian

/-!
# Little intervals lie over linear orders by a trivial fibration

The map from the ∞-operad of little intervals to the associative one, which remembers only the
order of the intervals, has the right lifting property against all monomorphisms.  It lists the
intervals in one interval from left to right.

## Main definitions and results

* `ComplementaryLemmas.LittleCubesTower.toAss`: the map to the associative ∞-operad, in every universe.
* `ComplementaryLemmas.LittleCubesTower.trivialFibrations_toAss`: it is a trivial fibration.
* `ComplementaryLemmas.LittleCubesTower.toAss_order`: the order from left to right.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite SSet InfinityCat CoherentNerve
open FurtherTheory.LittleIntervals FoundationalLemmas.LittleCubes
open Operad.LittleCubesTensor (fibreList leftEnd leftEnd_of pairwise_fibreList)

noncomputable section

namespace ComplementaryLemmas.LittleCubesTower

/-- The functor that reads maps of orders between the objects of little intervals. -/
def readOrders : DiscreteHoms (InducedCategory Assoc orders.obj) ⥤ Assoc :=
  DiscreteHoms.forget ⋙ inducedFunctor orders.obj

/-- The functor of orders is bijective on objects, so it only renames the objects. -/
theorem isIso_nerveMap_readOrders : IsIso (nerveMap readOrders) := by
  let K : Assoc ⥤ DiscreteHoms (InducedCategory Assoc orders.obj) :=
    { obj m := ⟨(m : ℕ)⟩
      map f := InducedCategory.homMk f }
  exact ⟨nerveMap K, rfl, rfl⟩

/-- **Little intervals over linear orders**: the map of ∞-operads is a trivial fibration. -/
theorem trivialFibrations_toAssoc : trivialFibrations toAssoc := by
  have : ∀ X Y : CubeFam 1, KanComplex (sHom X Y) := fun X Y =>
    inferInstanceAs (KanComplex (TopCat.toSSet.obj (TopCat.of (X ⟶ Y))))
  have hG := isConstantOnEdges_orders
  have hlift := rlp_monomorphisms_mapOfEnriched (discretize hG) (fun X => ⟨X.obj, rfl⟩)
    (rlp_monomorphisms_discretize hG (fun _ _ => orderMap_surjective) (fun X Y f g h => by
      rw [CubeFam.homEquiv'_eq, CubeFam.homEquiv'_eq]
      exact exists_edge h) fun _ _ _ => exists_filler)
  have := DiscreteHoms.isIso_toNerve (InducedCategory Assoc orders.obj)
  have := isIso_nerveMap_readOrders
  have hH : toAssoc = (mapOfEnriched (discretize hG) ≫ DiscreteHoms.toNerve _) ≫
      nerveMap readOrders := by
    ext d S
    exact toNerveApp_eq_discretize hG _ S
  rw [hH]
  change (MorphismProperty.monomorphisms SSet.{0}).rlp _
  exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.comp_mem _ _ _ hlift
    (MorphismProperty.of_isIso _ _)) (MorphismProperty.of_isIso _ _)

/-- The map from little intervals to linear orders that remembers the order of the intervals. -/
def toAss : LittleCubesOperad.lift.{u} 1 ⟶ assNerve.{u} :=
  SSet.uliftFunctor.{u, 0}.map toAssoc

/-- It keeps the maps of pointed sets. -/
theorem toAss_comp_assProj : toAss ≫ assProj = proj.{u} 1 := by
  have h : FurtherTheory.AssociativeCut.forgetMap.{0} ≫ nfinIso.hom = assProj := by
    rw [show FurtherTheory.AssociativeCut.forgetMap.{0} = assProj ≫ nfinIso.inv from rfl,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  ext d x
  have ht := congrArg (fun f => nfinHom.app d (f.app d x.down)) toAssoc_comp
  have hz := congrArg (fun f => f.app d (ULift.up (toAssoc.app d x.down))) h
  exact congrArg (fun y => UniverseLift.finPointedIso.hom.app d (ULift.up y)) (hz.symm.trans ht)

/-- **Little intervals over linear orders**: the map is a trivial fibration in every universe. -/
theorem trivialFibrations_toAss : trivialFibrations toAss.{u} := by
  change (MorphismProperty.monomorphisms SSet.{u}).rlp _
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  have := UniverseLift.hasLiftingProperty (Iso.refl _) (SSet.Ulift.boundaryArrowIso.{u, 0} m)
    (trivialFibrations_toAssoc ∂Δ[m].ι (MorphismProperty.monomorphisms.infer_property _))
  rwa [Iso.refl_hom, Category.comp_id] at this

/-- A section of the map to linear orders keeps the maps of pointed sets. -/
theorem trivialFibrationSection_comp_proj :
    trivialFibrationSection trivialFibrations_toAss.{u} ≫ proj 1 = assProj := by
  rw [← toAss_comp_assProj, trivialFibrationSection_comp_assoc]

/-- The map sends the edge of a morphism to the edge of its orders. -/
theorem toAss_edge {m n : ℕ} (f : CubeFam.Hom 1 m n) :
    toAss.{u}.app _ (ULift.up (LittleCubesOperad.edge f)) = assEdge (orderMap f) :=
  congrArg ULift.up (toNerveApp_ofNerve_mk₁ isConstantOnEdges_orders _)

/-- In a list ordered by a relation, one of two elements comes before the other if they are not
related the other way round. -/
theorem pair_sublist_of_pairwise {α : Type*} {r : α → α → Prop} {l : List α} (hl : l.Pairwise r)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) (hab : ¬ r b a) : [a, b].Sublist l := by
  induction l with
  | nil => exact (List.not_mem_nil ha).elim
  | cons x t ih =>
    obtain ⟨hx, ht⟩ := List.pairwise_cons.1 hl
    rcases List.mem_cons.1 hb with rfl | hb'
    · exact (hab (hx a ((List.mem_cons.1 ha).resolve_left hne))).elim
    · rcases List.mem_cons.1 ha with rfl | ha'
      · exact (List.singleton_sublist.2 hb').cons_cons _
      · exact (ih ht ha' hb').cons _

/-- The orders list the intervals in one interval from left to right. -/
theorem sublist_fibre_orderMap {m n : ℕ} (f : CubeFam.Hom 1 m n) {i i' : Fin m} {j : Fin n}
    {c c' : RectEmb 1} (h : f.1 i = Sum.inr ⟨j, c⟩) (h' : f.1 i' = Sum.inr ⟨j, c'⟩)
    (hc : c.shift 0 < c'.shift 0) : [i, i'].Sublist ((orderMap f).fibre j) := by
  have g : (homHomeo 1 m n f).1 i = some (j, toCorner c) := congrArg (slotEquiv 1 n) h
  have g' : (homHomeo 1 m n f).1 i' = some (j, toCorner c') := congrArg (slotEquiv 1 n) h'
  have hne : i ≠ i' := by
    rintro rfl
    cases h.symm.trans h'
    exact lt_irrefl _ hc
  refine pair_sublist_of_pairwise (pairwise_fibreList (homHomeo 1 m n f) j)
    ((Operad.LittleCubesTensor.mem_fibreList _).2 (congrArg (Option.map Prod.fst) g))
    ((Operad.LittleCubesTensor.mem_fibreList _).2 (congrArg (Option.map Prod.fst) g')) hne
    fun hlt => ?_
  rw [leftEnd_of g, leftEnd_of g'] at hlt
  have hd := Operad.LittleCubesTensor.hi_le_lo_of_disjoint
    ((disjoint_openBox_toCorner _ _).2 (f.2 i' i j c' c hne.symm h' h)) hlt.le
  simp only [toCorner] at hd
  linarith [c.scale_pos 0, c'.scale_pos 0]

/-- The map lists the intervals in one interval from left to right. -/
theorem toAss_order {e : (LittleCubesOperad.lift.{u} 1) _⦋1⦌} {m n : ℕ} {f : CubeFam.Hom 1 m n}
    (he : e = ULift.up (LittleCubesOperad.edge f)) :
    ∃ α : Ass.Hom m n, toAss.app _ e = assEdge α ∧ ∀ i i' j c c', f.1 i = Sum.inr ⟨j, c⟩ →
      f.1 i' = Sum.inr ⟨j, c'⟩ → c.shift 0 < c'.shift 0 → [i, i'].Sublist (α.fibre j) :=
  ⟨orderMap f, he ▸ toAss_edge f, fun _ _ _ _ _ h h' hc => sublist_fibre_orderMap f h h' hc⟩

end ComplementaryLemmas.LittleCubesTower

end
