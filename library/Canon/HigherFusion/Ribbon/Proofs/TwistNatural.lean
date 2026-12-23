import Canon.HigherFusion.Ribbon.Proofs.MonochromeSections
import Canon.HigherFusion.Ribbon.Proofs.ReadingSurjective
import Canon.HigherFusion.Ribbon.Proofs.SlantTurns
import Canon.HigherFusion.Ribbon.Proofs.ValuePaths
import Canon.Lemmas.HigherFusion.Ribbon.ObjectClasses

/-!
# The twist of a complete ribbon category

In a ribbon category with complete delooping every object and every morphism of the truncation is
read from values on cells of at most one step, and the turn of a gap commutes with these steps.
So the loops of the full turn form a natural twist, and the values are sections that turn by it.

## Main results

* `HigherFusion.RotatedPictureExtension.exists_twist`: the twist, and every diagram of grids without a
  step is the value of a section that turns by it.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion

namespace RotatedPictureExtension

variable (C : RotatedPictureExtension) [MonoidalCategory (BraidedTruncation C.Y)]
  [BraidedCategory (BraidedTruncation C.Y)] (B : BraidedTruncationComparisons C.Y)

/-- **Every diagram of grids with at most one step is the value of a section of a value.** -/
theorem exists_readingSection_iso (J : BoxCell) (hJ : J.cell.len 2 ≤ 1)
    (z : (cellGroupoids (BraidedTruncation C.Y)).obj (op J)) :
    ∃ a : (C.G.obj (op (BoxCell.toPicture.obj J))) _⦋0⦌,
      Nonempty ((readingSection (B.push (𝟭 _)) a).obj
        (ULift.up (𝟙 (BoxCell.toPicture.obj J)).op : (pictureSet _).obj (op J)) ≅ z) := by
  let A := B.push (𝟭 (BraidedTruncation C.Y))
  have hc : ∀ (c : SimplexCategory), c.len ≤ 1 →
      ∀ z : ((gridDiagram (BraidedTruncation C.Y)).obj (op (colourIndex c)) : Cat),
        ∃ w, Nonempty (readingValue A C.isPresentation.1 C.isPresentation.2.1
          (colourIndex c) w ≅ z) := by
    intro c hc
    induction c using SimplexCategory.rec with
    | _ n =>
      obtain rfl | rfl : n = 0 ∨ n = 1 := by
        have : n ≤ 1 := hc
        omega
      · exact exists_readingValue_iso_zero A C.isPresentation.1 C.isPresentation.2.1
      · exact exists_readingValue_iso_one A C.isPresentation.1 C.isPresentation.2.1
  let k := BoxCell.toIndex.obj J
  obtain ⟨y, ⟨i⟩⟩ := exists_readingValue_iso A C.isPresentation.1 C.isPresentation.2.1 k
    (hc (k 2) hJ) z
  obtain ⟨c, hc'⟩ := (C.isWeakEquivalence_comparison (op J)).bijective_mapπ₀.2 (SSet.π₀.mk y)
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk, component_app_vertex] at hc'
  obtain ⟨j⟩ := nonempty_iso_left_of_π₀_eq
    (G := ((gridDiagram (BraidedTruncation C.Y)).obj (op k) : Cat))
    ((readingMap A C.isPresentation.1 C.isPresentation.2.1).app (op k)) hc'
  refine ⟨a, ⟨eqToIso ?_ ≪≫ j ≪≫ i⟩⟩
  refine (readingSection_obj A a _).trans ?_
  exact congrArg (fun b => readingValue A C.isPresentation.1 C.isPresentation.2.1 k
    (C.comparisonFamily.pointAt (op J) b)) (congrArg (fun u => u.app (op ⦋0⦌) a) (C.G.map_id _))

include B

/-- The turn of the section of a value at a picture of the cell of one point is the loop of the
full turn. -/
theorem map_turnHom_readingSection {X : PictureCell} (a : (C.G.obj (op X)) _⦋0⦌)
    (g : PictureCell.mk (squareCell 0) ⟶ X) (q : (pictureSet X).obj (op (squareBox 0)))
    (hq : q = ULift.up g.op) :
    HEq ((squareValue (BraidedTruncation C.Y)).map (GapTurning.turnHom
        (M := gridDiagram (BraidedTruncation C.Y)) (readingSection (B.push (𝟭 _)) a)
        hasOneGap_squareBox q (0 : Fin 1)))
      (C.turnIso ((C.G.map g.op).app (op ⦋0⦌) a)).hom := by
  have : IsIso ((𝟭 (BraidedTruncation C.Y)).map (C.endHom ((C.G.map g.op).app (op ⦋0⦌) a) 0)) :=
    inferInstance
  have h := map_turnHom_of_steps_eq (readingSection (B.push (𝟭 (BraidedTruncation C.Y))) a) g q
    (congrArg ULift.down hq)
    (squareValue_readingSection_source (B.push (𝟭 _)) a g 0)
    (squareValue_readingSection_obj (B.push (𝟭 _)) a g)
    (squareValue_readingSection_step (B.push (𝟭 _)) a g 0)
    (squareValue_readingSection_step (B.push (𝟭 _)) a g 1)
  simp only [Functor.id_obj, Functor.id_map] at h
  simp only [turnIso, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom]
  exact h

/-- The value of the section of a value at a picture of the cell of one point. -/
theorem squareValue_readingSection_of_eq {X : PictureCell} (a : (C.G.obj (op X)) _⦋0⦌)
    (g : PictureCell.mk (squareCell 0) ⟶ X) (q : (pictureSet X).obj (op (squareBox 0)))
    (hq : q = ULift.up g.op) :
    (squareValue (BraidedTruncation C.Y)).obj ((readingSection (B.push (𝟭 _)) a).obj q) =
      C.objectClass ((C.G.map g.op).app (op ⦋0⦌) a) := by
  subst hq
  exact squareValue_readingSection_obj _ a g

variable (hY : IsKMonoidal 2 0 C.Y)
include hY

/-- **The loops of the full turn commute with every morphism** between the objects of values. -/
theorem turnIso_comm {b b' : (C.G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌}
    (f : C.objectClass b ⟶ C.objectClass b') :
    (C.turnIso b).hom ≫ f = f ≫ (C.turnIso b').hom := by
  obtain ⟨z, e, he⟩ := gridDiagram.exists_obj_steps
    (k := BoxCell.toIndex.op.obj (op slantBox))
    (fun _ _ t => (![C.objectClass b, C.objectClass b'] : Fin 2 → BraidedTruncation C.Y) t)
    fun _ _ t => match t with
      | ⟨0, _⟩ => f
  obtain ⟨a, ⟨i⟩⟩ := C.exists_readingSection_iso B slantBox le_rfl z
  let X := BoxCell.toPicture.obj slantBox
  let r₀ : Fin 1 := 0
  exact comm_of_slant (readingSection (B.push (𝟭 _)) a)
    (ULift.up (𝟙 X).op : (pictureSet X).obj (op slantBox))
    (C.squareValue_readingSection_of_eq B a _ _ (map_slantEnd_up (𝟙 X) 0))
    (C.squareValue_readingSection_of_eq B a _ _ (map_slantEnd_up (𝟙 X) 1))
    (C.map_turnHom_readingSection B a _ _ (map_slantEnd_up (𝟙 X) 0))
    (C.map_turnHom_readingSection B a _ _ (map_slantEnd_up (𝟙 X) 1))
    i (e r₀ r₀ (0 : Fin 2)) (e r₀ r₀ (1 : Fin 2)) (he r₀ r₀ (0 : Fin 1))
    (fun u => turnIso_natural hY u) fun u => turnIso_natural hY u

/-- **The twist of a ribbon category with complete delooping**: a natural twist whose loops are
those of the full turn, by which the values turn. -/
theorem exists_twist :
    ∃ φ : 𝟭 (BraidedTruncation C.Y) ≅ 𝟭 (BraidedTruncation C.Y),
      Nonempty (C.FullTurnTwistComparisons φ) ∧ ∀ J : BoxCell, J.cell.len 2 = 0 →
        (TwistedSection.value φ (𝟙 (BoxCell.toPicture.obj J))).EssSurj := by
  choose b hb using C.exists_truncationObj_iso
  let e := fun x => (hb x).some
  let φ : 𝟭 (BraidedTruncation C.Y) ≅ 𝟭 (BraidedTruncation C.Y) :=
    NatIso.ofComponents (fun x => (e x).symm ≪≫ C.turnIso (b x) ≪≫ e x) fun {x y} f => by
      have h := C.turnIso_comm B hY ((e x).hom ≫ f ≫ (e y).inv)
      rw [← cancel_epi (e x).hom]
      simp only [Category.assoc] at h
      simp [← reassoc_of% h]
  have hφ : ∀ a, φ.hom.app (C.objectClass a) = (C.turnIso a).hom := fun a => by
    change (e _).inv ≫ (C.turnIso _).hom ≫ (e _).hom = _
    exact (congrArg ((e (C.objectClass a)).inv ≫ ·)
      (turnIso_natural hY (e (C.objectClass a)))).trans (Iso.inv_hom_id_assoc _ _)
  let thC : C.FullTurnTwistComparisons φ := ⟨B, fun a => by
    rw [hφ]
    exact IsIso.hom_inv_id_assoc (C.endHom a 0) (C.endHom a 1)⟩
  refine ⟨φ, ⟨thC⟩, fun J hJ => ⟨fun z => ?_⟩⟩
  obtain ⟨a, hi⟩ := C.exists_readingSection_iso B J (hJ.le.trans zero_le_one) z
  exact ⟨twistedReading thC (𝟭 _) (fun _ => rfl) a, hi⟩

end RotatedPictureExtension

end HigherFusion

end
