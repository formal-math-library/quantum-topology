import Canon.CategoryTheory.Bicategory.Monoidal.DualPair
import Canon.Lemmas.Bicategory.DiscDeloop

/-!
# Swallowtail composites under a change of the constraint cells

On `DiscDeloop G A` the constraint cells may be moved by an invertible modification of the
associator, a function `h` of three objects, and of the two unitors, functions `u` and `v` of one
object. The result `DiscDeloop.gauged h u v` has pentagonator the coboundary of `h` and 2-unitors
made from `h`, `u` and `v`, none of which need vanish. A dual pair with cusp cells `α`, `β` of the
structure with identity constraints becomes the one with cusp cells
`α + u L - v L - h L R L` and `β - u R + v R + h R L R`, so the swallowtail composites of a dual
pair of `gauged h u v` are the difference of the transported cusp cells. This is proved here from
the two pastings, for all `h`, `u`, `v`.
-/

universe w u₁

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.DiscDeloop

variable {G : Type u₁} [AddCommGroup G] {A : Type w} [AddCommGroup A]

omit [AddCommGroup G] in
/-- In `DiscDeloop G A` the counit of an adjoint equivalence is the negative of its unit. -/
theorem val_equivalence_counit_hom {a b : DiscDeloop G A} (e : Bicategory.Equivalence a b) :
    val A e.counit.hom = -val A e.unit.hom := by
  have ht := congrArg (val A) e.left_triangle_hom
  simp [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso] at ht
  exact eq_neg_of_add_eq_zero_right ht

/-- In `DiscDeloop G A` the unit of the associator's adjoint equivalence is `0`. -/
theorem val_assocUnitIso_hom (X Y Z : DiscDeloop G A) :
    val A ((tensorAssociator G A).assocUnitIso X Y Z).hom = 0 := rfl

/-- In `DiscDeloop G A` the counit of the associator's adjoint equivalence is `0`. -/
theorem val_assocCounitIso_hom (X Y Z : DiscDeloop G A) :
    val A ((tensorAssociator G A).assocCounitIso X Y Z).hom = 0 := by
  simp [TensorAssociator.assocCounitIso, tensorAssociator, equivOfEq,
    Bicategory.Equivalence.mkOfAdjointifyCounit, adjointifyCounit, bicategoricalIsoComp]

/-- In `DiscDeloop G A` the inverse associator has naturality cells `0`. -/
theorem val_assocInvNat_hom {X Y Z X' Y' Z' : DiscDeloop G A} (f : X ⟶ X') (g : Y ⟶ Y')
    (k : Z ⟶ Z') : val A ((tensorAssociator G A).assocInvNat f g k).hom = 0 := rfl

variable (h : G → G → G → A) (u v : G → A)

/-- The monoidal bicategory on `DiscDeloop G A` obtained from the one with identity constraints by
changing the associator by `h` and the unitors by `u` and `v`. -/
def gauged : MonoidalBicategory (DiscDeloop G A) where
  toTensorAssociator := tensorAssociator G A
  pentagonator := pentagonator A fun a b c d =>
    h a b c + h a (b + c) d + h b c d - h (a + b) c d - h a b (c + d)
  associahedron := (associahedron_iff _).mpr fun a b c d e => by
    simp only [add_assoc]
    abel
  tensorUnit := tensorUnit G A
  twoUnitors := twoUnitors A (fun a b => h 0 a b + u (a + b) - u a)
    (fun a b => h a 0 b + u b - v a) (fun a b => h a b 0 + v b - v (a + b))
  unitPrism₂ := by
    intro a c d
    apply val_injective
    simp [bicategoricalComp]
    abel
  unitPrism₃ := by
    intro a b d
    apply val_injective
    simp [bicategoricalComp]
    abel

/-- The six unitor cells of `gauged h u v` are `0`. -/
theorem val_unitorCells_gauged {X Y : DiscDeloop G A} (f : X ⟶ Y) :
    val A ((gauged h u v).unitorCells X Y f).1.hom = 0 ∧
      val A ((gauged h u v).unitorCells X Y f).2.1.hom = 0 ∧
      val A ((gauged h u v).unitorCells X Y f).2.2.1.hom = 0 ∧
      val A ((gauged h u v).unitorCells X Y f).2.2.2.1.hom = 0 ∧
      val A ((gauged h u v).unitorCells X Y f).2.2.2.2.1.hom = 0 ∧
      val A ((gauged h u v).unitorCells X Y f).2.2.2.2.2.hom = 0 := by
  refine ⟨rfl, ?_, rfl, ?_, rfl, rfl⟩ <;>
  exact (val_equivalence_counit_hom _).trans neg_zero

/-- The dual pair of `gauged h u v` on the objects `L` and `-L` with cusp cells `a` and `b`. -/
def gaugedPair (L : G) (a b : A) : (gauged h u v).DualPair where
  left := ⟨L⟩
  right := ⟨-L⟩
  ev := ⟨DiscDeloop.ext (add_neg_cancel L)⟩
  coev := ⟨DiscDeloop.ext (neg_add_cancel L).symm⟩
  cuspLeft := isoOf a
  cuspRight := isoOf b

section Values

open TensorAssociator TensorUnit

variable {X X' Y Y' Z Z' W : DiscDeloop G A}

/-- In `gauged h u v` the tensor of two 2-cells has the sum of their values. -/
theorem val_gauged_tensorHomIso {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} (e₁ : f ≅ f')
    (e₂ : g ≅ g') :
    val A ((gauged h u v).tensorHomIso e₁ e₂).hom = val A e₁.hom + val A e₂.hom := rfl

/-- In `gauged h u v` the tensorator is `0`. -/
theorem val_gauged_tensorator (f : X ⟶ X') (f' : X' ⟶ Z) (g : Y ⟶ Y') (g' : Y' ⟶ W) :
    val A (tensorator (gauged h u v).tensor f f' g g').hom = 0 := neg_zero

/-- In `gauged h u v` the comparison `𝟙 ⊗ 𝟙 ≅ 𝟙` is `0`. -/
theorem val_gauged_tensorIdIso (X Y : DiscDeloop G A) :
    val A ((gauged h u v).tensorIdIso X Y).hom = 0 := rfl

/-- In `gauged h u v` the naturality cells of the associator are `0`. -/
theorem val_gauged_assocNat (f : X ⟶ X') (g : Y ⟶ Y') (k : Z ⟶ Z') :
    val A ((gauged h u v).assocNat f g k).hom = 0 ∧
      val A ((gauged h u v).assocInvNat f g k).hom = 0 := ⟨rfl, rfl⟩

/-- In `gauged h u v` the naturality cells of the unitors are `0`. -/
theorem val_gauged_unitorNat (f : X ⟶ X') :
    val A ((gauged h u v).tensorUnit.lNat f).hom = 0 ∧
      val A ((gauged h u v).tensorUnit.rNat f).hom = 0 := ⟨rfl, rfl⟩

/-- In `gauged h u v` the unit and the counit of the associator are `0`. -/
theorem val_gauged_assoc (X Y Z : DiscDeloop G A) :
    val A ((gauged h u v).assocUnitIso X Y Z).hom = 0 ∧
      val A ((gauged h u v).assocCounitIso X Y Z).hom = 0 :=
  ⟨val_assocUnitIso_hom X Y Z, val_assocCounitIso_hom X Y Z⟩

/-- The pentagonator of `gauged h u v` is the coboundary of `h`. -/
theorem val_gauged_pentagonator (X Y Z W : DiscDeloop G A) :
    val A ((gauged h u v).pentagonator.app X Y Z W).hom =
      h X.pt Y.pt Z.pt + h X.pt (Y.pt + Z.pt) W.pt + h Y.pt Z.pt W.pt
        - h (X.pt + Y.pt) Z.pt W.pt - h X.pt Y.pt (Z.pt + W.pt) := rfl

/-- The three 2-unitors of `gauged h u v`. -/
theorem val_gauged_twoUnitors (X Y : DiscDeloop G A) :
    val A ((gauged h u v).twoUnitors.leftApp X Y).hom =
        h 0 X.pt Y.pt + u (X.pt + Y.pt) - u X.pt ∧
      val A ((gauged h u v).twoUnitors.middleApp X Y).hom = h X.pt 0 Y.pt + u Y.pt - v X.pt ∧
      val A ((gauged h u v).twoUnitors.rightApp X Y).hom =
        h X.pt Y.pt 0 + v Y.pt - v (X.pt + Y.pt) := ⟨rfl, rfl, rfl⟩

/-- The unit object of `gauged h u v` is `0`. -/
theorem gauged_unit_pt : (gauged h u v).tensorUnit.unit.pt = 0 := rfl

end Values

set_option synthInstance.maxHeartbeats 400000 in
/-- In `gauged h u v` the comparison `l_I ≅ r_I` is the difference `u 0 - v 0` of the changes of
the two unitors at the unit object. -/
theorem val_unitorComparison_gauged :
    val A (gauged h u v).unitorComparison.hom = u 0 - v 0 := by
  simp only [MonoidalBicategory.unitorComparison, bicategoricalIsoComp, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, val_comp, val_whiskerLeft,
    val_whiskerRight, val_id, val_inv, val_gauged_unitorNat, val_gauged_twoUnitors,
    val_unitorCells_gauged, gauged_unit_pt]
  simp [BicategoricalCoherence.iso]
  abel

set_option synthInstance.maxHeartbeats 400000 in
/-- In `gauged h u v` the comparison `l•_I ≅ r•_I` is `v 0 - u 0`. -/
theorem val_unitorInvComparison_gauged :
    val A (gauged h u v).unitorInvComparison.hom = v 0 - u 0 := by
  simp only [MonoidalBicategory.unitorComparison, MonoidalBicategory.unitorInvComparison,
    bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, val_comp, val_whiskerLeft,
    val_whiskerRight, val_id, val_inv, val_gauged_unitorNat, val_gauged_twoUnitors,
    val_unitorCells_gauged, gauged_unit_pt]
  simp [BicategoricalCoherence.iso]
  abel

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The constraint part of the swallowtail composite (E) in `gauged h u v`. -/
theorem val_swallowtailEvCore_gauged {L R : DiscDeloop G A}
    (e : (gauged h u v).tensorObj L R ⟶ (gauged h u v).tensorUnit.unit)
    (c : (gauged h u v).tensorUnit.unit ⟶ (gauged h u v).tensorObj R L) :
    val A ((gauged h u v).swallowtailEvCore e c).hom =
      u R.pt - v R.pt - h R.pt L.pt R.pt + u L.pt - v L.pt - h L.pt R.pt L.pt := by
  simp only [MonoidalBicategory.swallowtailEvCore, MonoidalBicategory.pathTensorId,
    MonoidalBicategory.idTensorPath, MonoidalBicategory.unitorComparison, bicategoricalIsoComp,
    TensorAssociator.whiskerTensorLeft, TensorAssociator.whiskerTensorRight,
    TensorAssociator.tensorInterchange, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, val_comp, val_whiskerLeft, val_whiskerRight, val_id,
    val_inv, val_gauged_tensorHomIso, val_gauged_tensorator, val_gauged_tensorIdIso,
    val_gauged_assocNat, val_gauged_unitorNat, val_gauged_assoc, val_gauged_pentagonator,
    val_gauged_twoUnitors, val_leftUnitor_hom, val_rightUnitor_hom,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.left_iso,
    BicategoricalCoherence.left'_iso,
    neg_zero, add_zero, zero_add, val_unitorCells_gauged, gauged_unit_pt]
  simp [BicategoricalCoherence.iso]
  have hLR : L.pt + R.pt = 0 := congrArg DiscDeloop.pt e.eq
  rw [hLR, add_comm R.pt L.pt, hLR]
  abel

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The constraint part of the swallowtail composite (C) in `gauged h u v`. -/
theorem val_swallowtailCoevCore_gauged {L R : DiscDeloop G A}
    (e : (gauged h u v).tensorObj L R ⟶ (gauged h u v).tensorUnit.unit)
    (c : (gauged h u v).tensorUnit.unit ⟶ (gauged h u v).tensorObj R L) :
    val A ((gauged h u v).swallowtailCoevCore e c).hom =
      -(u R.pt - v R.pt - h R.pt L.pt R.pt + u L.pt - v L.pt - h L.pt R.pt L.pt) := by
  simp only [MonoidalBicategory.swallowtailCoevCore, MonoidalBicategory.pathTensorId,
    MonoidalBicategory.idTensorPath, MonoidalBicategory.unitorComparison,
    MonoidalBicategory.unitorInvComparison, bicategoricalIsoComp,
    TensorAssociator.whiskerTensorLeft, TensorAssociator.whiskerTensorRight,
    TensorAssociator.tensorInterchange, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, val_comp, val_whiskerLeft, val_whiskerRight, val_id,
    val_inv, val_gauged_tensorHomIso, val_gauged_tensorator, val_gauged_tensorIdIso,
    val_gauged_assocNat, val_gauged_unitorNat, val_gauged_assoc, val_gauged_pentagonator,
    val_gauged_twoUnitors, val_leftUnitor_hom, val_rightUnitor_hom,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.left_iso,
    BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso,
    neg_zero, add_zero, zero_add, val_unitorCells_gauged, gauged_unit_pt]
  simp [BicategoricalCoherence.iso]
  have hLR : L.pt + R.pt = 0 := congrArg DiscDeloop.pt e.eq
  rw [hLR, add_comm R.pt L.pt, hLR]
  abel

/-- The swallowtail composite (E) of a dual pair of `gauged h u v` is the difference `β - α` of
its cusp cells transported to identity constraints. -/
theorem val_swallowtailEv_gauged (P : (gauged h u v).DualPair) :
    val A P.swallowtailEv.hom =
      (val A P.cuspRight.hom + u P.right.pt - v P.right.pt - h P.right.pt P.left.pt P.right.pt) -
      (val A P.cuspLeft.hom - u P.left.pt + v P.left.pt + h P.left.pt P.right.pt P.left.pt) := by
  simp only [MonoidalBicategory.DualPair.swallowtailEv, bicategoricalIsoComp, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom, val_comp, val_whiskerRight, val_id, val_inv,
    val_gauged_tensorHomIso, val_gauged_tensorIdIso, val_swallowtailEvCore_gauged]
  simp [BicategoricalCoherence.iso]
  abel

/-- The swallowtail composite (C) of a dual pair of `gauged h u v` is the difference `α - β` of
its cusp cells transported to identity constraints. -/
theorem val_swallowtailCoev_gauged (P : (gauged h u v).DualPair) :
    val A P.swallowtailCoev.hom =
      (val A P.cuspLeft.hom - u P.left.pt + v P.left.pt + h P.left.pt P.right.pt P.left.pt) -
      (val A P.cuspRight.hom + u P.right.pt - v P.right.pt
        - h P.right.pt P.left.pt P.right.pt) := by
  simp only [MonoidalBicategory.DualPair.swallowtailCoev, bicategoricalIsoComp, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, val_comp, val_whiskerLeft, val_id, val_inv,
    val_gauged_tensorHomIso, val_gauged_tensorIdIso, val_swallowtailCoevCore_gauged]
  simp [BicategoricalCoherence.iso]
  abel

/-- A dual pair of `gauged h u v` is coherent exactly when its two cusp cells, transported to
identity constraints, are equal. -/
theorem isCoherent_gauged_iff (P : (gauged h u v).DualPair) :
    P.IsCoherent ↔
      val A P.cuspRight.hom + u P.right.pt - v P.right.pt - h P.right.pt P.left.pt P.right.pt =
        val A P.cuspLeft.hom - u P.left.pt + v P.left.pt + h P.left.pt P.right.pt P.left.pt := by
  refine ⟨fun hP => ?_, fun hP => ⟨val_injective ?_, val_injective ?_⟩⟩
  · have he := congrArg (val A) hP.swallowtailEv_hom
    rw [val_swallowtailEv_gauged, val_id] at he
    exact sub_eq_zero.mp he
  · rw [val_swallowtailEv_gauged, val_id, hP, sub_self]
  · rw [val_swallowtailCoev_gauged, val_id, hP, sub_self]

/-- `gaugedPair h u v L a b` is coherent exactly when
`b + u (-L) - v (-L) - h (-L) L (-L) = a - u L + v L + h L (-L) L`. -/
theorem isCoherent_gaugedPair_iff (L : G) (a b : A) :
    (gaugedPair h u v L a b).IsCoherent ↔
      b + u (-L) - v (-L) - h (-L) L (-L) = a - u L + v L + h L (-L) L :=
  isCoherent_gauged_iff h u v _

end CategoryTheory.Bicategory.DiscDeloop
