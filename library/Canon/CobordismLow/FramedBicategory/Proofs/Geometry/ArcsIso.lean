import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ObjectsReached
import Canon.Lemmas.CobordismLow.Transfer.DisjUnionAlgebra

/-!
# Arcs over identities, composites and disjoint unions of bijections

Two bordisms onto which sheets of one object are relabelled over one bijection at the end are
isomorphic. Hence arcs over the identity are isomorphic to the identity, and composites and
disjoint unions of arcs to the arcs over the composite and over the disjoint union.

## Main results

* `CobordismLow.FramedBordism.nonempty_arcs_refl_iso_id`,
  `CobordismLow.FramedBordism.nonempty_arcs_comp_arcs_iso`,
  `CobordismLow.FramedBordism.nonempty_arcs_disjUnion_arcs_iso`.
-/

open CategoryTheory Bicategory

noncomputable section

namespace CobordismLow

namespace FramedBordism

variable {X X' X'' Y Y' : FramedPoints}

/-- Bordisms onto which sheets of one object are relabelled over one bijection at the end are
isomorphic. -/
theorem nonempty_iso_of_relabelled_sheets {e : X.Bijection Y} {K K' : FramedBordism X X}
    {M N : FramedBordism X Y} (hK : K.toSurface = X.sheet) (hK' : K'.toSurface = X.sheet)
    (r : Relabelling (.refl X) e K M) (s : Relabelling (.refl X) e K' N) :
    Nonempty (M ≅ N) := by
  have hl := le_max_left K.length K'.length
  have hl' := le_max_right K.length K'.length
  set L := max K.length K'.length
  let t : Relabelling ((FramedPoints.Bijection.refl X).trans (.refl X))
      ((FramedPoints.Bijection.refl X).trans e) (K.withLength L hl) (N.withLength L
        (s.length_eq ▸ hl')) :=
    (Relabelling.ofEq (M := K.withLength L hl) (N := K'.withLength L hl')
      (hK.trans hK'.symm) rfl).trans (s.withLength L hl' (s.length_eq ▸ hl'))
  let u := ((r.withLength L hl (r.length_eq ▸ hl)).symm.trans t).cast
    (g := .refl X) (g' := .refl Y)
    (FramedPoints.Bijection.ext fun _ ↦ rfl)
    (FramedPoints.Bijection.ext fun y ↦ e.toEquiv.apply_symm_apply y)
  obtain ⟨i⟩ := u.nonempty_iso
  exact ⟨(FramedTwoCell.shapeIso (M.withLength L (r.length_eq ▸ hl)) M rfl).symm ≪≫ i ≪≫
    FramedTwoCell.shapeIso (N.withLength L (s.length_eq ▸ hl')) N rfl⟩

/-- Arcs over the identity are isomorphic to the identity. -/
theorem nonempty_arcs_refl_iso_id (X : FramedPoints) :
    Nonempty (arcs (FramedPoints.Bijection.refl X) ≅ FramedBordism.id X) :=
  nonempty_iso_of_relabelled_sheets rfl rfl (Relabelling.arcs _)
    (Relabelling.refl (FramedBordism.id X))

/-- A composite of arcs is isomorphic to the arcs over the composite of the bijections. -/
theorem nonempty_arcs_comp_arcs_iso (e : X.Bijection X') (f : X'.Bijection X'') :
    Nonempty ((arcs e).comp (arcs f) ≅ arcs (e.trans f)) :=
  nonempty_iso_of_relabelled_sheets (cylinder_comp_toSurface X zero_le_one zero_le_one) rfl
    ((Relabelling.arcs e).glue
      (((Relabelling.ofPoints e 1 zero_le_one).trans (Relabelling.arcs f)).cast (g := e)
        (g' := e.trans f) (FramedPoints.Bijection.ext fun _ ↦ rfl) rfl))
    (Relabelling.arcs (e.trans f))

/-- A disjoint union of arcs is isomorphic to the arcs over the disjoint union of the
bijections. -/
theorem nonempty_arcs_disjUnion_arcs_iso (e : X.Bijection X') (f : Y.Bijection Y') :
    Nonempty ((arcs e).disjUnion (arcs f) ≅ arcs (e.disjUnion f)) :=
  nonempty_iso_of_relabelled_sheets
    (FramedPoints.sheet_disjUnion X Y).symm rfl
    (((Relabelling.arcs e).disjUnion (Relabelling.arcs f)).cast
      (FramedPoints.Bijection.disjUnion_refl X Y) rfl)
    (Relabelling.arcs (e.disjUnion f))

end FramedBordism

end CobordismLow
