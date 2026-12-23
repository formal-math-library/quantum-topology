import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.CylinderShift
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ObjectsReached

/-!
# A relabelled bordism is the bordism between arcs

Gluing a relabelling between the relabellings of sheets onto arcs shows that a bordism is
isomorphic to any relabelling of it, composed with the arcs over the two bijections.

## Main results

* `CobordismLow.FramedBordism.Relabelling.nonempty_iso_arcs`.
-/

open Set CategoryTheory

noncomputable section

namespace CobordismLow

namespace FramedBordism.Relabelling

variable {X X' Y Y' : FramedPoints}

/-- A bordism is isomorphic to a relabelling of it composed with the arcs over the bijections at
its two ends. -/
theorem nonempty_iso_arcs {e : X.Bijection X'} {e' : Y.Bijection Y'} {M : FramedBordism X Y}
    {N : FramedBordism X' Y'} (r : Relabelling e e' M N) :
    Nonempty (M ≅ (FramedBordism.arcs e).comp (N.comp (FramedBordism.arcs e'.symm))) := by
  have h₁ : e'.trans (FramedPoints.Bijection.refl Y') = e' :=
    FramedPoints.Bijection.ext_toFun fun u hu ↦ by
      rw [FramedPoints.Bijection.toFun_trans _ _ hu, FramedPoints.Bijection.toFun_refl]
  have h₂ : e'.trans e'.symm = FramedPoints.Bijection.refl Y :=
    FramedPoints.Bijection.ext_toFun fun u hu ↦ by
      rw [FramedPoints.Bijection.toFun_trans _ _ hu, FramedPoints.Bijection.toFun_refl,
        FramedPoints.Bijection.symm_toFun_toFun _ hu]
  let t : Relabelling e' (.refl Y) (cylinder Y 1 zero_le_one) (FramedBordism.arcs e'.symm) :=
    ((ofPoints e' 1 zero_le_one).trans (Relabelling.arcs e'.symm)).cast h₁ h₂
  obtain ⟨i⟩ := ((Relabelling.arcs e).glue (r.glue t)).nonempty_iso
  obtain ⟨j⟩ := nonempty_cylinder_comp_iso (M.comp (cylinder Y 1 zero_le_one)) zero_le_one
  obtain ⟨k⟩ := M.nonempty_comp_cylinder_iso (Y := Y) zero_le_one
  exact ⟨(j ≪≫ k).symm ≪≫ i⟩

end FramedBordism.Relabelling

end CobordismLow
