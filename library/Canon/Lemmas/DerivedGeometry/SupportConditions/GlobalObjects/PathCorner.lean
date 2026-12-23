import Canon.Lemmas.DerivedGeometry.QuasiSmooth.FibreProduct
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.StrictPathDiagram

/-!
# The corner of a strict path

A map `f : X ⟶ S` of commutative dg algebras has as mapping path algebra its fibre product with an
end of the paths in `S`.  The projection to `X` is a quasi-isomorphism, and stays one in the
semifree resolutions when `X` is connective.

## Main results

* `DerivedGeometry.PathForms.isHomologyBijective_fibreFst`: the projection.
* `DerivedGeometry.isHomologyBijective_resolutionMap_fibreFst`: in the resolutions.
-/

universe u

open CategoryTheory CommDGAlgCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The mapping path algebra of a map is quasi-isomorphic to its source. -/
theorem PathForms.isHomologyBijective_fibreFst {X S : CommDGAlgCat.{u} k} (f : X ⟶ S) (v : Fin 2) :
    IsHomologyBijective (fibreFst f (PathForms.eval S v)) := by
  let F := CommDGAlgCat.fibreProduct f (PathForms.eval S v)
  let lift : X.obj.carrier → F.obj.carrier := fun x =>
    fibreMk x ((PathForms.const S).hom.toAlgHom (f.hom.toAlgHom x))
      (PathForms.eval_const v _).symm
  have hd : ∀ x, F.obj.d (lift x) = lift (X.obj.d x) := fun x => fibre_ext rfl (by
    show (PathForms.obj S).obj.d ((PathForms.const S).hom.toAlgHom _) =
      (PathForms.const S).hom.toAlgHom (f.hom.toAlgHom (X.obj.d x))
    rw [← (PathForms.const S).hom.map_d, ← f.hom.map_d])
  refine ⟨fun y hy => ⟨lift y, 0, (hd y).trans ?_, by rw [map_zero, add_zero]; rfl⟩,
    fun a ha ⟨x, hx⟩ => ?_⟩
  · rw [hy]
    exact fibre_ext (map_zero _).symm (by
      show (PathForms.const S).hom.toAlgHom (f.hom.toAlgHom 0) = _
      rw [map_zero, map_zero]
      rfl)
  let q := (fibreSnd f (PathForms.eval S v)).hom.toAlgHom (a - F.obj.d (lift x))
  have hq : (PathForms.obj S).obj.d q = 0 := by
    rw [← (fibreSnd _ _).hom.map_d, map_sub, ha, DGAlgCat.d_d, sub_zero, map_zero]
  have hfst : (fibreFst f (PathForms.eval S v)).hom.toAlgHom (a - F.obj.d (lift x)) = 0 := by
    rw [map_sub, (fibreFst _ _).hom.map_d, sub_eq_zero]
    exact hx.symm
  have hqv : (PathForms.eval S v).hom.toAlgHom q = 0 := by
    refine (Subtype.property (a - F.obj.d (lift x) :
      FibreCarrier f (PathForms.eval S v))).symm.trans ?_
    exact (congrArg f.hom.toAlgHom hfst).trans (map_zero _)
  obtain ⟨c, b, hc, hcb⟩ := (PathForms.isHomologyBijective_const S).1 q hq
  have hb : c + S.obj.d ((PathForms.eval S v).hom.toAlgHom b) = 0 := by
    rw [← PathForms.eval_const v c, ← (PathForms.eval S v).hom.map_d, ← map_add, hcb, hqv]
  refine ⟨lift x + fibreMk 0 (b - (PathForms.const S).hom.toAlgHom
    ((PathForms.eval S v).hom.toAlgHom b)) (by rw [map_zero, map_sub, PathForms.eval_const,
      sub_self]), fibre_ext ?_ ?_⟩
  · rw [map_add, map_add, (fibreFst _ _).hom.map_d, (fibreFst _ _).hom.map_d]
    show X.obj.d x + X.obj.d 0 = _
    rw [map_zero, add_zero, hx]
  · rw [map_add, map_add, (fibreSnd _ _).hom.map_d (fibreMk _ _ _)]
    show _ + (PathForms.obj S).obj.d (b - _) = _
    rw [map_sub, ← (PathForms.const S).hom.map_d, eq_neg_of_add_eq_zero_right hb, map_neg,
      sub_neg_eq_add, add_comm ((PathForms.obj S).obj.d b), hcb]
    show _ + (fibreSnd f _).hom.toAlgHom (a - F.obj.d (lift x)) = _
    rw [map_sub]
    exact add_sub_cancel _ _

/-- The resolved mapping path algebra of a connective algebra is quasi-isomorphic to its
resolution. -/
theorem isHomologyBijective_resolutionMap_fibreFst {X S : CommDGAlgCat.{u} k} (f : X ⟶ S)
    (v : Fin 2) (hX : ∀ m : ℤ, m < 0 → ∀ a ∈ X.obj.deg m, a = 0) :
    IsHomologyBijective (resolutionMap (fibreFst f (PathForms.eval S v))) := by
  have h := PathForms.isHomologyBijective_fibreFst f v
  refine IsHomologyBijective.of_trans (isHomologyBijective_resolutionProj_of_exact fun m hm a ha _ =>
    ⟨0, (map_zero _).trans (hX m hm a ha).symm⟩) ?_
  rw [resolutionMap_proj]
  exact (isHomologyBijective_resolutionProj_of_exact fun m hm a ha hda =>
    h.2 a hda ⟨0, (map_zero _).trans (hX m hm _ ((fibreFst f _).hom.map_mem ha)).symm⟩).trans h

end DerivedGeometry
