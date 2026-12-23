import Canon.Lemmas.CategoryTheory.FourierMukai.Convolution
import Canon.Lemmas.ClassicalLanglands.Mukai.SchemeCategory
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Over a field the projections of a product and the law of a group scheme are flat

Every scheme over a field is flat, so projections of products of schemes over a field are flat.
The group law of a group scheme is a projection after the shear, which is an isomorphism.

## Main results

* `AlgebraicGeometry.Scheme.projectionsIn_flat`: the projections along which convolution uses
  base change are flat.
* `AlgebraicGeometry.Scheme.flat_mul`: the group law is flat.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GrpObj

noncomputable section

namespace CategoryTheory.GrpObj

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] (G : C) [GrpObj G]

/-- The shear of a group object. -/
def shear : G ⊗ G ≅ G ⊗ G where
  hom := lift (fst G G * snd G G) (snd G G)
  inv := lift (fst G G * (snd G G)⁻¹) (snd G G)
  hom_inv_id := by
    ext <;> simp [MonObj.comp_mul, GrpObj.comp_inv]
  inv_hom_id := by
    ext <;> simp [MonObj.comp_mul]

/-- The group law is a projection after the shear. -/
theorem shear_hom_fst : (shear G).hom ≫ fst G G = μ := by
  simp [shear, MonObj.mul_eq_mul]

end CategoryTheory.GrpObj

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [Field k]

/-- Over a field the projections along which convolution uses base change are flat. -/
theorem projectionsIn_flat :
    FourierMukai.ProjectionsIn fun (X Y : (quasicompactSeparated
      (Spec (CommRingCat.of k))).FullSubcategory) (f : X ⟶ Y) => Flat f.hom.left where
  fst_mem X Y := inferInstanceAs (Flat (pullback.fst X.obj.hom Y.obj.hom))
  snd_mem X Y := inferInstanceAs (Flat (pullback.snd X.obj.hom Y.obj.hom))
  whiskerLeft_fst_mem X Y Z := by
    have h : X ◁ fst Y Z = (α_ X Y Z).inv ≫ fst (X ⊗ Y) Z := by
      ext <;> simp
    have : IsIso ((α_ X Y Z).inv).hom.left :=
      inferInstanceAs (IsIso ((Over.forget _).map
        ((quasicompactSeparated (Spec (CommRingCat.of k))).ι.map (α_ X Y Z).inv)))
    have : Flat (fst (X ⊗ Y) Z).hom.left :=
      inferInstanceAs (Flat (pullback.fst (X ⊗ Y).obj.hom Z.obj.hom))
    rw [h]
    exact inferInstanceAs (Flat ((α_ X Y Z).inv.hom.left ≫ (fst (X ⊗ Y) Z).hom.left))

/-- Over a field the law of a group scheme is flat. -/
theorem flat_mul (G : Over (Spec (CommRingCat.of k))) [GrpObj G] : Flat μ[G].left := by
  rw [← GrpObj.shear_hom_fst G, Over.comp_left]
  have : IsIso (GrpObj.shear G).hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map (GrpObj.shear G).hom))
  have : Flat (fst G G).left := inferInstanceAs (Flat (pullback.fst G.hom G.hom))
  infer_instance

end AlgebraicGeometry.Scheme

end
