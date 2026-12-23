import Canon.Lemmas.ClassicalLanglands.TopForm.Gluing
import Canon.Lemmas.SatakeTheory.DModuleFoundations.VectorFields
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# The tangent sheaf and the sheaf of top forms

Vector fields and top forms glue, so they are the sections of two sheaves of modules on a scheme
over a ring.

## Main definitions

* `ClassicalLanglands.tangentSheaf`: the sheaf with sections `vectorFields X U`.
* `ClassicalLanglands.topFormSheaf`: the sheaf with sections `TopForm X U`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

attribute [local instance] sectionsAlgebra

/-- The vector fields as a presheaf of abelian groups. -/
def vectorFieldAb : TopCat.Presheaf AddCommGrpCat.{u} X.left.toTopCat where
  obj U := AddCommGrpCat.of (vectorFields X U.unop)
  map i := AddCommGrpCat.ofHom
    (AddMonoidHom.mk' (restrictVectorField i.unop.le) (restrictVectorField_add _))
  map_id _ := rfl
  map_comp _ _ := rfl

instance (U : X.left.Opensᵒᵖ) :
    Module (X.left.ringCatSheaf.obj.obj U) ((vectorFieldAb X).obj U) :=
  inferInstanceAs (Module Γ(X.left, U.unop) (vectorFields X U.unop))

theorem vectorFieldAb_isSheaf : (vectorFieldAb X).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  exact fun ι U s hs => existsUnique_vectorField_gluing U s hs

/-- The tangent sheaf, with the vector fields as sections. -/
def tangentSheaf : X.left.Modules where
  val := PresheafOfModules.ofPresheaf (R := X.left.ringCatSheaf.obj) (vectorFieldAb X)
    fun _ _ i a θ => restrictVectorField_smul i.unop.le a θ
  isSheaf := vectorFieldAb_isSheaf X

/-- The top forms as a presheaf of abelian groups. -/
def topFormAb : TopCat.Presheaf AddCommGrpCat.{u} X.left.toTopCat where
  obj U := AddCommGrpCat.of (TopForm X U.unop)
  map i := AddCommGrpCat.ofHom (TopForm.restrict i.unop.le)
  map_id _ := rfl
  map_comp _ _ := rfl

instance (U : X.left.Opensᵒᵖ) :
    Module (X.left.ringCatSheaf.obj.obj U) ((topFormAb X).obj U) :=
  inferInstanceAs (Module Γ(X.left, U.unop) (TopForm X U.unop))

theorem topFormAb_isSheaf : (topFormAb X).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U s hs
  obtain ⟨t, ht⟩ := TopForm.exists_gluing U (le_iSup U) le_rfl s hs
  refine ⟨t, ht, fun t' ht' => TopForm.ext_nhds fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
  exact ⟨U i, le_iSup U i, hi, (ht' i).trans (ht i).symm⟩

/-- The sheaf of top forms as a sheaf of modules. -/
def topFormSheaf : X.left.Modules where
  val := PresheafOfModules.ofPresheaf (R := X.left.ringCatSheaf.obj) (topFormAb X)
    fun _ _ i a η => TopForm.restrict_smul i.unop.le a η
  isSheaf := topFormAb_isSheaf X

end ClassicalLanglands

end
