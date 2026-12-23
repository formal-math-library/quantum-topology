/-
The symmetric monoidal category of defect bordisms.
-/
import Canon.AlgebraicTopology.TQFT.Defect.StratifiedCategory
import Canon.Lemmas.OrientedStratified.DefectBordisms

/-!
# The category of defect bordisms

The closed stratified manifolds modelled on local neighbourhoods and the classes of stratified
bordisms modelled on them in the interior form a symmetric monoidal subcategory of stratified
bordisms.

## Main definitions

* `OrientedStratified.DefectObject n`: the objects.
* `OrientedStratified.defectCategory`: the category.
* `OrientedStratified.defectInclusion`: the inclusion in stratified bordisms.
* `OrientedStratified.defectSymmetricCategory`: its symmetric monoidal structure.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace OrientedStratified

open Bord

variable {n : ℕ}

theorem isDefectMorphism_mk {M N : Closed.{0} n} (hM : IsDefectObject M) (hN : IsDefectObject N)
    {W : Bord M N} (hW : W.IsDefect) : IsDefectMorphism (Class.mk W) :=
  ⟨hM, hN, W, rfl, hW⟩

theorem IsDefectMorphism.comp {M N P : Closed.{0} n} {f : Class M N} {g : Class N P}
    (hf : IsDefectMorphism f) (hg : IsDefectMorphism g) : IsDefectMorphism (Class.comp f g) := by
  obtain ⟨hM, hN, W, rfl, hW⟩ := hf
  obtain ⟨-, hP, V, rfl, hV⟩ := hg
  exact isDefectMorphism_mk hM hP (hW.comp hN hV)

theorem IsDefectMorphism.sum {M N M' N' : Closed.{0} n} {f : Class M N} {g : Class M' N'}
    (hf : IsDefectMorphism f) (hg : IsDefectMorphism g) : IsDefectMorphism (Class.sum f g) := by
  obtain ⟨hM, hN, W, rfl, hW⟩ := hf
  obtain ⟨hM', hN', V, rfl, hV⟩ := hg
  exact isDefectMorphism_mk (isDefectObject_sum hM hM') (isDefectObject_sum hN hN') (hW.sum hV)

/-- An object of defect bordisms: a closed stratified manifold with a neighbourhood of each point
isomorphic to a local neighbourhood.

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.9

Convention: the source's n + 1 is n + 1 here, charts are asked to exist and no system of them is chosen; in dimension zero top strata carry the orientation of the manifold. -/
structure DefectObject (n : ℕ) where
  /-- The closed stratified manifold. -/
  toClosed : Closed.{0} n
  /-- Every point has a neighbourhood isomorphic to a local neighbourhood. -/
  isDefectObject : IsDefectObject toClosed

/-- An isomorphism of manifolds between two objects gives a morphism of defect bordisms. -/
theorem isDefectMorphism_homeoHom {M N : DefectObject n} {e : M.1.carrier ≃ₜ N.1.carrier}
    (he : Closed.IsIso e) : IsDefectMorphism (homeoHom e he) :=
  isDefectMorphism_mk M.isDefectObject N.isDefectObject (isDefect_ofHomeo e he M.isDefectObject)

/-- The category of defect bordisms of dimension `n + 1`: its objects are the objects of defect
bordisms and its morphisms those morphisms of stratified bordisms that have a representative with
a neighbourhood of each interior point isomorphic to a local neighbourhood, composed as stratified
bordisms. With `OrientedStratified.defectSymmetricCategory` it is symmetric monoidal.

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.9
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.8

Convention: the source's n is n + 1; equivalences do not compare orientations of manifolds, so one representative has the property. -/
instance defectCategory : Category (DefectObject n) where
  Hom M N := {f : M.1 ⟶ N.1 // IsDefectMorphism f}
  id M := ⟨𝟙 M.1, isDefectMorphism_mk M.isDefectObject M.isDefectObject
    (isDefect_cylinder M.1 M.isDefectObject)⟩
  comp f g := ⟨f.1 ≫ g.1, f.2.comp g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The inclusion of defect bordisms in stratified bordisms; it is faithful. -/
def defectInclusion (n : ℕ) : DefectObject n ⥤ Closed.{0} n where
  obj M := M.1
  map f := f.1

/-- An isomorphism of manifolds as an isomorphism of defect bordisms. -/
def defectHomeoIso {M N : DefectObject n} (e : M.1.carrier ≃ₜ N.1.carrier) (he : Closed.IsIso e) :
    M ≅ N where
  hom := ⟨homeoHom e he, isDefectMorphism_homeoHom he⟩
  inv := ⟨homeoHom e.symm he.symm, isDefectMorphism_homeoHom he.symm⟩
  hom_inv_id := Subtype.ext (homeoIso e he).hom_inv_id
  inv_hom_id := Subtype.ext (homeoIso e he).inv_hom_id

instance defectMonoidalStruct : MonoidalCategoryStruct (DefectObject n) where
  tensorObj M N := ⟨M.1.sum N.1, isDefectObject_sum M.isDefectObject N.isDefectObject⟩
  whiskerLeft M _ _ f := ⟨M.1 ◁ f.1, IsDefectMorphism.sum (𝟙 M : M ⟶ M).2 f.2⟩
  whiskerRight f N := ⟨f.1 ▷ N.1, IsDefectMorphism.sum f.2 (𝟙 N : N ⟶ N).2⟩
  tensorHom f g := ⟨f.1 ⊗ₘ g.1, IsDefectMorphism.sum f.2 g.2⟩
  tensorUnit := ⟨Closed.empty n, isDefectObject_empty n⟩
  associator M N P := defectHomeoIso (assocHomeo M.1 N.1 P.1) (Closed.isIso_sumAssoc _ _ _)
  leftUnitor M := defectHomeoIso (leftHomeo M.1) (Closed.isIso_emptySum M.1)
  rightUnitor M := defectHomeoIso (rightHomeo M.1) (Closed.isIso_sumEmpty M.1)

/-- Disjoint union makes defect bordisms a monoidal category. -/
instance defectMonoidalCategory : MonoidalCategory (DefectObject n) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun M N => Subtype.ext (id_tensorHom_id M.1 N.1))
    (id_tensorHom := fun M _ _ f => Subtype.ext (id_tensorHom M.1 f.1))
    (tensorHom_id := fun f N => Subtype.ext (tensorHom_id f.1 N.1))
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ =>
      Subtype.ext (tensorHom_comp_tensorHom f₁.1 f₂.1 g₁.1 g₂.1))
    (associator_naturality := fun f₁ f₂ f₃ =>
      Subtype.ext (associator_naturality f₁.1 f₂.1 f₃.1))
    (leftUnitor_naturality := fun {X Y} f => Subtype.ext (by
      have := leftUnitor_naturality f.1
      exact this))
    (rightUnitor_naturality := fun {X Y} f => Subtype.ext (by
      have := rightUnitor_naturality f.1
      exact this))
    (pentagon := fun W X Y Z => Subtype.ext (pentagon W.1 X.1 Y.1 Z.1))
    (triangle := fun X Y => Subtype.ext (triangle X.1 Y.1))

/-- The category of defect bordisms is symmetric monoidal under disjoint union, with the unit,
coherence morphisms and braiding of stratified bordisms.

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.8
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.9
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.9
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.8
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.6

Convention: the source's n is n + 1. By p.6 of the source each top stratum of a stratified manifold carries the orientation induced from the manifold; so for n = 0 the top-oriented objects and bordisms make up all of the source's Bord^strat_1, as its base clause asks. -/
instance defectSymmetricCategory : SymmetricCategory (DefectObject n) where
  braiding M N := defectHomeoIso (commHomeo M.1 N.1) (Closed.isIso_sumComm M.1 N.1)
  braiding_naturality_left f P :=
    Subtype.ext (BraidedCategory.braiding_naturality_left f.1 P.1)
  braiding_naturality_right M _ _ f :=
    Subtype.ext (BraidedCategory.braiding_naturality_right M.1 f.1)
  hexagon_forward X Y Z := Subtype.ext (BraidedCategory.hexagon_forward X.1 Y.1 Z.1)
  hexagon_reverse X Y Z := Subtype.ext (BraidedCategory.hexagon_reverse X.1 Y.1 Z.1)
  symmetry X Y := Subtype.ext (SymmetricCategory.symmetry X.1 Y.1)

end OrientedStratified

end
