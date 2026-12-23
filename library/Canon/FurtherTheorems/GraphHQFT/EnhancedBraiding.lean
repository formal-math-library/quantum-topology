import Canon.Lemmas.DefectTQFT.GCentre.Unbraid

/-!
# The enhanced braiding of the centre of a graded category

* `DefectTQFT.IsGCentreConstruction.enhancedBraiding`: the braiding of objects of the centre with
  those of the graded category.
-/

universe w w' v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory TensorCat

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C]
  [MonoidalPreadditive C] {γ : Grading G C} {g : G}

/-- The isomorphism `Γ : A ⊗ X ≅ X ⊗ φ_V A`, for `V` and `X` of one degree: the half-braiding of `A`
with `X ⊗ Vᘁ`, cut to the image that is `φ_V A`. -/
def GCentre.CrossingFunctor.braiding {V : GCentre.DimensionedObject γ g}
    (Φ : GCentre.CrossingFunctor γ V) {X : C} (hX : γ.component g X) (A : γ.GCentre) :
    A.1 ⊗ X ≅ X ⊗ (Φ.functor.obj A).1 where
  hom := GCentre.preBraiding V.2.1 hX A ≫ X ◁ Φ.proj A
  inv := X ◁ Φ.incl A ≫ GCentre.unbraid V.2.1 hX V.2.2 A
  hom_inv_id := by
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Φ.proj_incl,
      ← GCentre.unbraid_preBraiding V.2.1 V.2.1 hX V.2.2 A, Category.assoc,
      GCentre.preBraiding_unbraid, Category.comp_id, GCentre.preBraiding_unbraid]
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc (GCentre.unbraid _ _ _ _), GCentre.unbraid_preBraiding,
      ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, ← Φ.proj_incl,
      Category.assoc, Φ.incl_proj, Category.comp_id, Φ.incl_proj, MonoidalCategory.whiskerLeft_id]

variable [Linear k C] [MonoidalLinear k C] {S : BraidedGCrossed k G γ.GCentre}

/-- The **enhanced braiding** of the constructed structure `S` on the `G`-centre: isomorphisms
`τ : A ⊗ X ≅ X ⊗ φ_g A` for `A` in the centre and `X` of degree `g` in the category. Followed by the
universal cones `φ_g ≅ φ_V` of the crossing they are the isomorphisms `Γ : A ⊗ X ≅ X ⊗ φ_V A`.

See more: turaev-virelizier-3-dimensional-homotopy p.49
Convention: in the terms of `BraidedGCrossed` the crossing is `φ_g = T_{g⁻¹}`; computed with one choice of `V` and of the cones of `S`, on which it does not depend. -/
def IsGCentreConstruction.enhancedBraiding (hS : IsGCentreConstruction γ S) {X : C}
    (hX : γ.component g X) (A : γ.GCentre) : A.1 ⊗ X ≅ X ⊗ ((S.action.F g⁻¹).obj A).1 :=
  let V := (hS.1 g).some
  let L := hS.2.2.choose g
  (L.system V).braiding hX A ≪≫
    whiskerLeftIso X ((Grading.GCentre.forget γ).mapIso ((L.cone V).symm.app A))

end DefectTQFT
