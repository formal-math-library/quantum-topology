/-
Calabi–Yau objects of symmetric monoidal categories and their images under braided monoidal
functors.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.CalabiYauImage
import Canon.Lemmas.Bicategory.LocallyDiscreteDuals
import Canon.Lemmas.Bicategory.LocallyDiscreteSymMon
import Canon.Lemmas.CategoryTheory.MonoidalDual

/-!
# Images of Calabi–Yau objects under braided monoidal functors

A symmetric monoidal category `C` is a symmetric monoidal bicategory with identity 2-cells only
(`CategoryTheory.LocallyDiscrete.symMonBicat C`), and a braided monoidal functor `F : C ⥤ D` is a
symmetric monoidal homomorphism between two such bicategories
(`CategoryTheory.LocallyDiscrete.symmetricMonoidalHomomorphism F`), whose constraints `χ` and `ι`
are the tensorator and the unit of `F`.  In this setting every Calabi–Yau object of `C` has an
image under `F`.

* `CategoryTheory.Functor.μ_map_η_comp_ε_map_δ`, `ε_map_δ_comp_μ_map_η`: a monoidal functor
  carries mutually inverse morphisms `X ⊗ Y ⟶ 𝟙` and `𝟙 ⟶ X ⊗ Y` to mutually inverse morphisms
  `F X ⊗ F Y ⟶ 𝟙` and `𝟙 ⟶ F X ⊗ F Y`.
* `CategoryTheory.LocallyDiscrete.adjunctionOfInverse`, `isIso_as_of_adjunction`,
  `hasAllAdjoints_iff_isIso`: in a locally discrete bicategory the adjunctions are the pairs of
  inverse isomorphisms, and the 1-cells with all adjoints are the isomorphisms.
* `CategoryTheory.LocallyDiscrete.unitCalabiYauObject C`: the unit object of `C` as a
  Calabi–Yau object.
* `CategoryTheory.LocallyDiscrete.mapAdjointDualPair F`, `mapCalabiYauObject F X`: the images
  of duality data and of a Calabi–Yau object `X` of `C` under `F`.
* `CategoryTheory.LocallyDiscrete.isCalabiYauImage_mapCalabiYauObject`: the Calabi–Yau object
  `mapCalabiYauObject F X` is an image of `X` under the homomorphism of `F`.
-/

universe v u v₁ u₁ v₂ u₂

open CategoryTheory Bicategory MonoidalCategory

namespace CategoryTheory.Functor

open LaxMonoidal OplaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

/-- A monoidal functor `F` carries mutually inverse morphisms `f : X ⊗ Y ⟶ 𝟙` and
`g : 𝟙 ⟶ X ⊗ Y` to mutually inverse morphisms `F X ⊗ F Y ⟶ F (X ⊗ Y) ⟶ F 𝟙 ⟶ 𝟙` and
`𝟙 ⟶ F 𝟙 ⟶ F (X ⊗ Y) ⟶ F X ⊗ F Y`: the first composite. -/
theorem μ_map_η_comp_ε_map_δ {X Y : C} (f : X ⊗ Y ⟶ 𝟙_ C) (g : 𝟙_ C ⟶ X ⊗ Y)
    (h : f ≫ g = 𝟙 (X ⊗ Y)) :
    (μ F X Y ≫ F.map f ≫ η F) ≫ ε F ≫ F.map g ≫ δ F X Y = 𝟙 (F.obj X ⊗ F.obj Y) := by
  simp only [Category.assoc, Monoidal.η_ε_assoc]
  rw [← F.map_comp_assoc, h, F.map_id, Category.id_comp, Monoidal.μ_δ]

/-- A monoidal functor `F` carries mutually inverse morphisms `f : X ⊗ Y ⟶ 𝟙` and
`g : 𝟙 ⟶ X ⊗ Y` to mutually inverse morphisms: the second composite. -/
theorem ε_map_δ_comp_μ_map_η {X Y : C} (f : X ⊗ Y ⟶ 𝟙_ C) (g : 𝟙_ C ⟶ X ⊗ Y)
    (h : g ≫ f = 𝟙 (𝟙_ C)) :
    (ε F ≫ F.map g ≫ δ F X Y) ≫ μ F X Y ≫ F.map f ≫ η F = 𝟙 (𝟙_ D) := by
  simp only [Category.assoc, Monoidal.δ_μ_assoc]
  rw [← F.map_comp_assoc, h, F.map_id, Category.id_comp, Monoidal.ε_η]

/-- For a monoidal functor `F`, the morphism `F X ⊗ F Y ⟶ F (X ⊗ Y) ⟶ F 𝟙 ⟶ 𝟙` of
`f : X ⊗ Y ⟶ 𝟙`, followed by the unit of `F`, is the tensorator followed by `F f`. -/
theorem μ_map_η_comp_ε {X Y : C} (f : X ⊗ Y ⟶ 𝟙_ C) :
    (μ F X Y ≫ F.map f ≫ η F) ≫ ε F = μ F X Y ≫ F.map f := by
  simp only [Category.assoc, Monoidal.η_ε, Category.comp_id]

/-- For a monoidal functor `F`, the morphism `𝟙 ⟶ F 𝟙 ⟶ F (X ⊗ Y) ⟶ F X ⊗ F Y` of
`g : 𝟙 ⟶ X ⊗ Y`, followed by the tensorator of `F`, is the unit of `F` followed by `F g`. -/
theorem ε_map_δ_comp_μ {X Y : C} (g : 𝟙_ C ⟶ X ⊗ Y) :
    (ε F ≫ F.map g ≫ δ F X Y) ≫ μ F X Y = ε F ≫ F.map g := by
  simp only [Category.assoc, Monoidal.δ_μ, Category.comp_id]

end CategoryTheory.Functor

namespace CategoryTheory.LocallyDiscrete

section Adjoints

variable {C : Type u} [Category.{v} C]

/-- Two parallel 2-cells of a locally discrete bicategory are equal. -/
theorem hom₂_ext {a b : LocallyDiscrete C} {f g : a ⟶ b} (η θ : f ⟶ g) : η = θ :=
  Subsingleton.elim _ _

/-- In a locally discrete bicategory, two mutually inverse morphisms of `C` are adjoint
1-cells. -/
def adjunctionOfInverse {a b : LocallyDiscrete C} (f : a ⟶ b) (g : b ⟶ a)
    (h₁ : f.as ≫ g.as = 𝟙 a.as) (h₂ : g.as ≫ f.as = 𝟙 b.as) : f ⊣ g where
  unit := eqToHom (Discrete.ext h₁.symm)
  counit := eqToHom (Discrete.ext h₂)
  left_triangle := Subsingleton.elim _ _
  right_triangle := Subsingleton.elim _ _

/-- In a locally discrete bicategory, the left adjoint of an adjunction is an isomorphism of
`C`: the unit and the counit are the two equations of an inverse. -/
theorem isIso_as_of_adjunction {a b : LocallyDiscrete C} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    IsIso f.as :=
  ⟨g.as, (Discrete.eq_of_hom adj.unit).symm, Discrete.eq_of_hom adj.counit⟩

/-- In a locally discrete bicategory, the 1-cells with all adjoints are the isomorphisms of
`C`. -/
theorem hasAllAdjoints_iff_isIso {a b : LocallyDiscrete C} (f : a ⟶ b) :
    HasAllAdjoints f ↔ IsIso f.as := by
  constructor
  · rintro ⟨P, hP, hf⟩
    obtain ⟨-, r, -, ⟨adj⟩⟩ := hP f hf
    exact isIso_as_of_adjunction adj
  · intro hf
    refine ⟨fun _ _ g => IsIso g.as, fun x y g hg => ?_, hf⟩
    have : IsIso g.as := hg
    exact ⟨⟨⟨inv g.as⟩, (inferInstance : IsIso (inv g.as)),
        ⟨adjunctionOfInverse _ _ (IsIso.inv_hom_id g.as) (IsIso.hom_inv_id g.as)⟩⟩,
      ⟨⟨inv g.as⟩, (inferInstance : IsIso (inv g.as)),
        ⟨adjunctionOfInverse _ _ (IsIso.hom_inv_id g.as) (IsIso.inv_hom_id g.as)⟩⟩⟩

end Adjoints

section Unit

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The unit object of a symmetric monoidal category `C` as a Calabi–Yau object of the symmetric
monoidal bicategory of `C`.  The unit is dual to itself, with the unitor `ρ : 𝟙 ⊗ 𝟙 ⟶ 𝟙` as
evaluation and the inverse of `ρ` as coevaluation and as right adjoint of the evaluation.  Its
Serre automorphism is the identity of `𝟙`, since the braiding of `𝟙` with `𝟙` is the identity. -/
def unitCalabiYauObject : (symMonBicat C).CalabiYauObject where
  dual :=
    { pair := dualPairOfExactPairing C (𝟙_ C) (𝟙_ C)
      evR := ⟨(ρ_ (𝟙_ C)).inv⟩
      adj := adjunctionOfInverse _ _ (Iso.hom_inv_id _) (Iso.inv_hom_id _) }
  fullyDualizable := ⟨dualPairOfExactPairing C (𝟙_ C) (𝟙_ C), rfl,
    (hasAllAdjoints_iff_isIso _).2 (inferInstanceAs (IsIso (ρ_ (𝟙_ C)).hom)),
    (hasAllAdjoints_iff_isIso _).2 (inferInstanceAs (IsIso (ρ_ (𝟙_ C)).inv))⟩
  triv := isoOfEq (by
    show (ρ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ (ρ_ (𝟙_ C)).inv) ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).inv ≫
      ((β_ (𝟙_ C) (𝟙_ C)).hom ⊗ₘ 𝟙 (𝟙_ C)) ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫
      (𝟙 (𝟙_ C) ⊗ₘ (ρ_ (𝟙_ C)).hom) ≫ (ρ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C)
    rw [braiding_tensorUnit_left, MonoidalCategory.unitors_equal, Iso.hom_inv_id]
    simp)

/-- The object of the unit Calabi–Yau object is the unit object. -/
@[simp]
theorem unitCalabiYauObject_left : (unitCalabiYauObject C).dual.pair.left = ⟨𝟙_ C⟩ := rfl

end Unit

section Image

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]
  (F : C ⥤ D) [F.Braided]

/-- The image under a braided monoidal functor `F : C ⥤ D` of a dual pair of `C` with a right
adjoint of its evaluation: the objects are `F X` and `F X^∨`, the evaluation is
`F X ⊗ F X^∨ ⟶ F (X ⊗ X^∨) ⟶ F 𝟙 ⟶ 𝟙`, the coevaluation is
`𝟙 ⟶ F 𝟙 ⟶ F (X^∨ ⊗ X) ⟶ F X^∨ ⊗ F X`, and the right adjoint of the evaluation is
`𝟙 ⟶ F 𝟙 ⟶ F (X ⊗ X^∨) ⟶ F X ⊗ F X^∨`, the images of the evaluation, of the coevaluation and
of the right adjoint between the tensorator and the unit of `F` and their inverses. -/
def mapAdjointDualPair (A : (symMonBicat C).AdjointDualPair) :
    (symMonBicat D).AdjointDualPair :=
  letI : ExactPairing A.pair.right.as A.pair.left.as := exactPairingOfDualPair A.pair
  letI : ExactPairing (F.obj A.pair.right.as) (F.obj A.pair.left.as) :=
    Functor.Monoidal.mapExactPairing F _ _
  { pair := dualPairOfExactPairing D (F.obj A.pair.right.as) (F.obj A.pair.left.as)
    evR := ⟨ε F ≫ F.map A.evR.as ≫ δ F A.pair.left.as A.pair.right.as⟩
    adj := adjunctionOfInverse _ _
      (F.μ_map_η_comp_ε_map_δ A.pair.ev.as A.evR.as (Discrete.eq_of_hom A.adj.unit).symm)
      (F.ε_map_δ_comp_μ_map_η A.pair.ev.as A.evR.as (Discrete.eq_of_hom A.adj.counit)) }

variable (A : (symMonBicat C).AdjointDualPair)

/-- The object of the image of duality data is the image of the object. -/
@[simp]
theorem mapAdjointDualPair_left : (mapAdjointDualPair F A).pair.left = ⟨F.obj A.pair.left.as⟩ :=
  rfl

/-- The dual of the image of duality data is the image of the dual. -/
@[simp]
theorem mapAdjointDualPair_right :
    (mapAdjointDualPair F A).pair.right = ⟨F.obj A.pair.right.as⟩ :=
  rfl

/-- The evaluation of the image of duality data. -/
theorem mapAdjointDualPair_ev_as :
    (mapAdjointDualPair F A).pair.ev.as =
      μ F A.pair.left.as A.pair.right.as ≫ F.map A.pair.ev.as ≫ η F :=
  rfl

/-- The coevaluation of the image of duality data. -/
theorem mapAdjointDualPair_coev_as :
    (mapAdjointDualPair F A).pair.coev.as =
      ε F ≫ F.map A.pair.coev.as ≫ δ F A.pair.right.as A.pair.left.as :=
  rfl

/-- The right adjoint of the evaluation of the image of duality data. -/
theorem mapAdjointDualPair_evR_as :
    (mapAdjointDualPair F A).evR.as =
      ε F ≫ F.map A.evR.as ≫ δ F A.pair.left.as A.pair.right.as :=
  rfl

/-- A braided monoidal functor carries fully dualizable objects to fully dualizable objects:
the evaluation and the coevaluation of a dual pair whose 1-cells have all adjoints are
isomorphisms, and so are their images. -/
theorem isFullyDualizableObject_map {L : LocallyDiscrete C}
    (h : (monoidalBicategory C).IsFullyDualizableObject L) :
    (monoidalBicategory D).IsFullyDualizableObject ⟨F.obj L.as⟩ := by
  obtain ⟨P, rfl, hev, hcoev⟩ := h
  let eq : ExactPairing P.right.as P.left.as := exactPairingOfDualPair P
  let eq' : ExactPairing (F.obj P.right.as) (F.obj P.left.as) :=
    Functor.Monoidal.mapExactPairing F _ _
  obtain ⟨⟨e, he₁, he₂⟩⟩ := (hasAllAdjoints_iff_isIso _).1 hev
  obtain ⟨⟨c, hc₁, hc₂⟩⟩ := (hasAllAdjoints_iff_isIso _).1 hcoev
  exact ⟨dualPairOfExactPairing D (F.obj P.right.as) (F.obj P.left.as), rfl,
    (hasAllAdjoints_iff_isIso _).2 ⟨ε F ≫ F.map e ≫ δ F P.left.as P.right.as,
      F.μ_map_η_comp_ε_map_δ P.ev.as e he₁, F.ε_map_δ_comp_μ_map_η P.ev.as e he₂⟩,
    (hasAllAdjoints_iff_isIso _).2 ⟨μ F P.right.as P.left.as ≫ F.map c ≫ η F,
      F.ε_map_δ_comp_μ_map_η c P.coev.as hc₁, F.μ_map_η_comp_ε_map_δ c P.coev.as hc₂⟩⟩

variable (X : (symMonBicat C).CalabiYauObject)

/-- The evaluation of the image of duality data is the image of the evaluation up to the
constraints `χ = μ` and `ι = ε` of the homomorphism of `F`. -/
def mapAdjointDualPairEvIso :
    (mapAdjointDualPair F X.dual).pair.ev ≫ (symmetricMonoidalHomomorphism F).ι.hom ≅
      (symmetricMonoidalHomomorphism F).χApp X.dual.pair.left X.dual.pair.right ≫
        (symmetricMonoidalHomomorphism F).map X.dual.pair.ev :=
  isoOfEq (F.μ_map_η_comp_ε X.dual.pair.ev.as)

/-- The right adjoint of the evaluation of the image of duality data is the image of the right
adjoint up to the constraints `χ = μ` and `ι = ε` of the homomorphism of `F`. -/
def mapAdjointDualPairEvRIso :
    (mapAdjointDualPair F X.dual).evR ≫
        (symmetricMonoidalHomomorphism F).χApp X.dual.pair.left X.dual.pair.right ≅
      (symmetricMonoidalHomomorphism F).ι.hom ≫ (symmetricMonoidalHomomorphism F).map X.dual.evR :=
  isoOfEq (F.ε_map_δ_comp_μ X.dual.evR.as)

open scoped Pseudofunctor.StrongTrans in
/-- The image of a Calabi–Yau object `(X, λ)` of a symmetric monoidal category `C` under a
braided monoidal functor `F : C ⥤ D`: the Calabi–Yau object of `D` on `F X` with the image
duality data `mapAdjointDualPair F` and with the trivialisation composed of the inverse of the
comparison of Serre automorphisms, the image of `λ`, and the unit constraint of the
homomorphism of `F`. -/
def mapCalabiYauObject : (symMonBicat D).CalabiYauObject where
  dual := mapAdjointDualPair F X.dual
  fullyDualizable := isFullyDualizableObject_map F X.fullyDualizable
  triv :=
    (TensorComparison.serreSquarePasting (symmetricMonoidalHomomorphism F).χ.hom
        (symmetricMonoidalHomomorphism F).ι.hom (symmetricMonoidalHomomorphism F).ω
        (symmetricMonoidalHomomorphism F).δ (symmetricMonoidalHomomorphism F).u
        X.dual.pair.ev X.dual.evR (mapAdjointDualPair F X.dual).pair.ev
        (mapAdjointDualPair F X.dual).evR (mapAdjointDualPairEvIso F X)
        (mapAdjointDualPairEvRIso F X)).symm ≪≫
      (symmetricMonoidalHomomorphism F).map₂Iso X.triv ≪≫
      (symmetricMonoidalHomomorphism F).mapId _

/-- The duality data of the image of a Calabi–Yau object are the image of its duality data. -/
@[simp]
theorem mapCalabiYauObject_dual :
    (mapCalabiYauObject F X).dual = mapAdjointDualPair F X.dual :=
  rfl

/-- For symmetric monoidal categories `C` and `D`, seen as symmetric monoidal bicategories with
identity 2-cells only, the Calabi–Yau object `mapCalabiYauObject F X` is an image of the
Calabi–Yau object `X` of `C` under the symmetric monoidal homomorphism of a braided monoidal
functor `F : C ⥤ D`. -/
theorem isCalabiYauImage_mapCalabiYauObject :
    (symmetricMonoidalHomomorphism F).IsCalabiYauImage X (mapCalabiYauObject F X) :=
  ⟨(mapAdjointDualPair F X.dual).pair.ev, (mapAdjointDualPair F X.dual).pair.coev,
    (mapAdjointDualPair F X.dual).pair.cuspLeft, (mapAdjointDualPair F X.dual).pair.cuspRight,
    (mapAdjointDualPair F X.dual).evR, (mapAdjointDualPair F X.dual).adj,
    isFullyDualizableObject_map F X.fullyDualizable, mapAdjointDualPairEvIso F X,
    mapAdjointDualPairEvRIso F X, hom₂_ext _ _, rfl⟩

end Image

end CategoryTheory.LocallyDiscrete
