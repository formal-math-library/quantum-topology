/-
Whiskering symmetric monoidal transformations with homomorphisms.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.Composite
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TransformationPair

/-!
# Whiskering transformations with homomorphisms

A transformation `θ : W → W'` whiskered with homomorphism data `G` on either side is a
transformation between the composites: its squares are those of the composites of `G` with the
data into squares and pairs that `θ` gives, so the four equations say that pastings of compatible
pairs are compatible.

## Main definitions

* `Canon.SymmetricMonoidalTransformationData.ofSquares`: a transformation from compatible squares.
* `Canon.SymmetricMonoidalTransformation.preWhisker`: whiskering with data before it.
* `Canon.SymmetricMonoidalTransformation.postWhisker`: whiskering with data after it.

## Main results

* `Canon.SymmetricMonoidalTransformation.preWhisker_axioms`,
  `Canon.SymmetricMonoidalTransformation.postWhisker_axioms`: both satisfy the four equations.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData ArrowPair
  SymmetricMonoidalHomomorphismData

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [SymmetricMonoidalBicategoryData B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {D : Type u₃} [Bicategory.{w₃, v₃} D]

namespace SymmetricMonoidalTransformationData

variable [SymmetricMonoidalBicategory D] {X Y : SymmetricMonoidalHomomorphismData B D}

/-- A transformation from squares with which the comparisons of the two data are compatible. -/
def ofSquares (app : ∀ a, X.obj a ⟶ Y.obj a)
    (square : ∀ {a b : B} (f : a ⟶ b), BicatSquare (X.map f) (Y.map f) (app a) (app b))
    (cell : ∀ a b : B, BicatSquare (X.tensorComparison a b).hom (Y.tensorComparison a b).hom
      (tensorHom (app a) (app b)) (app (tensorObj a b)))
    (unitSq : BicatSquare X.unitComparison.hom Y.unitComparison.hom (𝟙 unit) (app unit))
    (hnat : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g),
      app a ◁ Y.map₂ η ≫ (square g).hom = (square f).hom ≫ X.map₂ η ▷ app b)
    (hid : ∀ a : B, BicatSquare.IsCompatible (square (𝟙 a)) (BicatSquare.id (app a))
      (X.mapId a) (Y.mapId a))
    (hcomp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), BicatSquare.IsCompatible (square (f ≫ g))
      (BicatSquare.paste (square f) (square g)) (X.mapComp f g) (Y.mapComp f g))
    (htensor : ∀ {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b'), BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (square f) (square g)) (cell a' b'))
      (BicatSquare.paste (cell a b) (square (tensorHom f g)))
      (X.tensorComparisonNat f g) (Y.tensorComparisonNat f g)) :
    SymmetricMonoidalTransformationData X Y where
  app := app
  naturality f := (square f).symm
  naturality_naturality {a b f g} η := by
    simp only [Iso.symm_hom]
    rw [Iso.eq_inv_comp, ← reassoc_of% (hnat η), Iso.hom_inv_id, Category.comp_id]
  naturality_id a := by
    have e := hid a
    simp only [BicatSquare.IsCompatible] at e
    simp only [Iso.symm_hom]
    rw [Iso.inv_comp_eq, ← reassoc_of% e]
    simp
  naturality_comp {a b c} f g := by
    have e := hcomp f g
    simp only [BicatSquare.IsCompatible] at e
    simp only [Iso.symm_hom]
    rw [Iso.inv_comp_eq, ← reassoc_of% e]
    simp
  tensorCell := cell
  unitCell := unitSq.symm ≪≫ λ_ _
  tensorCell_natural {a a' b b'} f g := by
    have r := BicatSquare.IsNatural.isCompatible_paste
      (T := (BicatSquare.tensor (square f) (square g)).symm)
      (T' := (square (tensorHom f g)).symm) (BicatSquare.IsCompatible.rotate (htensor f g))
    rw [BicatSquare.tensor_symm] at r
    exact r

variable (app : ∀ a, X.obj a ⟶ Y.obj a)
  (square : ∀ {a b : B} (f : a ⟶ b), BicatSquare (X.map f) (Y.map f) (app a) (app b))
  (cell : ∀ a b : B, BicatSquare (X.tensorComparison a b).hom (Y.tensorComparison a b).hom
    (tensorHom (app a) (app b)) (app (tensorObj a b)))
  (unitSq : BicatSquare X.unitComparison.hom Y.unitComparison.hom (𝟙 unit) (app unit))

/-- The unit square of a transformation from squares is the given one. -/
theorem ofSquares_unitSquare (hnat hid hcomp htensor) :
    (ofSquares app square cell unitSq hnat hid hcomp htensor).unitSquare = unitSq := by
  ext
  simp [ofSquares]

end SymmetricMonoidalTransformationData

namespace SymmetricMonoidalTransformation

section

variable [SymmetricMonoidalBicategoryData C] [SymmetricMonoidalBicategory D]
  {W W' : SymmetricMonoidalHomomorphism C D} (θ : SymmetricMonoidalTransformation W W')

/-- The data into squares and pairs of a transformation. -/
def pair : SymmetricMonoidalHomomorphismData C (ArrowPair D) := θ.pairData

/-- The comparisons of the data into pairs are compatible. -/
instance isCompatibleData_pair : IsCompatibleData θ.pair :=
  inferInstanceAs (IsCompatibleData θ.pairData)

/-- The image of every 2-morphism is compatible. -/
instance pair_map₂ {a b : C} {f g : a ⟶ b} (η : f ⟶ g) : IsCompatiblePair (θ.pair.map₂ η) :=
  θ.map₂_pair η

/-- The image of every invertible 2-morphism is compatible. -/
instance pair_map₂Iso {a b : C} {f g : a ⟶ b} (η : f ≅ g) :
    IsCompatiblePair (θ.pair.toPseudofunctor.map₂Iso η).hom :=
  θ.map₂_pair η.hom

end

section Pre

variable [SymmetricMonoidalBicategory C] [SymmetricMonoidalBicategory D]
  {W W' : SymmetricMonoidalHomomorphism C D} (G : SymmetricMonoidalHomomorphismData B C)
  (θ : SymmetricMonoidalTransformation W W')

/-- A transformation whiskered with homomorphism data before it. -/
noncomputable def preWhisker : SymmetricMonoidalTransformationData (G.comp W.toSymmetricMonoidalHomomorphismData)
    (G.comp W'.toSymmetricMonoidalHomomorphismData) :=
  .ofSquares (fun a => θ.app (G.obj a)) (fun f => Hom.square (θ.pair.map (G.map f)))
    (fun a b => Hom.square (compTensor G θ.pair a b))
    (Hom.square (θ.pair.unitComparison.hom ≫ θ.pair.map G.unitComparison.hom))
    (fun η => (inferInstance : IsCompatiblePair (θ.pair.map₂ (G.map₂ η))).commutes)
    (fun a => (inferInstance : IsCompatiblePair
      (θ.pair.toPseudofunctor.map₂Iso (G.mapId a) ≪≫ θ.pair.mapId (G.obj a)).hom).commutes)
    (fun f g => (inferInstance : IsCompatiblePair
      (θ.pair.toPseudofunctor.map₂Iso (G.mapComp f g) ≪≫
        θ.pair.mapComp (G.map f) (G.map g)).hom).commutes)
    (fun f g => (inferInstance : IsCompatiblePair (compTensorNat G θ.pair f g).hom).commutes)

/-- Whiskering before a transformation keeps the equations. -/
theorem preWhisker_axioms :
    (∀ a b c, (preWhisker G θ).MBTA1 a b c) ∧ (∀ a, (preWhisker G θ).MBTA2 a) ∧
      (∀ a, (preWhisker G θ).MBTA3 a) ∧ ∀ a b, (preWhisker G θ).BTA1 a b := by
  refine ⟨fun a b c => ?_, fun a => ?_, fun a => ?_, fun a b => ?_⟩
  · exact (inferInstance : IsCompatiblePair (compAssociativityCell G θ.pair a b c).hom).commutes
  · rw [SymmetricMonoidalTransformationData.MBTA2]
    erw [SymmetricMonoidalTransformationData.ofSquares_unitSquare]
    exact (inferInstance : IsCompatiblePair (compLeftUnitCell G θ.pair a).hom).commutes
  · rw [SymmetricMonoidalTransformationData.MBTA3]
    erw [SymmetricMonoidalTransformationData.ofSquares_unitSquare]
    exact (inferInstance : IsCompatiblePair (compRightUnitCell G θ.pair a).hom).commutes
  · exact (inferInstance : IsCompatiblePair (compBraidingCell G θ.pair a b).hom).commutes

end Pre

section Post

variable [SymmetricMonoidalBicategory C] [SymmetricMonoidalBicategory D]
  {H H' : SymmetricMonoidalHomomorphism B C} (θ : SymmetricMonoidalTransformation H H')
  (K : SymmetricMonoidalHomomorphismData C D)

/-- A transformation whiskered with homomorphism data after it. -/
noncomputable def postWhisker : SymmetricMonoidalTransformationData (H.toSymmetricMonoidalHomomorphismData.comp K)
    (H'.toSymmetricMonoidalHomomorphismData.comp K) :=
  .ofSquares (fun a => K.map (θ.app a)) (fun f => Hom.square (K.mapPair.map (θ.pair.map f)))
    (fun a b => Hom.square (compTensor θ.pair K.mapPair a b))
    (Hom.square (K.mapPair.unitComparison.hom ≫ K.mapPair.map θ.pair.unitComparison.hom))
    (fun η => (inferInstance : IsCompatiblePair (K.mapPair.map₂ (θ.pair.map₂ η))).commutes)
    (fun a => (inferInstance : IsCompatiblePair
      (K.mapPair.toPseudofunctor.map₂Iso (θ.pair.mapId a) ≪≫
        K.mapPair.mapId (θ.pair.obj a)).hom).commutes)
    (fun f g => (inferInstance : IsCompatiblePair
      (K.mapPair.toPseudofunctor.map₂Iso (θ.pair.mapComp f g) ≪≫
        K.mapPair.mapComp (θ.pair.map f) (θ.pair.map g)).hom).commutes)
    (fun f g => (inferInstance : IsCompatiblePair
      (compTensorNat θ.pair K.mapPair f g).hom).commutes)

/-- Whiskering after a transformation keeps the equations. -/
theorem postWhisker_axioms :
    (∀ a b c, (postWhisker θ K).MBTA1 a b c) ∧ (∀ a, (postWhisker θ K).MBTA2 a) ∧
      (∀ a, (postWhisker θ K).MBTA3 a) ∧ ∀ a b, (postWhisker θ K).BTA1 a b := by
  refine ⟨fun a b c => ?_, fun a => ?_, fun a => ?_, fun a b => ?_⟩
  · exact (inferInstance : IsCompatiblePair
      (compAssociativityCell θ.pair K.mapPair a b c).hom).commutes
  · rw [SymmetricMonoidalTransformationData.MBTA2]
    erw [SymmetricMonoidalTransformationData.ofSquares_unitSquare]
    exact (inferInstance : IsCompatiblePair
      (compLeftUnitCell θ.pair K.mapPair a).hom).commutes
  · rw [SymmetricMonoidalTransformationData.MBTA3]
    erw [SymmetricMonoidalTransformationData.ofSquares_unitSquare]
    exact (inferInstance : IsCompatiblePair
      (compRightUnitCell θ.pair K.mapPair a).hom).commutes
  · exact (inferInstance : IsCompatiblePair
      (compBraidingCell θ.pair K.mapPair a b).hom).commutes

end Post

end SymmetricMonoidalTransformation

end Canon
