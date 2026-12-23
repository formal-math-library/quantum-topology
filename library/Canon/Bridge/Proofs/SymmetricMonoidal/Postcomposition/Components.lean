/-
Transformations between evaluations in normal form, followed by a homomorphism.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.Whisker
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EvaluationPrecomposition
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.EvalNormal

/-!
# Transformations between evaluations in normal form, followed by a homomorphism

A transformation between evaluations in models in `M` whose components are tensor products of
those at the generating objects, followed by a homomorphism `W : M → N`, is a transformation
between the restrictions of `W`: its components are the values of `W`, its cells `Π` and `M` the
naturality squares of the comparisons of `W`, and its equations the naturality of the cells of `W`.

## Main definitions

* `Canon.SymmetricMonoidalPresentation.Free.postNormal`: the transformation.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂ u

namespace Canon.SymmetricMonoidalPresentation.Free

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData
  SymmetricMonoidalComputad SymmetricMonoidalHomomorphismData Components ArrowPair

variable {P : SymmetricMonoidalPresentation.{u}} {M : Type u₁} [Bicategory.{w₁, v₁} M]
  [SymmetricMonoidalBicategory M] {N : Type u₂} [Bicategory.{w₂, v₂} N]
  [SymmetricMonoidalBicategory N] (W : SymmetricMonoidalHomomorphism M N) {I J : P.Model M}
  {φ : ∀ x : P.Obj, I.obj x ⟶ J.obj x}
  {σ : ∀ {x y : Word P.Obj} (f : P.Hom x y), (evalComponents φ).SquareAt (ofHom f)}

variable (σ) in
/-- The image under `W` of the square at a sentence. -/
abbrev postSquare {a b : P.Free} (f : a ⟶ b) :
    BicatSquare (W.map (I.evalHom f)) (W.map (J.evalHom f)) (W.map (wordTensor φ a.word))
      (W.map (wordTensor φ b.word)) :=
  BicatSquare.mapPseudofunctor W.toPseudofunctor ((evalComponents φ).sentenceSquare σ f)

/-- The data of a transformation in normal form followed by `W`. -/
noncomputable def postNormalData (h : (evalComponents φ).IsNaturalAtGenerators σ) :
    SymmetricMonoidalTransformationData (restrict I W).toSymmetricMonoidalHomomorphismData
      (restrict J W).toSymmetricMonoidalHomomorphismData :=
  .ofSquares (fun a => W.map (wordTensor φ a.word)) (fun f => postSquare W σ f)
    (fun a b => W.tensorComparisonNat (wordTensor φ a.word) (wordTensor φ b.word))
    W.unitComparisonSquare
    (fun {a b f g} η => by
      let X : ArrowPair M := ⟨_, _, wordTensor φ a.word⟩
      let Y : ArrowPair M := ⟨_, _, wordTensor φ b.word⟩
      let F : X ⟶ Y := Hom.mk (I.evalHom f) (J.evalHom f) ((evalComponents φ).sentenceSquare σ f)
      let G : X ⟶ Y := Hom.mk (I.evalHom g) (J.evalHom g) ((evalComponents φ).sentenceSquare σ g)
      let κ : F ⟶ G := Hom₂.mk (evalCell I η) (evalCell J η)
      have : IsCompatiblePair κ := ⟨h.natural η⟩
      exact (isCompatiblePair_mapPair_map₂ (W := W.toSymmetricMonoidalHomomorphismData) κ).commutes)
    (fun a => by
      have e := BicatSquare.isCompatible_mapPseudofunctor_id W.toPseudofunctor
        (wordTensor φ a.word)
      rw [← sentenceSquare_id φ σ a.word] at e
      exact e)
    (fun {a b c} f g => by
      have e := BicatSquare.isCompatible_mapPseudofunctor_paste W.toPseudofunctor
        ((evalComponents φ).sentenceSquare σ f) ((evalComponents φ).sentenceSquare σ g)
      rw [← evalComponents_compSquare] at e
      exact e)
    (fun {a a' b b'} f g => by
      have e := W.isCompatible_tensorComparisonNat ((evalComponents φ).sentenceSquare σ f)
        ((evalComponents φ).sentenceSquare σ g)
      rw [← evalComponents_tensorSquare] at e
      exact e)

/-- A transformation in normal form followed by `W`. -/
noncomputable def postNormal (h : (evalComponents φ).IsNaturalAtGenerators σ) :
    SymmetricMonoidalTransformation (restrict I W) (restrict J W) where
  toSymmetricMonoidalTransformationData := postNormalData W h
  mbta1 a b c := by
    have e := W.associativityCell_natural (wordTensor φ a.word) (wordTensor φ b.word)
      (wordTensor φ c.word)
    rw [← evalComponents_associatorSquare φ a b c] at e
    exact e
  mbta2 a := by
    rw [SymmetricMonoidalTransformationData.MBTA2]
    erw [SymmetricMonoidalTransformationData.ofSquares_unitSquare]
    have e := W.leftUnitCell_natural (wordTensor φ a.word)
    rw [← evalComponents_leftUnitorSquare φ a] at e
    exact e
  mbta3 a := by
    rw [SymmetricMonoidalTransformationData.MBTA3]
    erw [SymmetricMonoidalTransformationData.ofSquares_unitSquare]
    have e := W.rightUnitCell_natural (wordTensor φ a.word)
    rw [← evalComponents_rightUnitorSquare φ a] at e
    exact e
  bta1 a b := by
    have e := W.braidingCell_natural (wordTensor φ a.word) (wordTensor φ b.word)
    rw [← evalComponents_braidingSquare φ a b] at e
    exact e

/-- The component of a transformation in normal form followed by `W`. -/
theorem postNormal_app (h : (evalComponents φ).IsNaturalAtGenerators σ) (a : P.Free) :
    (postNormal W h).app a = W.map (wordTensor φ a.word) :=
  rfl

/-- The square at a sentence of a transformation in normal form followed by `W`. -/
theorem postNormal_square (h : (evalComponents φ).IsNaturalAtGenerators σ) {a b : P.Free}
    (f : a ⟶ b) : (postNormal W h).square f = postSquare W σ f :=
  Iso.ext rfl

/-- The unit square of a transformation in normal form followed by `W`. -/
theorem postNormal_unitSquare (h : (evalComponents φ).IsNaturalAtGenerators σ) :
    (postNormal W h).unitSquare = W.unitComparisonSquare :=
  by ext; simp [postNormal, postNormalData, SymmetricMonoidalTransformationData.ofSquares]

end Canon.SymmetricMonoidalPresentation.Free
