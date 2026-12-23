/-
The images of the squares at sentences.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Postcomposition.Components
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.Determined

/-!
# The images of the squares at sentences

The image under a homomorphism `W` of the square that components in normal form determine at a
sentence is the square that their images determine there: both solve the same equations, as the
cells of `W` are natural.

## Main results

* `Canon.SymmetricMonoidalPresentation.Free.sentenceSquare_postComponents`: the comparison.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂ u

noncomputable section

namespace Canon.SymmetricMonoidalPresentation.Free

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData
  SymmetricMonoidalComputad SymmetricMonoidalHomomorphismData Components ArrowPair

variable {P : SymmetricMonoidalPresentation.{u}} {M : Type u₁} [Bicategory.{w₁, v₁} M]
  [SymmetricMonoidalBicategory M] {N : Type u₂} [Bicategory.{w₂, v₂} N]
  [SymmetricMonoidalBicategory N] (W : SymmetricMonoidalHomomorphism M N) {I J : P.Model M}
  {φ : ∀ x : P.Obj, I.obj x ⟶ J.obj x}

variable (φ) in
/-- The images of components in normal form, with the squares of the comparisons of `W`. -/
abbrev postComponents : Components (restrict I W).toSymmetricMonoidalHomomorphismData
    (restrict J W).toSymmetricMonoidalHomomorphismData where
  app a := W.map (wordTensor φ a.word)
  tensorCell a b := W.tensorComparisonNat (wordTensor φ a.word) (wordTensor φ b.word)
  unitCell := W.unitComparisonSquare.symm ≪≫ λ_ _

/-- The unit square of the images is that of `W`. -/
theorem postComponents_unitSquare :
    (postComponents W φ).unitSquare = W.unitComparisonSquare := by
  ext
  simp [Components.unitSquare]

/-- The square at an inverse is the image of the square at the inverse. -/
theorem inverseSquare_postComponents {a b : P.Free} {f : a ⟶ b} {g : b ⟶ a}
    (i : WeakInverse f g) (s : (evalComponents φ).SquareAt f) :
    (postComponents W φ).inverseSquare i (BicatSquare.mapPseudofunctor W.toPseudofunctor s) =
      BicatSquare.mapPseudofunctor W.toPseudofunctor ((evalComponents φ).inverseSquare i s) := by
  refine BicatSquare.solveLeft_eq_of_paste_eq _ _ (BicatSquare.changeEnds_of_isCompatible ?_).symm
  have h := BicatSquare.isCompatible_paste_solveLeft (i.map (evalHomomorphism I).toPseudofunctor) s
    (BicatSquare.id (wordTensor φ a.word)) (i.map (evalHomomorphism I).toPseudofunctor).unit
    (i.map (evalHomomorphism J).toPseudofunctor).unit
  let X : ArrowPair M := ⟨_, _, wordTensor φ a.word⟩
  let F : X ⟶ X := Hom.mk (𝟙 _) (𝟙 _) (BicatSquare.id (wordTensor φ a.word))
  let G : X ⟶ X := Hom.mk _ _ (BicatSquare.paste s ((evalComponents φ).inverseSquare i s))
  let κ : F ⟶ G := Hom₂.mk (i.map (evalHomomorphism I).toPseudofunctor).unit.hom
    (i.map (evalHomomorphism J).toPseudofunctor).unit.hom
  have hκ : IsCompatiblePair κ := ⟨h⟩
  have h₁ : BicatSquare.IsCompatible
      (BicatSquare.mapPseudofunctor W.toPseudofunctor (BicatSquare.id (wordTensor φ a.word)))
      (BicatSquare.mapPseudofunctor W.toPseudofunctor
        (BicatSquare.paste s ((evalComponents φ).inverseSquare i s)))
      (W.toPseudofunctor.map₂Iso (i.map (evalHomomorphism I).toPseudofunctor).unit)
      (W.toPseudofunctor.map₂Iso (i.map (evalHomomorphism J).toPseudofunctor).unit) :=
    (isCompatiblePair_mapPair_map₂ (W := W.toSymmetricMonoidalHomomorphismData) κ).commutes
  have h₂ := ((BicatSquare.isCompatible_mapPseudofunctor_id W.toPseudofunctor
    (wordTensor φ a.word)).symm.trans h₁).trans
      (BicatSquare.isCompatible_mapPseudofunctor_paste W.toPseudofunctor s
        ((evalComponents φ).inverseSquare i s))
  convert h₂ using 1
  · ext; dsimp [WeakInverse.map]; simp; erw [W.map₂_id, Category.id_comp]
  · ext; dsimp [WeakInverse.map]; simp; erw [W.map₂_id, Category.id_comp]

variable (σ : ∀ {x y : Word P.Obj} (f : P.Hom x y), (evalComponents φ).SquareAt (ofHom f))

/-- The squares at sentences determined by the images are the images of those squares. -/
theorem sentenceSquare_postComponents : ∀ {x y : Word P.Obj} (g : Sentence P.Hom x y),
    (postComponents W φ).sentenceSquare
        (fun f => BicatSquare.mapPseudofunctor W.toPseudofunctor (σ f)) g =
      BicatSquare.mapPseudofunctor W.toPseudofunctor ((evalComponents φ).sentenceSquare σ g)
  | _, _, .of _ => rfl
  | _, _, .id x => idSquare_eq x
  | _, _, .idInv x => by
    refine Eq.trans ?_ (inverseSquare_postComponents W _ _)
    exact congrArg ((postComponents W φ).inverseSquare _) (idSquare_eq x)
  | _, _, .assoc x y z => associatorSquare_eq x y z
  | _, _, .assocInv x y z =>
    (congrArg ((postComponents W φ).inverseSquare _) (associatorSquare_eq x y z)).trans
      (inverseSquare_postComponents W _ _)
  | _, _, .leftUnitor x => leftUnitorSquare_eq x
  | _, _, .leftUnitorInv x =>
    (congrArg ((postComponents W φ).inverseSquare _) (leftUnitorSquare_eq x)).trans
      (inverseSquare_postComponents W _ _)
  | _, _, .rightUnitor x => rightUnitorSquare_eq x
  | _, _, .rightUnitorInv x =>
    (congrArg ((postComponents W φ).inverseSquare _) (rightUnitorSquare_eq x)).trans
      (inverseSquare_postComponents W _ _)
  | _, _, .braiding x y => braidingSquare_eq x y
  | _, _, .braidingInv x y => by
    refine Eq.trans ?_ (inverseSquare_postComponents W _ _)
    exact congrArg ((postComponents W φ).inverseSquare _) (braidingSquare_eq x y)
  | _, _, .comp g g' => by
    refine (congrArg₂ (postComponents W φ).compSquare (sentenceSquare_postComponents g)
      (sentenceSquare_postComponents g')).trans ?_
    have e := BicatSquare.isCompatible_mapPseudofunctor_paste W.toPseudofunctor
      ((evalComponents φ).sentenceSquare σ g) ((evalComponents φ).sentenceSquare σ g')
    rw [← evalComponents_compSquare] at e
    exact BicatSquare.changeEnds_symm_of_isCompatible e
  | _, _, .tensor g g' => by
    refine (congrArg₂ (postComponents W φ).tensorSquare (sentenceSquare_postComponents g)
      (sentenceSquare_postComponents g')).trans ?_
    have e := W.isCompatible_tensorComparisonNat ((evalComponents φ).sentenceSquare σ g)
      ((evalComponents φ).sentenceSquare σ g')
    rw [← evalComponents_tensorSquare] at e
    exact BicatSquare.solveLeft_eq_of_paste_eq _ _
      (BicatSquare.changeEnds_of_isCompatible e).symm
where
  idSquare_eq (x : Word P.Obj) : (postComponents W φ).idSquare ⟨x⟩ =
      BicatSquare.mapPseudofunctor W.toPseudofunctor ((evalComponents φ).idSquare ⟨x⟩) := by
    have e := BicatSquare.isCompatible_mapPseudofunctor_id W.toPseudofunctor (wordTensor φ x)
    rw [← evalComponents_idSquare φ ⟨x⟩] at e
    exact BicatSquare.changeEnds_symm_of_isCompatible e
  associatorSquare_eq (x y z : Word P.Obj) :
      (postComponents W φ).associatorSquare ⟨x⟩ ⟨y⟩ ⟨z⟩ =
        BicatSquare.mapPseudofunctor W.toPseudofunctor
          ((evalComponents φ).associatorSquare ⟨x⟩ ⟨y⟩ ⟨z⟩) := by
    have e := W.associativityCell_natural (wordTensor φ x) (wordTensor φ y) (wordTensor φ z)
    rw [← evalComponents_associatorSquare φ ⟨x⟩ ⟨y⟩ ⟨z⟩] at e
    exact BicatSquare.solveLeft_eq_of_paste_eq _ _ (BicatSquare.solveLeft_eq_of_paste_eq _ _
      (BicatSquare.changeEnds_of_isCompatible e).symm).symm
  leftUnitorSquare_eq (x : Word P.Obj) : (postComponents W φ).leftUnitorSquare ⟨x⟩ =
      BicatSquare.mapPseudofunctor W.toPseudofunctor
        ((evalComponents φ).leftUnitorSquare ⟨x⟩) := by
    have e := W.leftUnitCell_natural (wordTensor φ x)
    rw [← evalComponents_leftUnitorSquare φ ⟨x⟩] at e
    rw [Components.leftUnitorSquare, postComponents_unitSquare]
    exact BicatSquare.solveLeft_eq_of_paste_eq _ _ (BicatSquare.solveLeft_eq_of_paste_eq _ _
      (BicatSquare.changeEnds_symm_of_isCompatible e).symm).symm
  rightUnitorSquare_eq (x : Word P.Obj) : (postComponents W φ).rightUnitorSquare ⟨x⟩ =
      BicatSquare.mapPseudofunctor W.toPseudofunctor
        ((evalComponents φ).rightUnitorSquare ⟨x⟩) := by
    have e := W.rightUnitCell_natural (wordTensor φ x)
    rw [← evalComponents_rightUnitorSquare φ ⟨x⟩] at e
    rw [Components.rightUnitorSquare, postComponents_unitSquare]
    exact BicatSquare.changeEnds_symm_of_isCompatible e
  braidingSquare_eq (x y : Word P.Obj) : (postComponents W φ).braidingSquare ⟨x⟩ ⟨y⟩ =
      BicatSquare.mapPseudofunctor W.toPseudofunctor
        ((evalComponents φ).braidingSquare ⟨x⟩ ⟨y⟩) := by
    have e := W.braidingCell_natural (wordTensor φ x) (wordTensor φ y)
    rw [← evalComponents_braidingSquare φ ⟨x⟩ ⟨y⟩] at e
    exact BicatSquare.solveLeft_eq_of_paste_eq _ _
      (BicatSquare.changeEnds_symm_of_isCompatible e).symm

end Canon.SymmetricMonoidalPresentation.Free
