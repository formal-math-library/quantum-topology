/-
The layers of a slide past an inserted pair commute with a multiplication.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapPantsEq
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.ExchangeCoev

/-!
# Multiplications past the layers of an inserted pair

The slide past an inserted pair has three layers: a unit is inserted, the 1-morphism of the pair is
applied and the product is rebracketed.  Behind each of them a multiplication is exchanged with
what is inserted so far: with the unit, with the product and with the two members of the pair.
The layers commute with these exchanges, as they do between identities, where all cells are
structural.

## Main definitions

* `Push.Forest.passTwice`: a multiplication exchanged past two factors.

## Main results

* `Push.Forest.isCompatible_unitLayer`, `Push.Forest.isCompatible_middleLayer`,
  `Push.Forest.isCompatible_pairLayer`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.ArrowPair Canon.SymmetricMonoidalBicategoryData BicatSquare BicategoricalCoherence

noncomputable section

namespace BordismPresentation.Push.Forest

section Defs
variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M] {b c d p X X' : M}

/-- A multiplication commutes with what follows it. -/
abbrev pantsOfNat (m : tensorObj b c ⟶ d) (h : X ⟶ X') :
    BicatSquare (pantsOf m X) (pantsOf m X') (tensorHom (𝟙 b) (tensorHom (𝟙 c) h))
      (tensorHom (𝟙 d) h) :=
  BicatSquare.paste (associatorInvNat (𝟙 b) (𝟙 c) h)
    (BicatSquare.tensor
      (whiskerRightIso (tensorId b c) m ≪≫ λ_ m ≪≫ (ρ_ m).symm : BicatSquare m m _ (𝟙 d))
      (BicatSquare.id h))

/-- A multiplication exchanged past two factors. -/
def passTwice (m : tensorObj b c ⟶ d) (x y X : M) :
    tensorHom (𝟙 b) (swapPair c x y X) ≫
        swapPair b x y (tensorObj c X) ≫ tensorHom (𝟙 x) (tensorHom (𝟙 y) (pantsOf m X)) ≅
      pantsOf m (tensorObj x (tensorObj y X)) ≫ swapPair d x y X :=
  whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ (compTensorLeft x _ _)) ≪≫
    BicatSquare.changeSides (compTensorLeft b _ _) (Iso.refl _)
      (BicatSquare.comp (passSwap m x (tensorObj y X))
        (BicatSquare.paste (swapHeadNat (𝟙 b) (𝟙 x) (swapHead c y X))
          (BicatSquare.tensor (BicatSquare.id (𝟙 x)) (passSwap m y X))))

/-- The unit layer in front of a multiplication, then the exchange with the unit. -/
def unitLayerFront (m : tensorObj b c ⟶ d) (X : M) :=
  (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 b)) (unitInsertSquare c X))
    (BicatSquare.paste (unitInsertSquare b (tensorObj c X))
      (Iso.symm (leftUnitorNat (pantsOf m X)).mate :
        BicatSquare (pantsOf m X) (tensorHom (𝟙 unit) (pantsOf m X))
          (leftUnitor (tensorObj b (tensorObj c X))).inv (leftUnitor (tensorObj d X)).inv))) ≪≫
    whiskerRightIso (whiskerRightIso (tensorId b (tensorObj c X)) _ ≪≫ λ_ _ ≪≫ λ_ _ ≪≫
      (ρ_ _).symm) _

/-- The exchange with the unit, then the unit layer behind a multiplication. -/
def unitLayerBack (m : tensorObj b c ⟶ d) (X : M) :=
  whiskerLeftIso (tensorHom (𝟙 b) (tensorHom (𝟙 c) (leftUnitor X).inv)) (passSwap m unit X) ≪≫
    BicatSquare.paste (pantsOfNat m (leftUnitor X).inv) (unitInsertSquare d X)

/-- The middle layer in front of a multiplication, then the exchange with the product. -/
def middleLayerFront (e : unit ⟶ p) (m : tensorObj b c ⟶ d) (X : M) :=
  (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 b)) (coevPassSquare e c X))
    (BicatSquare.paste (coevPassSquare e b (tensorObj c X))
      (Iso.symm (BicatSquare.tensor (BicatSquare.idSides e) (BicatSquare.id (pantsOf m X))) :
        BicatSquare (tensorHom (𝟙 unit) (pantsOf m X)) (tensorHom (𝟙 p) (pantsOf m X))
          (tensorHom e (𝟙 (tensorObj b (tensorObj c X)))) (tensorHom e (𝟙 (tensorObj d X)))))) ≪≫
    whiskerRightIso (passSwap m unit X) _

/-- The exchange with the product, then the middle layer behind a multiplication. -/
def middleLayerBack (e : unit ⟶ p) (m : tensorObj b c ⟶ d) (X : M) :=
  whiskerLeftIso (tensorHom (𝟙 b) (tensorHom (𝟙 c) (tensorHom e (𝟙 X)))) (passSwap m p X) ≪≫
    BicatSquare.paste (pantsOfNat m (tensorHom e (𝟙 X))) (coevPassSquare e d X)

/-- The rebracketing in front of a multiplication, then the exchanges with both members. -/
def pairLayerFront (m : tensorObj b c ⟶ d) (x y X : M) :=
  (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 b)) (pairInsertSquare c x y X))
    (BicatSquare.paste (pairInsertSquare b x y (tensorObj c X))
      (Iso.symm (associatorNatThird x y (pantsOf m X)) :
        BicatSquare (tensorHom (𝟙 (tensorObj x y)) (pantsOf m X))
          (tensorHom (𝟙 x) (tensorHom (𝟙 y) (pantsOf m X)))
          (associator x y (tensorObj b (tensorObj c X))).hom
          (associator x y (tensorObj d X)).hom))) ≪≫
    whiskerRightIso (passSwap m (tensorObj x y) X) _

/-- The exchanges with both members, then the rebracketing behind a multiplication. -/
def pairLayerBack (m : tensorObj b c ⟶ d) (x y X : M) :=
  whiskerLeftIso (tensorHom (𝟙 b) (tensorHom (𝟙 c) (associator x y X).hom))
      (passTwice m x y X) ≪≫
    BicatSquare.paste (pantsOfNat m (associator x y X).hom) (pairInsertSquare d x y X)

end Defs

section Pairs
variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The unit of the left unitor is compatible. -/
instance isCompatiblePair_leftUnitorUnit (X : ArrowPair M) :
    IsCompatiblePair (SymmetricMonoidalBicategoryData.leftUnitor X).unit.hom :=
  ⟨(BicatSquare.isCompatible_paste_mate (leftUnitorNat X.hom)).symm⟩

/-- The counit of the left unitor is compatible. -/
instance isCompatiblePair_leftUnitorCounit (X : ArrowPair M) :
    IsCompatiblePair (SymmetricMonoidalBicategoryData.leftUnitor X).counit.hom :=
  ⟨BicatSquare.isCompatible_mate_paste (leftUnitorNat X.hom)⟩

/-- The splitting of an exchange with a product behind the bracketing is compatible. -/
instance isCompatiblePair_pairInsertSquare (x a b z : ArrowPair M) :
    IsCompatiblePair (pairInsertSquare x a b z).hom := by
  dsimp only [pairInsertSquare, WeakInverse.tensorLeft, bicategoricalIsoComp, bicategoricalIso]
  simp only [assoc_iso, assoc'_iso, refl_iso, left_iso,
    BicategoricalCoherence.whiskerRight_iso]
  infer_instance

/-- The inserted unit past an exchange is compatible. -/
instance isCompatiblePair_leftUnitorInvSwapHead (x z : ArrowPair M) :
    IsCompatiblePair (leftUnitorInvSwapHead x z).hom :=
  ⟨leftUnitorInvSwapHead_natural x.hom z.hom⟩

set_option maxHeartbeats 2000000 in
-- The instances are searched through long pastings.
/-- Both ways through the unit layer are compatible. -/
theorem isCompatiblePair_unitLayer {b c d : ArrowPair M} (m : tensorObj b c ⟶ d)
    (X : ArrowPair M) :
    IsCompatiblePair (unitLayerFront m X).hom ∧ IsCompatiblePair (unitLayerBack m X).hom := by
  have := isCompatiblePair_passSwap m (unit : ArrowPair M) X
  refine ⟨?_, ?_⟩
  · dsimp only [unitLayerFront, unitInsertSquare, BicatSquare.mate, BicatSquare.paste,
      BicatSquare.tensor, BicatSquare.id]
    infer_instance
  · dsimp only [unitLayerBack, unitInsertSquare, pantsOfNat, BicatSquare.paste,
      BicatSquare.tensor, BicatSquare.id]
    infer_instance

set_option maxHeartbeats 2000000 in
-- The instances are searched through long pastings.
/-- Both ways through the middle layer are compatible. -/
theorem isCompatiblePair_middleLayer {b c d p : ArrowPair M} (e : unit ⟶ p)
    (m : tensorObj b c ⟶ d) (X : ArrowPair M) :
    IsCompatiblePair (middleLayerFront e m X).hom ∧
      IsCompatiblePair (middleLayerBack e m X).hom := by
  have := isCompatiblePair_passSwap m (unit : ArrowPair M) X
  have := isCompatiblePair_passSwap m p X
  refine ⟨?_, ?_⟩
  · dsimp only [middleLayerFront, coevPassSquare, BicatSquare.paste, BicatSquare.tensor,
      BicatSquare.idSides, BicatSquare.id]
    infer_instance
  · dsimp only [middleLayerBack, coevPassSquare, pantsOfNat, BicatSquare.paste,
      BicatSquare.tensor, BicatSquare.id]
    infer_instance

/-- The multiplication exchanged past two factors is compatible. -/
theorem isCompatiblePair_passTwice {b c d : ArrowPair M} (m : tensorObj b c ⟶ d)
    (x y X : ArrowPair M) : IsCompatiblePair (passTwice m x y X).hom := by
  have := isCompatiblePair_passSwap m x (tensorObj y X)
  have := isCompatiblePair_passSwap m y X
  dsimp only [passTwice, BicatSquare.changeSides, BicatSquare.comp,
    BicatSquare.paste, BicatSquare.tensor, BicatSquare.id]
  infer_instance

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
-- The instances are searched through long pastings.
/-- Both ways through the rebracketing are compatible. -/
theorem isCompatiblePair_pairLayer {b c d : ArrowPair M} (m : tensorObj b c ⟶ d)
    (x y X : ArrowPair M) :
    IsCompatiblePair (pairLayerFront m x y X).hom ∧
      IsCompatiblePair (pairLayerBack m x y X).hom := by
  have := isCompatiblePair_passSwap m (tensorObj x y) X
  have := isCompatiblePair_passTwice m x y X
  refine ⟨?_, ?_⟩
  · dsimp only [pairLayerFront, associatorNatThird, BicatSquare.paste, BicatSquare.tensor,
      BicatSquare.id]
    infer_instance
  · dsimp only [pairLayerBack, pantsOfNat, BicatSquare.paste, BicatSquare.tensor, BicatSquare.id]
    infer_instance

/-- The unit layer commutes with an exchange of identities, as structural cells do. -/
theorem unitLayer_id (b c X : M) :
    unitLayerFront (𝟙 (tensorObj b c)) X = unitLayerBack (𝟙 (tensorObj b c)) X := by
  let l := CobordismLow.Named.letter fun o : Option Bool => o.elim X fun t => cond t b c
  exact Iso.ext (Eq.mp (by rfl) (CobordismLow.Named.val_hom_eq
    (unitLayerFront (𝟙 (tensorObj (l (some true)) (l (some false)))) (l none))
    (unitLayerBack (𝟙 (tensorObj (l (some true)) (l (some false)))) (l none))))

/-- The middle layer commutes with an exchange of identities, as structural cells do. -/
theorem middleLayer_id (b c X : M) :
    middleLayerFront (𝟙 (unit : M)) (𝟙 (tensorObj b c)) X =
      middleLayerBack (𝟙 (unit : M)) (𝟙 (tensorObj b c)) X := by
  let l := CobordismLow.Named.letter fun o : Option Bool => o.elim X fun t => cond t b c
  exact Iso.ext (Eq.mp (by rfl) (CobordismLow.Named.val_hom_eq
    (middleLayerFront (𝟙 unit) (𝟙 (tensorObj (l (some true)) (l (some false)))) (l none))
    (middleLayerBack (𝟙 unit) (𝟙 (tensorObj (l (some true)) (l (some false)))) (l none))))

/-- The rebracketing commutes with exchanges of identities, as structural cells do. -/
theorem pairLayer_id (b c x y X : M) :
    pairLayerFront (𝟙 (tensorObj b c)) x y X = pairLayerBack (𝟙 (tensorObj b c)) x y X := by
  let l := CobordismLow.Named.letter fun o : Option (Bool × Bool) =>
    o.elim X fun t => cond t.1 (cond t.2 b c) (cond t.2 x y)
  exact Iso.ext (Eq.mp (by rfl) (CobordismLow.Named.val_hom_eq
    (pairLayerFront (𝟙 (tensorObj (l (some (true, true))) (l (some (true, false)))))
      (l (some (false, true))) (l (some (false, false))) (l none))
    (pairLayerBack (𝟙 (tensorObj (l (some (true, true))) (l (some (true, false)))))
      (l (some (false, true))) (l (some (false, false))) (l none))))

/-- A product of nested identities is the identity. -/
def tensorIdTwo (b c X : M) :
    tensorHom (𝟙 b) (tensorHom (𝟙 c) (𝟙 X)) ≅ 𝟙 (tensorObj b (tensorObj c X)) :=
  tensorIso (Iso.refl _) (tensorId c X) ≪≫ tensorId b _

set_option maxHeartbeats 1000000 in
-- The components of the pairs unfold to the cells.
/-- A multiplication commutes with the unit layer. -/
theorem unitLayer_eq {b c d : M} (m : tensorObj b c ⟶ d) (X : M) :
    unitLayerFront m X = unitLayerBack m X := by
  let B : ArrowPair M := ⟨b, b, 𝟙 b⟩
  let C : ArrowPair M := ⟨c, c, 𝟙 c⟩
  let X' : ArrowPair M := ⟨X, X, 𝟙 X⟩
  let m' : tensorObj B C ⟶ (⟨tensorObj b c, d, m⟩ : ArrowPair M) :=
    ⟨𝟙 (tensorObj b c), m, whiskerRightIso (tensorId b c) m⟩
  obtain ⟨_, _⟩ := isCompatiblePair_unitLayer m' X'
  refine Iso.ext (right_eq_of_left_eq (η := unitLayerFront m' X') (θ := unitLayerBack m' X') ?_
    (k := 𝟙 _) (λ_ _ ≪≫ tensorIdTwo b c X))
  exact congrArg Iso.hom (unitLayer_id b c X)

set_option maxHeartbeats 1000000 in
-- The components of the pairs unfold to the cells.
/-- A multiplication commutes with the middle layer at an identity. -/
theorem middleLayer_unit {b c d : M} (m : tensorObj b c ⟶ d) (X : M) :
    middleLayerFront (𝟙 (unit : M)) m X = middleLayerBack (𝟙 (unit : M)) m X := by
  let B : ArrowPair M := ⟨b, b, 𝟙 b⟩
  let C : ArrowPair M := ⟨c, c, 𝟙 c⟩
  let X' : ArrowPair M := ⟨X, X, 𝟙 X⟩
  let m' : tensorObj B C ⟶ (⟨tensorObj b c, d, m⟩ : ArrowPair M) :=
    ⟨𝟙 (tensorObj b c), m, whiskerRightIso (tensorId b c) m⟩
  obtain ⟨_, _⟩ := isCompatiblePair_middleLayer (𝟙 (unit : ArrowPair M)) m' X'
  refine Iso.ext (right_eq_of_left_eq (η := middleLayerFront (𝟙 (unit : ArrowPair M)) m' X')
    (θ := middleLayerBack (𝟙 (unit : ArrowPair M)) m' X') ?_
    (k := 𝟙 _) (λ_ _ ≪≫ tensorIso (Iso.refl _) (tensorIso (Iso.refl _) (tensorId unit X)) ≪≫
      tensorIdTwo b c _))
  exact congrArg Iso.hom (middleLayer_id b c X)

set_option maxHeartbeats 1000000 in
-- The components of the pairs unfold to the cells.
/-- A multiplication commutes with the middle layer. -/
theorem middleLayer_eq {b c d p : M} (e : unit ⟶ p) (m : tensorObj b c ⟶ d) (X : M) :
    middleLayerFront e m X = middleLayerBack e m X := by
  let X' : ArrowPair M := ⟨X, X, 𝟙 X⟩
  let D' : ArrowPair M := ⟨d, d, 𝟙 d⟩
  let m' : tensorObj (⟨b, b, 𝟙 b⟩ : ArrowPair M) ⟨c, c, 𝟙 c⟩ ⟶ D' :=
    ⟨m, m, whiskerRightIso (tensorId b c) m ≪≫ λ_ m ≪≫ (ρ_ m).symm⟩
  let e' : (unit : ArrowPair M) ⟶ (⟨unit, p, e⟩ : ArrowPair M) :=
    ⟨𝟙 (unit : M), e, Iso.refl _⟩
  obtain ⟨_, _⟩ := isCompatiblePair_middleLayer e' m' X'
  refine Iso.ext (right_eq_of_left_eq (η := middleLayerFront e' m' X')
    (θ := middleLayerBack e' m' X') ?_
    (k := 𝟙 _) (λ_ _ ≪≫ tensorIso (Iso.refl _) (tensorIso (Iso.refl _) (tensorId unit X)) ≪≫
      tensorIdTwo b c _))
  exact congrArg Iso.hom (middleLayer_unit m X)

set_option maxHeartbeats 1000000 in
-- The components of the pairs unfold to the cells.
/-- A multiplication commutes with the rebracketing. -/
theorem pairLayer_eq {b c d : M} (m : tensorObj b c ⟶ d) (x y X : M) :
    pairLayerFront m x y X = pairLayerBack m x y X := by
  let B : ArrowPair M := ⟨b, b, 𝟙 b⟩
  let C : ArrowPair M := ⟨c, c, 𝟙 c⟩
  let x' : ArrowPair M := ⟨x, x, 𝟙 x⟩
  let y' : ArrowPair M := ⟨y, y, 𝟙 y⟩
  let X' : ArrowPair M := ⟨X, X, 𝟙 X⟩
  let m' : tensorObj B C ⟶ (⟨tensorObj b c, d, m⟩ : ArrowPair M) :=
    ⟨𝟙 (tensorObj b c), m, whiskerRightIso (tensorId b c) m⟩
  obtain ⟨_, _⟩ := isCompatiblePair_pairLayer m' x' y' X'
  refine Iso.ext (right_eq_of_left_eq (η := pairLayerFront m' x' y' X')
    (θ := pairLayerBack m' x' y' X') ?_ (k := 𝟙 _)
    (λ_ _ ≪≫ tensorIso (Iso.refl _) (tensorIso (Iso.refl _)
      (tensorIso (tensorId x y) (Iso.refl _) ≪≫ tensorId _ X)) ≪≫ tensorIdTwo b c _))
  exact congrArg Iso.hom (pairLayer_id b c x y X)

/-- The unit layer commutes with a multiplication and its exchange with the unit. -/
theorem isCompatible_unitLayer {b c d : M} (m : tensorObj b c ⟶ d) (X : M) :
    IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 b)) (unitInsertSquare c X))
        (BicatSquare.paste (unitInsertSquare b (tensorObj c X))
          (Iso.symm (leftUnitorNat (pantsOf m X)).mate :
            BicatSquare (pantsOf m X) (tensorHom (𝟙 unit) (pantsOf m X))
              (leftUnitor (tensorObj b (tensorObj c X))).inv (leftUnitor (tensorObj d X)).inv)))
      (BicatSquare.paste (pantsOfNat m (leftUnitor X).inv) (unitInsertSquare d X))
      (whiskerRightIso (tensorId b (tensorObj c X)) _ ≪≫ λ_ _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm)
      (passSwap m unit X) :=
  (congrArg Iso.hom (unitLayer_eq m X)).symm

/-- The middle layer commutes with a multiplication and its exchanges. -/
theorem isCompatible_middleLayer {b c d p : M} (e : unit ⟶ p) (m : tensorObj b c ⟶ d) (X : M) :
    IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 b)) (coevPassSquare e c X))
        (BicatSquare.paste (coevPassSquare e b (tensorObj c X))
          (Iso.symm (elbowExchangeSquare e (pantsOf m X)) :
            BicatSquare (tensorHom (𝟙 unit) (pantsOf m X)) (tensorHom (𝟙 p) (pantsOf m X))
              (tensorHom e (𝟙 (tensorObj b (tensorObj c X)))) (tensorHom e (𝟙 (tensorObj d X))))))
      (BicatSquare.paste (pantsOfNat m (tensorHom e (𝟙 X))) (coevPassSquare e d X))
      (passSwap m unit X) (passSwap m p X) :=
  (congrArg Iso.hom (middleLayer_eq e m X)).symm

/-- The rebracketing commutes with a multiplication and its exchanges with both members. -/
theorem isCompatible_pairLayer {b c d : M} (m : tensorObj b c ⟶ d) (x y X : M) :
    IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 b)) (pairInsertSquare c x y X))
        (BicatSquare.paste (pairInsertSquare b x y (tensorObj c X))
          (Iso.symm (associatorNatThird x y (pantsOf m X)) :
            BicatSquare (tensorHom (𝟙 (tensorObj x y)) (pantsOf m X))
              (tensorHom (𝟙 x) (tensorHom (𝟙 y) (pantsOf m X)))
              (associator x y (tensorObj b (tensorObj c X))).hom
              (associator x y (tensorObj d X)).hom)))
      (BicatSquare.paste (pantsOfNat m (associator x y X).hom) (pairInsertSquare d x y X))
      (passSwap m (tensorObj x y) X) (passTwice m x y X) :=
  (congrArg Iso.hom (pairLayer_eq m x y X)).symm

end Pairs

end BordismPresentation.Push.Forest
