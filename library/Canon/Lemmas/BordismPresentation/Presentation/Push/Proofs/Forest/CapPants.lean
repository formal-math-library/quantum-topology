/-
A cap past the exchange of pants with the capped factor.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PairExchange
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CupCapExchange

/-!
# A cap past exchanged pants

A cap behind pants passes them by its square.  It also passes them when its factor is first
exchanged to the head past the pants and capped there.  The two ways agree: both are natural in
the cap and in the pants, and between identities they are structural cells.

## Main definitions

* `Push.Forest.passSwap`: pants exchanged past a factor.
* `Push.Forest.capThroughSwap`: the cap passed through the exchange.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.ArrowPair Canon.SymmetricMonoidalBicategoryData BicatSquare BicategoricalCoherence

noncomputable section

namespace BordismPresentation.Push.Forest

section Defs
variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M] {x b c d : M}

/-- A multiplication applied to the first two factors. -/
abbrev pantsOf (m : tensorObj b c ⟶ d) (X : M) : tensorObj b (tensorObj c X) ⟶ tensorObj d X :=
  (associator b c X).inv ≫ tensorHom m (𝟙 X)

/-- A counit applied to the first factor. -/
abbrev capOf (e : x ⟶ unit) (X : M) : tensorObj x X ⟶ X :=
  tensorHom e (𝟙 X) ≫ (leftUnitor X).hom

/-- A factor slides past a multiplication. -/
def passSlide (m : tensorObj b c ⟶ d) (x X : M) :
    BicatSquare (tensorHom (𝟙 x) (pantsOf m X)) (pantsOf m (tensorObj x X))
      (swapPair x b c X) (swapHead x d X) :=
  BicatSquare.changeEnds (compTensorLeft x _ _) (Iso.refl _)
    (BicatSquare.paste (swapPairSquare x b c X) (swapElbowSquare m x X))

/-- The inverse of two exchanges of a factor with two others. -/
def passInverse (x b c X : M) :
    WeakInverse (swapPair x b c X)
      (tensorHom (𝟙 b) (swapHead c x X) ≫ swapHead b x (tensorObj c X)) :=
  (⟨(swapHeadInvolution x b _).symm, swapHeadInvolution b x _⟩ :
    WeakInverse (swapHead x b (tensorObj c X)) (swapHead b x (tensorObj c X))).comp
    (WeakInverse.tensorLeft b ⟨(swapHeadInvolution x c X).symm, swapHeadInvolution c x X⟩)

/-- A multiplication exchanged past a factor. -/
def passSwap (m : tensorObj b c ⟶ d) (x X : M) :
    BicatSquare (pantsOf m (tensorObj x X)) (swapHead b x (tensorObj c X) ≫
        tensorHom (𝟙 x) (pantsOf m X))
      (tensorHom (𝟙 b) (swapHead c x X)) (swapHead d x X) :=
  (α_ _ _ _).symm ≪≫
    (BicatSquare.invertSides
      (Iso.symm (passSlide m x X) :
        BicatSquare (swapPair x b c X) (swapHead x d X) (tensorHom (𝟙 x) (pantsOf m X))
          (pantsOf m (tensorObj x X)))
      (passInverse x b c X)
      ⟨(swapHeadInvolution x d X).symm, swapHeadInvolution d x X⟩).symm

/-- A factor slides past a counit. -/
def capPast (e : x ⟶ unit) (b X : M) :
    BicatSquare (tensorHom (𝟙 b) (capOf e X)) (capOf e (tensorObj b X))
      (swapHead b x X) (𝟙 (tensorObj b X)) :=
  BicatSquare.changeEnds (compTensorLeft b _ _) (Iso.refl _)
    (BicatSquare.paste (swapElbowSquare e b X) (swapUnitSquare b X))

/-- A cap behind a multiplication passes it by exchanges and the square of a cap at the head. -/
def capThroughSwap (e : x ⟶ unit) (m : tensorObj b c ⟶ d) (X : M) :
    pantsOf m (tensorObj x X) ≫ tensorHom (𝟙 d) (capOf e X) ≅
      tensorHom (𝟙 b) (tensorHom (𝟙 c) (capOf e X)) ≫ pantsOf m X :=
  whiskerLeftIso _ ((ρ_ _).symm ≪≫ (capPast e d X).symm) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (passSwap m x X).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (α_ _ _ _ ≪≫
      whiskerLeftIso _ (BicatSquare.paste (BicatSquare.tensor (BicatSquare.idSides e)
          (BicatSquare.id (pantsOf m X)))
        (leftUnitorNat (pantsOf m X))) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (capPast e b (tensorObj c X) ≪≫ ρ_ _) _) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (compTensorLeft b _ _ ≪≫ tensorIso (Iso.refl _) (capPast e c X ≪≫ ρ_ _)) _

/-- A cap behind a multiplication passes it by its square. -/
def capBehind (e : x ⟶ unit) (m : tensorObj b c ⟶ d) (X : M) :
    pantsOf m (tensorObj x X) ≫ tensorHom (𝟙 d) (capOf e X) ≅
      tensorHom (𝟙 b) (tensorHom (𝟙 c) (capOf e X)) ≫ pantsOf m X :=
  (BicatSquare.paste (associatorInvNat (𝟙 b) (𝟙 c) (capOf e X))
    (BicatSquare.tensor
      (whiskerRightIso (tensorId b c) m ≪≫ λ_ m ≪≫ (ρ_ m).symm : BicatSquare m m _ (𝟙 d))
      (BicatSquare.id (capOf e X)))).symm

end Defs

section Natural
variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The exchange of the heads of three squares is compatible. -/
instance isCompatiblePair_swapHeadNat {a a' b b' c c' : ArrowPair M} (f : a ⟶ a') (g : b ⟶ b')
    (h : c ⟶ c') : IsCompatiblePair (swapHeadNat f g h).hom :=
  ⟨isCompatible_swapHeadNat_squares (Hom.square f) (Hom.square g) (Hom.square h)⟩

/-- The left unitor past the exchange with the unit is compatible. -/
instance isCompatiblePair_swapHeadLeftUnitor (x z : ArrowPair M) :
    IsCompatiblePair (swapHeadLeftUnitor x z).hom :=
  ⟨swapHeadLeftUnitor_natural x.hom z.hom⟩

/-- The slide past a multiplication is compatible. -/
theorem isCompatiblePair_passSlide {b c d : ArrowPair M} (m : tensorObj b c ⟶ d)
    (x X : ArrowPair M) : IsCompatiblePair (passSlide m x X).hom := by
  dsimp only [passSlide, swapPairSquare, swapElbowSquare, BicatSquare.changeEnds,
    BicatSquare.paste, bicategoricalIsoComp, bicategoricalIso]
  simp only [assoc_iso, assoc'_iso, refl_iso, right_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso]
  infer_instance

/-- The second cell of the inverse of two exchanges is compatible. -/
theorem isCompatiblePair_passInverse (x b c X : ArrowPair M) :
    IsCompatiblePair (passInverse x b c X).counit.hom := by
  dsimp only [passInverse, WeakInverse.comp, WeakInverse.tensorLeft]
  infer_instance

/-- The exchanged multiplication is compatible. -/
theorem isCompatiblePair_passSwap {b c d : ArrowPair M} (m : tensorObj b c ⟶ d)
    (x X : ArrowPair M) : IsCompatiblePair (passSwap m x X).hom := by
  have := isCompatiblePair_passSlide m x X
  have := isCompatiblePair_passInverse x b c X
  have hu : IsCompatiblePair (passInverse x b c X).unit.hom := by
    dsimp only [passInverse, WeakInverse.comp, WeakInverse.tensorLeft]
    infer_instance
  dsimp only [passSwap, BicatSquare.invertSides, WeakInverse.whiskerLeftPreimage]
  infer_instance

/-- The slide past a counit is compatible. -/
theorem isCompatiblePair_capPast {x : ArrowPair M} (e : x ⟶ unit) (b X : ArrowPair M) :
    IsCompatiblePair (capPast e b X).hom := by
  dsimp only [capPast, swapElbowSquare, swapUnitSquare, BicatSquare.changeEnds, BicatSquare.paste]
  infer_instance

set_option maxHeartbeats 1000000 in
-- The instances are searched through a long pasting.
/-- The cap passed through the exchange is compatible. -/
theorem isCompatiblePair_capThroughSwap {x b c d : ArrowPair M} (e : x ⟶ unit)
    (m : tensorObj b c ⟶ d) (X : ArrowPair M) :
    IsCompatiblePair (capThroughSwap e m X).hom := by
  have := isCompatiblePair_passSwap m x X
  have := isCompatiblePair_capPast e d X
  have := isCompatiblePair_capPast e b (tensorObj c X)
  have := isCompatiblePair_capPast e c X
  dsimp only [capThroughSwap, BicatSquare.paste, BicatSquare.tensor, BicatSquare.idSides,
    BicatSquare.id]
  infer_instance

/-- The cap passed by its square is compatible. -/
theorem isCompatiblePair_capBehind {x b c d : ArrowPair M} (e : x ⟶ unit)
    (m : tensorObj b c ⟶ d) (X : ArrowPair M) :
    IsCompatiblePair (capBehind e m X).hom := by
  dsimp only [capBehind, BicatSquare.paste, BicatSquare.tensor, BicatSquare.idSides,
    BicatSquare.id]
  infer_instance

/-- At a counit and a multiplication which are identities the two ways agree, as structural
cells do. -/
theorem capThroughSwap_id (b c X : M) :
    capThroughSwap (𝟙 (unit : M)) (𝟙 (tensorObj b c)) X =
      capBehind (𝟙 (unit : M)) (𝟙 (tensorObj b c)) X := by
  let l := CobordismLow.Named.letter fun o : Option Bool => o.elim X fun t => cond t b c
  exact Iso.ext (Eq.mp (by rfl) (CobordismLow.Named.val_hom_eq
    (capThroughSwap (𝟙 unit) (𝟙 (tensorObj (l (some true)) (l (some false)))) (l none))
    (capBehind (𝟙 unit) (𝟙 (tensorObj (l (some true)) (l (some false)))) (l none))))

end Natural

end BordismPresentation.Push.Forest
