/-
The exchange of two slots commutes with absorptions of a cup.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapPantsEq
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Natural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PassLayers

/-!
# The transposition commutes with absorptions

A colour absorbs a cup by the left unit, behind the exchanges which bring the cup to its slot.  The
exchange of the two newest slots commutes with this: the cells are natural in the unit and the
multiplication, and between identities and the left unitor they are structural.

## Main results

* `Push.Forest.isCompatible_absorb_transpose`: the field `absorb` of the naturality of the
  transposition.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.ArrowPair Canon.SymmetricMonoidalBicategoryData BicatSquare BicategoricalCoherence

noncomputable section

namespace BordismPresentation.Push.Forest

section Defs

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M] {x b : M}

/-- A unit inserted as the first factor. -/
abbrev cupOf (i : unit ⟶ x) (X : M) : X ⟶ tensorObj x X :=
  (leftUnitor X).inv ≫ tensorHom i (𝟙 X)

/-- A multiplication behind a cup absorbs it by a left unit. -/
def unitOf {i : unit ⟶ x} {m : tensorObj x b ⟶ b}
    (l : tensorHom i (𝟙 b) ≫ m ≅ (leftUnitor b).hom) (c : M) :
    cupOf i (tensorObj b c) ≫ pantsOf m c ≅ 𝟙 (tensorObj b c) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (leftUnitor (tensorObj b c)).inv
      (whiskerRightIso (associatorInvNatFirst i b c) (tensorHom m (𝟙 c))) ≪⊗≫
    whiskerLeftIso ((leftUnitor (tensorObj b c)).inv ≫ (associator unit b c).inv)
      (compTensorRight (tensorHom i (𝟙 b)) m c ≪≫ tensorIso l (Iso.refl _)) ≪⊗≫
    whiskerRightIso (leftUnitorInvTensor b c).symm (tensorHom (leftUnitor b).hom (𝟙 c)) ≪⊗≫
    ((WeakInverse.ofEquivalence (leftUnitor b)).tensorRight c).counit

/-- An action absorbs an inserted unit by a cell to the left unitor. -/
def unitAct {i : unit ⟶ x} {p : tensorObj x b ⟶ b}
    (l : tensorHom i (𝟙 b) ≫ p ≅ (leftUnitor b).hom) : cupOf i b ≫ p ≅ 𝟙 b :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ l ≪≫ (leftUnitor b).counit

/-- A factor slid past an inserted unit. -/
def unitSlide (i : unit ⟶ x) (y X : M) :
    BicatSquare (tensorHom (𝟙 y) (cupOf i X)) (cupOf i (tensorObj y X))
      (𝟙 (tensorObj y X)) (swapHead y x X) :=
  BicatSquare.changeEnds (compTensorLeft y _ _) (Iso.refl _)
    (BicatSquare.paste
      (λ_ _ ≪≫ (leftUnitorInvSwapHead y X).symm :
        BicatSquare (tensorHom (𝟙 y) (leftUnitor X).inv) (leftUnitor (tensorObj y X)).inv
          (𝟙 (tensorObj y X)) (swapHead y unit X))
      (swapElbowSquare i y X))

/-- An inserted unit commutes with what follows it. -/
def unitNat (i : unit ⟶ x) {c c' : M} (h : c ⟶ c') :
    BicatSquare (cupOf i c) (cupOf i c') h (tensorHom (𝟙 x) h) :=
  BicatSquare.paste (leftUnitorNat h).mate
    (BicatSquare.tensor (BicatSquare.idSides i) (BicatSquare.id h))

/-- An absorption behind a further factor. -/
def absorbUnder {i : unit ⟶ x} {X : M} {p : tensorObj x X ⟶ X} (ab : cupOf i X ≫ p ≅ 𝟙 X) (y : M) :
    cupOf i (tensorObj y X) ≫ swapHead x y X ≫ tensorHom (𝟙 y) p ≅ 𝟙 (tensorObj y X) :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (whiskerRightIso ((λ_ _).symm ≪≫ unitSlide i y X) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (swapHeadInvolution y x _) ≪≫ ρ_ _) _ ≪≫
    compTensorLeft y _ _ ≪≫ tensorIso (Iso.refl _) ab ≪≫ tensorId _ _

/-- An exchange carries a multiplication behind a factor to the head. -/
def passSwapBack (m : tensorObj x b ⟶ b) (y X : M) :
    BicatSquare (swapHead x y (tensorObj b X) ≫ tensorHom (𝟙 y) (pantsOf m X))
      (pantsOf m (tensorObj y X)) (tensorHom (𝟙 x) (swapHead y b X)) (swapHead y b X) :=
  (λ_ _).symm ≪≫ whiskerRightIso (swapHeadInvolution x y _).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ passSlide m y X) ≪≫ (α_ _ _ _).symm

/-- An exchange of two factors carries an action behind both to itself. -/
def actThroughSwap {X : M} (p : tensorObj x X ⟶ X) (y z : M) :
    BicatSquare
      (swapHead x y (tensorObj z X) ≫ tensorHom (𝟙 y) (swapHead x z X ≫ tensorHom (𝟙 z) p))
      (swapHead x z (tensorObj y X) ≫ tensorHom (𝟙 z) (swapHead x y X ≫ tensorHom (𝟙 y) p))
      (tensorHom (𝟙 x) (swapHead y z X)) (swapHead y z X) :=
  BicatSquare.changeEnds (α_ _ _ _ ≪≫ whiskerLeftIso _ (compTensorLeft y _ _))
    (α_ _ _ _ ≪≫ whiskerLeftIso _ (compTensorLeft z _ _))
    (BicatSquare.paste
      ((swapHeadBraid x y z X).symm ≪≫ (α_ _ _ _).symm :
        BicatSquare (swapHead x y (tensorObj z X) ≫ tensorHom (𝟙 y) (swapHead x z X))
          (swapHead x z (tensorObj y X) ≫ tensorHom (𝟙 z) (swapHead x y X))
          (tensorHom (𝟙 x) (swapHead y z X)) (swapHead y z (tensorObj x X)))
      (Iso.symm (swapHeadNat (𝟙 y) (𝟙 z) p) :
        BicatSquare (tensorHom (𝟙 y) (tensorHom (𝟙 z) p)) (tensorHom (𝟙 z) (tensorHom (𝟙 y) p))
          (swapHead y z (tensorObj x X)) (swapHead y z X)))

variable {i : unit ⟶ x} {m : tensorObj x b ⟶ b} (l : tensorHom i (𝟙 b) ≫ m ≅ (leftUnitor b).hom)

/-- The exchange of the head with the absorbing factor, read through the absorptions. -/
def absorbBack (y X : M) :
    BicatSquare (𝟙 (tensorObj y (tensorObj b X))) (𝟙 (tensorObj b (tensorObj y X)))
      (swapHead y b X) (swapHead y b X) :=
  BicatSquare.changeEnds (absorbUnder (unitOf l X) y) (unitOf l (tensorObj y X))
    (BicatSquare.paste (unitNat i (swapHead y b X)) (passSwapBack m y X))

/-- The exchange of the absorbing factor with the next, read through the absorptions. -/
def absorbForth (y X : M) :
    BicatSquare (𝟙 (tensorObj b (tensorObj y X))) (𝟙 (tensorObj y (tensorObj b X)))
      (swapHead b y X) (swapHead b y X) :=
  BicatSquare.changeEnds (unitOf l (tensorObj y X)) (absorbUnder (unitOf l X) y)
    (BicatSquare.paste (unitNat i (swapHead b y X)) (passSwap m y X))

/-- The exchange of two factors before the absorbing one, read through the absorptions. -/
def absorbThrough {X : M} {p : tensorObj x X ⟶ X} (ab : cupOf i X ≫ p ≅ 𝟙 X) (y z : M) :
    BicatSquare (𝟙 (tensorObj y (tensorObj z X))) (𝟙 (tensorObj z (tensorObj y X)))
      (swapHead y z X) (swapHead y z X) :=
  BicatSquare.changeEnds (absorbUnder (absorbUnder ab z) y) (absorbUnder (absorbUnder ab y) z)
    (BicatSquare.paste (unitNat i (swapHead y z X)) (actThroughSwap p y z))

end Defs

section Pairs

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The square of the inverse left unitor is compatible. -/
instance isCompatiblePair_leftUnitorMate {X Y : ArrowPair M} (h : X ⟶ Y) :
    IsCompatiblePair (leftUnitorNat h).mate.hom :=
  ⟨isCompatible_leftUnitorNat_mate_squares (Hom.square h)⟩

/-- The bracketing of an inserted unit is compatible. -/
instance isCompatiblePair_leftUnitorInvTensor (x z : ArrowPair M) :
    IsCompatiblePair (leftUnitorInvTensor x z).hom :=
  ⟨leftUnitorInvTensor_natural x.hom z.hom⟩

/-- The braid relation of the exchanges is compatible. -/
instance isCompatiblePair_swapHeadBraid (x y z X : ArrowPair M) :
    IsCompatiblePair (swapHeadBraid x y z X).hom :=
  ⟨swapHeadBraid_natural x.hom y.hom z.hom X.hom⟩

variable {x b : ArrowPair M} {i : unit ⟶ x} {m : tensorObj x b ⟶ b}
  (l : tensorHom i (𝟙 b) ≫ m ≅ (leftUnitor b).hom)

/-- The slide past an inserted unit is compatible. -/
theorem isCompatiblePair_unitSlide (i : unit ⟶ x) (y X : ArrowPair M) :
    IsCompatiblePair (unitSlide i y X).hom := by
  dsimp only [unitSlide, swapElbowSquare, BicatSquare.changeEnds, BicatSquare.paste]
  infer_instance

/-- The square of an inserted unit is compatible. -/
theorem isCompatiblePair_unitNat (i : unit ⟶ x) {c c' : ArrowPair M} (h : c ⟶ c') :
    IsCompatiblePair (unitNat i h).hom := by
  dsimp only [unitNat, BicatSquare.paste, BicatSquare.tensor, BicatSquare.idSides, BicatSquare.id]
  infer_instance

/-- The absorption by a left unit is compatible. -/
theorem isCompatiblePair_unitOf [IsCompatiblePair l.hom] (c : ArrowPair M) :
    IsCompatiblePair (unitOf l c).hom := by
  dsimp only [unitOf, associatorInvNatFirst, WeakInverse.tensorRight, bicategoricalIsoComp,
    bicategoricalIso]
  simp only [assoc_iso, assoc'_iso, refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso]
  infer_instance

/-- The absorption by an action is compatible. -/
theorem isCompatiblePair_unitAct [IsCompatiblePair l.hom] :
    IsCompatiblePair (unitAct l).hom := by
  dsimp only [unitAct]
  infer_instance

/-- An absorption behind a factor is compatible. -/
theorem isCompatiblePair_absorbUnder {X : ArrowPair M} {p : tensorObj x X ⟶ X}
    (ab : cupOf i X ≫ p ≅ 𝟙 X) [IsCompatiblePair ab.hom] (y : ArrowPair M) :
    IsCompatiblePair (absorbUnder ab y).hom := by
  have := isCompatiblePair_unitSlide i y X
  dsimp only [absorbUnder]
  infer_instance

/-- The passage of a multiplication back to the head is compatible. -/
theorem isCompatiblePair_passSwapBack (m : tensorObj x b ⟶ b) (y X : ArrowPair M) :
    IsCompatiblePair (passSwapBack m y X).hom := by
  have := isCompatiblePair_passSlide m y X
  dsimp only [passSwapBack]
  infer_instance

/-- The passage of an action through an exchange is compatible. -/
theorem isCompatiblePair_actThroughSwap {X : ArrowPair M} (p : tensorObj x X ⟶ X)
    (y z : ArrowPair M) : IsCompatiblePair (actThroughSwap p y z).hom := by
  dsimp only [actThroughSwap, BicatSquare.changeEnds, BicatSquare.paste]
  infer_instance

set_option maxHeartbeats 1000000 in
-- The instances are searched through long pastings.
/-- The cells read through the absorptions are compatible. -/
theorem isCompatiblePair_absorbs [IsCompatiblePair l.hom] (y z X : ArrowPair M) :
    IsCompatiblePair (absorbBack l y X).hom ∧ IsCompatiblePair (absorbForth l y X).hom ∧
      IsCompatiblePair (absorbThrough (unitAct l) y z).hom := by
  have := isCompatiblePair_unitOf l X
  have := isCompatiblePair_unitOf l (tensorObj y X)
  have := isCompatiblePair_absorbUnder (unitOf l X) y
  have := isCompatiblePair_passSwapBack m y X
  have := isCompatiblePair_passSwap m y X
  have := isCompatiblePair_unitNat i (swapHead y b X)
  have := isCompatiblePair_unitNat i (swapHead b y X)
  have := isCompatiblePair_unitNat i (swapHead y z b)
  have := isCompatiblePair_unitAct l
  have := isCompatiblePair_absorbUnder (unitAct l) z
  have := isCompatiblePair_absorbUnder (unitAct l) y
  have := isCompatiblePair_absorbUnder (absorbUnder (unitAct l) z) y
  have := isCompatiblePair_absorbUnder (absorbUnder (unitAct l) y) z
  have := isCompatiblePair_actThroughSwap m y z
  refine ⟨?_, ?_, ?_⟩ <;>
  · dsimp only [absorbBack, absorbForth, absorbThrough, BicatSquare.changeEnds, BicatSquare.paste]
    infer_instance

end Pairs

section Agree

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- At an identity and a left unitor the exchange back is trivial, as structural cells are. -/
theorem absorbBack_id (b y X : M) :
    absorbBack (i := 𝟙 (unit : M)) (m := (leftUnitor b).hom)
        (whiskerRightIso (tensorId unit b) _ ≪≫ λ_ _) y X = BicatSquare.id _ := by
  let l := CobordismLow.Named.letter fun o : Option Bool => o.elim X fun t => cond t b y
  exact Iso.ext (Eq.mp (by rfl) (CobordismLow.Named.val_hom_eq
    (absorbBack (i := 𝟙 unit) (m := (leftUnitor (l (some true))).hom)
      (whiskerRightIso (tensorId unit _) _ ≪≫ λ_ _) (l (some false)) (l none))
    (BicatSquare.id _)))

/-- At an identity and a left unitor the exchange forth is trivial, as structural cells are. -/
theorem absorbForth_id (b y X : M) :
    absorbForth (i := 𝟙 (unit : M)) (m := (leftUnitor b).hom)
        (whiskerRightIso (tensorId unit b) _ ≪≫ λ_ _) y X = BicatSquare.id _ := by
  let l := CobordismLow.Named.letter fun o : Option Bool => o.elim X fun t => cond t b y
  exact Iso.ext (Eq.mp (by rfl) (CobordismLow.Named.val_hom_eq
    (absorbForth (i := 𝟙 unit) (m := (leftUnitor (l (some true))).hom)
      (whiskerRightIso (tensorId unit _) _ ≪≫ λ_ _) (l (some false)) (l none))
    (BicatSquare.id _)))

/-- At an identity and a left unitor the exchange of two further factors is trivial. -/
theorem absorbThrough_id (b y z : M) :
    absorbThrough (unitAct (i := 𝟙 (unit : M)) (p := (leftUnitor b).hom)
        (whiskerRightIso (tensorId unit b) _ ≪≫ λ_ _)) y z = BicatSquare.id _ := by
  let l := CobordismLow.Named.letter fun o : Option Bool => o.elim b fun t => cond t y z
  exact Iso.ext (Eq.mp (by rfl) (CobordismLow.Named.val_hom_eq
    (absorbThrough (unitAct (i := 𝟙 unit) (p := (leftUnitor (l none)).hom)
      (whiskerRightIso (tensorId unit _) _ ≪≫ λ_ _)) (l (some true)) (l (some false)))
    (BicatSquare.id _)))

/-- A left unit cell is compatible with the identity and the left unitor. -/
theorem isCompatible_unit_left {x b : M} {i : unit ⟶ x} {m : tensorObj x b ⟶ b}
    (l : tensorHom i (𝟙 b) ≫ m ≅ (leftUnitor b).hom) :
    BicatSquare.IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (Iso.refl _ : BicatSquare (𝟙 (unit : M)) i (𝟙 (unit : M)) i)
          (BicatSquare.id (𝟙 b)))
        (l ≪≫ (ρ_ _).symm : BicatSquare (leftUnitor b).hom m (tensorHom i (𝟙 b)) (𝟙 b)))
      (leftUnitorNat (𝟙 b)) (whiskerRightIso (tensorId unit b) _ ≪≫ λ_ _) l := by
  rw [SymmetricMonoidalBicategory.isTransformation.leftUnitorNat_id']
  simp only [BicatSquare.IsCompatible, BicatSquare.id_id]
  simp only [BicatSquare.tensor, BicatSquare.paste, BicatSquare.idSides, BicatSquare.changeSides,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  have e : Prod.mkHom (𝟙 (𝟙 (unit : M) ≫ i)) ((λ_ (𝟙 b)).hom ≫ (ρ_ (𝟙 b)).inv) =
      𝟙 (Prod.mkHom (𝟙 (unit : M) ≫ i) (𝟙 b ≫ 𝟙 b)) := Prod.ext rfl (by simp [unitors_equal])
  erw [e, SymmetricMonoidalBicategoryData.tensor.map₂_id]
  simp [tensorComp]

set_option maxHeartbeats 1000000 in
-- The components of the pairs unfold to the cells.
/-- **An exchange commutes with an absorption**, at the absorbing factor or before it. -/
theorem absorbs_eq {x b : M} {i : unit ⟶ x} {m : tensorObj x b ⟶ b}
    (l : tensorHom i (𝟙 b) ≫ m ≅ (leftUnitor b).hom) (y z X : M) :
    absorbBack l y X = BicatSquare.id _ ∧ absorbForth l y X = BicatSquare.id _ ∧
      absorbThrough (unitAct l) y z = BicatSquare.id _ := by
  let X' : ArrowPair M := ⟨X, X, 𝟙 X⟩
  let Y' : ArrowPair M := ⟨y, y, 𝟙 y⟩
  let Z' : ArrowPair M := ⟨z, z, 𝟙 z⟩
  let B' : ArrowPair M := ⟨b, b, 𝟙 b⟩
  let i' : (unit : ArrowPair M) ⟶ ⟨unit, x, i⟩ := ⟨𝟙 (unit : M), i, Iso.refl _⟩
  let m' : tensorObj (⟨unit, x, i⟩ : ArrowPair M) B' ⟶ B' :=
    ⟨(leftUnitor b).hom, m, l ≪≫ (ρ_ _).symm⟩
  let l' : tensorHom i' (𝟙 B') ≫ m' ≅ (leftUnitor B').hom :=
    ArrowPair.isoMk (whiskerRightIso (tensorId unit b) _ ≪≫ λ_ _) l
  have : IsCompatiblePair l'.hom := ⟨isCompatible_unit_left l⟩
  obtain ⟨_, _, _⟩ := isCompatiblePair_absorbs l' Y' Z' X'
  have k₁ := absorbBack_id b y X
  have k₂ := absorbForth_id b y X
  have k₃ := absorbThrough_id b y z
  refine ⟨?_, ?_, ?_⟩
  · refine Iso.ext (right_eq_of_left_eq (η := absorbBack l' Y' X') (θ := BicatSquare.id _) ?_
      (k := 𝟙 _) (λ_ _ ≪≫ tensorIso (Iso.refl _) (tensorId b X) ≪≫ tensorId y _))
    exact congrArg Iso.hom k₁
  · refine Iso.ext (right_eq_of_left_eq (η := absorbForth l' Y' X') (θ := BicatSquare.id _) ?_
      (k := 𝟙 _) (λ_ _ ≪≫ tensorIso (Iso.refl _) (tensorId y X) ≪≫ tensorId b _))
    exact congrArg Iso.hom k₂
  · refine Iso.ext (right_eq_of_left_eq (η := absorbThrough (unitAct l') Y' Z')
      (θ := BicatSquare.id _) ?_
      (k := 𝟙 _) (λ_ _ ≪≫ tensorIso (Iso.refl _) (tensorId z b) ≪≫ tensorId y _))
    exact congrArg Iso.hom k₃

/-- Every absorption by an action is that of a cell to the left unitor. -/
theorem exists_unitAct_eq {x X : M} {i : unit ⟶ x} {p : tensorObj x X ⟶ X}
    (ab : cupOf i X ≫ p ≅ 𝟙 X) : ∃ l, unitAct l = ab := by
  let e : WeakInverse (leftUnitor X).inv (leftUnitor X).hom :=
    ⟨(leftUnitor X).counit.symm, (leftUnitor X).unit.symm⟩
  refine ⟨e.whiskerLeftPreimage ((α_ _ _ _).symm ≪≫ ab ≪≫ (leftUnitor X).counit.symm), ?_⟩
  ext
  simp [unitAct, WeakInverse.whiskerLeft_whiskerLeftPreimage]

/-- An exchange of two factors commutes with every absorption behind them. -/
theorem absorbThrough_eq {x X : M} {i : unit ⟶ x} {p : tensorObj x X ⟶ X}
    (ab : cupOf i X ≫ p ≅ 𝟙 X) (y z : M) : absorbThrough ab y z = BicatSquare.id _ := by
  obtain ⟨l, rfl⟩ := exists_unitAct_eq ab
  exact (absorbs_eq l y z X).2.2

variable {a : M} {m : tensorObj a a ⟶ a} {i : unit ⟶ a}
  (l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom)

/-- **The transposition commutes with the absorption of a cup by each colour.** -/
theorem isCompatible_absorb_transpose {q : ℕ} (c : Fin (q + 2)) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (cupHeadNat i (swapHead a a (slots a q)))
        ((ColourMap.transpose m q).carries c))
      (BicatSquare.id (swapHead a a (slots a q)))
      (absorb m l (q + 2) c) (absorb m l (q + 2) ((ColourMap.transpose m q).toFun c)) := by
  have key : ∀ {u v : slots a (q + 2) ⟶ slots a (q + 2)} (P : u ≅ 𝟙 _) (Q : v ≅ 𝟙 _)
      (s : BicatSquare u v (swapHead a a (slots a q)) (swapHead a a (slots a q))),
      BicatSquare.changeEnds P Q s = BicatSquare.id _ →
        BicatSquare.IsCompatible s (BicatSquare.id _) P Q := fun P Q s h =>
    h ▸ BicatSquare.isCompatible_changeEnds P Q s
  induction c using Fin.cases with
  | zero => exact key _ _ _ (absorbs_eq l a a (slots a q)).2.1
  | succ c =>
    induction c using Fin.cases with
    | zero => exact key _ _ _ (absorbs_eq l a a (slots a q)).1
    | succ c => exact key _ _ _ (absorbThrough_eq (absorb m l q c) a a)

end Agree

end BordismPresentation.Push.Forest
