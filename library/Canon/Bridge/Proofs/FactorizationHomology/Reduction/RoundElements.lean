/-
The round attachments as morphisms of elements.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.PairedElements
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedLayerGlue

/-!
# The round attachments as elements

Discs attached along a morphism of a pair are a morphism out of the element of the pair. The
cells of the attachments and their comparison with gluing the plane without its origin are then
morphisms of pairs.

* `FactorizationHomology.Bridge.besideMor`: a pair with its second member carried.
* `roundLegMor`: discs attached; `roundLegMor_cell`, `roundLegMor_roundCoconeIso`.
-/

universe w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface DiskFunctor DiskFunctor.Elements

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
  (h : 𝔾 ≫ PrTensor.PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrTensor.PrOp.proj k) 𝔾)
  (X : MarkedPointSurface.{w + 1})

section Pairs

variable {U U' : Surface.{w + 1} false} (a : U ⟶ U')
  (P : (markedReading 𝔾).obj ⟨markedOne X, trivial⟩)
  (x : (markedReading 𝔾).obj ⟨markedOne (unmarked U), trivial⟩)

/-- A pair with its second member carried. -/
def besideMor : (pairPairing h hG X (unmarked U)).pt P x ⟶
    (pairPairing h hG X (unmarked U')).pt P (((markedReading 𝔾).app
      (X := ⟨markedOne (unmarked U), trivial⟩) (Y := ⟨markedOne (unmarked U'), trivial⟩)
      (unmarkedOne.map a)).obj x) :=
  (pairPairing h hG X (unmarked U')).toPair P _ ((pairPairing h hG X (unmarked U)).proj₁ P x)
    ((pairPairing h hG X (unmarked U)).proj₂ P x ≫
      carry (X := ⟨markedOne (unmarked U), trivial⟩) (Y := ⟨markedOne (unmarked U'), trivial⟩)
        (unmarkedOne.map a) x)
    ((besideFunctor X).map a) ((besideAll h hG X).fst_map (U := ⟨U, trivial⟩) (U' := ⟨U',
        trivial⟩) a)
    ((besideSnd X).naturality a)

instance isIso_besideMor : IsIso (Hom.fibre (besideMor h hG X a P x)) :=
  Pairing.isIso_toPair _ _ _ _ _ _ _ _

theorem besideMor_eq : besideMor h hG X a P x =
    (besideAll h hG X).pairMapMor (U := ⟨U, trivial⟩) (U' := ⟨U', trivial⟩) a (P, x) :=
  ((pairPairing h hG X (unmarked U')).isPairing P _).hom_ext
    ((Pairing.toPair_proj₁ _ _ _ _ _ _ _ _).trans
      ((besideAll h hG X).pairMapMor_fstMor (U := ⟨U, trivial⟩) (U' := ⟨U', trivial⟩) a (P,
          x)).symm)
    ((Pairing.toPair_proj₂ _ _ _ _ _ _ _ _).trans
      ((besideAll h hG X).pairMapMor_sndMor (U := ⟨U, trivial⟩) (U' := ⟨U', trivial⟩) a (P,
          x)).symm)

/-- A morphism through a carried pair, as a map after a composite. -/
theorem carry_besideMor {Y : {_D : coveringClass.{w + 1}.Wide // True}}
    (g : markedPair X (unmarked U') ⟶ Y.1) (f : markedPair X (unmarked U) ⟶ Y.1)
    (w : (besideFunctor X).map a ≫ g = f) :
    carry (X := ⟨markedPair X (unmarked U), trivial⟩) (Y := Y) f
        ((pairPairing h hG X (unmarked U)).value.obj (P, x)) ≫
      lift (((markedReading 𝔾).mapComp (D := ⟨markedPair X (unmarked U), trivial⟩)
          (D' := ⟨markedPair X (unmarked U'), trivial⟩) (D'' := Y) ((besideFunctor X).map a) g f
              w).hom.app
            ((pairPairing h hG X (unmarked U)).value.obj (P, x)) ≫
        ((markedReading 𝔾).app (X := ⟨markedPair X (unmarked U'), trivial⟩) (Y := Y) g).map
          (((besideAll h hG X).pairIso (U := ⟨U, trivial⟩) (U' := ⟨U', trivial⟩) a).hom.app
            (P, x))) =
      besideMor h hG X a P x ≫ carry (X := ⟨markedPair X (unmarked U'), trivial⟩) (Y := Y) g _ := by
  refine ((besideAll h hG X).carry_pairMapMor (U := ⟨U, trivial⟩) (U' := ⟨U', trivial⟩) a (P, x)
    (Y := Y) g f w).trans ?_
  exact congrArg (· ≫ carry (X := ⟨markedPair X (unmarked U'), trivial⟩) (Y := Y) g _)
    (besideMor_eq h hG X a P x).symm

end Pairs

variable (g : markedPair X (unmarked puncturedPlane) ⟶ markedOne X)
  {U V : {D : Surface.{w + 1} false // D.IsDiskUnion false}}

/-- Discs attached, as a morphism out of their pair. -/
def roundLegMor (f : U.1 ⟶ puncturedPlane) (P : (markedReading 𝔾).obj ⟨markedOne X, trivial⟩)
    (x : (surfaceReading 𝔾).obj U) :
    (pairPairing h hG X (unmarked U.1)).pt P x ⟶
      ⟨⟨markedOne X, trivial⟩, (((roundCocone X h hG g).cocone.leg U f).obj x).obj P⟩ :=
  (pairPairing h hG X (unmarked U.1)).toAlong (V := ⟨markedOne X, trivial⟩) P x
    ((besideFunctor X).map f ≫ g)

instance isIso_roundLegMor (f : U.1 ⟶ puncturedPlane)
    (P : (markedReading 𝔾).obj ⟨markedOne X, trivial⟩) (x : (surfaceReading 𝔾).obj U) :
    IsIso (Hom.fibre (roundLegMor h hG X g f P x)) :=
  Pairing.isIso_toAlong _ _

variable (P : (markedReading 𝔾).obj ⟨markedOne X, trivial⟩) (x : (surfaceReading 𝔾).obj U)

/-- The cell of the attachments is the pair carried. -/
theorem roundLegMor_cell (a : U.1 ⟶ V.1) (f' : V.1 ⟶ puncturedPlane) (f : U.1 ⟶ puncturedPlane)
    (w : a ≫ f' = f) :
    roundLegMor h hG X g f P x ≫
        lift ((((roundCocone X h hG g).cocone.cell a f' f w).hom.app x).app P) =
      besideMor h hG X a P x ≫ carry (X := ⟨markedPair X (unmarked V.1), trivial⟩)
        (Y := ⟨markedOne X, trivial⟩) ((besideFunctor X).map f' ≫ g)
        ((pairPairing h hG X (unmarked V.1)).value.obj (P, _)) :=
  carry_besideMor h hG X a P x (Y := ⟨markedOne X, trivial⟩) ((besideFunctor X).map f' ≫ g)
    ((besideFunctor X).map f ≫ g) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g)
      (((besideFunctor X).map_comp a f').symm.trans (congrArg (besideFunctor X).map w))))

/-- Attaching is gluing the pair carried to the plane without its origin. -/
theorem roundLegMor_roundCoconeIso (f : U.1 ⟶ puncturedPlane) :
    roundLegMor h hG X g f P x ≫
        lift ((((PathCocone.appIso (roundCoconeIso h hG X g) U f).app x).app P).hom)  =
      besideMor h hG X f P x ≫
        (pairPairing h hG X (unmarked puncturedPlane)).toAlong (V := ⟨markedOne X, trivial⟩) P _
          g := by
  refine Eq.trans (congrArg (fun t => roundLegMor h hG X g f P x ≫ lift t) ?_)
    (carry_besideMor h hG X f P x (Y := ⟨markedOne X, trivial⟩) g ((besideFunctor X).map f ≫ g) rfl)
  exact Category.comp_id _

end FactorizationHomology.Bridge

end
