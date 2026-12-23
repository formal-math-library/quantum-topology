/-
The attachments round a puncture as the punctured plane glued, in the reading of marked surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.PairFillingTaut
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedOverlap
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.RingShift

/-!
# The value at the punctured plane

In the reading of a symmetric monoidal map, attaching unions of discs of the plane without its
origin along a morphism of the pair of a surface and that plane is the taut cocone at the punctured
plane followed by gluing it. So round attachments by the standard gluings are a filling of the
standard overlap, to which the shift extends.

* `FactorizationHomology.Bridge.besideAll`: pairing with a marked surface, at every surface.
* `ringCocone`: the unions of discs in the value at the punctured plane.
* `roundCoconeIso`: attaching is gluing.
* `ringFilling`: the filling of the standard overlap.
-/

universe uA w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface DiskFunctor

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
  (h : 𝔾 ≫ PrTensor.PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrTensor.PrOp.proj k) 𝔾)

/-- Pairing with a marked surface, at every surface without marks. -/
def besideAll (X : MarkedPointSurface.{w + 1}) :
    PairedFunctor (markedReading 𝔾) unmarkedOne (P' := fun _ => True) (fun _ _ => trivial)
      ⟨markedOne X, trivial⟩ where
  functor := besideFunctor X
  continuous_map := continuous_besideFunctor X
  mem _ _ := trivial
  fst := besideFst X
  snd := besideSnd X
  isEquivalence U := isEquivalence_pairPicks h hG X (unmarked U.1)

/-- The unions of discs of the plane without its origin in the value at the punctured plane. -/
abbrev ringCocone (𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k) :
    (surfaceReading 𝔾).PathCocone puncturedPlane.{w + 1}
      ((markedReading 𝔾).obj ⟨markedOne (unmarked puncturedPlane), trivial⟩) :=
  PathCocone.comap unmarkedOne continuous_unmarkedOne (fun _ _ => trivial)
    ((markedReading 𝔾).tautCocone ⟨markedOne (unmarked puncturedPlane), trivial⟩)

/-- Pairing followed by a morphism is the functor of two variables of the pairing. -/
def pairWithIso (X : MarkedPointSurface.{w + 1})
    (g : markedPair X (unmarked puncturedPlane) ⟶ markedOne X) :
    (besideAll h hG X).pairWith (hC' := Surface.continuous_comp false) continuous_unmarkedOne
        ⟨puncturedPlane.{w + 1}, trivial⟩ (B := ⟨markedOne X, trivial⟩) g ≅
      ((pairPairing h hG X (unmarked puncturedPlane)).along (V := ⟨markedOne X, trivial⟩) g).flip :=
  NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => Iso.refl _)
    fun {_ _} _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    fun {_ _} _ => NatTrans.ext (funext fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm)

/-- **Attaching is gluing the punctured plane.** -/
def roundCoconeIso (X : MarkedPointSurface.{w + 1})
    (g : markedPair X (unmarked puncturedPlane) ⟶ markedOne X) :
    roundCocone X h hG g ≅ (ringCocone 𝔾).postcomp
      ((pairPairing h hG X (unmarked puncturedPlane)).along (V := ⟨markedOne X, trivial⟩) g).flip :=
  (besideAll h hG X).pullTautIso (P' := Surface.IsDiskUnion.{w + 1} false) (fun _ _ => trivial)
      continuous_unmarkedOne ⟨puncturedPlane.{w + 1}, trivial⟩ (B := ⟨markedOne X, trivial⟩) g ≪≫
    PathCocone.whiskerIso (ringCocone 𝔾) (pairWithIso h hG X g)

variable {S S' : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)
  {A : Type uA} [Category.{w} A]
  {d : AttachmentPair A ((markedReading 𝔾).obj ⟨markedOne (unmarked S'), trivial⟩)
    ((markedReading 𝔾).obj ⟨markedOne markedPlane, trivial⟩)}
  {R : RoundAttachments d (surfaceReading 𝔾)}

/-- Round attachments by the standard gluings fill the standard overlap. -/
def ringFilling (iOut : R.out ≅ roundCocone (unmarked S') h hG (glueOut hr))
    (iIn : R.into ≅ roundCocone markedPlane h hG glueIn) :
    (markedOverlap h hG hr).RoundFilling R where
  cocone := ringCocone 𝔾
  out := iOut ≪≫ roundCoconeIso h hG (unmarked S') (glueOut hr)
  into := iIn ≪≫ roundCoconeIso h hG markedPlane glueIn

end FactorizationHomology.Bridge

end
