/-
Discs in the slit attached, as comparisons of elements.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.AttachDiscNatural
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedRoundAttachments
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.RoundElements

/-!
# Discs in the slit as comparisons

Discs in a slit attached along the isotopy of the slit are the comparison of the attached discs
with the union attached, along the isotopy after their inclusion.

* `FactorizationHomology.Bridge.slitDiscPath`: that isotopy.
* `cell_trans_legAttachIso`: the comparison.
-/

universe w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface DiskFunctor DiskFunctor.Elements

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
  (h : 𝔾 ≫ PrTensor.PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrTensor.PrOp.proj k) 𝔾)
  {X : MarkedPointSurface.{w + 1}} {g : markedPair X (unmarked puncturedPlane) ⟶ markedOne X}
  {U : {D : Surface.{w + 1} false // D.IsDiskUnion false}}
  {s : Surface.plane.{w + 1} false ⟶ puncturedPlane}
  {at' : markedPair X MarkedPointSurface.plane ⟶ markedOne X}
  (Γ : Path (besideArrow X s ≫ g) at') (u : U.1 ⟶ Surface.plane false) {f : U.1 ⟶ puncturedPlane}
  (hu : u ≫ s = f)

include hu in
theorem besideArrow_slit : besideArrow X f ≫ g = besideArrow X u ≫ besideArrow X s ≫ g := by
  rw [← Category.assoc, ← hu]
  exact congrArg (· ≫ g) ((besideFunctor X).map_comp u s)

/-- The isotopy of the slit after an inclusion of discs. -/
def slitDiscPath : Path (besideArrow X f ≫ g) (besideArrow X u ≫ at') :=
  pathPrecomp coveringClass.continuous_comp (besideArrow X u) Γ (besideArrow_slit u hu).symm rfl

variable (P : (markedReading 𝔾).obj ⟨markedOne X, trivial⟩) (y : (surfaceReading 𝔾).obj U)

/-- A union of discs in the plane, the plane attached. -/
def attachedDiscMor (at' : markedPair X MarkedPointSurface.plane ⟶ markedOne X) :
    (pairPairing h hG X (unmarked U.1)).pt P y ⟶ ⟨⟨markedOne X, trivial⟩,
      ((markedReading 𝔾).app (X := ⟨markedPair X MarkedPointSurface.plane, trivial⟩)
          (Y := ⟨markedOne X, trivial⟩) at').obj
        ((pairPairing h hG X MarkedPointSurface.plane).value.obj
          (P, (((surfaceReading 𝔾).map U planeDisks).obj ⟨u⟩).obj y))⟩ :=
  besideMor h hG X u P y ≫
    carry (X := ⟨markedPair X MarkedPointSurface.plane, trivial⟩) (Y := ⟨markedOne X, trivial⟩)
      at' _

instance isIso_attachedDiscMor (at' : markedPair X MarkedPointSurface.plane ⟶ markedOne X) :
    IsIso (Hom.fibre (attachedDiscMor h hG u P y at')) :=
  (pairPairing h hG X MarkedPointSurface.plane).isIso_comp_toAlong
    (V := ⟨markedOne X, trivial⟩) (besideMor h hG X u P y) (isIso_besideMor h hG X u P y) at'

/-- **Discs in the slit attached are compared along the isotopy of the slit after them.** -/
theorem cell_trans_legAttachIso :
    ((((roundCocone X h hG g).cocone.cell (D' := planeDisks) u s f hu).hom.app y).app P) ≫
        ((legAttachIso h hG Γ).hom.app
          (((surfaceReading 𝔾).map U planeDisks).obj ⟨u⟩ |>.obj y)).app P =
      (pathCompare (roundLegMor h hG X g f P y)
        (attachedDiscMor h hG u P y at') (slitDiscPath Γ u hu)).hom := by
  exact comp_map_path (W := markedReading 𝔾)
    (X := ⟨markedPair X MarkedPointSurface.plane, trivial⟩) (Y := ⟨markedOne X, trivial⟩)
    (f := besideArrow X s ≫ g) (f' := at') Γ
    (z := (pairPairing h hG X MarkedPointSurface.plane).value.obj
      (P, (((surfaceReading 𝔾).map U planeDisks).obj ⟨u⟩).obj y))
    (roundLegMor h hG X g f P y) (attachedDiscMor h hG u P y at') (besideMor h hG X u P y)
    (roundLegMor_cell h hG X g (V := planeDisks) P y u s f hu) rfl (slitDiscPath Γ u hu)
    fun t => pathPrecomp_apply coveringClass.continuous_comp _ _ _ _ t

end FactorizationHomology.Bridge

end
