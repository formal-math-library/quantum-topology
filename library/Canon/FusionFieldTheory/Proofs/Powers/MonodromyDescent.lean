/-
The monodromy of a composite of families along maps of parameters.
-/
import Canon.FusionFieldTheory.Proofs.Extension.LabelCellComposite
import Canon.FusionFieldTheory.Proofs.Powers.MonodromyComposite

/-!
# Monodromy along restrictions of one family

Let one family of composable arrows between a constant object and a moving one be restricted
along maps to spaces of families over the circle. The values at the base point of the two arrows,
of a composite and of the comparison are those of the one family, so the absorptions of the
monodromies of the middle object are the monodromies of the composite, conjugated by one
comparison.

* `FusionFieldTheory.absorption`: letting an arrow out of one factor and absorbing it in the other.
* `FusionFieldTheory.exists_monodromy_composite_at`: the monodromy at named values.
* `FusionFieldTheory.exists_monodromy_descent`: **the monodromies of one family.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionOne (evalPower constPower)
open FusionFieldTheory.Dualizable (pt arr arrFunctor zeroArrow zeroFunctor)
open FusionFieldTheory.Boundary
open FusionFieldTheory.Extension (homImage)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

/-- Letting `t` out of the second of two composable arrows and absorbing it in the first. -/
def absorption {B : Type*} [Bicategory B] {a b c : B} {u : a ⟶ b} {u' : b ⟶ c} {t : b ⟶ b}
    (φ : u ≫ t ≅ u) (ψ : u' ≅ t ≫ u') : u ≫ u' ⟶ u ≫ u' :=
  u ◁ ψ.hom ≫ (α_ u t u').inv ≫ φ.hom ▷ u'

/-- The named image of an invertible cell into a composite is invertible. -/
theorem isIso_imageInto {L B : Type*} [Bicategory L] [Bicategory B] (F : Pseudofunctor L B)
    {a b c : L} {a₀ b₀ c₀ : B} (ha : F.obj a = a₀) (hb : F.obj b = b₀) (hc : F.obj c = c₀)
    {k : a ⟶ c} {g : a ⟶ b} {g' : b ⟶ c} {k₀ : a₀ ⟶ c₀} {g₀ : a₀ ⟶ b₀} {g₀' : b₀ ⟶ c₀}
    (ik : (homImage F ha hc).obj k ≅ k₀) (ig : (homImage F ha hb).obj g ≅ g₀)
    (ig' : (homImage F hb hc).obj g' ≅ g₀') (Θ : k ≅ g ≫ g') :
    IsIso (imageInto F ha hb hc ik ig ig' Θ.hom) := by
  unfold imageInto
  infer_instance

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2)} (hX : IsCompleteNFoldSegal X) {c : X.Obj}
  [SSet.KanComplex (X.zeroSlice _⦋0⦌)] [SSet.KanComplex ((X.homSpace c c).zeroSlice _⦋0⦌)]
  {XK : NUpleSimplicialSpace.{0} (n + 2)} (hXK : IsCompleteNFoldSegal XK)
  (φ : powerSpace circle X ⟶ XK) [IsIso φ] (B : XK ⟶ X) (τ : X ⟶ XK)
  (hφ : φ ≫ B = evalPower X circleBase) (hτφ : constPower X circle ≫ φ = τ) (hτ : τ ≫ B = 𝟙 X)

include hφ in
/-- The monodromy of a composite, at named values at the base point. -/
theorem exists_monodromy_composite_at {b : XK.Obj} {b₀ : X.Obj} (hb : objMap B b = b₀)
    {a : (X.homSpace b₀ b₀).Obj}
    (ha : zeroArrow a = (pathSpaceArrow (L := X.zeroSlice _⦋0⦌)
      ((pathUple X).objZero (objMap (inv φ ≫ circleRestrict X) b))).map (constMap X.zeroSlice))
    (u : (XK.homSpace (objMap τ c) b).Obj) (u' : (XK.homSpace b (objMap τ c)).Obj)
    {u₀ : (X.homSpace c b₀).Obj} {u₀' : (X.homSpace b₀ c).Obj}
    (hu : objMap (homSpaceMapOfEq B (objMap_const τ B hτ c) hb) u = u₀)
    (hu' : objMap (homSpaceMapOfEq B hb (objMap_const τ B hτ c)) u' = u₀')
    (m : (powerSpace circle (X.homSpace c c)).Obj) {z : (X.homSpace c c).Obj}
    (hz : objMap (evalPower (X.homSpace c c) circleBase) m = z) :
    ∃ (φu : arr hX u₀ ≫ arr hX a ≅ arr hX u₀) (ψu : arr hX u₀' ≅ arr hX a ≫ arr hX u₀'),
      ∀ ν : hoCat.mk z ⟶ hoCat.mk z,
        HoPoint.arrow ((zeroFunctor (isCompleteNFoldSegal_homSpace hX c c)).map ν) =
            (pathSpaceArrow (circleLoop (W := (X.homSpace c c).zeroSlice)
              ((powerSpace circle (X.homSpace c c)).objZero m))).map
                (constMap (X.homSpace c c).zeroSlice) →
        ∀ ζ : arr hXK (familyArrow φ τ hτφ m) ⟶ arr hXK u ≫ arr hXK u',
          imageInto (cellsMarkMap hXK hX B).pseudofunctor
              (obj_cellsMarkMap hXK hX _ (objMap_const τ B hτ c)) (obj_cellsMarkMap hXK hX _ hb)
              (obj_cellsMarkMap hXK hX _ (objMap_const τ B hτ c))
              (eqToIso ((cellsHom_obj_arr hXK hX _ _ _ _).trans
                (congrArg (arr hX) ((objMap_familyArrow_value φ B τ hφ hτφ hτ m).trans hz))))
              (eqToIso ((cellsHom_obj_arr hXK hX _ _ hb u).trans (congrArg (arr hX) hu)))
              (eqToIso ((cellsHom_obj_arr hXK hX _ hb _ u').trans (congrArg (arr hX) hu'))) ζ ≫
            _ ◁ ψu.hom ≫ (α_ _ (arr hX a) _).inv ≫ φu.hom ▷ _ =
          (arrFunctor hX c c).map ν ≫ imageInto (cellsMarkMap hXK hX B).pseudofunctor
              (obj_cellsMarkMap hXK hX _ (objMap_const τ B hτ c)) (obj_cellsMarkMap hXK hX _ hb)
              (obj_cellsMarkMap hXK hX _ (objMap_const τ B hτ c))
              (eqToIso ((cellsHom_obj_arr hXK hX _ _ _ _).trans
                (congrArg (arr hX) ((objMap_familyArrow_value φ B τ hφ hτφ hτ m).trans hz))))
              (eqToIso ((cellsHom_obj_arr hXK hX _ _ hb u).trans (congrArg (arr hX) hu)))
              (eqToIso ((cellsHom_obj_arr hXK hX _ hb _ u').trans (congrArg (arr hX) hu'))) ζ := by
  subst hb hu hu' hz
  obtain ⟨φu, ψu, h⟩ :=
    exists_monodromy_composite hX hXK φ B τ hφ hτφ hτ (c := c) (a := a) ha u u'
  exact ⟨φu, ψu, fun ν hν ζ ↦ h m ν hν ζ⟩

variable {XS : NUpleSimplicialSpace.{0} (n + 2)} (hXS : IsCompleteNFoldSegal XS) (BS : XS ⟶ X)
  (τS : X ⟶ XS) (hτS : τS ≫ BS = 𝟙 X) {I : Type*} (R : I → (XS ⟶ XK))
  (hRB : ∀ i, R i ≫ B = BS) (hRτ : ∀ i, τS ≫ R i = τ)

omit [SSet.KanComplex (X.zeroSlice _⦋0⦌)] in
include hRτ in
/-- Restrictions of constant families are constant. -/
theorem objMap_restriction_const (i : I) (x : X.Obj) : objMap (R i) (objMap τS x) = objMap τ x :=
  congrArg (fun F ↦ objMap F x) (hRτ i)

include hXK hφ hRB hτ in
/-- **The monodromies of one family.** Let `M` be a composite of `u` and `u'` in the family. The
restrictions of `M` have the composite classes of those of `u` and `u'`, and with one comparison
`ζ₀` of values, letting each monodromy of the middle object out of `u'` and absorbing it in `u` is
the monodromy of the restriction of `M` conjugated by `ζ₀`. -/
theorem exists_monodromy_descent {bS : XS.Obj}
    {a : I → (X.homSpace (objMap BS bS) (objMap BS bS)).Obj}
    (ha : ∀ i, zeroArrow (a i) = (pathSpaceArrow (L := X.zeroSlice _⦋0⦌)
      ((pathUple X).objZero (objMap (inv φ ≫ circleRestrict X) (objMap (R i) bS)))).map
        (constMap X.zeroSlice))
    (u : (XS.homSpace (objMap τS c) bS).Obj) (u' : (XS.homSpace bS (objMap τS c)).Obj)
    (M : (XS.homSpace (objMap τS c) (objMap τS c)).Obj)
    (ζ : arr hXS M ≅ arr hXS u ≫ arr hXS u')
    (m : I → (powerSpace circle (X.homSpace c c)).Obj)
    (hm : ∀ i, objMap (homSpaceMapOfEq (R i) (objMap_restriction_const τ τS R hRτ i c)
      (objMap_restriction_const τ τS R hRτ i c)) M = familyArrow φ τ hτφ (m i)) :
    ∃ ζ₀ : arr hX (objMap (homSpaceMapOfEq BS (objMap_const τS BS hτS c)
          (objMap_const τS BS hτS c)) M) ≅
        arr hX (valueOut τS BS hτS u) ≫ arr hX (valueIn τS BS hτS u'),
      ∀ i, hoCat.homMk (familyArrow φ τ hτφ (m i)) =
          hoCat.homMk (objMap (homSpaceMapOfEq (R i) (objMap_restriction_const τ τS R hRτ i c) rfl)
              u) ≫
            hoCat.homMk (objMap (homSpaceMapOfEq (R i) rfl
              (objMap_restriction_const τ τS R hRτ i c)) u') ∧
        objMap (evalPower (X.homSpace c c) circleBase) (m i) =
          objMap (homSpaceMapOfEq BS (objMap_const τS BS hτS c) (objMap_const τS BS hτS c)) M ∧
        ∃ (φu : arr hX (valueOut τS BS hτS u) ≫ arr hX (a i) ≅ arr hX (valueOut τS BS hτS u))
          (ψu : arr hX (valueIn τS BS hτS u') ≅ arr hX (a i) ≫ arr hX (valueIn τS BS hτS u')),
          ∀ ν : hoCat.mk (objMap (homSpaceMapOfEq BS (objMap_const τS BS hτS c)
                (objMap_const τS BS hτS c)) M) ⟶ _,
            HoPoint.arrow ((zeroFunctor (isCompleteNFoldSegal_homSpace hX c c)).map ν) =
                (pathSpaceArrow (circleLoop (W := (X.homSpace c c).zeroSlice)
                  ((powerSpace circle (X.homSpace c c)).objZero (m i)))).map
                    (constMap (X.homSpace c c).zeroSlice) →
            absorption φu ψu = ζ₀.inv ≫ (arrFunctor hX c c).map ν ≫ ζ₀.hom := by
  let hc := objMap_restriction_const τ τS R hRτ
  let hS := objMap_const τS BS hτS c
  have hT := objMap_const τ B hτ c
  let z := objMap (homSpaceMapOfEq BS hS hS) M
  let iM := (cellsHom_obj_arr hXS hX BS hS hS M)
  let iu := (cellsHom_obj_arr hXS hX BS hS rfl u)
  let iu' := (cellsHom_obj_arr hXS hX BS rfl hS u')
  have := isIso_imageInto (cellsMarkMap hXS hX BS).pseudofunctor
    (obj_cellsMarkMap hXS hX BS hS) (obj_cellsMarkMap hXS hX BS rfl)
    (obj_cellsMarkMap hXS hX BS hS) (eqToIso iM) (eqToIso iu) (eqToIso iu') ζ
  refine ⟨asIso (imageInto (cellsMarkMap hXS hX BS).pseudofunctor (obj_cellsMarkMap hXS hX BS hS)
    (obj_cellsMarkMap hXS hX BS rfl) (obj_cellsMarkMap hXS hX BS hS) (eqToIso iM) (eqToIso iu)
    (eqToIso iu') ζ.hom), fun i ↦ ?_⟩
  let jM := (cellsHom_obj_arr hXS hXK (R i) (hc i c) (hc i c) M).trans (congrArg (arr hXK) (hm i))
  let ju := cellsHom_obj_arr hXS hXK (R i) (hc i c) rfl u
  let ju' := cellsHom_obj_arr hXS hXK (R i) rfl (hc i c) u'
  have := isIso_imageInto (cellsMarkMap hXS hXK (R i)).pseudofunctor
    (obj_cellsMarkMap hXS hXK (R i) (hc i c)) (obj_cellsMarkMap hXS hXK (R i) rfl)
    (obj_cellsMarkMap hXS hXK (R i) (hc i c)) (eqToIso jM) (eqToIso ju) (eqToIso ju') ζ
  have hz : objMap (evalPower (X.homSpace c c) circleBase) (m i) = z :=
    (objMap_familyArrow_value φ B τ hφ hτφ hτ (m i)).symm.trans
      ((congrArg (objMap (homSpaceMapOfEq B hT hT)) (hm i).symm).trans
        (objMap_homSpaceMapOfEq_of_comp_eq (R i) B (hRB i) (hc i c) (hc i c) hT hT hS hS M))
  have hb : objMap B (objMap (R i) bS) = objMap BS bS :=
    congrArg (fun F ↦ objMap F bS) (hRB i)
  have hu := objMap_homSpaceMapOfEq_of_comp_eq (R i) B (hRB i) (hc i c) rfl hT hb hS rfl u
  have hu' := objMap_homSpaceMapOfEq_of_comp_eq (R i) B (hRB i) rfl (hc i c) hb hT rfl hS u'
  obtain ⟨φu, ψu, h⟩ := exists_monodromy_composite_at hX hXK φ B τ hφ hτφ hτ hb (ha i)
    (objMap (homSpaceMapOfEq (R i) (hc i c) rfl) u) (objMap (homSpaceMapOfEq (R i) rfl (hc i c)) u')
    hu hu' (m i) hz
  refine ⟨Extension.homMk_eq_of_iso_comp hXK ⟨asIso (imageInto
    (cellsMarkMap hXS hXK (R i)).pseudofunctor
    (obj_cellsMarkMap hXS hXK (R i) (hc i c)) (obj_cellsMarkMap hXS hXK (R i) rfl)
    (obj_cellsMarkMap hXS hXK (R i) (hc i c)) (eqToIso jM) (eqToIso ju) (eqToIso ju') ζ.hom)⟩,
    hz, φu, ψu, fun ν hν ↦ (Iso.eq_inv_comp _).2 ?_⟩
  have e := imageInto_comp (cellsMarkMap hXS hXK (R i)) (cellsMarkMap hXK hX B)
    ((comp_cellsMarkMap hXS hXK hX (R i) B).trans (congrArg (cellsMarkMap hXS hX) (hRB i)))
    (obj_cellsMarkMap hXS hXK (R i) (hc i c)) (obj_cellsMarkMap hXS hXK (R i) rfl)
    (obj_cellsMarkMap hXS hXK (R i) (hc i c)) (obj_cellsMarkMap hXK hX B hT)
    (obj_cellsMarkMap hXK hX B hb) (obj_cellsMarkMap hXK hX B hT)
    (obj_cellsMarkMap hXS hX BS hS) (obj_cellsMarkMap hXS hX BS rfl)
    (obj_cellsMarkMap hXS hX BS hS) jM ju ju'
    ((cellsHom_obj_arr hXK hX B hT hT _).trans
      (congrArg (arr hX) ((objMap_familyArrow_value φ B τ hφ hτφ hτ (m i)).trans hz)))
    ((cellsHom_obj_arr hXK hX B hT hb _).trans (congrArg (arr hX) hu))
    ((cellsHom_obj_arr hXK hX B hb hT _).trans (congrArg (arr hX) hu')) iM iu iu' ζ.hom
  rw [asIso_hom, ← e]
  exact h ν hν _

end FusionFieldTheory
