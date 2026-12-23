/-
The selection of restricted families by loops, read at transferred labels.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.SelectedDescent
import Canon.FusionFieldTheory.Proofs.Powers.MonodromyRestrictions

/-!
# Selection of restricted families by loops

Let arrows of families over parameters lead from a constant arrow to a family and back, with
values at a parameter transferred from `w` and `w'`, and let the loops of parameters act on the
family as a group. What every such action gives on `w ≫ w'` is then given by automorphisms for
which two different morphisms fixed by the monodromy of the restricted composite are the same as
a non-zero fixed morphism from a transferred one.

## Main results

* `FusionFieldTheory.Boundary.exists_descent_selection`: **selection by loops.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionOne (evalPower constPower)
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable (arr pt arrFunctor zeroArrow zeroFunctor HomTransfer)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

variable {S : SSet.{0}} {s : S _⦋0⦌} {n : ℕ} {Y : NUpleSimplicialSpace.{0} (n + 2 + 1)}
  {x y : Y.Obj} {v : (Y.homSpace x y).Obj}
  [SSet.KanComplex ((Y.homSpace x y).zeroSlice _⦋0⦌)]
  [SSet.KanComplex (((Y.homSpace x y).homSpace v v).zeroSlice _⦋0⦌)]
  (hY : IsCompleteNFoldSegal Y) (hYS : IsCompleteNFoldSegal (powerSpace S Y))
  (hYc : IsCompleteNFoldSegal (powerSpace circle Y))
  {b : ((powerSpace S Y).homSpace (constObj S x) (constObj S y)).Obj}

universe w₁ v₁ u₁

set_option maxHeartbeats 400000 in
include hY hYS hYc in
/-- **Selection by loops.** When the values at `s` of two arrows of families from a constant
arrow to a family and back are transferred from `w` and `w'`, and the monodromies of the family
compose as a group of loops with different classes for different loops, what every such action
gives on `w ≫ w'` is given by some endomorphisms `A`, and two different morphisms fixed by the
monodromy of the composite restricted along a loop are a non-zero morphism fixed by `A`. -/
theorem exists_descent_selection
    (u : (((powerSpace S Y).homSpace (constObj S x) (constObj S y)).homSpace
      (objMap (homSpaceMap (constPower Y S) x y) v) b).Obj)
    (u' : (((powerSpace S Y).homSpace (constObj S x) (constObj S y)).homSpace b
      (objMap (homSpaceMap (constPower Y S) x y) v)).Obj)
    {G : Type} [Group G] (f : G → (circle ⟶ S))
    (hf : ∀ g, (f g).app (op ⦋0⦌) circleBase = s)
    (hl : ∀ g i, intervalVertex i ≫ circleProj ≫ f g = SSet.const s)
    (hmul : ∀ g h, HoArrow.IsComposite (pathArrow (circleProj ≫ f g))
      (pathArrow (circleProj ≫ f h)) (pathArrow (circleProj ≫ f (g * h))))
    {a : G → ((Y.homSpace x y).homSpace (objMap (familyArrowValue s) b)
      (objMap (familyArrowValue s) b)).Obj}
    (ha : ∀ g, zeroArrow (a g) = (pathSpaceArrow (L := (Y.homSpace x y).zeroSlice _⦋0⦌)
      ((pathUple (Y.homSpace x y)).objZero (objMap (restrictArrows x y)
        (objMap (restrictFamily (f g)) b)))).map (constMap (Y.homSpace x y).zeroSlice))
    (hcomp : ∀ g h, Nonempty (arr (isCompleteNFoldSegal_homSpace hY x y) (a g) ≫
      arr (isCompleteNFoldSegal_homSpace hY x y) (a h) ≅
        arr (isCompleteNFoldSegal_homSpace hY x y) (a (g * h))))
    (hid : Nonempty (arr (isCompleteNFoldSegal_homSpace hY x y) (a 1) ≅
      𝟙 (pt (isCompleteNFoldSegal_homSpace hY x y) (objMap (familyArrowValue s) b))))
    (hinj : ∀ g h, Nonempty (arr (isCompleteNFoldSegal_homSpace hY x y) (a g) ≅
      arr (isCompleteNFoldSegal_homSpace hY x y) (a h)) → g = h)
    {T : Type u₁} [Bicategory.{w₁, v₁} T] [∀ c c' : T, Limits.HasZeroMorphisms (c ⟶ c')]
    {q : Fin 2 → T} {w : q 0 ⟶ q 1} {w' : q 1 ⟶ q 0}
    (Φ : HomTransfer q fun i ↦ pt (isCompleteNFoldSegal_homSpace hY x y)
      (![v, objMap (familyArrowValue s) b] i))
    (eu : Φ.obj (i := 0) (j := 1) w ≅ arr (isCompleteNFoldSegal_homSpace hY x y)
      (valueOut (XK := (powerSpace S Y).homSpace (constObj S x) (constObj S y))
        (homSpaceMap (constPower Y S) x y) (familyArrowValue s)
        (constPower_familyArrowValue s) u))
    (eu' : Φ.obj (i := 1) (j := 0) w' ≅ arr (isCompleteNFoldSegal_homSpace hY x y)
      (valueIn (XK := (powerSpace S Y).homSpace (constObj S x) (constObj S y))
        (homSpaceMap (constPower Y S) x y) (familyArrowValue s)
        (constPower_familyArrowValue s) u'))
    (Sel : (G → (w ≫ w' ⟶ w ≫ w')) → Prop)
    (hsel : ∀ {B₂ : Type} [Bicategory.{0, 0} B₂] {p : Fin 2 → B₂} (Ψ : HomTransfer q p)
      {d : p 0 ⟶ p 1} {d' : p 1 ⟶ p 0} {t : G → (p 1 ⟶ p 1)}
      (iw : (Ψ.equiv 0 1).functor.obj w ≅ d) (iw' : (Ψ.equiv 1 0).functor.obj w' ≅ d')
      (_ : ∀ g g', Nonempty (t g ≫ t g' ≅ t (g * g'))) (_ : Nonempty (t 1 ≅ 𝟙 (p 1)))
      (_ : ∀ g g', Nonempty (t g ≅ t g') → g = g')
      (φ : ∀ g, d ≫ t g ⟶ d) (χ : ∀ g, d' ⟶ t g ≫ d'),
      (∀ g, IsIso (φ g)) → (∀ g, IsIso (χ g)) →
      (∀ g g', (d ◁ χ g ≫ (Bicategory.associator _ _ _).inv ≫ φ g ▷ d') ≫
          (d ◁ χ g' ≫ (Bicategory.associator _ _ _).inv ≫ φ g' ▷ d') =
        d ◁ χ (g * g') ≫ (Bicategory.associator _ _ _).inv ≫ φ (g * g') ▷ d') →
      ∃ A : G → (w ≫ w' ⟶ w ≫ w'),
        (∀ g, (Ψ.equiv 0 0).functor.map (A g) =
          ((Ψ.compIso (i := 0) (j := 1) (l := 0) w w').inv ≫
            iw.hom ▷ (Ψ.equiv 1 0).functor.obj w' ≫ d ◁ iw'.hom) ≫
            (d ◁ χ g ≫ (Bicategory.associator _ _ _).inv ≫ φ g ▷ d') ≫
              d ◁ iw'.inv ≫ iw.inv ▷ (Ψ.equiv 1 0).functor.obj w' ≫
                (Ψ.compIso (i := 0) (j := 1) (l := 0) w w').hom) ∧ Sel A) :
    ∃ (A : G → (w ≫ w' ⟶ w ≫ w')) (z : ((Y.homSpace x y).homSpace v v).Obj)
      (ν : G → (hoCat.mk z ⟶ hoCat.mk z))
      (m : G → (powerSpace circle ((Y.homSpace x y).homSpace v v)).Obj),
      Sel A ∧
      (∀ g, objMap (evalPower ((Y.homSpace x y).homSpace v v) circleBase) (m g) = z ∧
        HoPoint.arrow ((zeroFunctor (isCompleteNFoldSegal_homSpace
            (isCompleteNFoldSegal_homSpace hY x y) v v)).map (ν g)) =
          (pathSpaceArrow (circleLoop (W := ((Y.homSpace x y).homSpace v v).zeroSlice)
            ((powerSpace circle ((Y.homSpace x y).homSpace v v)).objZero (m g)))).map
              (constMap ((Y.homSpace x y).homSpace v v).zeroSlice) ∧
        hoCat.homMk (familyArrow (powerHomSpace circle Y x y) (constArrow x y)
              (constPower_powerHomSpace circle Y x y) (m g)) =
          hoCat.homMk (objMap (homSpaceMapOfEq (restrictFamily (f g))
              (objMap_restriction_const (constArrow x y) (homSpaceMap (constPower Y S) x y)
                (fun i ↦ restrictFamily (f i)) (fun i ↦ constPower_restrictFamily (f i)) g v)
              rfl) u) ≫
            hoCat.homMk (objMap (homSpaceMapOfEq (restrictFamily (f g)) rfl
              (objMap_restriction_const (constArrow x y) (homSpaceMap (constPower Y S) x y)
                (fun i ↦ restrictFamily (f i))
                (fun i ↦ constPower_restrictFamily (f i)) g v)) u')) ∧
      ∀ (g : G) (l : q 0 ⟶ q 0) (κ : ((Y.homSpace x y).homSpace v v).Obj),
        (Φ.obj (i := 0) (j := 0) l ≅ arr (isCompleteNFoldSegal_homSpace hY x y) κ) →
          ((∃ θ θ' : hoCat.mk κ ⟶ hoCat.mk z, θ ≠ θ' ∧ θ ≫ ν g = θ ∧ θ' ≫ ν g = θ') ↔
            ∃ σ : l ⟶ w ≫ w', σ ≠ 0 ∧ σ ≫ A g = σ) := by
  let hX := isCompleteNFoldSegal_homSpace hY x y
  have h := exists_descent_data hY hYS hYc f hf hl hmul ha u u'
  obtain ⟨z, ν, m, ζ₀, φ, χ, hν, hm, habs⟩ := h
  have h := exists_descent_transfer hX Φ eu eu' ζ₀ hν φ χ habs
  obtain ⟨hmulφ, hfixed⟩ := h
  have h := hsel Φ eu eu' hcomp hid hinj (fun g ↦ (φ g).hom) (fun g ↦ (χ g).hom)
    (fun g ↦ (φ g).isIso_hom) (fun g ↦ (χ g).isIso_hom) hmulφ
  obtain ⟨A, hA, hS⟩ := h
  exact ⟨A, z, ν, m, hS, hm, fun g l κ i ↦ hfixed g (A g) (hA g) l κ i⟩

end FusionFieldTheory.Boundary
