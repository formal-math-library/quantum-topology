/-
Selections by loops of cells between families.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectionFixed
import Canon.FusionFieldTheory.Proofs.Boundary.DescentCore
import Canon.FusionFieldTheory.Proofs.Boundary.DescentLabels

/-!
# Selections by loops of cells between families

Restricted along loops of parameters that act on a family through distinct monodromies, two
different arrows from a constant endomorphism to the composite of cells to and from the family
are a non-zero morphism fixed by the automorphism that every such action gives on the composite
of the transferred values of the cells.

## Main results

* `FusionFieldTheory.Extension.exists_selection_loops`: **selections by loops of cells between
  families.**
-/

open CategoryTheory MonoidalClosed Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open CobordismLow.DimensionOne (evalPower constPower)
open FusionFieldTheory.Dualizable (arr pt zeroArrow zeroFunctor HomTransfer)
open FusionFieldTheory.Boundary (valueOut valueIn)
open TensorCat
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

section Families

variable {n : ℕ} {Y : NUpleSimplicialSpace.{0} (n + 2 + 1)} {x y : Y.Obj}
  {v : (Y.homSpace x y).Obj} {S : SSet.{0}} {f : circle ⟶ S}

/-- **Restricted composites.** When the restrictions of two arrows of families compose to the
class of a family of endomorphisms, the restriction of their composite has this class. -/
theorem homMk_restrictFamily_composite
    {b : ((powerSpace S Y).homSpace (constObj S x) (constObj S y)).Obj}
    (u : (((powerSpace S Y).homSpace (constObj S x) (constObj S y)).homSpace
      (objMap (homSpaceMap (constPower Y S) x y) v) b).Obj)
    (u' : (((powerSpace S Y).homSpace (constObj S x) (constObj S y)).homSpace b
      (objMap (homSpaceMap (constPower Y S) x y) v)).Obj)
    {M : (((powerSpace S Y).homSpace (constObj S x) (constObj S y)).homSpace
      (objMap (homSpaceMap (constPower Y S) x y) v)
      (objMap (homSpaceMap (constPower Y S) x y) v)).Obj}
    (hM : hoCat.homMk M = hoCat.homMk u ≫ hoCat.homMk u')
    {m : (powerSpace circle ((Y.homSpace x y).homSpace v v)).Obj}
    (hv : objMap (restrictFamily f) (objMap (homSpaceMap (constPower Y S) x y) v) =
      objMap (constArrow x y) v)
    (hm : hoCat.homMk (familyArrow (powerHomSpace circle Y x y) (constArrow x y)
          (constPower_powerHomSpace circle Y x y) m) =
        hoCat.homMk (objMap (homSpaceMapOfEq (restrictFamily f) hv rfl) u) ≫
          hoCat.homMk (objMap (homSpaceMapOfEq (restrictFamily f) rfl hv) u')) :
    hoCat.homMk (objMap (homSpaceMapOfEq (restrictFamily f) hv hv) M) =
      hoCat.homMk (objMap (homSpaceMapOfEq (powerHomSpace circle Y x y)
          (objMap_powerHomSpace_constObj circle Y x y v)
          (objMap_powerHomSpace_constObj circle Y x y v))
        (objMap (powerHomSpace circle (Y.homSpace x y) v v) m)) :=
  (homMk_objMap_comp (restrictFamily f) hv rfl hv hM).trans hm.symm

/-- Restrictions of constant families of 2-morphisms are constant. -/
theorem objMap_restrictFamily_const (κ : ((Y.homSpace x y).homSpace v v).Obj)
    (hv : objMap (restrictFamily f) (objMap (homSpaceMap (constPower Y S) x y) v) =
      objMap (constArrow x y) v) :
    objMap (homSpaceMapOfEq (restrictFamily f) hv hv)
        (objMap (homSpaceMap (homSpaceMap (constPower Y S) x y) v v) κ) =
      objMap (homSpaceMapOfEq (powerHomSpace circle Y x y)
          (objMap_powerHomSpace_constObj circle Y x y v)
          (objMap_powerHomSpace_constObj circle Y x y v))
        (objMap (powerHomSpace circle (Y.homSpace x y) v v) (constObj circle κ)) := by
  rw [objMap_powerHomSpace_constObj circle (Y.homSpace x y) v v κ]
  refine Eq.trans ?_ (Eq.symm (Boundary.objMap_homSpaceMapOfEq_of_comp_eq
    (constPower (Y.homSpace x y) circle) (powerHomSpace circle Y x y)
    (constPower_powerHomSpace circle Y x y) rfl rfl _ _ rfl rfl κ))
  exact Boundary.objMap_homSpaceMapOfEq_of_comp_eq _ _ (constPower_restrictFamily f) rfl rfl
    _ _ rfl rfl κ

/-- Restrictions named as maps of targets restrict constant families to constant families. -/
theorem objMap_of_eq_pre_const {G : powerSpace S Y ⟶ powerSpace circle Y}
    (hG : G = Functor.whiskerLeft Y (pre f)) (hx : objMap G (constObj S x) = constObj circle x)
    (hy : objMap G (constObj S y) = constObj circle y)
    (hv : objMap (homSpaceMapOfEq G hx hy) (objMap (homSpaceMap (constPower Y S) x y) v) =
      objMap (constArrow x y) v) (κ : ((Y.homSpace x y).homSpace v v).Obj) :
    objMap (homSpaceMapOfEq (homSpaceMapOfEq G hx hy) hv hv)
        (objMap (homSpaceMap (homSpaceMap (constPower Y S) x y) v v) κ) =
      objMap (homSpaceMapOfEq (powerHomSpace circle Y x y)
          (objMap_powerHomSpace_constObj circle Y x y v)
          (objMap_powerHomSpace_constObj circle Y x y v))
        (objMap (powerHomSpace circle (Y.homSpace x y) v v) (constObj circle κ)) := by
  subst hG
  exact objMap_restrictFamily_const κ hv

/-- Restrictions named as maps of targets send composites to composites. -/
theorem homMk_of_eq_pre_composite {G : powerSpace S Y ⟶ powerSpace circle Y}
    (hG : G = Functor.whiskerLeft Y (pre f)) (hx : objMap G (constObj S x) = constObj circle x)
    (hy : objMap G (constObj S y) = constObj circle y)
    (hv : objMap (homSpaceMapOfEq G hx hy) (objMap (homSpaceMap (constPower Y S) x y) v) =
      objMap (constArrow x y) v)
    {b : ((powerSpace S Y).homSpace (constObj S x) (constObj S y)).Obj}
    (u : (((powerSpace S Y).homSpace (constObj S x) (constObj S y)).homSpace
      (objMap (homSpaceMap (constPower Y S) x y) v) b).Obj)
    (u' : (((powerSpace S Y).homSpace (constObj S x) (constObj S y)).homSpace b
      (objMap (homSpaceMap (constPower Y S) x y) v)).Obj)
    {M : (((powerSpace S Y).homSpace (constObj S x) (constObj S y)).homSpace
      (objMap (homSpaceMap (constPower Y S) x y) v)
      (objMap (homSpaceMap (constPower Y S) x y) v)).Obj}
    (hM : hoCat.homMk M = hoCat.homMk u ≫ hoCat.homMk u')
    {m : (powerSpace circle ((Y.homSpace x y).homSpace v v)).Obj}
    (hv' : objMap (restrictFamily f) (objMap (homSpaceMap (constPower Y S) x y) v) =
      objMap (constArrow x y) v)
    (hm : hoCat.homMk (familyArrow (powerHomSpace circle Y x y) (constArrow x y)
          (constPower_powerHomSpace circle Y x y) m) =
        hoCat.homMk (objMap (homSpaceMapOfEq (restrictFamily f) hv' rfl) u) ≫
          hoCat.homMk (objMap (homSpaceMapOfEq (restrictFamily f) rfl hv') u')) :
    hoCat.homMk (objMap (homSpaceMapOfEq (homSpaceMapOfEq G hx hy) hv hv) M) =
      hoCat.homMk (objMap (homSpaceMapOfEq (powerHomSpace circle Y x y)
          (objMap_powerHomSpace_constObj circle Y x y v)
          (objMap_powerHomSpace_constObj circle Y x y v))
        (objMap (powerHomSpace circle (Y.homSpace x y) v v) m)) := by
  subst hG
  exact homMk_restrictFamily_composite u u' hM hv hm

/-- Restrictions named as maps of targets send constant arrows to constant arrows. -/
theorem objMap_of_eq_pre_constArrow {G : powerSpace S Y ⟶ powerSpace circle Y}
    (hG : G = Functor.whiskerLeft Y (pre f)) (hx : objMap G (constObj S x) = constObj circle x)
    (hy : objMap G (constObj S y) = constObj circle y) :
    objMap (homSpaceMapOfEq G hx hy) (objMap (homSpaceMap (constPower Y S) x y) v) =
      objMap (constArrow x y) v := by
  subst hG
  exact congrArg (fun F ↦ objMap F v) (constPower_restrictFamily f)

end Families

section Part

/-- Stated for arbitrary maps, so that the maps of a composite of named spaces are compared
before their values. -/
private theorem objMap_comp_eq {n : ℕ} {Y₁ Y₂ Y₃ : NUpleSimplicialSpace.{0} n} (φ : Y₁ ⟶ Y₂)
    (ψ : Y₂ ⟶ Y₃) (z : Y₁.Obj) : objMap (φ ≫ ψ) z = objMap ψ (objMap φ z) :=
  rfl

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {S : SSet.{0}} {x y : (D.obj oneLabel).Obj}
  {v : ((D.obj oneLabel).homSpace x y).Obj}

/-- A family of endomorphisms over the circle is an arrow between constant families. -/
theorem familyTwoHom_eq
    (m : (powerSpace circle (((D.obj oneLabel).homSpace x y).homSpace v v)).Obj) :
    objMap (homSpaceMapOfEq (powerHomSpace circle (D.obj oneLabel) x y)
        (objMap_powerHomSpace_constObj circle (D.obj oneLabel) x y v)
        (objMap_powerHomSpace_constObj circle (D.obj oneLabel) x y v))
      (objMap (powerHomSpace circle ((D.obj oneLabel).homSpace x y) v v) m) =
      Powers.familyTwoHom m :=
  (objMap_comp_eq (powerHomSpace circle ((D.obj oneLabel).homSpace x y) v v)
    (homSpaceMapOfEq (powerHomSpace circle (D.obj oneLabel) x y)
      (objMap_powerHomSpace_constObj circle (D.obj oneLabel) x y v)
      (objMap_powerHomSpace_constObj circle (D.obj oneLabel) x y v)) m).symm.trans
    (congrArg (fun F ↦ objMap F m)
      (rfl : _ = powerTwoHomSpace circle (D.obj oneLabel) x y v v))

variable (f : circle ⟶ S)

/-- Restricted constant objects of a power are constant. -/
theorem objMap_powerTargetPre_constObj (x : (D.obj oneLabel).Obj) :
    objMap ((powerTargetPre f D).app oneLabel) (constObj S x) = constObj circle x :=
  congrArg (fun F ↦ objMap F x) (constPower_whiskerLeft_pre (D.obj oneLabel) f)

/-- Restricted constant 1-morphisms of a power are constant. -/
theorem objMap_powerTargetPre_constArrow
    {hx : objMap ((powerTargetPre f D).app oneLabel) (constObj S x) = constObj circle x}
    {hy : objMap ((powerTargetPre f D).app oneLabel) (constObj S y) = constObj circle y} :
    objMap (homSpaceMapOfEq ((powerTargetPre f D).app oneLabel) hx hy)
      (objMap (homSpaceMap (constPower (D.obj oneLabel) S) x y) v) = Powers.constOneHom v := by
  have hG : (powerTargetPre f D).app oneLabel = Functor.whiskerLeft (D.obj oneLabel) (pre f) := rfl
  with_reducible have h := @objMap_of_eq_pre_constArrow 0 (D.obj oneLabel) x y v S f _ hG hx hy
  with_reducible exact h

end Part

universe w₁ v₁ u₁

section Pair

variable {S : SSet.{0}} {s : S _⦋0⦌} {n : ℕ} {Y : NUpleSimplicialSpace.{0} (n + 2 + 1)}
  {x y : Y.Obj} {v : (Y.homSpace x y).Obj}
  [SSet.KanComplex ((Y.homSpace x y).zeroSlice _⦋0⦌)]
  [SSet.KanComplex (((Y.homSpace x y).homSpace v v).zeroSlice _⦋0⦌)]
  (hY : IsCompleteNFoldSegal Y) (hYS : IsCompleteNFoldSegal (powerSpace S Y))
  (hYc : IsCompleteNFoldSegal (powerSpace circle Y))
  {b : ((powerSpace S Y).homSpace (constObj S x) (constObj S y)).Obj}

include hY hYS hYc in
/-- The selection by loops, where the values of the halves have named classes in a space with a
transfer. -/
theorem exists_transferred_selection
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
    {Z : NUpleSimplicialSpace.{0} (n + 2)} (hZ : IsCompleteNFoldSegal Z)
    (ψ : Y.homSpace x y ⟶ Z)
    [∀ c d, (hoCat.map (homSpaceMapOfEq ψ (x := c) (y := d) rfl rfl)).IsEquivalence]
    {T : Type u₁} [Bicategory.{w₁, v₁} T] [∀ c c' : T, Limits.HasZeroMorphisms (c ⟶ c')]
    {q : Fin 2 → T} {w : q 0 ⟶ q 1} {w' : q 1 ⟶ q 0} {z : Fin 2 → Z.Obj}
    (Φ₀ : HomTransfer q fun i ↦ pt hZ (z i))
    (e₀ : hoCat.mk (objMap ψ v) ≅ hoCat.mk (z 0))
    (e₁ : hoCat.mk (objMap ψ (objMap (familyArrowValue s) b)) ≅ hoCat.mk (z 1))
    {a₁ : (Z.homSpace (z 0) (z 1)).Obj} (ia : Φ₀.obj (i := 0) (j := 1) w ≅ arr hZ a₁)
    {a₂ : (Z.homSpace (z 1) (z 0)).Obj} (ia' : Φ₀.obj (i := 1) (j := 0) w' ≅ arr hZ a₂)
    (hu : hoCat.homMk (objMap (homSpaceMapOfEq ψ rfl rfl) (valueOut
        (XK := (powerSpace S Y).homSpace (constObj S x) (constObj S y))
        (homSpaceMap (constPower Y S) x y) (familyArrowValue s)
        (constPower_familyArrowValue s) u)) ≫ e₁.hom = e₀.hom ≫ hoCat.homMk a₁)
    (hu' : hoCat.homMk (objMap (homSpaceMapOfEq ψ rfl rfl) (valueIn
        (XK := (powerSpace S Y).homSpace (constObj S x) (constObj S y))
        (homSpaceMap (constPower Y S) x y) (familyArrowValue s)
        (constPower_familyArrowValue s) u')) ≫ e₀.hom = e₁.hom ≫ hoCat.homMk a₂)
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
    ∃ (A : G → (w ≫ w' ⟶ w ≫ w')) (z₀ : ((Y.homSpace x y).homSpace v v).Obj)
      (ν : G → (hoCat.mk z₀ ⟶ hoCat.mk z₀))
      (m : G → (powerSpace circle ((Y.homSpace x y).homSpace v v)).Obj),
      Sel A ∧
      (∀ g, objMap (evalPower ((Y.homSpace x y).homSpace v v) circleBase) (m g) = z₀ ∧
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
      ∀ (g : G) (l : q 0 ⟶ q 0) (κ : ((Y.homSpace x y).homSpace v v).Obj)
        (a₀ : (Z.homSpace (z 0) (z 0)).Obj), (Φ₀.obj (i := 0) (j := 0) l ≅ arr hZ a₀) →
        hoCat.homMk (objMap (homSpaceMapOfEq ψ rfl rfl) κ) ≫ e₀.hom =
          e₀.hom ≫ hoCat.homMk a₀ →
          ((∃ θ θ' : hoCat.mk κ ⟶ hoCat.mk z₀, θ ≠ θ' ∧ θ ≫ ν g = θ ∧ θ' ≫ ν g = θ') ↔
            ∃ σ : l ⟶ w ≫ w', σ ≠ 0 ∧ σ ≫ A g = σ) := by
  let e : ∀ i, hoCat.mk (objMap ψ (![v, objMap (familyArrowValue s) b] i)) ≅ hoCat.mk (z i) :=
    fun i ↦ match i with
      | 0 => e₀
      | 1 => e₁
  obtain ⟨Φ, hΦ⟩ :=
    Boundary.exists_transfer_arrows (isCompleteNFoldSegal_homSpace hY x y) hZ ψ e Φ₀
  obtain ⟨eu⟩ := hΦ w a₁ _ ⟨ia⟩ hu
  obtain ⟨eu'⟩ := hΦ w' a₂ _ ⟨ia'⟩ hu'
  obtain ⟨A, z₀, ν, m, hSel, hm, hfixed⟩ := Boundary.exists_descent_selection hY hYS hYc u u' f
    hf hl hmul ha hcomp hid hinj Φ eu eu' Sel hsel
  refine ⟨A, z₀, ν, m, hSel, hm, fun g l κ a₀ i h ↦ ?_⟩
  obtain ⟨iκ⟩ := hΦ l a₀ κ ⟨i⟩ h
  exact hfixed g l κ iκ

end Pair

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hD : IsSymmetricMonoidalComplete D)
  {S : SSet.{0}} {x y : (D.obj oneLabel).Obj} {v : ((D.obj oneLabel).homSpace x y).Obj}
  {hS : IsSymmetricMonoidalComplete ((powerTarget S).obj D ⋙ truncation 2 1)}
  {hMS : IsSymmetricMonoidalComplete
    (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom S))}
  {hMK : IsSymmetricMonoidalComplete
    (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom circle))}
  {hMA : IsSymmetricMonoidalComplete (Functor.curry.obj (model (arrows D) ⋙ ihom circle))}
  {a b : LabelBicat hS oneLabel} {a' b' : LabelBicat hMS oneLabel}
  (ha : a.mark = labelMark (D := (powerTarget S).obj D) (constObj S x))
  (hb : b.mark = labelMark (D := (powerTarget S).obj D) (constObj S y))
  (ha' : (targetMap hS hMS (truncationPowerUnit S D) oneLabel).obj a = a')
  (hb' : (targetMap hS hMS (truncationPowerUnit S D) oneLabel).obj b = b')
  [hK₁ : SSet.KanComplex ((homSpace (n := 0 + 2) (D.obj oneLabel) x y).zeroSlice _⦋0⦌)]
  [hK₂ : SSet.KanComplex ((((D.obj oneLabel).homSpace x y).homSpace v v).zeroSlice _⦋0⦌)]

set_option maxHeartbeats 1000000 in
include hD ha hb ha' hb' hK₁ hK₂ in
/-- **Selections by loops of cells between families.** -/
theorem exists_selection_loops
    (hdisc : ∀ c d,
      IsHomotopyDiscrete ((((D.obj oneLabel).homSpace x y).homSpace v v).homSpace c d).core)
    (hfix : ∀ P Q : hoCat (((D.obj oneLabel).homSpace x y).homSpace v v),
      ∃ z : P ⟶ Q, ∀ (i : P ≅ P) (j : Q ≅ Q), i.hom ≫ z ≫ j.hom = z)
    (s : S _⦋0⦌) {G : Type} [Group G] (r : G → (circle ⟶ S))
    (hr : ∀ g, (r g).app (op ⦋0⦌) circleBase = s)
    (hl : ∀ g i, intervalVertex i ≫ circleProj ≫ r g = SSet.const s)
    (hmul : ∀ g h, HoArrow.IsComposite (pathArrow (circleProj ≫ r g))
      (pathArrow (circleProj ≫ r h)) (pathArrow (circleProj ≫ r (g * h))))
    {W : ((powerSpace S (D.obj oneLabel)).homSpace (constObj S x) (constObj S y)).Obj}
    {am : G → (homSpace (n := 0 + 1) (homSpace (n := 0 + 2) (D.obj oneLabel) x y)
      (objMap (familyArrowValue s) W) (objMap (familyArrowValue s) W)).Obj}
    (ham : ∀ γ, zeroArrow (am γ) =
      (pathSpaceArrow (L := (homSpace (n := 0 + 2) (D.obj oneLabel) x y).zeroSlice _⦋0⦌)
        ((pathUple (homSpace (n := 0 + 2) (D.obj oneLabel) x y)).objZero
          (objMap (restrictArrows (n := 0) x y) (objMap (restrictFamily (r γ)) W)))).map
        (constMap (homSpace (n := 0 + 2) (D.obj oneLabel) x y).zeroSlice))
    (hcomp : ∀ γ δ, Nonempty
      (arr (n := 0) (isCompleteNFoldSegal_homSpace (n := 0 + 2) (hD.2 oneLabel) x y) (am γ) ≫
        arr (n := 0) (isCompleteNFoldSegal_homSpace (n := 0 + 2) (hD.2 oneLabel) x y) (am δ) ≅
      arr (n := 0) (isCompleteNFoldSegal_homSpace (n := 0 + 2) (hD.2 oneLabel) x y) (am (γ * δ))))
    (hid : Nonempty
      (arr (n := 0) (isCompleteNFoldSegal_homSpace (n := 0 + 2) (hD.2 oneLabel) x y) (am 1) ≅
        𝟙 (pt (n := 0) (isCompleteNFoldSegal_homSpace (n := 0 + 2) (hD.2 oneLabel) x y)
          (objMap (familyArrowValue s) W))))
    (hinj : ∀ γ δ, Nonempty
      (arr (n := 0) (isCompleteNFoldSegal_homSpace (n := 0 + 2) (hD.2 oneLabel) x y) (am γ) ≅
        arr (n := 0) (isCompleteNFoldSegal_homSpace (n := 0 + 2) (hD.2 oneLabel) x y) (am δ)) →
      γ = δ)
    {F M : a' ⟶ b'}
    (hF : F.edge = mapPoint (targetCellsMap (truncationPowerUnit S D))
      (labelEdge ((powerTarget S).obj D)
        (objMap (Y := (powerSpace S (D.obj oneLabel)).homSpace (constObj S x)
          (constObj S y)) (homSpaceMap (constPower (D.obj oneLabel) S) x y) v)))
    (hM : M.edge = mapPoint (targetCellsMap (truncationPowerUnit S D))
      (labelEdge ((powerTarget S).obj D) W))
    {p : F ⟶ M} {p' : M ⟶ F}
    {U : (((powerSpace S (D.obj oneLabel)).homSpace (constObj S x) (constObj S y)).homSpace
      (objMap (Y := (powerSpace S (D.obj oneLabel)).homSpace (constObj S x)
        (constObj S y)) (homSpaceMap (constPower (D.obj oneLabel) S) x y) v) W).Obj}
    {U' : (((powerSpace S (D.obj oneLabel)).homSpace (constObj S x) (constObj S y)).homSpace W
      (objMap (Y := (powerSpace S (D.obj oneLabel)).homSpace (constObj S x)
        (constObj S y)) (homSpaceMap (constPower (D.obj oneLabel) S) x y) v)).Obj}
    (hp : cellArrowOf hMS p = (labelArrow ((powerTarget S).obj D) (appendObj ⦋0⦌ _ U)).map
      ((targetCellsMap (truncationPowerUnit S D)).app (op ⦋1⦌)))
    (hp' : cellArrowOf hMS p' = (labelArrow ((powerTarget S).obj D) (appendObj ⦋0⦌ _ U')).map
      ((targetCellsMap (truncationPowerUnit S D)).app (op ⦋1⦌)))
    {W₀ : ((D.obj oneLabel).homSpace x y).Obj}
    (hW₀ : objMap (homSpaceMapOfEq (evalPower (D.obj oneLabel) s) (objMap_evalPower_constObj s x)
      (objMap_evalPower_constObj s y)) W = W₀)
    (hv₀ : objMap (homSpaceMapOfEq (evalPower (D.obj oneLabel) s) (objMap_evalPower_constObj s x)
      (objMap_evalPower_constObj s y))
        (objMap (Y := (powerSpace S (D.obj oneLabel)).homSpace (constObj S x)
          (constObj S y)) (homSpaceMap (constPower (D.obj oneLabel) S) x y) v) = v)
    -- classes over a space with a transfer
    {Z : NUpleSimplicialSpace.{0} 2} (hZ : IsCompleteNFoldSegal Z)
    (ψ : (D.obj oneLabel).homSpace x y ⟶ Z)
    [∀ f g, (hoCat.map (homSpaceMapOfEq ψ (x := f) (y := g) rfl rfl)).IsEquivalence]
    {T : Type u₁} [Bicategory.{w₁, v₁} T] [∀ c c' : T, Limits.HasZeroMorphisms (c ⟶ c')]
    {q : Fin 2 → T} {w : q 0 ⟶ q 1} {w' : q 1 ⟶ q 0} {z : Fin 2 → Z.Obj}
    (Φ₀ : HomTransfer q fun i ↦ pt (n := 0) hZ (z i))
    (e₀ : hoCat.mk (objMap ψ v) ≅ hoCat.mk (z 0)) (e₁ : hoCat.mk (objMap ψ W₀) ≅ hoCat.mk (z 1))
    {a₁ : (Z.homSpace (z 0) (z 1)).Obj} (ia : Φ₀.obj (i := 0) (j := 1) w ≅ arr (n := 0) hZ a₁)
    {a₂ : (Z.homSpace (z 1) (z 0)).Obj} (ia' : Φ₀.obj (i := 1) (j := 0) w' ≅ arr (n := 0) hZ a₂)
    (hU : hoCat.homMk (objMap (homSpaceMapOfEq ψ rfl rfl) (objMap (homSpaceMapOfEq
      (homSpaceMapOfEq (evalPower (D.obj oneLabel) s) (objMap_evalPower_constObj s x)
        (objMap_evalPower_constObj s y)) hv₀ hW₀) U)) ≫ e₁.hom = e₀.hom ≫ hoCat.homMk a₁)
    (hU' : hoCat.homMk (objMap (homSpaceMapOfEq ψ rfl rfl) (objMap (homSpaceMapOfEq
      (homSpaceMapOfEq (evalPower (D.obj oneLabel) s) (objMap_evalPower_constObj s x)
        (objMap_evalPower_constObj s y)) hW₀ hv₀) U')) ≫ e₀.hom = e₁.hom ≫ hoCat.homMk a₂)
    (Sel : (G → (w ≫ w' ⟶ w ≫ w')) → Prop)
    (hsel : ∀ {B₂ : Type} [Bicategory.{0, 0} B₂] {p : Fin 2 → B₂} (Ψ : HomTransfer q p)
      {d : p 0 ⟶ p 1} {d' : p 1 ⟶ p 0} {t : G → (p 1 ⟶ p 1)}
      (iw : (Ψ.equiv 0 1).functor.obj w ≅ d) (iw' : (Ψ.equiv 1 0).functor.obj w' ≅ d')
      (_ : ∀ g g', Nonempty (t g ≫ t g' ≅ t (g * g'))) (_ : Nonempty (t 1 ≅ 𝟙 (p 1)))
      (_ : ∀ g g', Nonempty (t g ≅ t g') → g = g')
      (φ : ∀ g, d ≫ t g ⟶ d) (χ : ∀ g, d' ⟶ t g ≫ d'),
      (∀ g, IsIso (φ g)) → (∀ g, IsIso (χ g)) →
      (∀ g g', (d ◁ χ g ≫ (α_ _ _ _).inv ≫ φ g ▷ d') ≫
          (d ◁ χ g' ≫ (α_ _ _ _).inv ≫ φ g' ▷ d') =
        d ◁ χ (g * g') ≫ (α_ _ _ _).inv ≫ φ (g * g') ▷ d') →
      ∃ A : G → (w ≫ w' ⟶ w ≫ w'),
        (∀ g, (Ψ.equiv 0 0).functor.map (A g) =
          ((Ψ.compIso (i := 0) (j := 1) (l := 0) w w').inv ≫
            iw.hom ▷ (Ψ.equiv 1 0).functor.obj w' ≫ d ◁ iw'.hom) ≫
            (d ◁ χ g ≫ (α_ _ _ _).inv ≫ φ g ▷ d') ≫
              d ◁ iw'.inv ≫ iw.inv ▷ (Ψ.equiv 1 0).functor.obj w' ≫
                (Ψ.compIso (i := 0) (j := 1) (l := 0) w w').hom) ∧ Sel A) :
    ∃ A : G → (w ≫ w' ⟶ w ≫ w'), Sel A ∧
      ∀ (γ : G) (l : q 0 ⟶ q 0) (κ : (((D.obj oneLabel).homSpace x y).homSpace v v).Obj)
        (a₀ : (Z.homSpace (z 0) (z 0)).Obj),
        (Φ₀.obj (i := 0) (j := 0) l ≅ arr (n := 0) hZ a₀) →
        hoCat.homMk (objMap (homSpaceMapOfEq ψ rfl rfl) κ) ≫ e₀.hom =
          e₀.hom ≫ hoCat.homMk a₀ →
        ∀ {pκ : F ⟶ F}, cellArrowOf hMS pκ = (labelArrow ((powerTarget S).obj D)
            (appendObj ⦋0⦌ _ (objMap (homSpaceMap
              (homSpaceMap (constPower (D.obj oneLabel) S) x y) v v) κ))).map
            ((targetCellsMap (truncationPowerUnit S D)).app (op ⦋1⦌)) →
        ∀ {c' d' : LabelBicat hMK oneLabel}
          (hc : (targetMap hMS hMK (Functor.curry.map (Functor.whiskerLeft
            (model (D ⋙ truncation 2 1)) (pre (r γ)))) oneLabel).obj a' = c')
          (hd : (targetMap hMS hMK (Functor.curry.map (Functor.whiskerLeft
            (model (D ⋙ truncation 2 1)) (pre (r γ)))) oneLabel).obj b' = d'),
          (HasTwoCells hMA (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
              (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D))
              ((targetHom (Functor.curry.map (Functor.whiskerLeft (model (D ⋙ truncation 2 1))
                (pre (r γ)))) hc hd).map pκ)
              ((targetHom (Functor.curry.map (Functor.whiskerLeft (model (D ⋙ truncation 2 1))
                (pre (r γ)))) hc hd).map (p ≫ p')) ↔
            ∃ σ : l ⟶ w ≫ w', σ ≠ 0 ∧ σ ≫ A γ = σ) := by
  subst hW₀
  have hYD := hD.2 oneLabel
  have hYS : IsCompleteNFoldSegal (powerSpace S (D.obj oneLabel)) :=
    (isSymmetricMonoidalComplete_powerTarget S hD).2 oneLabel
  have hYc : IsCompleteNFoldSegal (powerSpace circle (D.obj oneLabel)) :=
    (isSymmetricMonoidalComplete_powerTarget circle hD).2 oneLabel
  have hX := isCompleteNFoldSegal_homSpace (n := 0 + 2) hYD x y
  with_reducible have key := @exists_transferred_selection S s 0 (D.obj oneLabel) x y v hK₁ hK₂
  with_reducible have k₁ := @key hYD hYS hYc W U U' G _ r hr hl hmul am ham hcomp hid hinj
  with_reducible have k₂ := @k₁ Z hZ ψ inferInstance T _ _ q w w' z Φ₀ e₀ e₁ a₁ ia a₂ ia'
  with_reducible have k₃ := k₂ hU hU' Sel (fun {_} _ {_} Ψ {_ _ _} => hsel Ψ)
  obtain ⟨A, z₀, ν, m, hSel, hm, hfixed⟩ := k₃
  refine ⟨A, hSel, ?_⟩
  intro γ l κ a₀ i h pκ hpκ c' d' hc hd
  with_reducible have hmg := hm γ
  with_reducible have hz := hmg.1
  with_reducible have hν := hmg.2.1
  with_reducible have hmγ := hmg.2.2
  have hXS := isCompleteNFoldSegal_homSpace (n := 2) hYS (constObj S x) (constObj S y)
  obtain ⟨Q, hQ⟩ := exists_homMk_eq hXS (hoCat.homMk U ≫ hoCat.homMk U')
  have hpq := (exists_selectionCell hD ha hb ha' hb' hF hM p).2 hF p' hp hp' hQ
  have hx := objMap_powerTargetPre_constObj (D := D) (r γ) x
  have hy := objMap_powerTargetPre_constObj (D := D) (r γ) y
  have hv := objMap_powerTargetPre_constArrow (D := D) (v := v) (r γ) (hx := hx) (hy := hy)
  have hG : (powerTargetPre (r γ) D).app oneLabel =
      Functor.whiskerLeft (D.obj oneLabel) (pre (r γ)) := rfl
  with_reducible have hκ := @objMap_of_eq_pre_const 0 (D.obj oneLabel) x y v S (r γ) _ hG hx hy hv κ
  with_reducible
    have hQm := fun hv' hmm ↦ @homMk_of_eq_pre_composite 0 (D.obj oneLabel) x y v S (r γ) _ hG hx
      hy hv W U U' Q hQ (m γ) hv' hmm
  have A₁ := hasTwoCells_pre_iff_fixed hD ha hb ha' hb' hdisc hfix (r γ) hF κ hpκ hpq
    (hMA := hMA) (hMK := hMK)
    (hW := isCompleteNFoldSegal_homSpace (n := 1) (isCompleteNFoldSegal_homSpace (n := 2)
      (hD.2 oneLabel) x y) v v)
    (hx := hx) (hy := hy) (hv := hv)
  with_reducible have B₁ := congrArg hoCat.homMk (hκ.trans (familyTwoHom_eq _))
  with_reducible have B₂ := (hQm _ hmγ).trans (congrArg hoCat.homMk (familyTwoHom_eq _))
  with_reducible have A₂ := @A₁ B₁ (m γ)
  with_reducible have A₃ := A₂ B₂ (z := z₀)
  with_reducible have A₄ := A₃ hz (ν := ν γ)
  with_reducible have A₅ := A₄ hν hc hd
  with_reducible exact A₅.trans (hfixed γ l κ a₀ i h)

end FusionFieldTheory.Extension
