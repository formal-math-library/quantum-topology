/-
Parameters over which a 2-morphism of families at vector spaces with trivial loops is trivial.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.UnitScalars
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.InvertibleEnd
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.PartLabels
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectionLoops
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectionValues
import Canon.FusionFieldTheory.Proofs.Powers.FamilyTwoCells
import Canon.FusionFieldTheory.Proofs.Powers.TrivialMonodromy

/-!
# Trivial arcs over new parameters

Over an object of a part read at vector spaces a family of endomorphisms of the identity
1-morphism, with value the identity at a parameter and with two different arrows from the identity
to each of its restrictions along loops of parameters at it, has trivial monodromies, as scalars
which fix two different scalars are one. So it is the identity over parameters to which the point
and all the loops lift.

## Main results

* `FusionFieldTheory.exists_parameters_map₂_eq_id`: **trivial arcs.**
-/

open CategoryTheory Simplicial Opposite MonoidalClosed HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open TensorCat hiding IsInvertible
open CobordismLow.DimensionOne (constPower evalPower)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.DualLink (IsComponentInclusion)
open CobordismLow.Local (model)
open FusionFieldTheory.CircleValue (powerAt constPower_powerAt)
open FusionFieldTheory.Dualizable (EdgeClasses HasEdgesIn separableEdges labelReading zeroFunctor
  isInvertible_map)
open FusionFieldTheory.Extension
open FusionFieldTheory.Powers (endFamilyCell exists_endFamilyCell_eq objMap_pre_endFamilyCell
  endFamilyCell_const π₀_mk_endFamilyCell objMap_evalPower_endFamilyCell)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

section Loops

variable {n : ℕ} {W : NUpleSimplicialSpace.{0} (n + 1)} [SSet.KanComplex (W.zeroSlice _⦋0⦌)]

/-- A loop whose monodromy is the identity has the identity as arrow. -/
theorem pathArrow_map_eq_id_of_monodromy (hW : IsCompleteNFoldSegal W) (l : circle ⟶ W.core)
    (h : ∀ μ : hoCat.mk (objMap (evalPower W circleBase) (Canon.ihomVertex l)) ⟶
        hoCat.mk (objMap (evalPower W circleBase) (Canon.ihomVertex l)),
      HoPoint.arrow ((zeroFunctor hW).map μ) = (pathSpaceArrow (circleLoop (W := W.zeroSlice)
        ((powerSpace circle W).objZero (Canon.ihomVertex l)))).map (constMap W.zeroSlice) →
      μ = 𝟙 _) :
    (pathArrow (circleProj ≫ l ≫
        W.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op)).map (constMap W.zeroSlice) =
      HoArrow.id (W.objZero (l.app (op ⦋0⦌) circleBase)) := by
  obtain ⟨μ, hμ⟩ := exists_monodromy hW (Canon.ihomVertex l : (powerSpace circle W).Obj)
  rw [h μ hμ, CategoryTheory.Functor.map_id, HoPoint.arrow_id] at hμ
  rw [← arrow_circleLoop_objZero]
  exact hμ.symm.trans
    (congrArg (fun o ↦ HoArrow.id (W.objZero o)) (Canon.evalVertex_ihomVertex l circleBase))

end Loops

/-- An identity is the conjugate of the identity of an equal object. -/
private theorem id_eq_conj_eqToHom {C : Type*} [Category C] {a b : C} (h : a = b) :
    𝟙 a = eqToHom h ≫ 𝟙 b ≫ eqToHom h.symm := by
  subst h
  simp

/-- Where two different fixed endomorphisms force the identity, so do two different fixed
morphisms to an isomorphic object. -/
private theorem eq_id_of_fixed_iso {C : Type*} [Category C] {a b : C} (e : a ≅ b)
    (h : ∀ θ θ' ν : b ⟶ b, θ ≠ θ' → θ ≫ ν = θ → θ' ≫ ν = θ' → ν = 𝟙 _) {ν : a ⟶ a}
    {θ θ' : b ⟶ a} (hne : θ ≠ θ') (hθ : θ ≫ ν = θ) (hθ' : θ' ≫ ν = θ') : ν = 𝟙 a := by
  have key := h (θ ≫ e.hom) (θ' ≫ e.hom) (e.inv ≫ ν ≫ e.hom)
    (fun he ↦ hne ((cancel_mono e.hom).1 he)) (by simp [reassoc_of% hθ])
    (by simp [reassoc_of% hθ'])
  exact (cancel_mono e.hom).1 ((cancel_epi e.inv).1 (key.trans (by simp)))

universe w₁ w₂ v₁ v₂ u₁ u₂ in
/-- Cells with equal images give equal images of the cells moved by 1-morphisms. -/
private theorem map₂_moved_congr {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂}
    [Bicategory.{w₂, v₂} B'] (T : Pseudofunctor B B') {a b c d : B} {l : c ⟶ a} {r : b ⟶ d}
    {f g : a ⟶ b} {F : c ⟶ d} (i : l ≫ f ≫ r ≅ F) {k : l ≫ g ≫ r ≅ F} {p q : f ⟶ g}
    (h : T.map₂ p = T.map₂ q) :
    T.map₂ (i.inv ≫ l ◁ (p ▷ r) ≫ k.hom) = T.map₂ (i.inv ≫ l ◁ (q ▷ r) ≫ k.hom) := by
  simp [T.map₂_whisker_left, T.map₂_whisker_right, h]

section Cells

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hD : IsSymmetricMonoidalComplete D)
  {x y : (D.obj oneLabel).Obj} {u v : ((D.obj oneLabel).homSpace x y).Obj}

include hD in
/-- 2-morphisms with one arrow in the fibrant model lie in one component. -/
theorem π₀_mk_eq_of_labelArrow_map (hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1))
    (hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model (D ⋙ truncation 2 1))))
    (P Q : (((D.obj oneLabel).homSpace x y).homSpace u v).Obj)
    (h : (labelArrow D (appendObj ⦋0⦌ _ P)).map (modelLabels D) =
      (labelArrow D (appendObj ⦋0⦌ _ Q)).map (modelLabels D)) :
    SSet.π₀.mk (X := (((D.obj oneLabel).homSpace x y).homSpace u v).core) P = SSet.π₀.mk Q := by
  obtain ⟨Ψ, -, -, hm⟩ := exists_labelFunctor hD (hC := hC)
    (a := (⟨labelMark x⟩ : LabelBicat hC oneLabel)) (b := ⟨labelMark y⟩) (x := x) (y := y) rfl rfl
  have := isEquivalence_mapFunctor_toModel (hC := hC) (hM := hM) (k := oneLabel) ⟨labelMark x⟩
    ⟨labelMark y⟩
  let T := (targetMap hC hM (toModel _) oneLabel).mapFunctor ⟨labelMark x⟩ ⟨labelMark y⟩
  have key : ∀ R, cellArrowOf hM (T.map (Ψ.map (hoCat.homMk (x := u) (y := v) R))) =
      (labelArrow D (appendObj ⦋0⦌ _ R)).map (modelLabels D) := fun R ↦
    (cellArrowOf_targetHom (toModel (D ⋙ truncation 2 1)) rfl rfl _).trans
      (congrArg (HoArrow.map _) (hm R))
  have e := T.map_injective
    (eq_of_heq (heq_of_cellArrowOf_eq hM _ _ rfl rfl ((key P).trans (h.trans (key Q).symm))))
  exact (π₀_mk_appendObj_eq_iff P Q).1
    ((labelArrow_eq_iff D hD _ _).1
      ((hm P).symm.trans ((congrArg (cellArrowOf hC) e).trans (hm Q))))

variable {S K : SSet.{0}} (r : K ⟶ S)
  {hMS : IsSymmetricMonoidalComplete
    (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom S))}
  {hMK : IsSymmetricMonoidalComplete
    (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom K))}
  {a b : LabelBicat hMS oneLabel}

/-- **Arrows of restrictions.** The restriction of a cell over a 2-morphism of families has the
arrow of the restricted 2-morphism. -/
theorem cellArrowOf_map₂_pre {x y : (((powerTarget S).obj D).obj oneLabel).Obj}
    {x' y' : (((powerTarget K).obj D).obj oneLabel).Obj}
    {u v : ((((powerTarget S).obj D).obj oneLabel).homSpace x y).Obj}
    {u' v' : ((((powerTarget K).obj D).obj oneLabel).homSpace x' y').Obj}
    (hx : objMap ((powerTargetPre r D).app oneLabel) x = x')
    (hy : objMap ((powerTargetPre r D).app oneLabel) y = y')
    (hu : objMap (homSpaceMapOfEq ((powerTargetPre r D).app oneLabel) hx hy) u = u')
    (hv : objMap (homSpaceMapOfEq ((powerTargetPre r D).app oneLabel) hx hy) v = v')
    (P : (((((powerTarget S).obj D).obj oneLabel).homSpace x y).homSpace u v).Obj)
    {f g : a ⟶ b} {p : f ⟶ g}
    (hp : cellArrowOf hMS p = (labelArrow ((powerTarget S).obj D) (appendObj ⦋0⦌ _ P)).map
      ((targetCellsMap (truncationPowerUnit S D)).app (op ⦋1⦌))) :
    cellArrowOf hMK ((targetMap hMS hMK (Functor.curry.map (Functor.whiskerLeft
        (model (D ⋙ truncation 2 1)) (pre r))) oneLabel).map₂ p) =
      (labelArrow ((powerTarget K).obj D) (appendObj ⦋0⦌ _
        (objMap (homSpaceMapOfEq (homSpaceMapOfEq ((powerTargetPre r D).app oneLabel) hx hy)
          hu hv) P))).map ((targetCellsMap (truncationPowerUnit K D)).app (op ⦋1⦌)) := by
  have hcomp : (truncationPowerUnit S D).app oneLabel ≫
        (Functor.curry.map (Functor.whiskerLeft (model (D ⋙ truncation 2 1))
          (pre r))).app oneLabel =
      (Functor.whiskerRight (powerTargetPre r D) (truncation 2 1)).app oneLabel ≫
        (truncationPowerUnit K D).app oneLabel :=
    congrArg (fun t ↦ t.app oneLabel) (truncationPowerUnit_pre r D)
  rw [cellArrowOf_map₂, hp, ← labelArrow_appendObj_map (powerTargetPre r D) hx hy hu hv P,
    HoArrow.map_map, HoArrow.map_map]
  refine congrArg (HoArrow.map · _) ?_
  rw [← pinnedMap_cellsMap_comp_app, ← pinnedMap_cellsMap_comp_app, hcomp]

end Cells

/-- Images along composites. -/
private theorem objMap_comp_eq {n : ℕ} {Y₁ Y₂ Y₃ : NUpleSimplicialSpace.{0} n} (φ : Y₁ ⟶ Y₂)
    (ψ : Y₂ ⟶ Y₃) (z : Y₁.Obj) : objMap (φ ≫ ψ) z = objMap ψ (objMap φ z) :=
  rfl

section PowerHom

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {x y : (D.obj oneLabel).Obj}

/-- Families of 1-morphisms as 1-morphisms between constant families, in the target of powers. -/
private def targetPowerHom (S : SSet.{0}) (x y : (D.obj oneLabel).Obj) :
    powerSpace S ((D.obj oneLabel).homSpace x y) ⟶
      (((powerTarget S).obj D).obj oneLabel).homSpace (constObj S (m := 3) x)
        (constObj S (m := 3) y) :=
  powerHomSpace S (D.obj oneLabel) x y

/-- Families of 1-morphisms are the 1-morphisms between constant families. -/
private theorem isIso_targetPowerHom (S : SSet.{0}) : IsIso (targetPowerHom S x y) :=
  isIso_powerHomSpace S (D.obj oneLabel) x y

/-- The constant family on a 1-morphism. -/
private theorem objMap_targetPowerHom (S : SSet.{0}) (v : ((D.obj oneLabel).homSpace x y).Obj) :
    objMap (targetPowerHom S x y) (constObj S v) =
      objMap (homSpaceMap (constPower (D.obj oneLabel) S) x y) v :=
  objMap_powerHomSpace_constObj S (D.obj oneLabel) x y v

/-- Constant families of 1-morphisms. -/
private theorem constPower_targetPowerHom (S : SSet.{0}) :
    constPower ((D.obj oneLabel).homSpace x y) S ≫ targetPowerHom S x y =
      homSpaceMap (constPower (D.obj oneLabel) S) x y :=
  constPower_powerHomSpace S (D.obj oneLabel) x y

/-- Restrictions of families of 1-morphisms. -/
private theorem targetPowerHom_pre {K S : SSet.{0}} (r : K ⟶ S)
    (hx : objMap ((powerTargetPre r D).app oneLabel) (constObj S (m := 3) x) = constObj K x)
    (hy : objMap ((powerTargetPre r D).app oneLabel) (constObj S (m := 3) y) = constObj K y) :
    targetPowerHom S x y ≫ homSpaceMapOfEq ((powerTargetPre r D).app oneLabel) hx hy =
      Functor.whiskerLeft ((D.obj oneLabel).homSpace x y) (pre r) ≫ targetPowerHom K x y :=
  (powerHomSpace_pre r (D.obj oneLabel) x y hx hy).symm

/-- Values of families of 1-morphisms. -/
private theorem targetPowerHom_evalPower {S : SSet.{0}} (s : S _⦋0⦌) :
    targetPowerHom S x y ≫ homSpaceMapOfEq (evalPower (D.obj oneLabel) s)
        (objMap_evalPower_constObj s x) (objMap_evalPower_constObj s y) =
      evalPower ((D.obj oneLabel).homSpace x y) s :=
  powerHomSpace_evalPower S (D.obj oneLabel) s x y _ _

/-- Over the circle the 2-morphism of a family is that of its loop. -/
private theorem endFamilyCell_circle {v : ((D.obj oneLabel).homSpace x y).Obj}
    (w : circle ⟶ (((D.obj oneLabel).homSpace x y).homSpace v v).core) :
    endFamilyCell (targetPowerHom circle x y) (objMap_targetPowerHom circle v) w =
      Powers.familyTwoHom (Canon.ihomVertex w) :=
  familyTwoHom_eq (Canon.ihomVertex w)

/-- Restrictions of constant 1-morphisms are constant. -/
private theorem objMap_pre_constHom {K S : SSet.{0}} (r : K ⟶ S)
    {v : ((D.obj oneLabel).homSpace x y).Obj}
    (hx : objMap ((powerTargetPre r D).app oneLabel) (constObj S (m := 3) x) = constObj K x)
    (hy : objMap ((powerTargetPre r D).app oneLabel) (constObj S (m := 3) y) = constObj K y) :
    objMap (homSpaceMapOfEq ((powerTargetPre r D).app oneLabel) hx hy)
        (objMap (homSpaceMap (constPower (D.obj oneLabel) S) x y) v) =
      objMap (homSpaceMap (constPower (D.obj oneLabel) K) x y) v := by
  rw [← objMap_targetPowerHom S v, ← objMap_targetPowerHom K v]
  refine (objMap_comp_eq _ _ _).symm.trans ((congrArg (fun F ↦ objMap F (constObj S v))
    (targetPowerHom_pre r hx hy)).trans ((objMap_comp_eq _ _ _).trans ?_))
  exact congrArg (objMap (targetPowerHom K x y))
    (congrArg (fun F ↦ objMap F v) (constPower_whiskerLeft_pre ((D.obj oneLabel).homSpace x y) r))

/-- The 2-morphism between constant families of a family of endomorphisms of a 1-morphism. -/
private abbrev labelFamilyCell {S : SSet.{0}} {v : ((D.obj oneLabel).homSpace x y).Obj}
    (m : S ⟶ (((D.obj oneLabel).homSpace x y).homSpace v v).core) :=
  endFamilyCell (targetPowerHom S x y) (objMap_targetPowerHom S v) m

/-- The 2-morphism of a constant family is the constant family of the 2-morphism. -/
private theorem labelFamilyCell_const {S : SSet.{0}} {v : ((D.obj oneLabel).homSpace x y).Obj}
    (κ : (((D.obj oneLabel).homSpace x y).homSpace v v).Obj) :
    labelFamilyCell (SSet.const κ : S ⟶ _) =
      objMap (homSpaceMap (homSpaceMap (constPower (D.obj oneLabel) S) x y) v v) κ :=
  endFamilyCell_const _ _ (constPower_targetPowerHom S) (objMap_targetPowerHom S v) κ

/-- A cell over the constant family of a 2-morphism is over the cell of the constant family. -/
private theorem cellArrowOf_labelFamilyCell_const {S : SSet.{0}}
    {v : ((D.obj oneLabel).homSpace x y).Obj} {hMS : IsSymmetricMonoidalComplete
      (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom S))}
    {a b : LabelBicat hMS oneLabel} {f g : a ⟶ b} {p : f ⟶ g}
    (κ : (((D.obj oneLabel).homSpace x y).homSpace v v).Obj)
    (hp : cellArrowOf hMS p = (labelArrow ((powerTarget S).obj D) (appendObj ⦋0⦌ _ (objMap
      (homSpaceMap (homSpaceMap (constPower (D.obj oneLabel) S) x y) v v) κ))).map
        ((targetCellsMap (truncationPowerUnit S D)).app (op ⦋1⦌))) :
    cellArrowOf hMS p = (labelArrow ((powerTarget S).obj D) (appendObj ⦋0⦌ _
      (labelFamilyCell (SSet.const κ : S ⟶ _)))).map
        ((targetCellsMap (truncationPowerUnit S D)).app (op ⦋1⦌)) := by
  rw [hp, labelFamilyCell_const]

end PowerHom

section Families

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hD : IsSymmetricMonoidalComplete D)
  {S : SSet.{0}} {x y : (D.obj oneLabel).Obj} {v : ((D.obj oneLabel).homSpace x y).Obj}
  {hS : IsSymmetricMonoidalComplete ((powerTarget S).obj D ⋙ truncation 2 1)}
  {hMS : IsSymmetricMonoidalComplete
    (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom S))}
  {a b : LabelBicat hS oneLabel} {a' b' : LabelBicat hMS oneLabel}
  (ha : a.mark = labelMark (D := (powerTarget S).obj D) (constObj S (m := 3) x))
  (hb : b.mark = labelMark (D := (powerTarget S).obj D) (constObj S (m := 3) y))
  (ha' : (targetMap hS hMS (truncationPowerUnit S D) oneLabel).obj a = a')
  (hb' : (targetMap hS hMS (truncationPowerUnit S D) oneLabel).obj b = b')

include hD in
/-- **Equal restrictions.** Cells over families whose restrictions lie in one component have
equal restrictions. -/
private theorem map₂_pre_eq_of_π₀ {K : SSet.{0}} (π : K ⟶ S)
    {hMP : IsSymmetricMonoidalComplete
      (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom K))}
    {F : a' ⟶ b'} {p q : F ⟶ F} (m m' : S ⟶ (((D.obj oneLabel).homSpace x y).homSpace v v).core)
    (hp : cellArrowOf hMS p = (labelArrow ((powerTarget S).obj D) (appendObj ⦋0⦌ _
        (labelFamilyCell m))).map ((targetCellsMap (truncationPowerUnit S D)).app (op ⦋1⦌)))
    (hq : cellArrowOf hMS q = (labelArrow ((powerTarget S).obj D) (appendObj ⦋0⦌ _
        (labelFamilyCell m'))).map ((targetCellsMap (truncationPowerUnit S D)).app (op ⦋1⦌)))
    (h : SSet.π₀.mk (Canon.ihomVertex (π ≫ m)) = SSet.π₀.mk (Canon.ihomVertex (π ≫ m'))) :
    (targetMap hMS hMP (Functor.curry.map (Functor.whiskerLeft
        (model (D ⋙ truncation 2 1)) (pre π))) oneLabel).map₂ p =
      (targetMap hMS hMP (Functor.curry.map (Functor.whiskerLeft
        (model (D ⋙ truncation 2 1)) (pre π))) oneLabel).map₂ q := by
  have hx : objMap ((powerTargetPre π D).app oneLabel) (constObj S (m := 3) x) = constObj K x :=
    congrArg (fun F ↦ objMap F x) (constPower_whiskerLeft_pre (D.obj oneLabel) π)
  have hy : objMap ((powerTargetPre π D).app oneLabel) (constObj S (m := 3) y) = constObj K y :=
    congrArg (fun F ↦ objMap F y) (constPower_whiskerLeft_pre (D.obj oneLabel) π)
  have hv := objMap_pre_constHom (v := v) π hx hy
  have e := fun w ↦ objMap_pre_endFamilyCell (targetPowerHom K x y) (objMap_targetPowerHom K v) π
    (targetPowerHom S x y) (objMap_targetPowerHom S v) _ (targetPowerHom_pre π hx hy) hv w
  refine eq_of_heq (heq_of_cellArrowOf_eq _ _ _ rfl rfl ?_)
  refine (cellArrowOf_map₂_pre π hx hy hv hv _ hp).trans
    (Eq.trans ?_ (cellArrowOf_map₂_pre π hx hy hv hv _ hq).symm)
  refine congrArg (fun t ↦ HoArrow.map _ t) ?_
  refine (labelArrow_eq_iff _ (isSymmetricMonoidalComplete_powerTarget K hD) _ _).2
    ((π₀_mk_appendObj_eq_iff _ _).2 ?_)
  exact (congrArg SSet.π₀.mk (e m)).trans
    ((π₀_mk_endFamilyCell _ _ h).trans (congrArg SSet.π₀.mk (e m')).symm)

variable
  {hMK : IsSymmetricMonoidalComplete
    (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom circle))}
  {hMA : IsSymmetricMonoidalComplete (Functor.curry.obj (model (arrows D) ⋙ ihom circle))}
  [SSet.KanComplex ((((D.obj oneLabel).homSpace x y).homSpace v v).zeroSlice _⦋0⦌)]

include hD ha hb ha' hb' in
/-- **Trivialising parameters.** A family with two different arrows from a constant one along
every loop, where two different fixed endomorphisms force the identity, is constant over
parameters to which the point and the loops lift. -/
private theorem exists_parameters_π₀_eq (hW : IsCompleteNFoldSegal
      (((D.obj oneLabel).homSpace x y).homSpace v v))
    (hdisc : ∀ c d,
      IsHomotopyDiscrete ((((D.obj oneLabel).homSpace x y).homSpace v v).homSpace c d).core)
    (hfix : ∀ P Q : hoCat (((D.obj oneLabel).homSpace x y).homSpace v v),
      ∃ z : P ⟶ Q, ∀ (i : P ≅ P) (j : Q ≅ Q), i.hom ≫ z ≫ j.hom = z)
    (s : S _⦋0⦌) {G : Type*} (r : G → (circle ⟶ S))
    (hr : ∀ g, (r g).app (op ⦋0⦌) circleBase = s)
    {F : a' ⟶ b'} (hF : F.edge = mapPoint (targetCellsMap (truncationPowerUnit S D))
      (labelEdge ((powerTarget S).obj D)
        (objMap (homSpaceMap (constPower (D.obj oneLabel) S) x y) v)))
    {p q : F ⟶ F} (κ : (((D.obj oneLabel).homSpace x y).homSpace v v).Obj)
    (hscal : ∀ θ θ' ν : hoCat.mk κ ⟶ hoCat.mk κ, θ ≠ θ' → θ ≫ ν = θ → θ' ≫ ν = θ' → ν = 𝟙 _)
    (m : S ⟶ (((D.obj oneLabel).homSpace x y).homSpace v v).core)
    (hπ : SSet.π₀.mk (X := (((D.obj oneLabel).homSpace x y).homSpace v v).core)
      (m.app (op ⦋0⦌) s) = SSet.π₀.mk κ)
    (hp : cellArrowOf hMS p = (labelArrow ((powerTarget S).obj D) (appendObj ⦋0⦌ _
        (labelFamilyCell (SSet.const κ)))).map
          ((targetCellsMap (truncationPowerUnit S D)).app (op ⦋1⦌)))
    (hq : cellArrowOf hMS q = (labelArrow ((powerTarget S).obj D) (appendObj ⦋0⦌ _
        (labelFamilyCell m))).map ((targetCellsMap (truncationPowerUnit S D)).app (op ⦋1⦌)))
    (hcirc : ∀ g, HasTwoCells hMA (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
        (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D))
        ((targetHom (hC := hMS) (hC' := hMK) (Functor.curry.map (Functor.whiskerLeft
          (model (D ⋙ truncation 2 1)) (pre (r g)))) (x := a') (y := b') rfl rfl).map p)
        ((targetHom (hC := hMS) (hC' := hMK) (Functor.curry.map (Functor.whiskerLeft
          (model (D ⋙ truncation 2 1)) (pre (r g)))) (x := a') (y := b') rfl rfl).map q)) :
    ∃ (S' : SSet.{0}) (π : S' ⟶ S) (s' : S' _⦋0⦌), π.app (op ⦋0⦌) s' = s ∧
      (∀ g, ∃ r' : circle ⟶ S', r'.app (op ⦋0⦌) circleBase = s' ∧ r' ≫ π = r g) ∧
      SSet.π₀.mk (Canon.ihomVertex (π ≫ m)) =
        SSet.π₀.mk (Canon.ihomVertex (π ≫ (SSet.const κ : S ⟶ _))) := by
  let W := ((D.obj oneLabel).homSpace x y).homSpace v v
  have : SSet.KanComplex W.core := hW.2.1 _
  obtain ⟨E⟩ := nonempty_edge_of_π₀_mk_eq _ hπ
  obtain ⟨e⟩ := hoCat.nonempty_iso_of_edge E
  have hnull : ∀ g, (pathArrow (circleProj ≫ (r g ≫ m) ≫
      W.map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op)).map (constMap W.zeroSlice) =
      HoArrow.id (W.objZero (m.app (op ⦋0⦌) s)) := fun g ↦ by
    refine (pathArrow_map_eq_id_of_monodromy hW (r g ≫ m) fun ν hν ↦ ?_).trans
      (congrArg (fun o ↦ HoArrow.id (W.objZero o)) (congrArg (m.app (op ⦋0⦌)) (hr g)))
    have hxg := objMap_powerTargetPre_constObj (D := D) (r g) x
    have hyg := objMap_powerTargetPre_constObj (D := D) (r g) y
    have hvg := objMap_powerTargetPre_constArrow (D := D) (v := v) (r g) (hx := hxg) (hy := hyg)
    have e' := fun w ↦ (objMap_pre_endFamilyCell (targetPowerHom circle x y)
      (objMap_targetPowerHom circle v) (r g) (targetPowerHom S x y) (objMap_targetPowerHom S v) _
      (targetPowerHom_pre (r g) hxg hyg) hvg w).trans (endFamilyCell_circle (r g ≫ w))
    have A₁ := hasTwoCells_pre_iff_fixed hD ha hb ha' hb' hdisc hfix (r g) hF κ hp hq
      (hMA := hMA) (hMK := hMK) (hW := hW) (hx := hxg) (hy := hyg) (hv := hvg)
    have hκ₀ : Canon.ihomVertex (r g ≫ (SSet.const κ : S ⟶ W.core)) = constObj circle κ :=
      (congrArg Canon.ihomVertex (SSet.comp_const (r g) κ)).trans (Powers.ihomVertex_const κ)
    have hκg := (e' (SSet.const κ)).trans (congrArg Powers.familyTwoHom hκ₀)
    have B₁ := congrArg hoCat.homMk hκg
    have B₂ := congrArg hoCat.homMk (e' m)
    let μ : (powerSpace circle W).Obj := Canon.ihomVertex (r g ≫ m)
    have A₂ := @A₁ B₁ μ
    have A₃ := @A₂ B₂ (objMap (evalPower W circleBase) μ)
    have A₄ := @A₃ rfl ν hν _ _ rfl rfl
    obtain ⟨θ, θ', hne, hθ, hθ'⟩ := A₄.1 (hcirc g)
    have hz : objMap (evalPower W circleBase) (Canon.ihomVertex (r g ≫ m)) = m.app (op ⦋0⦌) s :=
      (Canon.evalVertex_ihomVertex (r g ≫ m) circleBase).trans (congrArg (m.app (op ⦋0⦌)) (hr g))
    exact eq_id_of_fixed_iso (eqToIso (congrArg hoCat.mk hz) ≪≫ e) hscal hne hθ hθ'
  obtain ⟨S', π, s', hs', hlift, hpath⟩ :=
    Powers.exists_trivialising_parameters hW m s r hr hnull
  refine ⟨S', π, s', hs', hlift, hpath.trans ?_⟩
  rw [SSet.comp_const, Powers.ihomVertex_const, Powers.ihomVertex_const]
  exact Bridge.π₀_mk_app_eq (Canon.constantFamilyMaps S' W.core) hπ

end Families

section Part

variable {k : Type} [Field k] [CharZero k] {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1)}
  {F₀ : Set (EdgeClasses A)} (hF₀ : F₀ ⊆ separableEdges P) {ι : D ⟶ A}
  (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn F₀ m K z)
  (hD : IsSymmetricMonoidalComplete D) (hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1))
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model (D ⋙ truncation 2 1)))}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {S : SSet.{0}}
  {hMS : IsSymmetricMonoidalComplete
    (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom S))}
  {hMK : IsSymmetricMonoidalComplete
    (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom circle))}
  {hMA : IsSymmetricMonoidalComplete (Functor.curry.obj (model (arrows D) ⋙ ihom circle))}
  {a : LabelBicat hM oneLabel}
  {E₀ : (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj a ⟶
    (toModelReading hN (labelReading P hA₂)).pt (FinTensorCat.vect k)}

-- The labels of the part and the moved cells are one long elaboration.
set_option maxHeartbeats 400000 in
include P hF₀ hι hD in
/-- **Trivial arcs.** A 2-morphism of families at an identity over vector spaces, the identity at
a parameter and with two different arrows from the identity along every loop at it, is the
identity over parameters to which the point and the loops lift. -/
theorem exists_parameters_map₂_eq_id (h₀ : IsInvertible E₀) (s : S _⦋0⦌) {G : Type*}
    (r : G → (circle ⟶ S)) (hr : ∀ g, (r g).app (op ⦋0⦌) circleBase = s) :
    let Φ := targetMap hM hMS (constantModel S (D ⋙ truncation 2 1)) oneLabel
    let V := targetHom (hC := hMS) (hC' := hM)
      (Functor.curry.map (powerAt s (model (D ⋙ truncation 2 1))))
      (targetMap_section_obj (constPower_powerAt s) a)
      (targetMap_section_obj (constPower_powerAt s) a)
    ∀ w : Φ.map (𝟙 a) ⟶ Φ.map (𝟙 a), V.map w = 𝟙 _ →
      (∀ g,
        let T := targetMap hMS hMK (Functor.curry.map
          (Functor.whiskerLeft (model (D ⋙ truncation 2 1)) (pre (r g)))) oneLabel
        HasTwoCells hMA (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
          (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D))
          (T.map₂ (𝟙 _)) (T.map₂ w)) →
      ∃ (S' : SSet.{0}) (π : S' ⟶ S) (s' : S' _⦋0⦌), π.app (op ⦋0⦌) s' = s ∧
        (∀ g, ∃ r' : circle ⟶ S', r'.app (op ⦋0⦌) circleBase = s' ∧ r' ≫ π = r g) ∧
        (targetMap hMS (isSymmetricMonoidalComplete_modelPower S' hC) (Functor.curry.map
          (Functor.whiskerLeft (model (D ⋙ truncation 2 1)) (pre π))) oneLabel).map₂ w = 𝟙 _ := by
  intro Φ V w hbase hcirc
  -- the labels of the part
  have h₀' := h₀
  obtain ⟨E₁, ⟨iE⟩, ⟨jE⟩⟩ := h₀'
  have h₁ : IsInvertible E₁ := ⟨E₀, ⟨jE.symm⟩, ⟨iE.symm⟩⟩
  obtain ⟨x, y, hx, hy, Q₀, Q₁, Ψ, hQ₀, hQ₁, hfull, hess, hΨ, ⟨χ⟩⟩ :=
    exists_partLabels P hι hD hC (a := a) (b := a) h₀ h₁
  let L := Ψ ⋙ Bicategory.precomp (partPoint hC hM y) Q₀ ⋙ Bicategory.postcomp a Q₁
  obtain ⟨p₀, ⟨j⟩⟩ := Functor.EssSurj.mem_essImage (F := L) (𝟙 a)
  obtain ⟨v, rfl⟩ := hoCat.mk_bijective.2 p₀
  have hS : IsSymmetricMonoidalComplete ((powerTarget S).obj D ⋙ truncation 2 1) :=
    (fixLast_zero _) ▸
      isSymmetricMonoidalComplete_fixLast (isSymmetricMonoidalComplete_powerTarget S hD) ⦋0⦌
  have hΨe : ∀ z, (Ψ.obj (hoCat.mk z)).edge =
      mapPoint (targetCellsMap (toModel (D ⋙ truncation 2 1))) (labelEdge D z) := fun z ↦
    congrArg HoArrow.src (hΨ (((D.obj oneLabel).homSpace x y).idHom z))
  obtain ⟨ca, hca, hca'⟩ := exists_constantPoint (S := S) (hC := hC) (hS := hS) (hMS := hMS)
    (hM := hM) (a₁ := ⟨labelMark x⟩) (a₀ := partPoint hC hM x) rfl rfl
  obtain ⟨cb, hcb, hcb'⟩ := exists_constantPoint (S := S) (hC := hC) (hS := hS) (hMS := hMS)
    (hM := hM) (a₁ := ⟨labelMark y⟩) (a₀ := partPoint hC hM y) rfl rfl
  have hF := edge_map_constantModel (hMS := hMS) (hΨe v)
  -- the family
  have hQ₀' := isInvertible_map Φ hQ₀
  have hQ₁' := isInvertible_map Φ hQ₁
  obtain ⟨i, -⟩ := exists_iso_map₂_moved Φ (l := Q₀) (r := Q₁) (f := Ψ.obj (hoCat.mk v)) j
  obtain ⟨p, hp⟩ := exists_eq_moved hQ₀' hQ₁' i i w
  obtain ⟨⟨U, hU⟩, -⟩ := exists_selectionCell hD hca hcb hca' hcb' hF hF p
  obtain ⟨m, rfl⟩ := @exists_endFamilyCell_eq _ _ _ _ _ (targetPowerHom S x y) _
    (objMap_targetPowerHom S v) (isIso_targetPowerHom S) U
  let W₂ := ((D.obj oneLabel).homSpace x y).homSpace v v
  let κ : W₂.Obj := ((D.obj oneLabel).homSpace x y).idHom v
  let pκ : Φ.map (Ψ.obj (hoCat.mk v)) ⟶ Φ.map (Ψ.obj (hoCat.mk v)) :=
    Φ.map₂ (Ψ.map (hoCat.homMk κ))
  have hκ1 : pκ = 𝟙 _ := by simp [pκ, κ, hoCat.homMk_idHom]
  have hκ₂ : 𝟙 (Φ.map (𝟙 a)) = i.inv ≫ Φ.map Q₀ ◁ (pκ ▷ Φ.map Q₁) ≫ i.hom := by simp [hκ1]
  have hUκ := cellArrowOf_labelFamilyCell_const (hMS := hMS) κ
    (cellArrowOf_map₂_constantModel (hMS := hMS) κ (hΨ κ))
  -- the value at the parameter
  let h := constPower_powerAt s (Y := model (D ⋙ truncation 2 1))
  let V₀ := targetHom (hC := hMS) (hC' := hM)
    (Functor.curry.map (powerAt s (model (D ⋙ truncation 2 1))))
    (targetMap_section_obj h (partPoint hC hM x)) (targetMap_section_obj h (partPoint hC hM y))
  have ef : V₀.obj (Φ.map (Ψ.obj (hoCat.mk v))) = Ψ.obj (hoCat.mk v) := targetHom_section_obj h _
  have hv₀ := objMap_evalPower_homSpaceMap_constPower s (D.obj oneLabel) x y v
  obtain ⟨U₀, hU₀, hp₀⟩ := map_powerAt_eq s _ _ hΨ hv₀ hv₀ ef ef hU
  obtain ⟨n⟩ := nonempty_targetHom_whisker_iso (hC := hMS) (hC' := hM)
    (Functor.curry.map (powerAt s (model (D ⋙ truncation 2 1))))
    (targetMap_section_obj h (partPoint hC hM x)) (targetMap_section_obj h (partPoint hC hM y))
    (targetMap_section_obj h a) (targetMap_section_obj h a)
    (targetHom_section_obj h Q₀) (targetHom_section_obj h Q₁)
  have eL : L.map (hoCat.homMk U₀) ≫ (carriedIso n i ef (targetHom_section_obj h (𝟙 a))).hom =
      (carriedIso n i ef (targetHom_section_obj h (𝟙 a))).hom ≫ 𝟙 _ :=
    map_comp_carriedIso_endo n i ef (targetHom_section_obj h (𝟙 a)) hp
      (p₀ := Ψ.map (hoCat.homMk U₀)) hp₀ (hbase.trans (id_eq_conj_eqToHom _))
  have := isEquivalence_precomp_postcomp hQ₀ hQ₁
  have eU : Ψ.map (hoCat.homMk U₀) = Ψ.map (hoCat.homMk κ) := by
    have e₁ : Ψ.map (hoCat.homMk κ) = 𝟙 _ := by simp [κ, hoCat.homMk_idHom]
    rw [e₁]
    refine (Bicategory.precomp (partPoint hC hM y) Q₀ ⋙
      Bicategory.postcomp a Q₁).map_injective ?_
    rw [CategoryTheory.Functor.map_id]
    exact (cancel_mono _).1 (eL.trans ((Category.comp_id _).trans (Category.id_comp _).symm))
  have hπ : SSet.π₀.mk (X := W₂.core) (m.app (op ⦋0⦌) s) = SSet.π₀.mk κ := by
    refine Eq.trans ?_ (π₀_mk_eq_of_labelArrow_map hD hC hM U₀ κ
      ((hΨ U₀).symm.trans ((congrArg (cellArrowOf hM) eU).trans (hΨ κ))))
    exact congrArg SSet.π₀.mk ((objMap_evalPower_endFamilyCell _ _ s _ (targetPowerHom_evalPower s)
      hv₀ m).symm.trans hU₀.symm)
  -- the spaces of the part
  have hX₁ := isCompleteNFoldSegal_homSpace (hD.2 oneLabel) x y
  have hVV := isCompleteNFoldSegal_homSpace hX₁ v v
  have : SSet.KanComplex ((((D.obj oneLabel).homSpace x y).homSpace v v).zeroSlice _⦋0⦌) :=
    hVV.2.1 _
  let ψ := homSpaceMapOfEq (ι.app oneLabel) hx hy
  have : ∀ f g, (hoCat.map (homSpaceMapOfEq ψ (x := f) (y := g) rfl rfl)).IsEquivalence :=
    fun f g ↦
      have := isIso_twoHom_part hι hx hy (u := f) (v := g) rfl rfl
      (isEquivalence_and_discrete_iff (isCompleteNFoldSegal_homSpace hX₁ _ _)
        (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_oneHom P _ _) _ _) _
          fun K ↦ isWeakEquivalence_of_isIso _).1
  obtain ⟨-, -, -, -, -, -, -, -, -, hdisc⟩ := exists_twoHom_label P hD hF₀ hι v v
  have hfix : ∀ p q : hoCat (((D.obj oneLabel).homSpace x y).homSpace v v),
      ∃ z : p ⟶ q, ∀ (i : p ≅ p) (j : q ≅ q), i.hom ≫ z ≫ j.hom = z := fun p q ↦ by
    let Fr := Dualizable.arrFunctor hX₁ v v
    obtain ⟨z, hz, -⟩ := Boundary.existsUnique_fixed_part P hD hF₀ hι hX₁ (Fr.obj p) (Fr.obj q)
    obtain ⟨z, rfl⟩ := Fr.map_surjective z
    exact ⟨z, fun i j ↦ Fr.map_injective (by simpa using hz (Fr.mapIso i) (Fr.mapIso j))⟩
  let R := toModelReading hN (labelReading P hA₂)
  let Wf := modelArrows P hA₂ hN (P.obj (FinTensorCat.vect k)) (P.obj (FinTensorCat.vect k)) ⋙
    Bicategory.precomp _ E₀ ⋙ Bicategory.postcomp _ E₁
  have : Wf.IsEquivalence := @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ inferInstance
    (isEquivalence_precomp_postcomp h₀ h₁)
  obtain ⟨eV, -⟩ := exists_iso_map_over χ j
    (y := hoCat.mk (P.one (FinBimodCat.regular (FinTensorCat.vect k))))
    ((targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).mapId a ≪≫
      iE ≪≫ Bicategory.whiskerRightIso
        ((ρ_ E₀).symm ≪≫ Bicategory.whiskerLeftIso E₀ (R.unit (FinTensorCat.vect k)).symm) E₁)
  -- the parameters
  have hcirc' := fun g ↦ (hasTwoCells_map₂_moved_targetHom (hC := hMK) (hA := hMA)
    (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
    (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D))
    (Functor.curry.map (Functor.whiskerLeft (model (D ⋙ truncation 2 1)) (pre (r g))))
    hQ₀' hQ₁' hκ₂ hp rfl rfl).1 (hcirc g)
  obtain ⟨S', π, s', hs', hlift, hpath⟩ := exists_parameters_π₀_eq hD hca hcb hca' hcb' hVV hdisc
    hfix s r hr hF κ (fun _ _ _ ↦ eq_id_of_fixed_idHom (v := v) P hX₁ ψ eV) m hπ hUκ hU
    (hMA := hMA) (hMK := hMK) hcirc'
  refine ⟨S', π, s', hs', hlift, ?_⟩
  let T := targetMap hMS (isSymmetricMonoidalComplete_modelPower S' hC) (Functor.curry.map
    (Functor.whiskerLeft (model (D ⋙ truncation 2 1)) (pre π))) oneLabel
  have hpp : T.map₂ p = T.map₂ pκ :=
    map₂_pre_eq_of_π₀ hD π m (SSet.const κ) hU hUκ hpath
  refine (congrArg T.map₂ hp).trans ((map₂_moved_congr T i (k := i) hpp).trans ?_)
  exact (congrArg T.map₂ hκ₂.symm).trans (T.map₂_id _)

end Part

end FusionFieldTheory
