/-
The pairs of a component put in at a row of its ends.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.SlotLoop
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.SlotPlace

/-!
# The pairs of a component on its row

The pairs of the newest colour lead from the row of their ends and letters to the row of the
letters followed by those pairs, the oldest put in first.  The row of a component on the value in
front of a state is this move, then what carries the pairs to the surface.

## Main definitions

* `Push.pairFront`: a pair at the head of a row.
* `Push.pairPast`, `Push.letterPast`: behind a further letter which passes the pair.
* `Push.torusLoopHom`: an automorphism of the torus on the pair.
* `Push.pairsMove`: all pairs.
* `Push.runFront`: what carries the pairs to the surface.

## Main results

* `Push.componentFront_eq`: the row of a component through its pairs.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (nest coevHead tensorHom tensorObj tensorHom₂
  compTensorLeft)

noncomputable section

namespace BordismPresentation.Push

open MappingClass

attribute [local instance] Canon.Bridge.symMon

/-- A step of pairs leaves pairs behind it. -/
theorem pull_step_append {B : Type*} [Bicategory B] {Y W X Z : B} {k : Y ⟶ W} {f : W ⟶ X}
    {O : Y ⟶ X} {P : X ⟶ X} (δ : k ≫ f ≅ O ≫ P) {R : X ⟶ X} {S : X ⟶ Z}
    {RS : X ⟶ Z} (i : RS ≅ R ≫ S) (w : Aut (f ≫ R)) :
    (Move.mk k ((α_ _ _ _).symm ≪≫ whiskerRightIso δ RS ≪≫ α_ _ _ _) :
        Move (f ≫ RS) (O ≫ P ≫ RS)).pull
      (carryHom (whiskerLeftIso f i ≪≫ (α_ _ _ _).symm).symm (afterHom (f ≫ R) S w)) =
    carryHom (whiskerLeftIso O (whiskerLeftIso P i ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm).symm
      (afterHom _ S ((Move.mk k ((α_ _ _ _).symm ≪≫ whiskerRightIso δ R ≪≫ α_ _ _ _) :
        Move (f ≫ R) (O ≫ P ≫ R)).pull w)) := by
  refine Iso.ext ?_
  simp only [Move.pull_hom, carryHom_hom, afterHom_hom, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv]
  generalize w.hom = z
  calc _ = 𝟙 _ ⊗≫ (δ.inv ▷ RS ≫ (k ≫ f) ◁ i.hom) ⊗≫ k ◁ z ▷ S ⊗≫
        ((k ≫ f) ◁ i.inv ≫ δ.hom ▷ RS) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((O ≫ P) ◁ i.hom ≫ δ.inv ▷ (R ≫ S)) ⊗≫ k ◁ z ▷ S ⊗≫
        (δ.hom ▷ (R ≫ S) ≫ (O ≫ P) ◁ i.inv) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange δ.inv, ← whisker_exchange δ.hom]
    _ = _ := by bicategory

/-- Without pairs nothing is put in. -/
theorem pull_run_nil {B : Type*} [Bicategory B] {Y X Z : B} {f : Y ⟶ X} (S : X ⟶ Z) (x : Aut f) :
    carryHom (whiskerLeftIso f (λ_ S).symm ≪≫ (α_ f (𝟙 X) S).symm).symm
        (afterHom (f ≫ 𝟙 X) S ((Move.mk (𝟙 Y) (λ_ f ≪≫ (ρ_ f).symm) :
          Move f (f ≫ 𝟙 X)).pull x)) = afterHom f S x :=
  Iso.ext (by simp)

/-- A move whose target is composed with a 1-cell, in front of a further one. -/
def Move.andAfter {B : Type*} [Bicategory B] {Y W X : B} {f : W ⟶ X} {g : Y ⟶ X} {P : X ⟶ X}
    (μ : Move f (g ≫ P)) {Z : B} (R : X ⟶ Z) : Move (f ≫ R) (g ≫ P ≫ R) :=
  ⟨μ.map, (α_ _ _ _).symm ≪≫ whiskerRightIso μ.iso R ≪≫ α_ _ _ _⟩

/-- Two composable 1-cells behind a letter, the letter carried by the second. -/
def Forest.consCarries {M : Type u} [Bicategory.{w, v} M] [Canon.SymmetricMonoidalBicategory M]
    {a X Y : M} {p : tensorObj a X ⟶ X} {F : X ⟶ X} (f : Y ⟶ X) (e : Forest.Carries p p F) :
    cons p (f ≫ F) ≅ cons p f ≫ F :=
  whiskerRightIso (Canon.SymmetricMonoidalBicategoryData.compTensorLeft a f F).symm p ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ e ≪≫ (α_ _ _ _).symm

/-- A respecting automorphism behind a letter is itself. -/
theorem Forest.carryHom_consCarries {M : Type u} [Bicategory.{w, v} M]
    [Canon.SymmetricMonoidalBicategory M] {a X Y : M} {p : tensorObj a X ⟶ X} {F : X ⟶ X}
    (f : Y ⟶ X) {e : Forest.Carries p p F} {φ : Aut F} (hφ : Forest.Respects φ e e) :
    carryHom (Forest.consCarries f e) (behindLetter p (f ≫ F) (beforeHom f F φ)) =
      beforeHom (cons p f) F φ := by
  refine Iso.ext ?_
  simp only [Forest.Respects, Canon.BicatSquare.IsNatural] at hφ
  have hn := Canon.HomFunctor.compTensorLeft_natural_right a f φ.hom
  replace hn : tensorHom₂ (𝟙 (𝟙 a)) (f ◁ φ.hom) ≫ (compTensorLeft a f F).inv =
      (compTensorLeft a f F).inv ≫ tensorHom (𝟙 a) f ◁ tensorHom₂ (𝟙 (𝟙 a)) φ.hom := by
    rw [Iso.comp_inv_eq, Category.assoc, hn, Iso.inv_hom_id_assoc]
  rw [carryHom_hom, Iso.inv_comp_eq]
  show tensorHom₂ (𝟙 (𝟙 a)) (f ◁ φ.hom) ▷ p ≫ (Forest.consCarries f e).hom =
    (Forest.consCarries f e).hom ≫ (tensorHom (𝟙 a) f ≫ p) ◁ φ.hom
  simp only [Forest.consCarries, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  rw [← comp_whiskerRight_assoc, hn, comp_whiskerRight_assoc]
  simp only [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc]
  erw [hφ]
  simp

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) (q : ℕ)

/-- A pair of the newest colour at the head of a row. -/
def pairFront (L : List PUnit.{u + 1}) :
    Move (row D.mul D.unit (0 : Fin (q + 1)) (PUnit.unit :: PUnit.unit :: L))
      (row D.mul D.unit (0 : Fin (q + 1)) L ≫ newestPair (D := D) q) :=
  ⟨coevHead (D.unit ≫ D.comul) (nest (letterValue D) L),
    Forest.pairCell (D.unit ≫ D.comul) 0 0 (constNest 0 L)⟩

/-- A move which puts in a pair, behind a further letter which passes the pair. -/
def pairPast {L L' : List PUnit.{u + 1}}
    (μ : Move (row D.mul D.unit (0 : Fin (q + 1)) L')
      (row D.mul D.unit (0 : Fin (q + 1)) L ≫ newestPair (D := D) q)) :
    Move (row D.mul D.unit (0 : Fin (q + 1)) (PUnit.unit :: L'))
      (row D.mul D.unit (0 : Fin (q + 1)) (PUnit.unit :: L) ≫ newestPair (D := D) q) :=
  ⟨tensorHom (𝟙 D.obj) μ.map,
    Forest.liftCellMap (L := L) (L' := L') (cs := constNest 0 L') (cs' := constNest 0 L)
      (0 : Fin (q + 1))
      (Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) 0 0 0) μ.iso⟩

/-- An automorphism in front of a pair, behind a further letter which passes the pair. -/
def letterPast (L : List PUnit.{u + 1}) :
    Aut (row D.mul D.unit (0 : Fin (q + 1)) L ≫ newestPair (D := D) q) →*
      Aut (row D.mul D.unit (0 : Fin (q + 1)) (PUnit.unit :: L) ≫ newestPair (D := D) q) :=
  (carryHom (Forest.consCarries (row D.mul D.unit (0 : Fin (q + 1)) L)
    (Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) 0 0 0))).comp
      (behindLetter (Forest.act D.mul (q + 1) 0) _)

/-- An automorphism of the torus, after the unit, on the pair of the newest colour. -/
def torusLoopHom : Aut (torus D) →* Aut (newestPair (D := D) q) :=
  (slotLoop D.assoc (D.unit ≫ D.comul) (0 : Fin (q + 1))).comp
    ((carryHom (α_ D.unit D.comul D.mul).symm).comp (beforeHom D.unit (torus D)))

/-- The pairs of the newest colour put in at a row of their ends and letters. -/
def pairsMove : (g : ℕ) → (L : List PUnit.{u + 1}) →
    Move (row D.mul D.unit (0 : Fin (q + 1)) (newestEnds q g L))
      (row D.mul D.unit (0 : Fin (q + 1)) L ≫ pairsRun D (loops q g))
  | 0, L => ⟨𝟙 (nest (letterValue D) L), λ_ _ ≪≫ (ρ_ _).symm⟩
  | g + 1, L => (pairsMove g (PUnit.unit :: PUnit.unit :: L)).comp
      ((pairFront D q L).andAfter (pairsRun D (loops q g)))

variable {D q}

/-- What is behind the further letter is carried as the move carries it. -/
theorem pull_pairPast {L L' : List PUnit.{u + 1}}
    (μ : Move (row D.mul D.unit (0 : Fin (q + 1)) L')
      (row D.mul D.unit (0 : Fin (q + 1)) L ≫ newestPair (D := D) q))
    (y : Aut (row D.mul D.unit (0 : Fin (q + 1)) L')) :
    (pairPast D q μ).pull (behindLetter (Forest.act D.mul (q + 1) 0) _ y) =
      letterPast D q L (μ.pull y) := by
  have e : ∀ z, (pairPast D q μ).pull z =
      carryHom (Forest.consCarries (row D.mul D.unit (0 : Fin (q + 1)) L)
        (Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) 0 0 0))
        ((μ.lift (p := Forest.act D.mul (q + 1) 0)).pull z) := fun z => by
    refine Iso.ext ?_
    simp [pairPast, Forest.liftCellMap, Forest.consCarries, Move.lift, comp_whiskerRight]
  exact (e _).trans (congrArg _ (Move.pull_lift μ y))

/-- An automorphism of the pair respecting the passing letter stays. -/
theorem letterPast_beforeHom (L : List PUnit.{u + 1}) {φ : Aut (newestPair (D := D) q)}
    (hφ : Forest.Respects φ (Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) 0 0 0)
      (Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) 0 0 0)) :
    letterPast D q L (beforeHom (row D.mul D.unit (0 : Fin (q + 1)) L) _ φ) =
      beforeHom (row D.mul D.unit (0 : Fin (q + 1)) (PUnit.unit :: L)) _ φ :=
  Forest.carryHom_consCarries _ hφ

/-- The ends of a component in front of a state through its pairs. -/
theorem endsMove_regroup (ps : List (Fin q × Fin q)) : ∀ (g : ℕ) (L : List PUnit.{u + 1})
    (x : Aut (row D.mul D.unit (0 : Fin (q + 1)) (newestEnds q g L))),
    (endsMove D (loops q g ++ olderPairs ps) (constNest (0 : Fin (q + 1)) L)).pull
        (regroup D ps g L (endsBehind D (olderPairs ps) _ x)) =
      carryHom (whiskerLeftIso _ (pairsRunAppend D (loops q g) (olderPairs ps)) ≪≫
          (α_ _ _ _).symm).symm
        (afterHom _ (pairsRun D (olderPairs ps)) ((pairsMove D q g L).pull x))
  | 0, L, x => by
    refine (endsMove_endsBehind (olderPairs ps) (constNest 0 L) x).trans ?_
    exact (pull_run_nil _ x).symm
  | g + 1, L, x => by
    refine (Move.pull_comp _ _ _).trans ((congrArg _ (endsMove_regroup ps g
      (PUnit.unit :: PUnit.unit :: L) x)).trans ?_)
    exact (pull_step_append _ _ _).trans (congrArg (fun w => carryHom _ (afterHom _ _ w))
      (Move.pull_comp (pairsMove D q g _) ((pairFront D q L).andAfter _) x).symm)

variable (D) in
/-- What carries the pairs of a component in front of a state to its surface. -/
def runFront (h : D.RigidityLaw) (g : ℕ) (ps : List (Fin q × Fin q)) :
    Aut (row D.mul D.unit (0 : Fin (q + 1)) ([] : List PUnit.{u + 1}) ≫ pairsRun D (loops q g)) →*
      Aut (surface D g ≫ (⟨q, PUnit.unit, ps⟩ : State.{u} []).value D) :=
  (carryHom (componentState D h g ⟨q, PUnit.unit, ps⟩)).comp ((carryHom (α_ _ _ _)).comp
    ((afterHom _ (Forest.dropAll D.counit (q + 1))).comp
      ((carryHom (whiskerLeftIso _ (pairsRunAppend D (loops q g) (olderPairs ps)) ≪≫
          (α_ _ _ _).symm).symm).comp (afterHom _ (pairsRun D (olderPairs ps))))))

/-- **The row of a component is read through its pairs.** -/
theorem componentFront_eq (h : D.RigidityLaw) (g : ℕ) (ps : List (Fin q × Fin q))
    (x : Aut (row D.mul D.unit (0 : Fin (q + 1)) (newestEnds q g ([] : List PUnit.{u + 1})))) :
    componentFront.{w, v, u₁, u} h q g ps x = runFront D h g ps ((pairsMove D q g []).pull x) := by
  exact congrArg (fun z => carryHom (componentState D h g ⟨q, PUnit.unit, ps⟩)
    (carryHom (α_ _ _ _) (afterHom _ (Forest.dropAll D.counit (q + 1)) z)))
      (endsMove_regroup ps g [] x)

end BordismPresentation.Push
