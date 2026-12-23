/-
The tube operator of two slot steps has the trace of a loop around the dual object of the
Drinfeld centre.
-/
import Canon.Lemmas.DrinfeldCenter.ColoopEncircle

/-!
# The tube operator of two slot steps and the loop around the dual

Let `Y` be an object of the Drinfeld centre of a rigid pivotal monoidal category `C`, with
underlying object `B`, and let `L`, `P` be objects of `C` with a crossing `g : L ⊗ P ⟶ P ⊗ L`.
Two slot steps (`CenterInduction.slotStep`), of `L` through `g` and of `B` through the
half-braiding of `Y`, turn the morphism `P ⟶ 𝟙 ⊗ P ⊗ 𝟙` into a morphism
`P ⟶ (Bᘁ ⊗ (Lᘁ ⊗ 𝟙)) ⊗ P ⊗ ((𝟙 ⊗ L) ⊗ B)`, whose tube operator (`CenterInduction.tubeOp`) acts
on `Hom((𝟙 ⊗ L) ⊗ B, 𝟙)`.  Under the isomorphism `Hom(L, Bᘁ) ≅ Hom((𝟙 ⊗ L) ⊗ B, 𝟙)` that pairs
a morphism with `B`, this operator is the loop of `P` around the dual `Yᘁ` of `Y`
(`HalfBraiding.rcoloop`), so the two have the same trace.

* `CategoryTheory.HalfBraiding.rightPartialTrace_conj`: a loop closed on the right slides
  across an object with a half-braiding.
* `CategoryTheory.HalfBraiding.rightPartialTrace_comp_evaluation`: a loop around the dual,
  paired with the object, is a loop that crosses the object before the pairing.
* `CenterInduction.slotCrossing`: the crossing `Z ⊗ P ⟶ P ⊗ Z` attached to `c : P ⟶ Z' ⊗ P ⊗ Z`;
  `CenterInduction.tubeOp_eq_rightPartialTrace` writes the tube operator of `c` as a loop
  through it, and `CenterInduction.slotCrossing_slotStep` computes it after a slot step.
* `TensorCat.DrinfeldCenter.unitSlot`: the morphism `P ⟶ 𝟙 ⊗ P ⊗ 𝟙`.
* `TensorCat.DrinfeldCenter.tubeOp_slotStep_slotStep`: the tube operator of the two slot steps
  on a morphism `L ⟶ B'` paired with `B`, for a dual `B'` of `B` that carries the half-braiding
  of the dual.
* `TensorCat.DrinfeldCenter.trace_tubeEnd_slotStep_slotStep`: the equality of traces.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace CategoryTheory

namespace HalfBraiding

section Slide

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {B : C} (b : HalfBraiding B)

/-- A loop closed on the right slides across an object with a half-braiding: the partial trace
over `P` of a morphism `w : L ⊗ P ⟶ M ⊗ P` conjugated by the half-braiding of `B` at `P` is the
partial trace of `w`, whiskered by `B`. -/
theorem rightPartialTrace_conj (P P' : C) [ExactPairing P P'] [ExactPairing P' P] {L M : C}
    (w : L ⊗ P ⟶ M ⊗ P) :
    Pivotal.rightPartialTrace P P'
        ((α_ L B P).hom ≫ L ◁ (b.β P).hom ≫ (α_ L P B).inv ≫ w ▷ B ≫ (α_ M P B).hom ≫
          M ◁ (b.β P).inv ≫ (α_ M B P).inv) =
      Pivotal.rightPartialTrace P P' w ▷ B := by
  have n := b.naturality w
  rw [b.monoidal, b.monoidal] at n
  have key : (α_ L B P).hom ≫ L ◁ (b.β P).hom ≫ (α_ L P B).inv ≫ w ▷ B ≫ (α_ M P B).hom ≫
        M ◁ (b.β P).inv ≫ (α_ M B P).inv =
      (b.β L).inv ▷ P ≫ ((α_ B L P).hom ≫ B ◁ w ≫ (α_ B M P).inv) ≫ (b.β M).hom ▷ P := by
    calc
      _ = (b.β L).inv ▷ P ≫ (α_ B L P).hom ≫ (((α_ B L P).inv ≫ (b.β L).hom ▷ P ≫
            (α_ L B P).hom ≫ L ◁ (b.β P).hom ≫ (α_ L P B).inv) ≫ w ▷ B) ≫ (α_ M P B).hom ≫
              M ◁ (b.β P).inv ≫ (α_ M B P).inv := by
        simp
      _ = _ := by
        rw [← n]
        simp
  have n' := b.naturality (Pivotal.rightPartialTrace P P' w)
  rw [key, Pivotal.rightPartialTrace_comp_left, Pivotal.rightPartialTrace_comp_right,
    Pivotal.rightPartialTrace_whiskerLeft, n', Iso.inv_hom_id_assoc]

end Slide

section Dual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {B : C} (b : HalfBraiding B)
  (B' : C) [ExactPairing B B'] (b' : HalfBraiding B')
  (hb' : ∀ U : C, (b'.β U).hom = ExactPairing.rotate B B' (b.β U).inv)

include hb' in
/-- Let `B'` be a dual of `B` carrying the half-braiding of the dual: the inverse half-braiding
of `B` bent along the pairing.  For `h : L ⟶ B'` and a crossing `g : L ⊗ P ⟶ P ⊗ L`, the loop of
`P` around `B'` above `h`, closed on the right and then paired with `B`, is the loop of `P`
that crosses `B` by its half-braiding, crosses `L` through `g` and is closed after `h` has been
paired with `B`. -/
theorem rightPartialTrace_comp_evaluation (P P' : C) [ExactPairing P P'] [ExactPairing P' P]
    {L : C} (g : L ⊗ P ⟶ P ⊗ L) (h : L ⟶ B') :
    Pivotal.rightPartialTrace P P'
        ((α_ L B P).hom ≫ L ◁ (b.β P).hom ≫ (α_ L P B).inv ≫ g ▷ B ≫ (α_ P L B).hom ≫
          P ◁ (h ▷ B ≫ ε_ B B') ≫ (ρ_ P).hom ≫ (λ_ P).inv) =
      b'.rcoloop P P' g h ▷ B ≫ ε_ B B' := by
  have e := b.evaluation_comm B' P
  rw [← hb'] at e
  have e' : P ◁ ε_ B B' ≫ (ρ_ P).hom ≫ (λ_ P).inv =
      (α_ P B' B).inv ≫ (b'.β P).inv ▷ B ≫ (α_ B' P B).hom ≫ B' ◁ (b.β P).inv ≫
        (α_ B' B P).inv ≫ ε_ B B' ▷ P := by
    calc
      _ = (α_ P B' B).inv ≫ (b'.β P).inv ▷ B ≫ (α_ B' P B).hom ≫ B' ◁ (b.β P).inv ≫
            (α_ B' B P).inv ≫ (((α_ B' B P).hom ≫ B' ◁ (b.β P).hom ≫ (α_ B' P B).inv ≫
              (b'.β P).hom ▷ B ≫ (α_ P B' B).hom) ≫ P ◁ ε_ B B') ≫ (ρ_ P).hom ≫ (λ_ P).inv := by
        simp
      _ = _ := by
        rw [← e]
        simp
  have key : (α_ L B P).hom ≫ L ◁ (b.β P).hom ≫ (α_ L P B).inv ≫ g ▷ B ≫ (α_ P L B).hom ≫
        P ◁ (h ▷ B ≫ ε_ B B') ≫ (ρ_ P).hom ≫ (λ_ P).inv =
      ((α_ L B P).hom ≫ L ◁ (b.β P).hom ≫ (α_ L P B).inv ≫
        (g ≫ P ◁ h ≫ (b'.β P).inv) ▷ B ≫ (α_ B' P B).hom ≫ B' ◁ (b.β P).inv ≫
          (α_ B' B P).inv) ≫ ε_ B B' ▷ P := by
    rw [MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    rw [e']
    simp
  rw [key, Pivotal.rightPartialTrace_comp_right, b.rightPartialTrace_conj]
  rfl

end Dual

end HalfBraiding

end CategoryTheory

namespace CenterInduction

section Crossing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The crossing `Z ⊗ P ⟶ P ⊗ Z` attached to `c : P ⟶ Z' ⊗ P ⊗ Z`: the leg `Z'` of `c` is bent
down by the evaluation `Z ⊗ Z' ⟶ 𝟙`. -/
def slotCrossing (Z Z' : C) [ExactPairing Z' Z] {P : C} (c : P ⟶ Z' ⊗ P ⊗ Z) : Z ⊗ P ⟶ P ⊗ Z :=
  Z ◁ c ≫ (α_ Z Z' (P ⊗ Z)).inv ≫ ε_ Z' Z ▷ (P ⊗ Z) ≫ (λ_ (P ⊗ Z)).hom

/-- The tube operator of `c` is the loop of `P`, closed on the right, through the crossing
attached to `c`. -/
theorem tubeOp_eq_rightPartialTrace (Z Z' P P' : C) [ExactPairing Z' Z] [ExactPairing P P']
    [ExactPairing P' P] (c : P ⟶ Z' ⊗ P ⊗ Z) (γ : Z ⟶ 𝟙_ C) :
    tubeOp Z Z' P P' c γ =
      Pivotal.rightPartialTrace P P'
        (slotCrossing Z Z' c ≫ P ◁ γ ≫ (ρ_ P).hom ≫ (λ_ P).inv) := by
  dsimp only [tubeOp, slotCrossing, Pivotal.rightPartialTrace]
  monoidal

/-- The crossing attached to a slot step: the strand `S` crosses `P` through `g`, then `Z`
crosses `P` by the crossing attached to `c`. -/
theorem slotCrossing_slotStep (S S' : C) [ExactPairing S' S] {P Z Z' : C} [ExactPairing Z' Z]
    (g : S ⊗ P ⟶ P ⊗ S) (c : P ⟶ Z' ⊗ P ⊗ Z) :
    slotCrossing (Z ⊗ S) (S' ⊗ Z') (slotStep S S' g c) =
      (α_ Z S P).hom ≫ Z ◁ g ≫ (α_ Z P S).inv ≫ slotCrossing Z Z' c ▷ S ≫ (α_ P Z S).hom := by
  dsimp only [slotCrossing, slotStep]
  rw [ExactPairing.tensor_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ Z ◁ S ◁ η_ S' S ▷ P ⊗≫
          Z ◁ ((S ⊗ S') ◁ (g ≫ c ▷ S) ≫ ε_ S' S ▷ ((Z' ⊗ P ⊗ Z) ⊗ S)) ⊗≫
            ε_ Z' Z ▷ (P ⊗ Z ⊗ S) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ Z ◁ (S ◁ η_ S' S ⊗≫ ε_ S' S ▷ S) ▷ P ⊗≫ Z ◁ (g ≫ c ▷ S) ⊗≫
          ε_ Z' Z ▷ (P ⊗ Z ⊗ S) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal

end Crossing

end CenterInduction

namespace TensorCat

namespace DrinfeldCenter

section UnitSlot

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The morphism `P ⟶ 𝟙 ⊗ P ⊗ 𝟙` through which the unit of the induction is the canonical
morphism of the unit object. -/
def unitSlot (P : C) : P ⟶ 𝟙_ C ⊗ P ⊗ 𝟙_ C :=
  (λ_ P).inv ≫ 𝟙_ C ◁ (ρ_ P).inv

/-- The crossing attached to `unitSlot P` is the canonical isomorphism `𝟙 ⊗ P ≅ P ⊗ 𝟙`. -/
theorem slotCrossing_unitSlot (P : C) :
    CenterInduction.slotCrossing (𝟙_ C) (𝟙_ C) (unitSlot P) = (λ_ P).hom ≫ (ρ_ P).inv := by
  have hε : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
  dsimp only [CenterInduction.slotCrossing, unitSlot]
  rw [hε]
  monoidal

/-- The tube operator of two slot steps, at a morphism `(𝟙 ⊗ L) ⊗ B ⟶ 𝟙` that pairs
`h : L ⟶ B'` with `B`: it is the pairing with `B` of the loop of `P` around `B'` above `h`. -/
theorem tubeOp_slotStep_slotStep {B : C} (b : HalfBraiding B) (B' : C) [ExactPairing B B']
    [ExactPairing B' B] (b' : HalfBraiding B')
    (hb' : ∀ U : C, (b'.β U).hom = ExactPairing.rotate B B' (b.β U).inv) (L L' : C)
    [ExactPairing L' L] (P P' : C) [ExactPairing P P'] [ExactPairing P' P]
    (g : L ⊗ P ⟶ P ⊗ L) (h : L ⟶ B') :
    CenterInduction.tubeOp ((𝟙_ C ⊗ L) ⊗ B) (B' ⊗ (L' ⊗ 𝟙_ C)) P P'
        (CenterInduction.slotStep B B' (b.β P).hom
          (CenterInduction.slotStep L L' g (unitSlot P)))
        ((λ_ L).hom ▷ B ≫ h ▷ B ≫ ε_ B B') =
      (λ_ L).hom ▷ B ≫ b'.rcoloop P P' g h ▷ B ≫ ε_ B B' := by
  rw [CenterInduction.tubeOp_eq_rightPartialTrace, CenterInduction.slotCrossing_slotStep,
    CenterInduction.slotCrossing_slotStep, slotCrossing_unitSlot]
  have key : ((α_ (𝟙_ C ⊗ L) B P).hom ≫ (𝟙_ C ⊗ L) ◁ (b.β P).hom ≫ (α_ (𝟙_ C ⊗ L) P B).inv ≫
        ((α_ (𝟙_ C) L P).hom ≫ 𝟙_ C ◁ g ≫ (α_ (𝟙_ C) P L).inv ≫
          ((λ_ P).hom ≫ (ρ_ P).inv) ▷ L ≫ (α_ P (𝟙_ C) L).hom) ▷ B ≫
            (α_ P (𝟙_ C ⊗ L) B).hom) ≫
        P ◁ ((λ_ L).hom ▷ B ≫ h ▷ B ≫ ε_ B B') ≫ (ρ_ P).hom ≫ (λ_ P).inv =
      ((λ_ L).hom ▷ B) ▷ P ≫ (α_ L B P).hom ≫ L ◁ (b.β P).hom ≫ (α_ L P B).inv ≫ g ▷ B ≫
        (α_ P L B).hom ≫ P ◁ (h ▷ B ≫ ε_ B B') ≫ (ρ_ P).hom ≫ (λ_ P).inv := by
    monoidal
  rw [key, Pivotal.rightPartialTrace_comp_left, b.rightPartialTrace_comp_evaluation B' b' hb']

end UnitSlot

end DrinfeldCenter

end TensorCat

namespace TensorCat

namespace DrinfeldCenter

section Mate

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]

attribute [local instance] PivotalCategoryB.leftDualPairing

/-- For an object `Y` of the centre with underlying object `B`, objects `L`, `P` of `C`
and a crossing `g : L ⊗ P ⟶ P ⊗ L`: the tube operator of the two slot steps (`L` through `g`,
then `B` through the half-braiding of `Y`) on `Hom((𝟙 ⊗ L) ⊗ B, 𝟙)` has the same trace as the
loop of `P` through `g` around the dual of `Y` on `Hom(L, U Yᘁ)`. -/
theorem trace_tubeEnd_slotStep_slotStep (Y : DrinfeldCenter C) (L P : C)
    (g : L ⊗ P ⟶ P ⊗ L) :
    LinearMap.trace k (((𝟙_ C ⊗ L) ⊗ (forget C).obj Y) ⟶ 𝟙_ C)
        (CenterInduction.tubeEnd k ((𝟙_ C ⊗ L) ⊗ (forget C).obj Y)
          ((((forget C).obj Y)ᘁ : C) ⊗ ((Lᘁ : C) ⊗ 𝟙_ C)) P (Pᘁ : C)
          (CenterInduction.slotStep ((forget C).obj Y) (((forget C).obj Y)ᘁ : C)
            (halfBraiding Y P).hom
            (CenterInduction.slotStep L (Lᘁ : C) g (unitSlot P)))) =
      LinearMap.trace k (L ⟶ (forget C).obj (Yᘁ : DrinfeldCenter C))
        ((hb (Yᘁ : DrinfeldCenter C)).rcoloopEnd k P (Pᘁ : C) g) := by
  let E : (L ⟶ (forget C).obj (Yᘁ : DrinfeldCenter C)) ≃ₗ[k]
      ((𝟙_ C ⊗ L) ⊗ (forget C).obj Y ⟶ 𝟙_ C) :=
    (Linear.homCongr k (Iso.refl L) (λ_ (((forget C).obj Y)ᘁ : C)).symm).trans
      ((Semisimple.tensorRightHomLinearEquiv (k := k) L ((forget C).obj Y)
        (((forget C).obj Y)ᘁ : C) (𝟙_ C)).symm.trans
        (Linear.homCongr k (whiskerRightIso (λ_ L) ((forget C).obj Y)).symm (Iso.refl (𝟙_ C))))
  have hE : ∀ h : L ⟶ (forget C).obj (Yᘁ : DrinfeldCenter C),
      E h = (λ_ L).hom ▷ (forget C).obj Y ≫ h ▷ (forget C).obj Y ≫
        ε_ ((forget C).obj Y) (((forget C).obj Y)ᘁ : C) := by
    intro h
    change ((λ_ L).hom ▷ (forget C).obj Y ≫ (((𝟙 L ≫ h) ≫ (λ_ (((forget C).obj Y)ᘁ : C)).inv) ▷
      (forget C).obj Y ≫ (α_ _ _ _).hom ≫ 𝟙_ C ◁ ε_ ((forget C).obj Y) (((forget C).obj Y)ᘁ : C) ≫
        (ρ_ (𝟙_ C)).hom)) ≫ 𝟙 (𝟙_ C) = _
    monoidal
  have hconj : CenterInduction.tubeEnd k ((𝟙_ C ⊗ L) ⊗ (forget C).obj Y)
        ((((forget C).obj Y)ᘁ : C) ⊗ ((Lᘁ : C) ⊗ 𝟙_ C)) P (Pᘁ : C)
        (CenterInduction.slotStep ((forget C).obj Y) (((forget C).obj Y)ᘁ : C)
          (halfBraiding Y P).hom (CenterInduction.slotStep L (Lᘁ : C) g (unitSlot P))) =
      E.conj ((hb (Yᘁ : DrinfeldCenter C)).rcoloopEnd k P (Pᘁ : C) g) := by
    apply LinearMap.ext
    intro γ
    obtain ⟨h, rfl⟩ := E.surjective γ
    rw [LinearEquiv.conj_apply_apply, E.symm_apply_apply, hE, hE]
    exact tubeOp_slotStep_slotStep (hb Y) (((forget C).obj Y)ᘁ : C) (hb (Yᘁ : DrinfeldCenter C))
      (fun U => rfl) L (Lᘁ : C) P (Pᘁ : C) g h
  rw [hconj]
  exact LinearMap.trace_conj' _ E

end Mate

end DrinfeldCenter

end TensorCat
