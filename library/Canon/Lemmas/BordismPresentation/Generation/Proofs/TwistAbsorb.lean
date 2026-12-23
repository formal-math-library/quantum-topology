/-
Twists absorbed by the tube and by the bubble.
-/
import Canon.Lemmas.BordismPresentation.Model.Build
import Canon.Lemmas.BordismPresentation.Model.Proofs.Anomaly
import Canon.Lemmas.BordismPresentation.Model.Reduce

/-!
# Twists absorbed by handles

For an input of the circle the tube `μ` absorbs the twist of the circle on which it ends, as a
twist on a cup is trivial, and a bubble opened by `ε†` absorbs the twist of its first leg.

## Main results

* `BordismPresentation.Model.BuildInput.IsCircleInput.mu_comp_twist`: the tube.
* `BordismPresentation.Model.BuildInput.IsCircleInput.epsilonDagger_legTwist_epsilon`: the bubble.
-/

universe w v u₁

open CategoryTheory Bicategory
open BordismB Oriented Oriented.CobBicat

noncomputable section

namespace BordismPresentation

namespace Generation

/-- A 2-cell onto an identity, out of a composite which ends in `f`, absorbs a 2-cell of that
identity which is trivial after `f`. -/
theorem comp_eq_self_of_whiskerLeft_eq_id {B : Type u₁} [Bicategory.{w, v} B] {a b : B}
    {g : b ⟶ a} {f : a ⟶ b} (η : g ≫ f ⟶ 𝟙 b) {θ : 𝟙 b ⟶ 𝟙 b} (h : f ◁ θ = 𝟙 (f ≫ 𝟙 b)) :
    η ≫ θ = η := by
  calc η ≫ θ = (ρ_ (g ≫ f)).inv ≫ (η ▷ 𝟙 b ≫ 𝟙 b ◁ θ) ≫ (ρ_ (𝟙 b)).hom := by bicategory
    _ = (ρ_ (g ≫ f)).inv ≫ ((α_ g f (𝟙 b)).hom ≫ g ◁ (f ◁ θ) ≫ (α_ g f (𝟙 b)).inv ≫ η ▷ 𝟙 b) ≫
        (ρ_ (𝟙 b)).hom := by
      rw [← whisker_exchange]; bicategory
    _ = η := by rw [h]; bicategory

variable {B : Type u₁} [Bicategory.{w, v} B] {a b c d : B}

/-- A cell `x` of the identity of the seam of `f ≫ g`, whiskered into the composite. -/
abbrev seamCell (f : a ⟶ b) (x : 𝟙 b ⟶ 𝟙 b) (g : b ⟶ c) : f ≫ g ⟶ f ≫ g :=
  ((ρ_ f).inv ≫ f ◁ x ≫ (ρ_ f).hom) ▷ g

end Generation

namespace Model

open Generation

/-- The twists `x` of the first and `y` of the second leg of a handle `Δ ≫ m`. -/
abbrev legCell {N : SymMonBicat.{w, v, u₁}} (D : Bicategory.ModularObjectData N)
    (x y : 𝟙 D.obj ⟶ 𝟙 D.obj) : D.comul ≫ D.mul ⟶ D.comul ≫ D.mul :=
  (bubbleIso D).hom ≫ D.comul ◁ tensorMap₂ N.monoidal.tensor x y ▷ D.mul ≫ (bubbleIso D).inv

/-- Twists on the two legs are a seam cell of `Δ ≫ m`. -/
theorem legCell_eq_seamCell {N : SymMonBicat.{w, v, u₁}} (D : Bicategory.ModularObjectData N)
    (x y : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    legCell D x y = seamCell D.comul ((N.monoidal.tensorIdIso D.obj D.obj).inv ≫
      tensorMap₂ N.monoidal.tensor x y ≫ (N.monoidal.tensorIdIso D.obj D.obj).hom) D.mul := by
  simp only [legCell, seamCell, bubbleIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv]
  bicategory

namespace BuildInput.IsCircleInput

variable {I : BuildInput} (hI : I.IsCircleInput)
include hI

/-- The tube absorbs the twist of its circle. -/
theorem mu_comp_twist : I.data.mu ≫ I.data.twist.hom = I.data.mu :=
  comp_eq_self_of_whiskerLeft_eq_id _ hI.twistUnit

/-- The bubble absorbs the twist of its first leg. -/
theorem epsilonDagger_legTwist_epsilon :
    I.data.epsilonDagger ≫ legCell I.data I.data.twist.hom (𝟙 _) ≫ I.data.epsilon = 𝟙 _ := by
  refine Eq.trans ?_ hI.bubble_twist_id
  rw [bubble_eq]
  simp only [legCell, Category.assoc]

end BuildInput.IsCircleInput

end Model

end BordismPresentation
