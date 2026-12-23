/-
Normal forms of the composites in the relations of the anomaly-free modular presentation.
-/
import Canon.Lemmas.BordismPresentation.Model.Pivotality

/-!
# Normal forms of the composites of the relations

The bubble, the anomaly and the left zig-zag are rewritten as vertical composites of whiskered
generators and of explicit structure isomorphisms.  All coherence cells are gathered in those
isomorphisms, so in the bordism bicategory the handle attachments alternate with mapping
cylinders.

## Main definitions

* `BordismPresentation.Model.bubbleIso`: the isomorphism `Δ ≫ m ≅ Δ ≫ (1 ⊗ 1) ≫ m` of the bubble.
* `BordismPresentation.Model.sphereIso`: the isomorphism of the anomaly.

## Main results

* `bubble_eq`, `anomaly_eq`, `leftZigzag_eq`.
-/

universe w v u₁

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.Model

section Zigzag

variable {B : Type u₁} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- The left zig-zag as a composite of three cells. -/
theorem leftZigzag_eq (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    leftZigzag η ε = η ▷ f ≫ (α_ f g f).hom ≫ f ◁ ε := by
  dsimp only [leftZigzag, bicategoricalComp]
  bicategory

end Zigzag

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The isomorphism `Δ ≫ m ≅ Δ ≫ (1 ⊗ 1) ≫ m` of the bubble. -/
def bubbleIso :
    D.comul ≫ D.mul ≅ D.comul ≫ N.monoidal.tensorHom (𝟙 D.obj) (𝟙 D.obj) ≫ D.mul :=
  whiskerLeftIso D.comul
    ((λ_ D.mul).symm ≪≫ whiskerRightIso (N.monoidal.tensorIdIso D.obj D.obj).symm D.mul)

/-- The bubble opens by `ε†`, acts on the legs and closes by `ε`. -/
theorem bubble_eq (x y : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    D.bubble x y = D.epsilonDagger ≫ (bubbleIso D).hom ≫
      D.comul ◁ tensorMap₂ N.monoidal.tensor x y ▷ D.mul ≫ (bubbleIso D).inv ≫ D.epsilon := by
  simp only [ModularObjectData.bubble, bubbleIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, bicategoricalComp]
  bicategory

/-- The isomorphism `u ≫ e ≅ u ≫ 1 ≫ e` of the anomaly. -/
def sphereIso : D.unit ≫ D.counit ≅ D.unit ≫ 𝟙 D.obj ≫ D.counit :=
  whiskerLeftIso D.unit (λ_ D.counit).symm

/-- The anomaly is the bubble of a twist on the sphere, between the isomorphisms which insert
and remove the identity of the circle. -/
theorem anomaly_eq :
    D.anomaly = (sphereIso D).hom ≫
      D.unit ◁ D.bubble D.twist.hom (𝟙 (𝟙 D.obj)) ▷ D.counit ≫ (sphereIso D).inv := by
  simp only [ModularObjectData.anomaly, sphereIso, whiskerLeftIso_hom, whiskerLeftIso_inv,
    Iso.symm_hom, Iso.symm_inv, bicategoricalComp]
  bicategory

end BordismPresentation.Model
