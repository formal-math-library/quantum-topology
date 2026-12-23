/-
The closed network of the generalised 15j symbol drawn with one crossing.
-/
import Canon.CraneYetter.FifteenJ
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.RibbonDual

/-!
# The closed network of the 15j symbol with one crossing

In the closed network of the 15j symbol the legs of the dumbbells stand where the source
prints them, and the strand of the triangle `123` passes over the dumbbell of the tetrahedron
`0134`. When every dumbbell begins and ends with the braidings of its legs, as the dumbbells
of a colouring do, the network is conjugate, by the half twist of the three strands
`X₀₁₂`, `X₀₂₃`, `X₀₃₄`, to a composite with the legs of every upper end exchanged and one
crossing, the braiding of `X₀₁₂` with `X₂₃₄`.

* `CraneYetter.reverseThree X Y Z`: the braiding that reverses the order of three objects,
  the half twist of three strands.
* `CraneYetter.networkMirror_eq`: for a ribbon structure the mirror image, a trace on the
  dual object, is the trace of the endomorphism whose dual it takes.
* `CraneYetter.network_eq_ribbonTrace`, `CraneYetter.networkMirror_eq_ribbonTrace`: the
  closed network and, for a ribbon structure, its mirror image as traces of the composites
  with one crossing.
-/

namespace CraneYetter

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex fifteenJ

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

section ReverseThree

/-- The braiding that reverses the order of three objects, the half twist of three strands:
the first passes over the second, then both pass over the third. -/
def reverseThree (X Y Z : C) : X ⊗ Y ⊗ Z ≅ Z ⊗ Y ⊗ X :=
  (α_ X Y Z).symm ≪≫ whiskerRightIso (β_ X Y) Z ≪≫ β_ (Y ⊗ X) Z

/-- The half twist of three strands in another order: the second passes over the third, then
the first passes over both. -/
theorem reverseThree_hom (X Y Z : C) :
    (reverseThree X Y Z).hom =
      X ◁ (β_ Y Z).hom ≫ (β_ X (Z ⊗ Y)).hom ≫ (α_ Z Y X).hom := by
  have ha : (β_ X Y).hom ▷ Z ≫ (β_ (Y ⊗ X) Z).hom =
      (β_ (X ⊗ Y) Z).hom ≫ Z ◁ (β_ X Y).hom :=
    BraidedCategory.braiding_naturality_left (β_ X Y).hom Z
  change (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (β_ (Y ⊗ X) Z).hom = _
  rw [ha, BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

variable {X₀₃₄ X₀₂₃ X₀₁₂ X₀₁₃ X₁₂₃ X₀₁₄ X₁₃₄ X₁₂₄ X₂₃₄ X₀₂₄ : C}

/-- A morphism that begins with the braiding of `X₀₁₂` with `X₀₂₃`, followed by the strand
`X₁₂₃` passing over `X₀₃₄` and by the braiding of `X₀₁₃` with `X₀₃₄`: the half twist of the
three strands comes first. -/
theorem reverseThree_hom_comp_whiskerLeft (a₄ : X₀₂₃ ⊗ X₀₁₂ ⟶ X₀₁₃ ⊗ X₁₂₃) :
    (α_ X₀₁₂ X₀₂₃ X₀₃₄).inv ≫ ((β_ X₀₁₂ X₀₂₃).hom ≫ a₄) ▷ X₀₃₄ ≫ (α_ X₀₁₃ X₁₂₃ X₀₃₄).hom ≫
        X₀₁₃ ◁ (β_ X₁₂₃ X₀₃₄).hom ≫ (α_ X₀₁₃ X₀₃₄ X₁₂₃).inv ≫ (β_ X₀₁₃ X₀₃₄).hom ▷ X₁₂₃ =
      (reverseThree X₀₁₂ X₀₂₃ X₀₃₄).hom ≫ X₀₃₄ ◁ a₄ ≫ (α_ X₀₃₄ X₀₁₃ X₁₂₃).inv := by
  have h := BraidedCategory.braiding_naturality_left a₄ X₀₃₄
  have e : (α_ X₀₁₃ X₁₂₃ X₀₃₄).hom ≫ X₀₁₃ ◁ (β_ X₁₂₃ X₀₃₄).hom ≫ (α_ X₀₁₃ X₀₃₄ X₁₂₃).inv ≫
      (β_ X₀₁₃ X₀₃₄).hom ▷ X₁₂₃ =
      (β_ (X₀₁₃ ⊗ X₁₂₃) X₀₃₄).hom ≫ (α_ X₀₃₄ X₀₁₃ X₁₂₃).inv := by
    rw [BraidedCategory.braiding_tensor_left_hom]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change _ = ((α_ X₀₁₂ X₀₂₃ X₀₃₄).inv ≫ (β_ X₀₁₂ X₀₂₃).hom ▷ X₀₃₄ ≫
    (β_ (X₀₂₃ ⊗ X₀₁₂) X₀₃₄).hom) ≫ _
  rw [comp_whiskerRight, Category.assoc, Category.assoc, e, reassoc_of% h]
  simp only [Category.assoc]

/-- Two morphisms that end with the inverses of the braidings of `X₀₁₂` with `X₀₂₄` and of
`X₀₂₃` with `X₀₃₄`, followed by the half twist: the braiding of `X₀₁₂` with `X₂₃₄` stands
between them. -/
theorem comp_reverseThree_hom {W : C} (e₃ : W ⟶ X₀₂₄ ⊗ X₀₁₂) (e₁ : X₀₂₄ ⊗ X₂₃₄ ⟶ X₀₃₄ ⊗ X₀₂₃) :
    (e₃ ≫ (β_ X₀₁₂ X₀₂₄).inv) ▷ X₂₃₄ ≫ (α_ X₀₁₂ X₀₂₄ X₂₃₄).hom ≫
        X₀₁₂ ◁ (e₁ ≫ (β_ X₀₂₃ X₀₃₄).inv) ≫ (reverseThree X₀₁₂ X₀₂₃ X₀₃₄).hom =
      e₃ ▷ X₂₃₄ ≫ (α_ X₀₂₄ X₀₁₂ X₂₃₄).hom ≫ X₀₂₄ ◁ (β_ X₀₁₂ X₂₃₄).hom ≫
        (α_ X₀₂₄ X₂₃₄ X₀₁₂).inv ≫ e₁ ▷ X₀₁₂ ≫ (α_ X₀₃₄ X₀₂₃ X₀₁₂).hom := by
  have hd := BraidedCategory.braiding_naturality_right X₀₁₂ e₁
  have he : (β_ X₀₁₂ X₀₂₄).inv ▷ X₂₃₄ ≫ (α_ X₀₁₂ X₀₂₄ X₂₃₄).hom ≫
      (β_ X₀₁₂ (X₀₂₄ ⊗ X₂₃₄)).hom =
      (α_ X₀₂₄ X₀₁₂ X₂₃₄).hom ≫ X₀₂₄ ◁ (β_ X₀₁₂ X₂₃₄).hom ≫ (α_ X₀₂₄ X₂₃₄ X₀₁₂).inv := by
    rw [BraidedCategory.braiding_tensor_right_hom]
    simp only [Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
      id_whiskerRight, Category.id_comp]
  rw [reverseThree_hom, comp_whiskerRight, whiskerLeft_comp]
  simp only [Category.assoc]
  rw [← whiskerLeft_comp_assoc X₀₁₂ (β_ X₀₂₃ X₀₃₄).inv, Iso.inv_hom_id, whiskerLeft_id,
    Category.id_comp, reassoc_of% hd, reassoc_of% he]

/-- The half twist followed by a morphism and by the inverse of the braiding of `X₀₁₂` with
`X₂₃₄`: two morphisms that begin with the braidings of `X₀₂₃` with `X₀₃₄` and of `X₀₁₂` with
`X₀₂₄`. -/
theorem reverseThree_hom_comp_whiskerRight {W : C} (a₁ : X₀₃₄ ⊗ X₀₂₃ ⟶ X₀₂₄ ⊗ X₂₃₄)
    (a₃ : X₀₂₄ ⊗ X₀₁₂ ⟶ W) :
    X₀₁₂ ◁ ((β_ X₀₂₃ X₀₃₄).hom ≫ a₁) ≫ (α_ X₀₁₂ X₀₂₄ X₂₃₄).inv ≫
        ((β_ X₀₁₂ X₀₂₄).hom ≫ a₃) ▷ X₂₃₄ =
      (reverseThree X₀₁₂ X₀₂₃ X₀₃₄).hom ≫ (α_ X₀₃₄ X₀₂₃ X₀₁₂).inv ≫ a₁ ▷ X₀₁₂ ≫
        (α_ X₀₂₄ X₂₃₄ X₀₁₂).hom ≫ X₀₂₄ ◁ (β_ X₀₁₂ X₂₃₄).inv ≫ (α_ X₀₂₄ X₀₁₂ X₂₃₄).inv ≫
        a₃ ▷ X₂₃₄ := by
  have hd := BraidedCategory.braiding_naturality_right X₀₁₂ a₁
  have he : (β_ X₀₁₂ (X₀₂₄ ⊗ X₂₃₄)).hom ≫ (α_ X₀₂₄ X₂₃₄ X₀₁₂).hom ≫
      X₀₂₄ ◁ (β_ X₀₁₂ X₂₃₄).inv ≫ (α_ X₀₂₄ X₀₁₂ X₂₃₄).inv =
      (α_ X₀₁₂ X₀₂₄ X₂₃₄).inv ≫ (β_ X₀₁₂ X₀₂₄).hom ▷ X₂₃₄ := by
    rw [BraidedCategory.braiding_tensor_right_hom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, Iso.hom_inv_id,
      whiskerLeft_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id]
  rw [reverseThree_hom, comp_whiskerRight, whiskerLeft_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← reassoc_of% hd, reassoc_of% he]

/-- Two morphisms that end with the inverses of the braidings of `X₀₁₃` with `X₀₃₄` and of
`X₀₁₂` with `X₀₂₃`, the strand `X₁₂₃` passing over `X₀₃₄` between them: the inverse of the
half twist comes last. -/
theorem comp_reverseThree_inv {W : C} (e₂ : W ⟶ X₀₃₄ ⊗ X₀₁₃) (e₄ : X₀₁₃ ⊗ X₁₂₃ ⟶ X₀₂₃ ⊗ X₀₁₂) :
    (e₂ ≫ (β_ X₀₁₃ X₀₃₄).inv) ▷ X₁₂₃ ≫ (α_ X₀₁₃ X₀₃₄ X₁₂₃).hom ≫
        X₀₁₃ ◁ (β_ X₁₂₃ X₀₃₄).inv ≫ (α_ X₀₁₃ X₁₂₃ X₀₃₄).inv ≫
        (e₄ ≫ (β_ X₀₁₂ X₀₂₃).inv) ▷ X₀₃₄ ≫ (α_ X₀₁₂ X₀₂₃ X₀₃₄).hom =
      e₂ ▷ X₁₂₃ ≫ (α_ X₀₃₄ X₀₁₃ X₁₂₃).hom ≫ X₀₃₄ ◁ e₄ ≫ (reverseThree X₀₁₂ X₀₂₃ X₀₃₄).inv := by
  have h := BraidedCategory.braiding_inv_naturality_right X₀₃₄ e₄
  have e : (β_ X₀₁₃ X₀₃₄).inv ▷ X₁₂₃ ≫ (α_ X₀₁₃ X₀₃₄ X₁₂₃).hom ≫
      X₀₁₃ ◁ (β_ X₁₂₃ X₀₃₄).inv ≫ (α_ X₀₁₃ X₁₂₃ X₀₃₄).inv =
      (α_ X₀₃₄ X₀₁₃ X₁₂₃).hom ≫ (β_ (X₀₁₃ ⊗ X₁₂₃) X₀₃₄).inv := by
    rw [BraidedCategory.braiding_tensor_left_inv]
    simp only [Iso.hom_inv_id_assoc]
  have hinv : (reverseThree X₀₁₂ X₀₂₃ X₀₃₄).inv =
      (β_ (X₀₂₃ ⊗ X₀₁₂) X₀₃₄).inv ≫ (β_ X₀₁₂ X₀₂₃).inv ▷ X₀₃₄ ≫ (α_ X₀₁₂ X₀₂₃ X₀₃₄).hom := by
    unfold reverseThree
    simp only [Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, Category.assoc]
  rw [hinv, comp_whiskerRight, comp_whiskerRight]
  simp only [Category.assoc]
  rw [reassoc_of% e, ← reassoc_of% h]

end ReverseThree

section Network

variable [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)
  {X₀₃₄ X₀₂₃ X₀₁₂ X₀₁₃ X₁₂₃ X₀₁₄ X₁₃₄ X₁₂₄ X₂₃₄ X₀₂₄ : C}

/-- The closed network of morphisms `u₄`, `u₂`, `u₀` that begin with the braidings of their
upper legs and of morphisms `d₃`, `d₁` of dual objects whose left mates end with the inverses
of the braidings of their lower legs: the trace of the composite, from `X₀₃₄ ⊗ X₀₂₃ ⊗ X₀₁₂`
to itself, of what remains of the five, `a₄`, `a₂`, `a₀`, `e₃`, `e₁`, with one crossing,
the braiding of `X₀₁₂` with `X₂₃₄`. -/
theorem network_eq_ribbonTrace (u₄ : X₀₁₂ ⊗ X₀₂₃ ⟶ X₀₁₃ ⊗ X₁₂₃)
    (u₂ : X₀₁₃ ⊗ X₀₃₄ ⟶ X₀₁₄ ⊗ X₁₃₄) (u₀ : X₁₂₃ ⊗ X₁₃₄ ⟶ X₁₂₄ ⊗ X₂₃₄)
    (d₃ : (X₀₁₂ ⊗ X₀₂₄)ᘁ ⟶ (X₀₁₄ ⊗ X₁₂₄)ᘁ) (d₁ : (X₀₂₃ ⊗ X₀₃₄)ᘁ ⟶ (X₀₂₄ ⊗ X₂₃₄)ᘁ)
    (a₄ : X₀₂₃ ⊗ X₀₁₂ ⟶ X₀₁₃ ⊗ X₁₂₃) (a₂ : X₀₃₄ ⊗ X₀₁₃ ⟶ X₀₁₄ ⊗ X₁₃₄)
    (a₀ : X₁₃₄ ⊗ X₁₂₃ ⟶ X₁₂₄ ⊗ X₂₃₄)
    (e₃ : X₀₁₄ ⊗ X₁₂₄ ⟶ X₀₂₄ ⊗ X₀₁₂) (e₁ : X₀₂₄ ⊗ X₂₃₄ ⟶ X₀₃₄ ⊗ X₀₂₃)
    (h₄ : u₄ = (β_ X₀₁₂ X₀₂₃).hom ≫ a₄) (h₂ : u₂ = (β_ X₀₁₃ X₀₃₄).hom ≫ a₂)
    (h₀ : u₀ = (β_ X₁₂₃ X₁₃₄).hom ≫ a₀)
    (h₃ : (ᘁd₃ : X₀₁₄ ⊗ X₁₂₄ ⟶ X₀₁₂ ⊗ X₀₂₄) = e₃ ≫ (β_ X₀₁₂ X₀₂₄).inv)
    (h₁ : (ᘁd₁ : X₀₂₄ ⊗ X₂₃₄ ⟶ X₀₂₃ ⊗ X₀₃₄) = e₁ ≫ (β_ X₀₂₃ X₀₃₄).inv) :
    network θ u₄ u₂ u₀ d₃ d₁ =
      ribbonTrace θ
        (X₀₃₄ ◁ a₄ ≫ (α_ X₀₃₄ X₀₁₃ X₁₂₃).inv ≫ a₂ ▷ X₁₂₃ ≫ (α_ X₀₁₄ X₁₃₄ X₁₂₃).hom ≫
          X₀₁₄ ◁ a₀ ≫ (α_ X₀₁₄ X₁₂₄ X₂₃₄).inv ≫ e₃ ▷ X₂₃₄ ≫ (α_ X₀₂₄ X₀₁₂ X₂₃₄).hom ≫
          X₀₂₄ ◁ (β_ X₀₁₂ X₂₃₄).hom ≫ (α_ X₀₂₄ X₂₃₄ X₀₁₂).inv ≫ e₁ ▷ X₀₁₂ ≫
          (α_ X₀₃₄ X₀₂₃ X₀₁₂).hom) := by
  subst h₄ h₂ h₀
  unfold network
  rw [h₃, h₁, comp_whiskerRight (β_ X₀₁₃ X₀₃₄).hom a₂ X₁₂₃]
  simp only [Category.assoc]
  rw [← whiskerLeft_comp_assoc X₀₁₄, Iso.inv_hom_id_assoc,
    reassoc_of% (reverseThree_hom_comp_whiskerLeft (X₀₃₄ := X₀₃₄) a₄),
    ribbonTrace_comm θ (reverseThree X₀₁₂ X₀₂₃ X₀₃₄).hom _]
  simp only [Category.assoc]
  rw [comp_reverseThree_hom]

/-- For a ribbon structure the mirror image of the closed network is the trace of the
endomorphism of `X₀₁₂ ⊗ X₀₂₃ ⊗ X₀₃₄` itself, without the dual: an endomorphism and its dual
have the same trace. -/
theorem networkMirror_eq (hθ : IsRibbon θ) (u₁ : X₀₂₃ ⊗ X₀₃₄ ⟶ X₀₂₄ ⊗ X₂₃₄)
    (u₃ : X₀₁₂ ⊗ X₀₂₄ ⟶ X₀₁₄ ⊗ X₁₂₄) (d₀ : (X₁₂₃ ⊗ X₁₃₄)ᘁ ⟶ (X₁₂₄ ⊗ X₂₃₄)ᘁ)
    (d₂ : (X₀₁₃ ⊗ X₀₃₄)ᘁ ⟶ (X₀₁₄ ⊗ X₁₃₄)ᘁ) (d₄ : (X₀₁₂ ⊗ X₀₂₃)ᘁ ⟶ (X₀₁₃ ⊗ X₁₂₃)ᘁ) :
    networkMirror θ u₁ u₃ d₀ d₂ d₄ =
      ribbonTrace θ
        (X₀₁₂ ◁ u₁ ≫ (α_ X₀₁₂ X₀₂₄ X₂₃₄).inv ≫ u₃ ▷ X₂₃₄ ≫ (α_ X₀₁₄ X₁₂₄ X₂₃₄).hom ≫
          X₀₁₄ ◁ (ᘁd₀) ≫ X₀₁₄ ◁ (β_ X₁₂₃ X₁₃₄).hom ≫ (α_ X₀₁₄ X₁₃₄ X₁₂₃).inv ≫
          (ᘁd₂) ▷ X₁₂₃ ≫ (α_ X₀₁₃ X₀₃₄ X₁₂₃).hom ≫ X₀₁₃ ◁ (β_ X₁₂₃ X₀₃₄).inv ≫
          (α_ X₀₁₃ X₁₂₃ X₀₃₄).inv ≫ (ᘁd₄) ▷ X₀₃₄ ≫ (α_ X₀₁₂ X₀₂₃ X₀₃₄).hom) :=
  ribbonTrace_rightAdjointMate hθ _

/-- For a ribbon structure, the mirror image of the closed network of morphisms `u₁`, `u₃`
that begin with the braidings of their upper legs and of morphisms `d₀`, `d₂`, `d₄` of dual
objects whose left mates end with the inverses of the braidings of their lower legs: the
trace of the composite, from `X₀₃₄ ⊗ X₀₂₃ ⊗ X₀₁₂` to itself, of what remains of the five,
`a₁`, `a₃`, `e₀`, `e₂`, `e₄`, with one crossing, the inverse of the braiding of `X₀₁₂` with
`X₂₃₄`. -/
theorem networkMirror_eq_ribbonTrace (hθ : IsRibbon θ) (u₁ : X₀₂₃ ⊗ X₀₃₄ ⟶ X₀₂₄ ⊗ X₂₃₄)
    (u₃ : X₀₁₂ ⊗ X₀₂₄ ⟶ X₀₁₄ ⊗ X₁₂₄) (d₀ : (X₁₂₃ ⊗ X₁₃₄)ᘁ ⟶ (X₁₂₄ ⊗ X₂₃₄)ᘁ)
    (d₂ : (X₀₁₃ ⊗ X₀₃₄)ᘁ ⟶ (X₀₁₄ ⊗ X₁₃₄)ᘁ) (d₄ : (X₀₁₂ ⊗ X₀₂₃)ᘁ ⟶ (X₀₁₃ ⊗ X₁₂₃)ᘁ)
    (a₁ : X₀₃₄ ⊗ X₀₂₃ ⟶ X₀₂₄ ⊗ X₂₃₄) (a₃ : X₀₂₄ ⊗ X₀₁₂ ⟶ X₀₁₄ ⊗ X₁₂₄)
    (e₀ : X₁₂₄ ⊗ X₂₃₄ ⟶ X₁₃₄ ⊗ X₁₂₃) (e₂ : X₀₁₄ ⊗ X₁₃₄ ⟶ X₀₃₄ ⊗ X₀₁₃)
    (e₄ : X₀₁₃ ⊗ X₁₂₃ ⟶ X₀₂₃ ⊗ X₀₁₂)
    (h₁ : u₁ = (β_ X₀₂₃ X₀₃₄).hom ≫ a₁) (h₃ : u₃ = (β_ X₀₁₂ X₀₂₄).hom ≫ a₃)
    (h₀ : (ᘁd₀ : X₁₂₄ ⊗ X₂₃₄ ⟶ X₁₂₃ ⊗ X₁₃₄) = e₀ ≫ (β_ X₁₂₃ X₁₃₄).inv)
    (h₂ : (ᘁd₂ : X₀₁₄ ⊗ X₁₃₄ ⟶ X₀₁₃ ⊗ X₀₃₄) = e₂ ≫ (β_ X₀₁₃ X₀₃₄).inv)
    (h₄ : (ᘁd₄ : X₀₁₃ ⊗ X₁₂₃ ⟶ X₀₁₂ ⊗ X₀₂₃) = e₄ ≫ (β_ X₀₁₂ X₀₂₃).inv) :
    networkMirror θ u₁ u₃ d₀ d₂ d₄ =
      ribbonTrace θ
        ((α_ X₀₃₄ X₀₂₃ X₀₁₂).inv ≫ a₁ ▷ X₀₁₂ ≫ (α_ X₀₂₄ X₂₃₄ X₀₁₂).hom ≫
          X₀₂₄ ◁ (β_ X₀₁₂ X₂₃₄).inv ≫ (α_ X₀₂₄ X₀₁₂ X₂₃₄).inv ≫ a₃ ▷ X₂₃₄ ≫
          (α_ X₀₁₄ X₁₂₄ X₂₃₄).hom ≫ X₀₁₄ ◁ e₀ ≫ (α_ X₀₁₄ X₁₃₄ X₁₂₃).inv ≫ e₂ ▷ X₁₂₃ ≫
          (α_ X₀₃₄ X₀₁₃ X₁₂₃).hom ≫ X₀₃₄ ◁ e₄) := by
  subst h₁ h₃
  rw [networkMirror_eq θ hθ, h₀, h₂, h₄,
    ← whiskerLeft_comp_assoc X₀₁₄ (e₀ ≫ (β_ X₁₂₃ X₁₃₄).inv), Category.assoc,
    Iso.inv_hom_id, Category.comp_id, reassoc_of% (reverseThree_hom_comp_whiskerRight a₁ a₃),
    comp_reverseThree_inv, ribbonTrace_comm θ (reverseThree X₀₁₂ X₀₂₃ X₀₃₄).hom _]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Network

end CraneYetter
