/-
Cut nets on the annulus as morphisms into the induced object of the Drinfeld centre.
-/
import Canon.Lemmas.Center.Induction

/-!
# Cut nets on the annulus and the induction to the Drinfeld centre

In the setting of `Canon.Lemmas.Center.Induction`, let `Z` be an object with a two-sided dual
`Z'` (pairings `(Z, Z')` and `(Z', Z)`). A cut net on the annulus with the strand `Z` across the
radius, a morphism `f : Z ⊗ V ⟶ W ⊗ Z`, gives a morphism

`CenterInduction.tubeUnit X' h Z Z' f : V ⟶ ⨁ᵢ X' i ⊗ W ⊗ X i`,

the strand `Z` being bent around to the left of `V` and the result being pushed into the
induced object by its canonical morphism at `Z`. Under the adjunction between the induction and
the forgetful functor of the Drinfeld centre this is a morphism of the centre from the induction
of `V` to the induction of `W`.

* `CenterInduction.tubeUnit_slide`: the morphism does not change when a morphism `φ` whose two
  mates agree is slid across the radius; in particular it does not depend on the two-sided dual,
  among duals for which the two mates of the identity agree.
* `CenterInduction.tubeUnit_unit`: the net of radial strands gives the unit of the induction.
* `CenterInduction.tubeUnit_comp_adjHom`: stacking two annuli corresponds to composition in
  the Drinfeld centre.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Semisimple

universe v u w

namespace CenterInduction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable [Preadditive C] [MonoidalPreadditive C]
variable {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]
variable {ι : Type w} {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
variable (h : IsSplitSemisimple k X)

section Def

variable {V W : C} [HasBiproduct (summand X X' W)]

/-- The strand `Z` of a cut net `f : Z ⊗ V ⟶ W ⊗ Z` bent around to the left of `V`, by the
coevaluation `𝟙 ⟶ Z' ⊗ Z`. -/
def tubeBend (Z Z' : C) [ExactPairing Z' Z] (f : Z ⊗ V ⟶ W ⊗ Z) : V ⟶ Z' ⊗ W ⊗ Z :=
  (λ_ V).inv ≫ η_ Z' Z ▷ V ≫ (α_ Z' Z V).hom ≫ Z' ◁ f

/-- The morphism from `V` to the induced object `⨁ᵢ X' i ⊗ W ⊗ X i` given by a cut net on the
annulus from `V` to `W` with the strand `Z` across the radius: the strand is bent around to the
left of `V` and the canonical morphism of the induced object at `Z` is applied. -/
noncomputable def tubeUnit (Z Z' : C) [ExactPairing Z Z'] [ExactPairing Z' Z]
    (f : Z ⊗ V ⟶ W ⊗ Z) : V ⟶ indObj X X' W :=
  tubeBend Z Z' f ≫ iota X' W h Z Z'

/-- The inverse of `tubeBend`: the strand `Z'` on the left of a morphism `g : V ⟶ Z' ⊗ W ⊗ Z`
is bent back by the evaluation `Z ⊗ Z' ⟶ 𝟙`. -/
def tubeUnbend (Z Z' : C) [ExactPairing Z' Z] (g : V ⟶ Z' ⊗ W ⊗ Z) : Z ⊗ V ⟶ W ⊗ Z :=
  Z ◁ g ≫ (α_ Z Z' (W ⊗ Z)).inv ≫ ε_ Z' Z ▷ (W ⊗ Z) ≫ (λ_ (W ⊗ Z)).hom

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Bending the strand of a cut net around and back gives the cut net. -/
theorem tubeUnbend_tubeBend (Z Z' : C) [ExactPairing Z' Z] (f : Z ⊗ V ⟶ W ⊗ Z) :
    tubeUnbend Z Z' (tubeBend Z Z' f) = f := by
  dsimp only [tubeUnbend, tubeBend]
  calc
    _ = 𝟙 _ ⊗≫ Z ◁ η_ Z' Z ▷ V ⊗≫ ((Z ⊗ Z') ◁ f ≫ ε_ Z' Z ▷ (W ⊗ Z)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (Z ◁ η_ Z' Z ⊗≫ ε_ Z' Z ▷ Z) ▷ V ⊗≫ f := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Bending the strand back and around again gives the morphism. -/
theorem tubeBend_tubeUnbend (Z Z' : C) [ExactPairing Z' Z] (g : V ⟶ Z' ⊗ W ⊗ Z) :
    tubeBend Z Z' (tubeUnbend Z Z' g) = g := by
  dsimp only [tubeUnbend, tubeBend]
  calc
    _ = 𝟙 _ ⊗≫ (η_ Z' Z ▷ V ≫ (Z' ⊗ Z) ◁ g) ⊗≫ Z' ◁ ε_ Z' Z ▷ (W ⊗ Z) ⊗≫ 𝟙 _ := by
      monoidal
    _ = g ⊗≫ (η_ Z' Z ▷ Z' ⊗≫ Z' ◁ ε_ Z' Z) ▷ (W ⊗ Z) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

omit [MonoidalLinear k C] in
/-- Bending the strand is additive in the cut net. -/
theorem tubeBend_add (Z Z' : C) [ExactPairing Z' Z]
    (f g : Z ⊗ V ⟶ W ⊗ Z) : tubeBend Z Z' (f + g) = tubeBend Z Z' f + tubeBend Z Z' g := by
  simp [tubeBend]

/-- Bending the strand commutes with scalars. -/
theorem tubeBend_smul (Z Z' : C) [ExactPairing Z' Z] (c : k) (f : Z ⊗ V ⟶ W ⊗ Z) :
    tubeBend Z Z' (c • f) = c • tubeBend Z Z' f := by
  simp [tubeBend]

omit [MonoidalLinear k C] in
/-- The morphism `tubeUnit` is additive in the cut net. -/
theorem tubeUnit_add (Z Z' : C) [ExactPairing Z Z'] [ExactPairing Z' Z] (f g : Z ⊗ V ⟶ W ⊗ Z) :
    tubeUnit X' h Z Z' (f + g) = tubeUnit X' h Z Z' f + tubeUnit X' h Z Z' g := by
  rw [tubeUnit, tubeUnit, tubeUnit, tubeBend_add, Preadditive.add_comp]

/-- The morphism `tubeUnit` commutes with scalars. -/
theorem tubeUnit_smul (Z Z' : C) [ExactPairing Z Z'] [ExactPairing Z' Z] (c : k)
    (f : Z ⊗ V ⟶ W ⊗ Z) : tubeUnit X' h Z Z' (c • f) = c • tubeUnit X' h Z Z' f := by
  rw [tubeUnit, tubeUnit, tubeBend_smul, Linear.smul_comp]

/-- **Slide invariance.** For a morphism `φ : A ⟶ B` whose two mates agree, the cut nets
`φ ▷ V ≫ f` with the strand `A` and `f ≫ W ◁ φ` with the strand `B` give the same morphism to
the induced object. -/
theorem tubeUnit_slide (A A' B B' : C) [ExactPairing A A'] [ExactPairing A' A]
    [ExactPairing B B'] [ExactPairing B' B] (φ : A ⟶ B) (hφ : MatesAgree A A' B B' φ)
    (f : B ⊗ V ⟶ W ⊗ A) :
    tubeUnit X' h A A' (φ ▷ V ≫ f) = tubeUnit X' h B B' (f ≫ W ◁ φ) := by
  have h1 := coevaluation_leftMate A A' B B' φ
  have h2 := iota_dinatural X' W h A A' B B' φ
  dsimp only [MatesAgree] at hφ
  rw [hφ] at h2
  dsimp only [dmap] at h2
  rw [MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id, Category.comp_id,
    id_whiskerRight, Category.id_comp] at h2
  dsimp only [tubeUnit, tubeBend]
  calc
    _ = (λ_ V).inv ≫ (η_ A' A ≫ A' ◁ φ) ▷ V ≫ (α_ A' B V).hom ≫ A' ◁ f ≫ iota X' W h A A' := by
      simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        associator_naturality_middle_assoc]
    _ = (λ_ V).inv ≫ η_ B' B ▷ V ≫ (α_ B' B V).hom ≫ B' ◁ f ≫
          leftMate A A' B B' φ ▷ (W ⊗ A) ≫ iota X' W h A A' := by
      rw [← h1]
      simp only [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc]
      rw [← whisker_exchange_assoc]
    _ = _ := by
      rw [h2]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

end Def

section Unit

variable (V : C) [HasBiproduct (summand X X' V)]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The cut net of radial strands, with the unit object across the radius, gives the unit of
the induction. -/
theorem tubeUnit_unit :
    tubeUnit X' h (𝟙_ C) (𝟙_ C) ((λ_ V).hom ≫ (ρ_ V).inv) = inductionUnit X' V h := by
  have hη : η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv := rfl
  dsimp only [tubeUnit, tubeBend, inductionUnit]
  rw [hη]
  simp only [← Category.assoc]
  congr 1
  monoidal

end Unit

section Comp

variable [Fintype ι] [RigidCategory C] {U V W : C} [HasBiproduct (summand X X' V)]
  [HasBiproduct (summand X X' W)]

/-- **Stacking is composition.** Let `f : Z ⊗ U ⟶ V ⊗ Z` and `g : Y ⊗ V ⟶ W ⊗ Y` be cut nets.
The morphism from `U` to the induced object of `V` given by `f`, followed by the morphism of
induced objects that corresponds to `g` under the adjunction, is the morphism given by the
stacked net, with the strand `Y ⊗ Z` across the radius and the tensor pairings. -/
theorem tubeUnit_comp_adjHom (Z Z' Y Y' : C) [ExactPairing Z Z'] [ExactPairing Z' Z]
    [ExactPairing Y Y'] [ExactPairing Y' Y] (f : Z ⊗ U ⟶ V ⊗ Z) (g : Y ⊗ V ⟶ W ⊗ Y) :
    tubeUnit X' h Z Z' f ≫ adjHom X' V (halfBraiding X' W h) (tubeUnit X' h Y Y' g) =
      tubeUnit X' h (Y ⊗ Z) (Z' ⊗ Y')
        ((α_ Y Z U).hom ≫ Y ◁ f ≫ (α_ Y V Z).inv ≫ g ▷ Z ≫ (α_ W Y Z).hom) := by
  have hβ : ((halfBraiding X' W h).β Z).hom = sigma X' W h Z Z' :=
    induction_β_hom X' W h Z Z'
  rw [tubeUnit, Category.assoc, iota_adjHom X' h (halfBraiding X' W h) _ Z Z']
  dsimp only [adjComp]
  rw [hβ, tubeUnit, comp_whiskerRight, Category.assoc,
    iota_whiskerRight_sigma X' W h Z Z' Y Y', braidComp]
  dsimp only [tubeUnit, tubeBend, pushR]
  rw [ExactPairing.tensor_coevaluation]
  calc
    _ = 𝟙 _ ⊗≫ η_ Z' Z ▷ U ⊗≫ Z' ◁ f ⊗≫ Z' ◁ (η_ Y' Y ▷ V) ▷ Z ⊗≫ Z' ◁ (Y' ◁ g) ▷ Z ⊗≫
          Z' ◁ η_ Z Z' ▷ ((Y' ⊗ W ⊗ Y) ⊗ Z) ⊗≫
          ((Z' ⊗ Z) ◁ iota X' W h (Y ⊗ Z) (Z' ⊗ Y') ≫ ε_ Z Z' ▷ indObj X X' W) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ η_ Z' Z ▷ U ⊗≫ Z' ◁ f ⊗≫ Z' ◁ (η_ Y' Y ▷ V) ▷ Z ⊗≫ Z' ◁ (Y' ◁ g) ▷ Z ⊗≫
          (Z' ◁ η_ Z Z' ⊗≫ ε_ Z Z' ▷ Z') ▷ ((Y' ⊗ W ⊗ Y) ⊗ Z) ⊗≫
          iota X' W h (Y ⊗ Z) (Z' ⊗ Y') := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ η_ Z' Z ▷ U ⊗≫ Z' ◁ (𝟙_ C ◁ f ≫ η_ Y' Y ▷ (V ⊗ Z)) ⊗≫ Z' ◁ (Y' ◁ g) ▷ Z ⊗≫
          iota X' W h (Y ⊗ Z) (Z' ⊗ Y') := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal
    _ = _ := by
      rw [whisker_exchange]; monoidal

end Comp

end CenterInduction
