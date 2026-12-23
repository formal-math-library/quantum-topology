import Canon.Lemmas.Center.Coloop
import Canon.Lemmas.Center.Induction

/-!
# A loop around the induced object moves into the slots of the coend

Let `I = ⨁ᵢ Xᵢ' ⊗ P ⊗ Xᵢ` be the induced object of `P` with its half-braiding, and let
`iota Z Z' : Z' ⊗ P ⊗ Z ⟶ I` be its canonical morphisms.  The loop of a strand `S` around `I`
through a crossing `g : S ⊗ P ⟶ P ⊗ S`, applied to a morphism `P ⟶ I` that factors through
`iota Z Z'` by `c : P ⟶ Z' ⊗ P ⊗ Z`, factors through `iota (Z ⊗ S) (S' ⊗ Z')` by
`CenterInduction.slotStep S S' g c`: the strand `S` is absorbed by the slots of the coend.

* `CenterInduction.coloop_comp_iota`: the statement above.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace CenterInduction

section Slot

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] {k : Type*} [Field k] [Linear k C] [MonoidalLinear k C]
  [RigidCategory C] {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C)
  [∀ i, ExactPairing (X i) (X' i)] (P : C) [HasBiproduct (summand X X' P)]
  (h : IsSplitSemisimple k X)

/-- (SLOT) The loop of `S` through `g` around the induced object, applied to a morphism that
factors through the canonical morphism of `Z`, factors through the canonical morphism of
`Z ⊗ S`, by `slotStep`. -/
theorem coloop_comp_iota (S S' : C) [ExactPairing S S'] [ExactPairing S' S]
    (g : S ⊗ P ⟶ P ⊗ S) (Z Z' : C) [ExactPairing Z Z'] (c : P ⟶ Z' ⊗ P ⊗ Z) :
    (halfBraiding X' P h).coloop S S' g (c ≫ iota X' P h Z Z') =
      slotStep S S' g c ≫ iota X' P h (Z ⊗ S) (S' ⊗ Z') := by
  have hβ : ((halfBraiding X' P h).β S).hom = sigma X' P h S S' :=
    induction_β_hom X' P h S S'
  have hm : g ≫ (c ≫ iota X' P h Z Z') ▷ S ≫ ((halfBraiding X' P h).β S).hom =
      g ≫ c ▷ S ≫ pushR P S S' Z' Z S ≫ S ◁ iota X' P h (Z ⊗ S) (S' ⊗ Z') := by
    rw [hβ, comp_whiskerRight, Category.assoc, iota_whiskerRight_sigma, braidComp]
  rw [HalfBraiding.coloop, hm]
  dsimp only [Pivotal.leftPartialTrace, slotStep, pushR]
  calc
    _ = (λ_ P).inv ≫ η_ S' S ▷ P ≫ (α_ S' S P).hom ≫ S' ◁ (g ≫ c ▷ S) ⊗≫
          S' ◁ η_ S S' ▷ ((Z' ⊗ P ⊗ Z) ⊗ S) ⊗≫
          ((S' ⊗ S) ◁ iota X' P h (Z ⊗ S) (S' ⊗ Z') ≫ ε_ S S' ▷ indObj X X' P) ⊗≫ 𝟙 _ := by
      monoidal
    _ = (λ_ P).inv ≫ η_ S' S ▷ P ≫ (α_ S' S P).hom ≫ S' ◁ (g ≫ c ▷ S) ⊗≫
          S' ◁ η_ S S' ▷ ((Z' ⊗ P ⊗ Z) ⊗ S) ⊗≫
          (ε_ S S' ▷ ((S' ⊗ Z') ⊗ P ⊗ (Z ⊗ S)) ≫
            𝟙_ C ◁ iota X' P h (Z ⊗ S) (S' ⊗ Z')) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = (λ_ P).inv ≫ η_ S' S ▷ P ≫ (α_ S' S P).hom ≫ S' ◁ (g ≫ c ▷ S) ⊗≫
          (S' ◁ η_ S S' ⊗≫ ε_ S S' ▷ S') ▷ ((Z' ⊗ P ⊗ Z) ⊗ S) ⊗≫
          iota X' P h (Z ⊗ S) (S' ⊗ Z') := by
      monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']
      monoidal

end Slot

end CenterInduction
