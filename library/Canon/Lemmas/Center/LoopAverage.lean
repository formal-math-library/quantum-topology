import Canon.Lemmas.Center.TubeUnit
import Canon.Lemmas.Pivotal.Trace

/-!
# Loops around an induced object

In the setting of `Canon.Lemmas.Center.TubeUnit`, a strand `U` that passes from one side of an
object `A` with a half-braiding to the other and is closed around the unit of the induction is the
morphism of a cut net: that of the strand `U'` across the radius which crosses `A`.

## Main results

* `CenterInduction.rightPartialTrace_inductionUnit`: the closed strand as a cut net.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Semisimple

universe v u w

namespace CenterInduction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A strand created beside an object passes it by the half-braiding. -/
theorem coevaluation_halfBraiding {A : C} (b : HalfBraiding A) (U U' : C) [ExactPairing U U'] :
    (ρ_ A).inv ≫ A ◁ η_ U U' ≫ (α_ A U U').inv ≫ (b.β U).hom ▷ U' ≫ (α_ U A U').hom =
      (λ_ A).inv ≫ η_ U U' ▷ A ≫ (α_ U U' A).hom ≫ U ◁ (b.β U').inv := by
  have h1 := b.naturality (η_ U U')
  rw [HalfBraiding.monoidal, HalfBraiding.β_unit_hom] at h1
  have h2 : A ◁ η_ U U' ≫ (α_ A U U').inv ≫ (b.β U).hom ▷ U' ≫ (α_ U A U').hom ≫
      U ◁ (b.β U').hom = (ρ_ A).hom ≫ (λ_ A).inv ≫ η_ U U' ▷ A ≫ (α_ U U' A).hom := by
    rw [← cancel_mono (α_ U U' A).inv]
    simpa using h1
  rw [← cancel_mono (U ◁ (b.β U').hom)]
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.comp_id, h2, Iso.inv_hom_id_assoc]

variable [Preadditive C] [MonoidalPreadditive C]
variable {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]
variable {ι : Type w} {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
variable (h : IsSplitSemisimple k X) (V : C) [HasBiproduct (summand X X' V)]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A morphism before the morphism of a cut net is absorbed in the net. -/
theorem comp_tubeUnit {A B : C} (g : A ⟶ B) (Z Z' : C) [ExactPairing Z Z'] [ExactPairing Z' Z]
    (f : Z ⊗ B ⟶ V ⊗ Z) :
    g ≫ tubeUnit X' h Z Z' f = tubeUnit X' h Z Z' (Z ◁ g ≫ f) := by
  dsimp only [tubeUnit, tubeBend]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ g ≫ η_ Z' Z ▷ B) ⊗≫ Z' ◁ f ≫ iota X' V h Z Z' := by
      monoidal
    _ = _ := by
      rw [whisker_exchange]
      monoidal

variable [Fintype ι]

/-- The inverse half-braiding of the induced object after the unit of the induction. -/
theorem whiskerLeft_inductionUnit_tau (U₀ U : C) [ExactPairing U₀ U] :
    U ◁ inductionUnit X' V h ≫ tau X' V h U₀ U =
      (𝟙 _ ⊗≫ U ◁ V ◁ η_ U₀ U ⊗≫ 𝟙 _ : U ⊗ V ⟶ (U ⊗ V ⊗ U₀) ⊗ U) ≫ iota X' V h U₀ U ▷ U := by
  rw [inductionUnit, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, Category.assoc, whiskerLeft_iota_tau X' V h U₀ U (𝟙_ C) (𝟙_ C), braidInvComp,
    ← iota_leftUnitor X' h U₀ U, comp_whiskerRight]
  dsimp only [pushL, dmap]
  monoidal

/-- **A strand closed around the unit of the induction.** It passes `A` by the half-braiding of `A`
and the unit by that of the induced object, and is the morphism of the cut net whose strand across
the radius crosses `A`. -/
theorem rightPartialTrace_inductionUnit {A : C} (b : HalfBraiding A) (g : A ⟶ V) (U U' : C)
    [ExactPairing U U'] [ExactPairing U' U] :
    rightPartialTrace U U' ((b.β U).hom ≫ U ◁ (g ≫ inductionUnit X' V h) ≫ tau X' V h U' U) =
      tubeUnit X' h U' U ((b.β U').inv ≫ g ▷ U') := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_inductionUnit_tau]
  calc
    _ = (ρ_ A).inv ≫ A ◁ η_ U U' ≫ (α_ A U U').inv ≫ (b.β U).hom ▷ U' ⊗≫ (U ◁ g) ▷ U' ⊗≫
          U ◁ V ◁ (η_ U' U ▷ U') ⊗≫
          (iota X' V h U' U ▷ (U ⊗ U') ≫ indObj X X' V ◁ ε_ U' U) ⊗≫ 𝟙 _ := by
      dsimp only [rightPartialTrace]
      monoidal
    _ = (ρ_ A).inv ≫ A ◁ η_ U U' ≫ (α_ A U U').inv ≫ (b.β U).hom ▷ U' ⊗≫ (U ◁ g) ▷ U' ⊗≫
          U ◁ V ◁ (η_ U' U ▷ U' ⊗≫ U' ◁ ε_ U' U) ⊗≫ iota X' V h U' U := by
      rw [← whisker_exchange]
      monoidal
    _ = ((ρ_ A).inv ≫ A ◁ η_ U U' ≫ (α_ A U U').inv ≫ (b.β U).hom ▷ U' ≫ (α_ U A U').hom) ≫
          U ◁ g ▷ U' ≫ iota X' V h U' U := by
      rw [ExactPairing.evaluation_coevaluation'']
      monoidal
    _ = _ := by
      rw [coevaluation_halfBraiding]
      dsimp only [tubeUnit, tubeBend]
      simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]

end CenterInduction
