import Canon.Lemmas.AGS.CharacterLoop

/-!
# Closing one of two strands

A map of two strands and an object becomes a map of one strand and the object when the other
strand is closed by the cup of a twist.  The inner strand is closed past the outer one
(`closeInner`), the outer strand directly (`closeOuter`).  Maps that do not touch the closed
strand pass out of both closings.

## Main definitions

* `DefectTQFT.strandTrace`: the closing of one strand beside an object.
* `DefectTQFT.closeInner`, `DefectTQFT.closeOuter`: the closings of one of two strands.

## Main results

* `DefectTQFT.quantumTrace_eq_twistedCup_comp`: a q-trace is the twisted cup
  followed by the matrix.
-/

open CategoryTheory MonoidalCategory CategoryTheory.BraidedCategory

namespace DefectTQFT

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  (θ : 𝟭 C ≅ 𝟭 C)

/-- The cup that a twist makes on the matrix units of an object. -/
def twistedCup (V : C) : 𝟙_ C ⟶ (Vᘁ : C) ⊗ V :=
  η_ V (Vᘁ : C) ≫ θ.hom.app V ▷ (Vᘁ : C) ≫ (β_ V (Vᘁ : C)).hom

/-- A quantum character is the twisted cup followed by the matrix. -/
theorem quantumTrace_eq_twistedCup_comp {A : C} (M : AGS.Monodromy A) (V : C) :
    AGS.quantumTrace θ M V = twistedCup θ V ≫ M V :=
  rfl

/-- The closing of the strand `V` of a map beside an object. -/
def strandTrace (V : C) {W W' : C} (h : V ⊗ W ⟶ V ⊗ W') : W ⟶ W' :=
  (λ_ W).inv ≫ twistedCup θ V ▷ W ≫ (α_ (Vᘁ : C) V W).hom ≫ dualEval V h

variable {U V W W' W'' : C}

/-- The closing of the inner strand `V`, past the outer strand `U`. -/
def closeInner (V : C) {U W W' : C} (G : U ⊗ (V ⊗ W) ⟶ U ⊗ (V ⊗ W')) : U ⊗ W ⟶ U ⊗ W' :=
  U ◁ ((λ_ W).inv ≫ twistedCup θ V ▷ W ≫ (α_ (Vᘁ : C) V W).hom) ≫ conjLeft (Vᘁ : C) G ≫
    U ◁ dualEval V (𝟙 (V ⊗ W'))

/-- The closing of the outer strand `U`. -/
def closeOuter (U : C) {V W W' : C} (G : U ⊗ (V ⊗ W) ⟶ U ⊗ (V ⊗ W')) : V ⊗ W ⟶ V ⊗ W' :=
  strandTrace θ U G

/-- A map that leaves the outer strand alone is closed to a closed strand. -/
theorem closeInner_whiskerLeft (h : V ⊗ W ⟶ V ⊗ W') :
    closeInner θ V (U ◁ h) = U ◁ strandTrace θ V h := by
  rw [closeInner, conjLeft_whiskerLeft, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp]
  simp only [strandTrace, Category.assoc]
  congr 4
  rw [whiskerLeft_dualEval, Category.comp_id]

/-- A map of the outer strand before the others leaves the closing of the inner one. -/
theorem closeInner_conjLeft_comp (k : U ⊗ W ⟶ U ⊗ W'')
    (G : U ⊗ (V ⊗ W'') ⟶ U ⊗ (V ⊗ W')) :
    closeInner θ V (conjLeft V k ≫ G) = k ≫ closeInner θ V G := by
  have hnat := conjLeft_naturality (𝟙_ C) (twistedCup θ V) k
  rw [conjLeft_unit, conjLeft_tensor] at hnat
  simp only [closeInner, MonoidalCategory.whiskerLeft_comp, Category.assoc, conjLeft_comp]
  have e : U ◁ twistedCup θ V ▷ W ≫ U ◁ (α_ (Vᘁ : C) V W).hom ≫
      conjLeft (Vᘁ : C) (conjLeft V k) =
      U ◁ (λ_ W).hom ≫ k ≫ U ◁ ((λ_ W'').inv ≫ twistedCup θ V ▷ W'' ≫
        (α_ (Vᘁ : C) V W'').hom) := by
    rw [← cancel_mono (U ◁ (α_ (Vᘁ : C) V W'').inv), Category.assoc, Category.assoc]
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, whiskerLeft_hom_inv,
      Category.comp_id]
    simpa only [Category.assoc] using hnat
  rw [reassoc_of% e]
  simp

/-- A map of the outer strand after the others leaves the closing of the inner one. -/
theorem closeInner_comp_conjLeft (G : U ⊗ (V ⊗ W) ⟶ U ⊗ (V ⊗ W''))
    (k : U ⊗ W'' ⟶ U ⊗ W') :
    closeInner θ V (G ≫ conjLeft V k) = closeInner θ V G ≫ k := by
  have hnat := conjLeft_naturality ((Vᘁ : C) ⊗ V) (ε_ V (Vᘁ : C)) k
  rw [conjLeft_unit, conjLeft_tensor] at hnat
  have hid : ∀ X : C, dualEval V (𝟙 (V ⊗ X)) =
      (α_ (Vᘁ : C) V X).inv ≫ ε_ V (Vᘁ : C) ▷ X ≫ (λ_ X).hom := fun X => by
    simp [dualEval_eq]
  have e : conjLeft (Vᘁ : C) (conjLeft V k) ≫ U ◁ dualEval V (𝟙 (V ⊗ W')) =
      U ◁ dualEval V (𝟙 (V ⊗ W'')) ≫ k := by
    rw [hid, hid]
    have h2 := congrArg (fun m => U ◁ (α_ (Vᘁ : C) V W'').inv ≫ m ≫ U ◁ (λ_ W').hom) hnat
    simp only [Category.assoc, whiskerLeft_inv_hom_assoc, whiskerLeft_inv_hom,
      Category.comp_id] at h2
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    exact h2.symm
  simp only [closeInner, conjLeft_comp, Category.assoc, e]

/-- A map of the inner strand beside the outer one leaves the closing of the outer one. -/
theorem closeOuter_whiskerLeft_comp (h : V ⊗ W ⟶ V ⊗ W'')
    (G : U ⊗ (V ⊗ W'') ⟶ U ⊗ (V ⊗ W')) :
    closeOuter θ U (U ◁ h ≫ G) = h ≫ closeOuter θ U G := by
  simp only [closeOuter, strandTrace, ← whiskerLeft_dualEval]
  rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ← leftUnitor_inv_naturality_assoc]

/-- A map of the inner strand after the outer one leaves the closing of the outer one. -/
theorem closeOuter_comp_whiskerLeft (G : U ⊗ (V ⊗ W) ⟶ U ⊗ (V ⊗ W''))
    (h : V ⊗ W'' ⟶ V ⊗ W') :
    closeOuter θ U (G ≫ U ◁ h) = closeOuter θ U G ≫ h := by
  simp only [closeOuter, strandTrace, Category.assoc, dualEval_comp]

/-- A strand closed past an object is the strand closed beside it. -/
theorem closeOuter_conjLeft (h : U ⊗ W ⟶ U ⊗ W') :
    closeOuter θ U (conjLeft V h) = V ◁ strandTrace θ U h := by
  have hn : twistedCup θ U ▷ V ≫ (β_ ((Uᘁ : C) ⊗ U) V).hom =
      (λ_ V).hom ≫ (ρ_ V).inv ≫ V ◁ twistedCup θ U := by
    rw [braiding_naturality_left, braiding_tensorUnit_left, Category.assoc]
  simp only [closeOuter, strandTrace]
  rw [dualEval_conjLeft]
  calc _ = 𝟙 _ ⊗≫ (twistedCup θ U ▷ V ≫ (β_ ((Uᘁ : C) ⊗ U) V).hom) ▷ W ⊗≫
        V ◁ ((α_ (Uᘁ : C) U W).hom ≫ dualEval U h) := by monoidal
    _ = _ := by rw [hn]; monoidal

end DefectTQFT
