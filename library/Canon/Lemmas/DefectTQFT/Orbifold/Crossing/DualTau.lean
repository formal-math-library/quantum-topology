/-
The crossings of a dual object.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.DualMates

/-!
# The crossings of a dual

For an object `X` of `C_A` the crossing of `Xᘁ` is the crossing back of `X` bent along the
duality.  It is linear for the dual actions.

## Main results

* `DefectTQFT.SpecialOrbifoldDatum.CrossingObject.dualBimodule`, `dualTau`.
* `CrossingObject.isCrossing_dualTau`.
-/

universe w v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Coaction

variable {A M N : C} [FrobeniusObj A]

/-- The form recovers an action from its coaction. -/
theorem coLeft_form (l : A ⊗ M ⟶ M) :
    A ◁ coLeft l ≫ (α_ A A M).inv ≫ (μ[A] ≫ ε[A]) ▷ M ≫ (λ_ M).hom = l := by
  simp only [coLeft]
  calc
    _ = 𝟙 _ ⊗≫ A ◁ (η[A] ≫ Δ[A]) ▷ M ⊗≫
        ((A ⊗ A) ◁ l ≫ (μ[A] ≫ ε[A]) ▷ M) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((ρ_ A).inv ≫ A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (μ[A] ≫ ε[A]) ▷ A ≫
          (λ_ A).hom) ▷ M ⊗≫ l := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [copairing_form_left]; monoidal

/-- A map of coactions is a map of actions. -/
theorem actLeft_comm_of_coLeft {l : A ⊗ M ⟶ M} {l' : A ⊗ N ⟶ N} {f : M ⟶ N}
    (h : f ≫ coLeft l' = coLeft l ≫ A ◁ f) : A ◁ f ≫ l' = l ≫ f := by
  conv_lhs => rw [← coLeft_form l']
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, h, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  conv_rhs => rw [← coLeft_form l]
  simp

/-- After a contraction the two inner coactions agree. -/
theorem contraction_coaction {r : M ⊗ A ⟶ M} {l : A ⊗ N ⟶ N}
    (mul_r : M ◁ μ[A] ≫ r = (α_ M A A).inv ≫ r ▷ A ≫ r)
    (mul_l : μ[A] ▷ N ≫ l = (α_ A A N).hom ≫ A ◁ l ≫ l) :
    contraction r l ≫ coRight r ▷ N ≫ (α_ M A N).hom = contraction r l ≫ M ◁ coLeft l := by
  conv_lhs => rw [← coLeft_contraction r l]
  conv_rhs => rw [← coRight_contraction r l]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, act_coRight mul_r, ← MonoidalCategory.whiskerLeft_comp,
    act_coLeft mul_l, ← coRight_contraction r μ[A], ← coLeft_contraction μ[A] l]
  calc
    _ = 𝟙 _ ⊗≫ (M ◁ coLeft l ≫ coRight r ▷ (A ⊗ N)) ⊗≫ M ◁ (μ[A] ▷ N) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

end Coaction

section Transpose

variable [RightRigidCategory C] {A B Q Q' X : C}

/-- A transpose followed by a bent map on the dual. -/
theorem transpose_bendOutput (f : Q ⊗ X ⟶ X ⊗ Q') (g : X ⟶ X ⊗ B) :
    transpose X (Xᘁ : C) f ≫ Q' ◁ bendOutput g =
      transpose X (Xᘁ : C) (Q ◁ g ≫ (α_ Q X B).inv ≫ f ▷ B ≫ (α_ X Q' B).hom) ≫
        (α_ Q' B (Xᘁ : C)).hom := by
  rw [← cancel_mono (α_ Q' B (Xᘁ : C)).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine transpose_hom_ext (X := X) ?_
  rw [transpose_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ transpose X (Xᘁ : C) f ▷ X ⊗≫
        Q' ◁ (bendOutput g ▷ X ≫ (α_ B (Xᘁ : C) X).hom ≫ B ◁ ε_ X (Xᘁ : C)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (transpose X (Xᘁ : C) f ▷ X ≫ (Q' ⊗ (Xᘁ : C)) ◁ g) ⊗≫
        Q' ◁ ε_ X (Xᘁ : C) ▷ B ⊗≫ 𝟙 _ := by
      rw [bendOutput_evaluation]; monoidal
    _ = 𝟙 _ ⊗≫ ((Xᘁ : C) ⊗ Q) ◁ g ⊗≫
        (transpose X (Xᘁ : C) f ▷ X ≫ (α_ Q' (Xᘁ : C) X).hom ≫ Q' ◁ ε_ X (Xᘁ : C)) ▷ B ⊗≫
          𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [transpose_evaluation]; monoidal

/-- A bent map on the dual followed by a transpose. -/
theorem bendOutput_transpose (f : Q ⊗ X ⟶ X ⊗ Q') (g : X ⟶ X ⊗ B) :
    bendOutput g ▷ Q ≫ (α_ B (Xᘁ : C) Q).hom ≫ B ◁ transpose X (Xᘁ : C) f =
      transpose X (Xᘁ : C) (f ≫ g ▷ Q' ≫ (α_ X B Q').hom) ≫ (α_ B Q' (Xᘁ : C)).hom := by
  rw [← cancel_mono (α_ B Q' (Xᘁ : C)).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine transpose_hom_ext (X := X) ?_
  rw [transpose_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ bendOutput g ▷ (Q ⊗ X) ⊗≫
        B ◁ (transpose X (Xᘁ : C) f ▷ X ≫ (α_ Q' (Xᘁ : C) X).hom ≫ Q' ◁ ε_ X (Xᘁ : C)) ⊗≫
          𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (bendOutput g ▷ (Q ⊗ X) ≫ (B ⊗ (Xᘁ : C)) ◁ f) ⊗≫
        B ◁ ε_ X (Xᘁ : C) ▷ Q' ⊗≫ 𝟙 _ := by
      rw [transpose_evaluation]; monoidal
    _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ f ⊗≫
        (bendOutput g ▷ X ≫ (α_ B (Xᘁ : C) X).hom ≫ B ◁ ε_ X (Xᘁ : C)) ▷ Q' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [bendOutput_evaluation]; monoidal

/-- A dual action before a transpose acts above the crossing. -/
theorem dualActLeft_transpose (f : Q ⊗ X ⟶ X ⊗ Q') (l : A ⊗ X ⟶ X) :
    dualActLeft l ▷ Q ≫ transpose X (Xᘁ : C) f =
      (α_ (Xᘁ : C) A Q).hom ≫
        transpose X (Xᘁ : C) ((α_ A Q X).hom ≫ A ◁ f ≫ (α_ A X Q').inv ≫ l ▷ Q') := by
  refine transpose_hom_ext (X := X) ?_
  simp only [comp_whiskerRight, Category.assoc]
  rw [transpose_evaluation, transpose_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ (dualActLeft l ▷ (Q ⊗ X) ≫ (Xᘁ : C) ◁ f) ⊗≫ ε_ X (Xᘁ : C) ▷ Q' ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ ((Xᘁ : C) ⊗ A) ◁ f ⊗≫
        (dualActLeft l ▷ X ≫ ε_ X (Xᘁ : C)) ▷ Q' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [dualActLeft_evaluation]; monoidal

/-- A dual action after a transpose acts below the crossing. -/
theorem transpose_dualActLeft (f : Q ⊗ X ⟶ X ⊗ Q') (l : A ⊗ X ⟶ X) :
    transpose X (Xᘁ : C) f ▷ A ≫ (α_ Q' (Xᘁ : C) A).hom ≫ Q' ◁ dualActLeft l =
      (α_ (Xᘁ : C) Q A).hom ≫ transpose X (Xᘁ : C) ((α_ Q A X).hom ≫ Q ◁ l ≫ f) := by
  refine transpose_hom_ext (X := X) ?_
  simp only [comp_whiskerRight, Category.assoc]
  rw [transpose_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ transpose X (Xᘁ : C) f ▷ (A ⊗ X) ⊗≫
        Q' ◁ (dualActLeft l ▷ X ≫ ε_ X (Xᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (transpose X (Xᘁ : C) f ▷ (A ⊗ X) ≫ (Q' ⊗ (Xᘁ : C)) ◁ l) ⊗≫
        Q' ◁ ε_ X (Xᘁ : C) ⊗≫ 𝟙 _ := by
      rw [dualActLeft_evaluation]; monoidal
    _ = 𝟙 _ ⊗≫ ((Xᘁ : C) ⊗ Q) ◁ l ⊗≫
        (transpose X (Xᘁ : C) f ▷ X ≫ (α_ Q' (Xᘁ : C) X).hom ≫ Q' ◁ ε_ X (Xᘁ : C)) ⊗≫
          𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [transpose_evaluation]; monoidal

end Transpose

variable [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

namespace SpecialOrbifoldDatum.CrossingObject

variable {D : SpecialOrbifoldDatum k θ} (X : D.CrossingObject) (i : Fin 2)

/-- The bimodule structure of a dual: the two dual actions. -/
def dualBimodule : BimoduleStructure D.A D.A (X.Xᘁ : C) where
  actLeft := dualActRight θ X.bimodule.actRight
  actRight := dualActLeft X.bimodule.actLeft
  one_actLeft := dualActRight_one D.isRibbon X.bimodule.actRight_one
  mul_actLeft := dualActRight_mul D.isRibbon X.bimodule.actRight_mul
  actRight_one := dualActLeft_one X.bimodule.one_actLeft
  actRight_mul := dualActLeft_mul X.bimodule.mul_actLeft
  actLeft_actRight := dualActRight_dualActLeft D.isRibbon X.bimodule.actLeft_actRight

/-- The crossing of a dual: the crossing back, bent along the duality. -/
def dualTau : (X.Xᘁ : C) ⊗ D.T ⟶ D.T ⊗ (X.Xᘁ : C) :=
  transpose X.X (X.Xᘁ : C) (X.tauBar i)

/-- The crossing of a dual absorbs the contraction below. -/
theorem contraction_dualTau :
    contraction (dualActLeft X.bimodule.actLeft) D.bimodule.actLeft ≫ X.dualTau i =
      X.dualTau i := by
  have h : coLeft D.bimodule.actLeft ▷ X.X ≫ (α_ D.A D.T X.X).hom ≫ D.A ◁ X.tauBar i ≫
      (α_ D.A X.X D.T).inv ≫ X.bimodule.actLeft ▷ D.T = X.tauBar i := by
    have e := X.tauBar_left i
    simp only [actFirstLeft, Category.assoc] at e
    rw [← e, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
      coLeft_act D.comul_mul D.bimodule.one_actLeft D.bimodule.mul_actLeft, id_whiskerRight,
      Category.id_comp]
  rw [← coLeft_contraction, dualTau, Category.assoc, Category.assoc, dualActLeft_transpose,
    Iso.inv_hom_id_assoc, ← transpose_whiskerRight, h]

/-- The crossing of a dual absorbs the contraction above. -/
theorem dualTau_contraction :
    X.dualTau i ≫ contraction (D.actAt i) (dualActRight θ X.bimodule.actRight) = X.dualTau i := by
  have h : D.T ◁ coRight X.bimodule.actRight ≫ (α_ D.T X.X D.A).inv ≫ X.tauBar i ▷ D.A ≫
      (α_ X.X D.T D.A).hom ≫ X.X ◁ D.actAt i = X.tauBar i := by
    have e := X.tauBar_right i
    simp only [actSecondRight, Category.assoc] at e
    rw [← e, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      coRight_act D.comul_mul X.bimodule.actRight_one X.bimodule.actRight_mul,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rw [← coLeft_contraction, dualTau, ← bendOutput_coRight D.isRibbon D.symmetric,
    ← Category.assoc, transpose_bendOutput, Category.assoc, Iso.hom_inv_id_assoc,
    ← transpose_whiskerLeft]
  simp only [Category.assoc]
  rw [h]

/-- The crossing of a dual is linear on the left. -/
theorem dualTau_left :
    actFirstLeft (dualActRight θ X.bimodule.actRight) D.T ≫ X.dualTau i =
      D.A ◁ X.dualTau i ≫ actFirstLeft D.bimodule.actLeft (X.Xᘁ : C) := by
  refine (actLeft_comm_of_coLeft ?_).symm
  rw [coLeft_actFirstLeft, coLeft_actFirstLeft, dualTau, Category.assoc,
    ← bendOutput_coRight D.isRibbon D.symmetric, bendOutput_transpose, ← Category.assoc,
    ← transpose_whiskerLeft, ← X.tauBar_contraction i, Category.assoc, Category.assoc,
    contraction_coaction X.bimodule.actRight_mul D.bimodule.mul_actLeft]

/-- The sheet crossed onto goes to the right action of the dual. -/
theorem dualTau_right :
    actSecondRight (D.actAt i) (X.Xᘁ : C) ≫ X.dualTau i =
      X.dualTau i ▷ D.A ≫ actSecondRight (dualActLeft X.bimodule.actLeft) D.T := by
  have e := X.tauBar_isBalanced i
  unfold IsBalancedPairing at e
  simp only [actSecondRight, dualTau, Category.assoc]
  rw [transpose_dualActLeft, ← transpose_whiskerRight, e]

/-- The other sheet stays on the line. -/
theorem dualTau_right_other :
    actSecondRight (D.actAt i.rev) (X.Xᘁ : C) ≫ X.dualTau i =
      X.dualTau i ▷ D.A ≫ actFirstRight (decide (i = 0)) (D.actAt i.rev) (X.Xᘁ : C) := by
  have hc : ∀ ov, transpose X.X (X.Xᘁ : C) (BraidedCategory.crossLeftwards ov D.A X.X).inv =
      (BraidedCategory.crossLeftwards ov D.A (X.Xᘁ : C)).hom := by
    intro ov
    cases ov
    · exact transpose_braiding_inv
    · exact transpose_braiding
  let c := BraidedCategory.crossLeftwards (decide (i = 0)) D.A X.X
  have h : crossPair (X.tauBar i) c.inv ≫ X.X ◁ D.actAt i.rev =
      D.actAt i.rev ▷ X.X ≫ X.tauBar i := by
    have e := X.tauBar_right_other i
    simp only [actFirstRight, actSecondRight, Category.assoc] at e
    simp only [crossPair, Category.assoc]
    rw [← e]
    simp [c]
  simp only [actSecondRight, dualTau, Category.assoc]
  rw [← transpose_whiskerRight, ← h, transpose_whiskerLeft, transpose_crossPair, hc]
  simp [crossPairBar, actFirstRight]

/-- The crossing of a dual is linear. -/
theorem isCrossing_dualTau : D.IsCrossing X.dualBimodule i (X.dualTau i) :=
  ⟨X.contraction_dualTau i, X.dualTau_contraction i, X.dualTau_left i, X.dualTau_right i,
    X.dualTau_right_other i⟩

end SpecialOrbifoldDatum.CrossingObject

end DefectTQFT

end
