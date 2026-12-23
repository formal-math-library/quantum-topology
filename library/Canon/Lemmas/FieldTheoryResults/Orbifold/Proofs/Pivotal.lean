/-
The pivotal structure of `C_A`.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DoubleDual
import Canon.TensorCat.PivotalTwist
import Canon.Lemmas.TensorCat.PivotalTwistBalanced

/-!
# The pivotal structure and the twist of `C_A`

The isomorphisms `u ∘ θ` between objects of `C_A` and their double duals are natural and
compatible with the product over `A`: they are a pivotal structure, and so the braided category
`C_A` gets a twist.

## Main definitions

* `FieldTheoryResults.Orbifold.pivotalCategory`: the pivotal structure.
* `FieldTheoryResults.Orbifold.orbifoldTwist D`: its twist.

## Main results

* `FieldTheoryResults.Orbifold.rightAdjointMate_fst`: mates are computed in `C`.
* `FieldTheoryResults.Orbifold.pairProj_rightDualTensorIso_inv`, `rightDualTensorIso_hom_fst`: the
  comparisons of duals of products.
* `FieldTheoryResults.Orbifold.isTwist_orbifoldTwist`.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory Pivotal DefectTQFT
  SpecialOrbifoldDatum SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ}


/-- The cap followed by the weight and the counit is the evaluation after the inner weight. -/
theorem capLeft_counit (X : D.CrossingObject) :
    X.capLeft ≫ D.psi.hom ≫ ε[D.A] =
      (X.Xᘁ : C) ◁ X.leftWeight.hom ≫ ε_ X.X (X.Xᘁ : C) := by
  rw [capLeft_eq_capLine]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  unfold capLine coRight
  simp only [Category.assoc]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc]
  congr 1
  calc
    _ = 𝟙 _ ⊗≫ (X.Xᘁ : C) ◁ X.X ◁ (η[D.A] ≫ Δ[D.A]) ⊗≫
        (X.Xᘁ : C) ◁ (X.bimodule.actRight ▷ D.A ≫ X.X ◁ ε[D.A]) ⊗≫
          ε_ X.X (X.Xᘁ : C) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (X.Xᘁ : C) ◁ (X.X ◁ (η[D.A] ≫ (Δ[D.A] ≫ D.A ◁ ε[D.A]))) ⊗≫
        (X.Xᘁ : C) ◁ X.bimodule.actRight ⊗≫ ε_ X.X (X.Xᘁ : C) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (X.Xᘁ : C) ◁ ((ρ_ X.X).inv ≫ X.X ◁ η[D.A] ≫ X.bimodule.actRight) ⊗≫
          ε_ X.X (X.Xᘁ : C) ⊗≫ 𝟙 _ := by
      rw [ComonObj.comul_counit]; monoidal
    _ = _ := by rw [X.bimodule.actRight_one, Iso.inv_hom_id]; monoidal

/-- Maps into the underlying dual agree when their pairings by the cap agree. -/
theorem capLeft_hom_ext (X : D.CrossingObject) {Z : C} {g g' : Z ⟶ (X.Xᘁ : C)}
    (h : g ▷ X.X ≫ X.capLeft = g' ▷ X.X ≫ X.capLeft) : g = g' := by
  refine evaluation_hom_ext ((cancel_epi (Z ◁ X.leftWeight.hom)).1 ?_)
  rw [whisker_exchange_assoc, whisker_exchange_assoc, ← capLeft_counit, reassoc_of% h]


/-- The cap is natural: a map of objects slides through it as its mate. -/
theorem rightAdjointMate_capLeft {X Y : D.CrossingObject} (f : X ⟶ Y) :
    (f.1)ᘁ ▷ X.X ≫ X.capLeft = (Y.Xᘁ : C) ◁ f.1 ≫ Y.capLeft := by
  have hw : f.1 ≫ Y.leftWeight.hom = X.leftWeight.hom ≫ f.1 :=
    (actLeftBy_naturality f.2.1 D.psi.hom).symm
  rw [capLeft_eq_capLine, capLeft_eq_capLine, ← whisker_exchange_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hw, MonoidalCategory.whiskerLeft_comp_assoc]
  congr 1
  unfold capLine
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, coRight_natural f.2.2.1,
    MonoidalCategory.whiskerLeft_comp_assoc, ← whisker_exchange_assoc]
  congr 1
  rw [associator_inv_naturality_left_assoc, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, rightAdjointMate_comp_evaluation]

section Category

variable [IsIdempotentComplete C]

attribute [local instance] monoidalCategory rightRigidCategory

/-- The mate of a morphism of `C_A` has the mate in `C` as underlying map. -/
theorem rightAdjointMate_fst {X Y : D.CrossingObject} (f : X ⟶ Y) :
    (rightAdjointMate f).1 = (f.1)ᘁ := by
  refine capLeft_hom_ext X ?_
  have h := congrArg (fun g => pairProj Y.dualObject X ≫ g.1)
    (rightAdjointMate_comp_evaluation f)
  simp only [comp_fst] at h
  erw [pairProj_whiskerRight_assoc, pairProj_whiskerLeft_assoc, map_evaluation X,
    map_evaluation Y] at h
  exact h.trans (rightAdjointMate_capLeft f).symm

end Category


/-- The evaluation of a product of pairings, bracketed. -/
theorem tensor_evaluation_eq {E : Type*} [Category E] [MonoidalCategory E] {X X' Y Y' : E}
    [ExactPairing X X'] [ExactPairing Y Y'] :
    ε_ (X ⊗ Y) (Y' ⊗ X') = (α_ Y' X' (X ⊗ Y)).hom ≫
      Y' ◁ ((α_ X' X Y).inv ≫ ε_ X X' ▷ Y ≫ (λ_ Y).hom) ≫ ε_ Y Y' := by
  rw [ExactPairing.tensor_evaluation]
  monoidal

section Nested

variable [IsIdempotentComplete C] (X Y : D.CrossingObject)

attribute [local instance] monoidalCategory rightRigidCategory

/-- Through the forgetful functor the evaluation of a product of duals nests the two caps. -/
theorem map_nested_evaluation :
    (pairProj Y.dualObject X.dualObject) ▷ (X.X ⊗ Y.X) ≫
        (pairObject Y.dualObject X.dualObject).X ◁ pairProj X Y ≫
          pairProj (pairObject Y.dualObject X.dualObject) (pairObject X Y) ≫
            (ε_ (X ⊗ Y) ((Yᘁ : D.CrossingObject) ⊗ (Xᘁ : D.CrossingObject))).1 =
      (α_ (Y.Xᘁ : C) (X.Xᘁ : C) (X.X ⊗ Y.X)).hom ≫
        (Y.Xᘁ : C) ◁ ((α_ (X.Xᘁ : C) X.X Y.X).inv ≫ X.capLeft ▷ Y.X ≫ Y.bimodule.actLeft) ≫
          Y.capLeft := by
  rw [tensor_evaluation_eq]
  simp only [comp_fst]
  erw [← whisker_exchange_assoc, pairProj_associator_assoc, pairProj_whiskerLeft_assoc,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, map_evaluation Y]
  congr 1
  congr 2
  simp only [comp_fst, Category.assoc]
  erw [reassoc_of% pairProj_associator_inv X.dualObject X Y, pairProj_whiskerRight_assoc,
    ← comp_whiskerRight_assoc, map_evaluation X, pairProj_leftUnitor]
  rfl

end Nested


section Dual

variable [IsIdempotentComplete C] (X Y : D.CrossingObject)

/-- The cap of a product, on the pair. -/
theorem whiskerLeft_pairProj_capLeft :
    ((pairObject X Y).Xᘁ : C) ◁ pairProj X Y ≫ (pairObject X Y).capLeft =
      (pairProj X Y)ᘁ ▷ (X.X ⊗ Y.X) ≫
        ((X.X ⊗ Y.X)ᘁ : C) ◁ (X.leftWeight.hom ▷ Y.X ≫ X.X ◁ coRight Y.bimodule.actRight ≫
          (α_ X.X Y.X D.A).inv) ≫ (α_ ((X.X ⊗ Y.X)ᘁ : C) (X.X ⊗ Y.X) D.A).inv ≫
            ε_ (X.X ⊗ Y.X) ((X.X ⊗ Y.X)ᘁ : C) ▷ D.A ≫ (λ_ D.A).hom ≫ D.psi.inv := by
  have hw : pairProj X Y ≫ (pairObject X Y).leftWeight.hom =
      X.leftWeight.hom ▷ Y.X ≫ pairProj X Y := by
    have e := actLeftBy_naturality (pairProj_left X Y) D.psi.hom
    rw [actLeftBy_actFirstLeft] at e
    exact e.symm
  have hc := coRight_natural (pairProj_right X Y)
  rw [coRight_actSecondRight, Category.assoc] at hc
  rw [capLeft_eq_capLine, ← MonoidalCategory.whiskerLeft_comp_assoc, hw,
    MonoidalCategory.whiskerLeft_comp_assoc]
  unfold capLine
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc ((pairObject X Y).Xᘁ : C) (pairProj X Y), hc,
    ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, rightAdjointMate_comp_evaluation,
    comp_whiskerRight_assoc]
  simp only [← whiskerLeft_comp_assoc, ← whisker_exchange_assoc]

end Dual


/-- The inverse comparison of duals of a product pairs as the product of pairings. -/
theorem rightDualTensorIso_inv_evaluation {E : Type*} [Category E] [MonoidalCategory E]
    (X Y : E) [HasRightDual X] [HasRightDual Y] [HasRightDual (X ⊗ Y)] :
    (rightDualTensorIso X Y).inv ▷ (X ⊗ Y) ≫ ε_ (X ⊗ Y) ((X ⊗ Y)ᘁ : E) =
      ε_ (X ⊗ Y) ((Yᘁ : E) ⊗ (Xᘁ : E)) := by
  have h := @rightAdjointMate_comp_evaluation E _ _ (X ⊗ Y) (X ⊗ Y) inferInstance
    ⟨(Yᘁ : E) ⊗ (Xᘁ : E)⟩ (𝟙 _)
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
  exact h

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A twist composed with the Drinfeld morphism on a direct summand of a product. -/
theorem doubleDual_summand (hθ : TensorCat.IsTwist θ) {X Y Z Z' W : C} {q : X ⊗ Y ⟶ Z}
    {i : Z ⟶ X ⊗ Y} {q' : (Yᘁ : C) ⊗ (Xᘁ : C) ⟶ Z'} {i' : Z' ⟶ (Yᘁ : C) ⊗ (Xᘁ : C)}
    {c : X ⊗ Y ⟶ X ⊗ Y} (hc : q ≫ i = c) (hcc : c ≫ c = c)
    (hc' : q' ≫ i' =
      (rightDualTensorIso X Y).inv ≫ rightAdjointMate c ≫ (rightDualTensorIso X Y).hom)
    (g : ((Xᘁ : C)ᘁ : C) ⊗ ((Yᘁ : C)ᘁ : C) ⟶ W) :
    q ≫ (θ.hom.app Z ≫ TensorCat.drinfeldMorphism Z) ≫
        rightAdjointMate (i' ≫ (rightDualTensorIso X Y).inv ≫ rightAdjointMate i) ≫
        rightAdjointMate q' ≫ (rightDualTensorIso (Yᘁ : C) (Xᘁ : C)).hom ≫ g =
      c ≫ ((θ.hom.app X ≫ TensorCat.drinfeldMorphism X) ⊗ₘ
          (θ.hom.app Y ≫ TensorCat.drinfeldMorphism Y)) ≫ g := by
  rw [← TensorCat.twist_comp_drinfeldMorphism_tensor hθ]
  simp only [doubleDualTensorHom, Category.assoc]
  rw [reassoc_of% TensorCat.twist_comp_drinfeldMorphism_naturality θ q,
    reassoc_of% TensorCat.twist_comp_drinfeldMorphism_naturality θ c]
  congr 1
  congr 1
  simp only [← comp_rightAdjointMate_assoc]
  congr 2
  have h2 : rightAdjointMate i ≫ rightAdjointMate q = rightAdjointMate c := by
    rw [← comp_rightAdjointMate, hc]
  simp only [Category.assoc]
  rw [reassoc_of% hc', h2, Iso.hom_inv_id_assoc, ← comp_rightAdjointMate, hcc]

section Comparison

variable [IsIdempotentComplete C] (X Y : D.CrossingObject)

omit [IsIdempotentComplete C] in
/-- The coaction of the second factor commutes with the contraction. -/
theorem coaction_contraction :
    X.X ◁ coRight Y.bimodule.actRight ≫ (α_ X.X Y.X D.A).inv ≫
        contraction X.bimodule.actRight Y.bimodule.actLeft ▷ D.A =
      contraction X.bimodule.actRight Y.bimodule.actLeft ≫ X.X ◁ coRight Y.bimodule.actRight ≫
        (α_ X.X Y.X D.A).inv := by
  have h : Y.bimodule.actLeft ≫ coRight Y.bimodule.actRight =
      D.A ◁ coRight Y.bimodule.actRight ≫ (α_ D.A Y.X D.A).inv ≫
        Y.bimodule.actLeft ▷ D.A := by
    have e := coRight_natural (r := actSecondRight Y.bimodule.actRight D.A)
      (r' := Y.bimodule.actRight) (f := Y.bimodule.actLeft) (by
        simp [actSecondRight, Y.bimodule.actLeft_actRight])
    rw [coRight_actSecondRight, Category.assoc] at e
    exact e
  rw [← coRight_contraction]
  generalize coRight X.bimodule.actRight = p
  generalize hq : coRight Y.bimodule.actRight = q at h ⊢
  symm
  calc
    _ = p ▷ Y.X ⊗≫ X.X ◁ (Y.bimodule.actLeft ≫ q) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (p ▷ Y.X ≫ (X.X ⊗ D.A) ◁ q) ⊗≫ X.X ◁ Y.bimodule.actLeft ▷ D.A ⊗≫ 𝟙 _ := by
      rw [h]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

omit [IsIdempotentComplete C] in
/-- A cap acting on an object is the evaluation after the contraction, up to weights. -/
theorem capLeft_actLeft :
    X.capLeft ▷ Y.X ≫ Y.bimodule.actLeft =
      (α_ (X.Xᘁ : C) X.X Y.X).hom ≫ (X.Xᘁ : C) ◁ (X.leftWeight.hom ▷ Y.X ≫
        contraction X.bimodule.actRight Y.bimodule.actLeft) ≫ (α_ (X.Xᘁ : C) X.X Y.X).inv ≫
          ε_ X.X (X.Xᘁ : C) ▷ Y.X ≫ (λ_ Y.X).hom ≫ Y.leftWeight.inv := by
  have hψ : D.psi.inv ▷ Y.X ≫ Y.bimodule.actLeft = Y.bimodule.actLeft ≫ Y.leftWeight.inv :=
    (actLeft_comp_actLeftBy Y.bimodule.mul_actLeft D.isCentralEnd_psi_inv.mul_right).symm
  rw [capLeft_eq_capLine, ← coRight_contraction]
  unfold capLine
  simp only [comp_whiskerRight, Category.assoc]
  rw [hψ]
  generalize X.leftWeight.hom = L
  generalize coRight X.bimodule.actRight = p
  generalize Y.leftWeight.inv = R
  calc
    _ = 𝟙 _ ⊗≫ (X.Xᘁ : C) ◁ (L ≫ p) ▷ Y.X ⊗≫
        (ε_ X.X (X.Xᘁ : C) ▷ (D.A ⊗ Y.X) ≫ 𝟙_ C ◁ Y.bimodule.actLeft) ⊗≫ R := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

omit [BraidedCategory C] [RightRigidCategory C] [IsIdempotentComplete C] [Preadditive C]
  [MonoidalPreadditive C] in
/-- A map before a projection on the left. -/
theorem whiskerLeft_whiskerRight_exchange {P W Q Z V R : C} (a : P ⟶ W) (g : W ⟶ V) (b : Q ⟶ Z)
    (e : V ⊗ Z ⟶ R) : P ◁ b ≫ (a ≫ g) ▷ Z ≫ e = a ▷ Q ≫ W ◁ b ≫ g ▷ Z ≫ e := by
  rw [comp_whiskerRight, Category.assoc, whisker_exchange_assoc]

omit [IsIdempotentComplete C] in
/-- Nested caps are the evaluation of a product after the contraction. -/
theorem nested_caps_eq :
    (α_ (Y.Xᘁ : C) (X.Xᘁ : C) (X.X ⊗ Y.X)).hom ≫
        (Y.Xᘁ : C) ◁ ((α_ (X.Xᘁ : C) X.X Y.X).inv ≫ X.capLeft ▷ Y.X ≫ Y.bimodule.actLeft) ≫
          Y.capLeft =
      ((rightDualTensorIso X.X Y.X).inv ≫
          rightAdjointMate (contraction X.bimodule.actRight Y.bimodule.actLeft)) ▷ (X.X ⊗ Y.X) ≫
        ((X.X ⊗ Y.X)ᘁ : C) ◁ (X.leftWeight.hom ▷ Y.X ≫ X.X ◁ coRight Y.bimodule.actRight ≫
          (α_ X.X Y.X D.A).inv) ≫ (α_ ((X.X ⊗ Y.X)ᘁ : C) (X.X ⊗ Y.X) D.A).inv ≫
            ε_ (X.X ⊗ Y.X) ((X.X ⊗ Y.X)ᘁ : C) ▷ D.A ≫ (λ_ D.A).hom ≫ D.psi.inv := by
  rw [capLeft_actLeft X Y]
  rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc]
  have he : ((rightDualTensorIso X.X Y.X).inv ≫
      (contraction X.bimodule.actRight Y.bimodule.actLeft)ᘁ) ▷ (X.X ⊗ Y.X) ≫
        ε_ (X.X ⊗ Y.X) ((X.X ⊗ Y.X)ᘁ : C) =
      ((Y.Xᘁ : C) ⊗ (X.Xᘁ : C)) ◁ contraction X.bimodule.actRight Y.bimodule.actLeft ≫
        ε_ (X.X ⊗ Y.X) ((Y.Xᘁ : C) ⊗ (X.Xᘁ : C)) := by
    rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
      ← whisker_exchange_assoc, rightDualTensorIso_inv_evaluation]
  rw [he, comp_whiskerRight, Category.assoc, ← associator_inv_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc]
  simp only [Category.assoc]
  rw [coaction_contraction, capLeft_eq_capLine, tensor_evaluation_eq]
  unfold capLine
  generalize contraction X.bimodule.actRight Y.bimodule.actLeft = c
  generalize coRight Y.bimodule.actRight = q
  calc
    _ = 𝟙 _ ⊗≫ (Y.Xᘁ : C) ◁ ((X.Xᘁ : C) ◁ (X.leftWeight.hom ▷ Y.X ≫ c)) ⊗≫
        (Y.Xᘁ : C) ◁ (ε_ X.X (X.Xᘁ : C) ▷ Y.X) ⊗≫
        (Y.Xᘁ : C) ◁ ((Y.leftWeight.inv ≫ Y.leftWeight.hom) ≫ q) ⊗≫
        ε_ Y.X (Y.Xᘁ : C) ▷ D.A ⊗≫ D.psi.inv := by monoidal
    _ = 𝟙 _ ⊗≫ (Y.Xᘁ : C) ◁ ((X.Xᘁ : C) ◁ (X.leftWeight.hom ▷ Y.X ≫ c)) ⊗≫
        (Y.Xᘁ : C) ◁ (ε_ X.X (X.Xᘁ : C) ▷ Y.X ≫ 𝟙_ C ◁ q) ⊗≫
        ε_ Y.X (Y.Xᘁ : C) ▷ D.A ⊗≫ D.psi.inv := by
      rw [Iso.inv_hom_id, Category.id_comp]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

attribute [local instance] monoidalCategory rightRigidCategory

/-- The comparison of the dual of a product with the product of the duals, on a pair. -/
theorem pairProj_rightDualTensorIso_inv :
    pairProj Y.dualObject X.dualObject ≫ (rightDualTensorIso X Y).inv.1 =
      (rightDualTensorIso X.X Y.X).inv ≫ (pairIncl X Y)ᘁ := by
  let W := pairObject Y.dualObject X.dualObject
  refine capLeft_hom_ext (pairObject X Y) ((cancel_epi (_ ◁ pairProj X Y)).1 ?_)
  have h := congrArg (fun g => W.X ◁ pairProj X Y ≫ pairProj W (pairObject X Y) ≫ g.1)
    (rightDualTensorIso_inv_evaluation X Y)
  simp only [comp_fst] at h
  erw [pairProj_whiskerRight_assoc, map_evaluation (pairObject X Y)] at h
  refine ((whiskerLeft_whiskerRight_exchange _ _ _ _).trans
    ((congrArg (_ ≫ ·) h).trans (map_nested_evaluation X Y))).trans ?_
  refine Eq.trans ?_ (whiskerLeft_whiskerRight_exchange (rightDualTensorIso X.X Y.X).inv
    (rightAdjointMate (pairIncl X Y)) (pairProj X Y) (pairObject X Y).capLeft).symm
  refine (nested_caps_eq X Y).trans ?_
  rw [whisker_exchange_assoc, whiskerLeft_pairProj_capLeft, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc, Category.assoc, ← comp_rightAdjointMate, pairProj_incl]

omit [IsIdempotentComplete C] in
/-- The contraction of two duals is the mate of the contraction. -/
theorem rightDualTensorIso_conj_contraction :
    (rightDualTensorIso X.X Y.X).inv ≫
        rightAdjointMate (contraction X.bimodule.actRight Y.bimodule.actLeft) ≫
          (rightDualTensorIso X.X Y.X).hom =
      contraction (dualActLeft Y.bimodule.actLeft) (dualActRight θ X.bimodule.actRight) := by
  rw [← rightMate_contraction (Q' := (Y.Xᘁ : C)) (P' := (X.Xᘁ : C)) X.bimodule.actRight
    (dualActLeft_evaluation Y.bimodule.actLeft) (by
      rw [← bendOutput_coRight D.isRibbon D.symmetric, bendOutput_evaluation])]
  refine CenterInduction.eq_rightMate_of_evaluation _ _ _ _ _ _ ?_
  rw [← rightDualTensorIso_inv_evaluation, ← comp_whiskerRight_assoc]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc]

/-- The comparison of the product of the duals with the dual of a product. -/
theorem rightDualTensorIso_hom_fst :
    (rightDualTensorIso X Y).hom.1 = (pairProj X Y)ᘁ ≫ (rightDualTensorIso X.X Y.X).hom ≫
      pairProj Y.dualObject X.dualObject := by
  have h := pairProj_rightDualTensorIso_inv X Y
  have hc := rightDualTensorIso_conj_contraction X Y
  have e : (rightDualTensorIso X Y).inv.1 ≫ rightAdjointMate (pairProj X Y) ≫
      (rightDualTensorIso X.X Y.X).hom ≫ pairProj Y.dualObject X.dualObject = 𝟙 _ := by
    refine (cancel_epi (pairProj Y.dualObject X.dualObject)).1 ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
    refine Eq.trans ?_ (Category.comp_id _).symm
    refine Eq.trans ?_ (contraction_tensorOverProj Y.dualObject.bimodule X.dualObject.bimodule
      D.comul_mul)
    have h2 : rightAdjointMate (pairIncl X Y) ≫ rightAdjointMate (pairProj X Y) =
        rightAdjointMate (contraction X.bimodule.actRight Y.bimodule.actLeft) := by
      rw [← comp_rightAdjointMate, pairProj_incl]
    refine Eq.trans ?_ (congrArg (· ≫ pairProj Y.dualObject X.dualObject) hc)
    rw [← h2]
    have ha : ∀ {P Q R S U V : C} (a : P ⟶ Q) (b : Q ⟶ R) (c : R ⟶ S) (d : S ⟶ U) (e : U ⟶ V),
        (a ≫ b) ≫ c ≫ d ≫ e = (a ≫ (b ≫ c) ≫ d) ≫ e := fun a b c d e => by simp
    exact ha _ _ _ _ _
  have hi := congrArg Subtype.val (rightDualTensorIso X Y).hom_inv_id
  simp only [comp_fst] at hi
  refine ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) e.symm)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) hi).trans ?_
  exact Category.id_comp _

omit [IsIdempotentComplete C] in
/-- The contraction is idempotent. -/
theorem contraction_idem :
    contraction X.bimodule.actRight Y.bimodule.actLeft ≫
        contraction X.bimodule.actRight Y.bimodule.actLeft =
      contraction X.bimodule.actRight Y.bimodule.actLeft :=
  contraction_comp D.comul_mul X.bimodule.actRight_one X.bimodule.actRight_mul
    (contraction_balanced X.bimodule.actRight_mul Y.bimodule.mul_actLeft)

/-- Products of `u ∘ θ` are compatible with the comparison of double duals. -/
theorem doubleDualIso_tensor :
    (doubleDualIso (X ⊗ Y)).hom ≫ doubleDualTensorHom X Y =
      (doubleDualIso X).hom ⊗ₘ (doubleDualIso Y).hom := by
  refine pairObject_hom_ext X Y ?_
  refine Eq.trans ?_ (pairProj_tensorHom _ _).symm
  simp only [doubleDualTensorHom, comp_fst]
  erw [rightAdjointMate_fst, rightDualTensorIso_hom_fst (Yᘁ : D.CrossingObject)
    (Xᘁ : D.CrossingObject)]
  rw [show (rightDualTensorIso X Y).inv.1 = pairIncl Y.dualObject X.dualObject ≫
      (rightDualTensorIso X.X Y.X).inv ≫ rightAdjointMate (pairIncl X Y) from
    (pairIncl_proj_assoc _ _ _).symm.trans
      (congrArg (pairIncl _ _ ≫ ·) (pairProj_rightDualTensorIso_inv X Y))]
  refine Eq.trans (doubleDual_summand (θ := θ) D.isRibbon.1 (pairProj_incl X Y)
    (contraction_idem X Y) ((pairProj_incl _ _).trans
      (rightDualTensorIso_conj_contraction X Y).symm)
    (pairProj X.dualObject.dualObject Y.dualObject.dualObject)) ?_
  exact contraction_comp D.comul_mul X.bimodule.actRight_one X.bimodule.actRight_mul
    (tensorHom_pairProj_isBalanced (doubleDualHom X) (doubleDualHom Y))

end Comparison

section Twist

variable [IsIdempotentComplete C]

attribute [local instance] monoidalCategory braidedCategory rightRigidCategory

/-- The pivotal structure of `C_A`: the twist of `C` followed by the Drinfeld morphism. -/
@[instance_reducible]
def pivotalCategory : PivotalCategoryB D.CrossingObject where
  pivotalIso X := doubleDualIso X
  pivotalIso_naturality {X Y} f := by
    refine Subtype.ext ?_
    change f.1 ≫ θ.hom.app Y.X ≫ TensorCat.drinfeldMorphism Y.X =
      (θ.hom.app X.X ≫ TensorCat.drinfeldMorphism X.X) ≫
        (rightAdjointMate (rightAdjointMate f)).1
    rw [rightAdjointMate_fst, rightAdjointMate_fst]
    exact TensorCat.twist_comp_drinfeldMorphism_naturality θ f.1
  pivotalIso_tensor X Y := doubleDualIso_tensor X Y

variable (D) in
/-- The twist of `C_A`. -/
def orbifoldTwist : 𝟭 D.CrossingObject ≅ 𝟭 D.CrossingObject :=
  TensorCat.pivotalTwist D.CrossingObject
    (fun X => (pivotalCategory (D := D)).pivotalIso X)
    (fun f => (pivotalCategory (D := D)).pivotalIso_naturality f)

/-- The twist of `C_A` followed by the Drinfeld morphism is the pivotal isomorphism. -/
theorem orbifoldTwist_comp_drinfeldMorphism (X : D.CrossingObject) :
    (orbifoldTwist D).hom.app X ≫ TensorCat.drinfeldMorphism X = (doubleDualIso X).hom := by
  let _ := pivotalCategory (D := D)
  exact TensorCat.pivotalTwist_hom_app_comp_drinfeldMorphism _ X

variable (D) in
/-- It is a twist. -/
theorem isTwist_orbifoldTwist : TensorCat.IsTwist (orbifoldTwist D) := by
  let _ := pivotalCategory (D := D)
  exact TensorCat.isTwist_pivotalTwist _

end Twist

end FieldTheoryResults.Orbifold
