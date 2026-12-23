/-
The pairing of a bimodule over a pair with its dual.
-/
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.DualActions
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.Inclusion

/-!
# The pairing of a bimodule over a pair with its dual

The coevaluation is the map out of `A ⊗ B` of the projected coevaluation of `E`, the evaluation
the map into `A ⊗ B` whose composite with the counits is the evaluation of `E`; they form an exact
pairing for the product over both algebras.

* `DefectTQFT.BimodulesOverPair.coevalHom`, `DefectTQFT.BimodulesOverPair.evalHom`: the two maps.
* `DefectTQFT.BimodulesOverPair.dualPairing`: the exact pairing.
-/

universe v u

namespace DefectTQFT.BimodulesOverPair

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

/-- If one zigzag of two maps is the identity, the other is absorbed by the evaluation. -/
theorem zigzag_whiskerRight_evaluation {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {X D : C} (c : 𝟙_ C ⟶ X ⊗ D) (e : D ⊗ X ⟶ 𝟙_ C)
    (h : c ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ e = (λ_ X).hom ≫ (ρ_ X).inv) :
    ((ρ_ D).inv ≫ D ◁ c ≫ (α_ _ _ _).inv ≫ e ▷ D ≫ (λ_ D).hom) ▷ X ≫ e = e := by
  calc _ = 𝟙 _ ⊗≫ (D ◁ c) ▷ X ⊗≫ (e ▷ (D ⊗ X) ≫ 𝟙_ C ◁ e) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ D ◁ (c ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ e) ⊗≫ e ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = e := by rw [h]; monoidal

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [IsIdempotentComplete E] {A B : E} [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A]
  [IsCommMonObj B] (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hB : Δ[B] ≫ μ[B] = 𝟙 B)
  (X : Bimod (Mon.mk A) (Mon.mk B)) [HasRightDual X.X]

/-- The coevaluation of a bimodule over the pair. -/
noncomputable def coevalHom : pairUnit A B ⟶ tensor hA hB X (pairDual X) :=
  freeHom (Z := tensor hA hB X (pairDual X)) (η_ X.X (X.Xᘁ : E) ≫ proj hA hB X (pairDual X))

/-- The evaluation of a bimodule over the pair. -/
noncomputable def evalHom : tensor hA hB (pairDual X) X ⟶ pairUnit A B :=
  cofreeHom hA hB (Z := tensor hA hB (pairDual X) X)
    (incl hA hB (pairDual X) X ≫ ε_ X.X (X.Xᘁ : E))

/-- The coevaluation sends `1 ⊗ 1` to the coevaluation of `E`. -/
@[reassoc]
theorem pairUnitElement_coevalHom :
    pairUnitElement A B ≫ (coevalHom hA hB X).hom =
      η_ X.X (X.Xᘁ : E) ≫ proj hA hB X (pairDual X) := by
  change pairUnitElement A B ≫ (ρ_ (A ⊗ B)).inv ≫
    (A ⊗ B) ◁ (η_ X.X (X.Xᘁ : E) ≫ proj hA hB X (pairDual X)) ≫
      pairUnitAct (tensor hA hB X (pairDual X)) = _
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, unitors_inv_equal.symm,
    ← leftUnitor_inv_naturality_assoc, pairUnitElement_pairUnitAct, Category.comp_id]

/-- The evaluation, followed by the counits, is the evaluation of `E`. -/
theorem proj_evalHom_counit :
    proj hA hB (pairDual X) X ≫ (evalHom hA hB X).hom ≫ (ε[A] ⊗ₘ ε[B]) ≫ (λ_ (𝟙_ E)).hom =
      ε_ X.X (X.Xᘁ : E) := by
  have h : (evalHom hA hB X).hom ≫ (ε[A] ⊗ₘ ε[B]) ≫ (λ_ (𝟙_ E)).hom =
      incl hA hB (pairDual X) X ≫ ε_ X.X (X.Xᘁ : E) := by
    let T := tensor hA hB (pairDual X) X
    let f : T.X ⟶ 𝟙_ E := incl hA hB (pairDual X) X ≫ ε_ X.X (X.Xᘁ : E)
    change ((((λ_ T.X).inv ≫ pairUnitElement A B ▷ T.X ≫ proj hA hB (pairUnit A B) T) ≫
      incl hA hB (pairUnit A B) T ≫ (A ⊗ B) ◁ f ≫ (ρ_ (A ⊗ B)).hom)) ≫ _ = f
    have hf : (A ⊗ B) ◁ f ≫ (ρ_ (A ⊗ B)).hom ≫ (ε[A] ⊗ₘ ε[B]) ≫ (λ_ (𝟙_ E)).hom =
        ((ε[A] ⊗ₘ ε[B]) ≫ (λ_ (𝟙_ E)).hom) ▷ T.X ≫ (λ_ T.X).hom ≫ f := by
      rw [← leftUnitor_naturality, ← whisker_exchange_assoc]
      monoidal
    simp only [Category.assoc] at hf ⊢
    rw [proj_incl_assoc, hf]
    have hP := congrArg (· ≫ f) (pairProjector_counit (A := A) (B := B) T)
    simpa only [Category.assoc, Category.id_comp] using hP
  rw [h, proj_incl_assoc,
    pairProjector_comp _ _ hA hB _ (evaluation_balanced X)]

/-- Acting by the value of a cofree map is averaging and pairing. -/
theorem whiskerLeft_cofreeHom_actPairUnit (Y : Bimod (Mon.mk A) (Mon.mk B))
    {Z : Bimod (Mon.mk A) (Mon.mk B)} (f : Z.X ⟶ 𝟙_ E) :
    Y.X ◁ (cofreeHom hA hB f).hom ≫ actPairUnit Y =
      pairProjector Y Z ≫ Y.X ◁ f ≫ (ρ_ Y.X).hom := by
  change Y.X ◁ (((λ_ Z.X).inv ≫ pairUnitElement A B ▷ Z.X ≫ proj hA hB (pairUnit A B) Z) ≫
      incl hA hB (pairUnit A B) Z ≫ (A ⊗ B) ◁ f ≫ (ρ_ (A ⊗ B)).hom) ≫ actPairUnit Y = _
  rw [← pairProjector_actPairUnit Y Z]
  simp only [Category.assoc]
  rw [proj_incl_assoc, ← whisker_exchange_assoc (actPairUnit Y) f]
  monoidal

/-- The coevaluation, tensored and projected, is cobalanced. -/
theorem coevaluation_whiskerRight_pairProjector :
    ((λ_ X.X).inv ≫ η_ X.X (X.Xᘁ : E) ▷ X.X ≫ (α_ X.X (X.Xᘁ : E) X.X).hom ≫
        X.X ◁ proj hA hB (pairDual X) X) ≫ pairProjector X (tensor hA hB (pairDual X) X) =
      (λ_ X.X).inv ≫ η_ X.X (X.Xᘁ : E) ▷ X.X ≫ (α_ X.X (X.Xᘁ : E) X.X).hom ≫
        X.X ◁ proj hA hB (pairDual X) X := by
  refine comp_pairProjector _ _ hA hB _ ?_ ?_
  · symm
    calc _ = 𝟙 _ ⊗≫ A ◁ (η_ X.X (X.Xᘁ : E)) ▷ X.X ⊗≫
          (A ◁ (X.X ◁ proj hA hB (pairDual X) X) ≫ (α_ _ _ _).inv ≫
            (β_ A X.X).hom ▷ (tensor hA hB (pairDual X) X).X) ⊗≫
              X.X ◁ (tensor hA hB (pairDual X) X).actLeft := by
          simp only [pairLeftSnd]; monoidal
      _ = 𝟙 _ ⊗≫ A ◁ (η_ X.X (X.Xᘁ : E)) ▷ X.X ⊗≫ (β_ A X.X).hom ▷ ((X.Xᘁ : E) ⊗ X.X) ⊗≫
          X.X ◁ (A ◁ proj hA hB (pairDual X) X ≫ (tensor hA hB (pairDual X) X).actLeft) := by
          rw [associator_inv_naturality_right_assoc, whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ η_ X.X (X.Xᘁ : E) ≫ pairLeftSnd X (pairDual X)) ▷ X.X ⊗≫
          X.X ◁ proj hA hB (pairDual X) X := by
          rw [proj_actLeft]; simp only [pairLeftSnd, pairLeftFst]; monoidal
      _ = _ := by
          rw [← coevaluation_cobalanced_left]
          simp only [pairLeftFst]
          calc _ = 𝟙 _ ⊗≫ A ◁ η_ X.X (X.Xᘁ : E) ▷ X.X ⊗≫
                (X.actLeft ▷ ((X.Xᘁ : E) ⊗ X.X) ≫ X.X ◁ proj hA hB (pairDual X) X) := by monoidal
            _ = _ := by rw [← whisker_exchange]; monoidal
  · symm
    calc _ = 𝟙 _ ⊗≫ (η_ X.X (X.Xᘁ : E)) ▷ (X.X ⊗ B) ⊗≫
          X.X ◁ (proj hA hB (pairDual X) X ▷ B ≫ (tensor hA hB (pairDual X) X).actRight) := by
          simp only [pairRightSnd]; monoidal
      _ = 𝟙 _ ⊗≫ (η_ X.X (X.Xᘁ : E)) ▷ (X.X ⊗ B) ⊗≫
          X.X ◁ (pairRightFst (pairDual X) X ≫ proj hA hB (pairDual X) X) := by
          rw [proj_actRight, (proj_balanced hA hB (pairDual X) X).2]
      _ = 𝟙 _ ⊗≫ (η_ X.X (X.Xᘁ : E) ▷ (X.X ⊗ B) ≫
          (X.X ⊗ (X.Xᘁ : E)) ◁ (β_ X.X B).hom) ⊗≫
            X.X ◁ (pairDual X).actRight ▷ X.X ⊗≫ X.X ◁ proj hA hB (pairDual X) X := by
          simp only [pairRightFst]; monoidal
      _ = 𝟙 _ ⊗≫ (β_ X.X B).hom ⊗≫ (η_ X.X (X.Xᘁ : E) ▷ B ≫ pairRightSnd X (pairDual X)) ▷ X.X ⊗≫
            X.X ◁ proj hA hB (pairDual X) X := by
          rw [← whisker_exchange]; simp only [pairRightSnd]; monoidal
      _ = _ := by
          rw [← coevaluation_cobalanced_right]
          symm
          calc _ = 𝟙 _ ⊗≫ η_ X.X (X.Xᘁ : E) ▷ X.X ▷ B ⊗≫
                X.X ◁ (proj hA hB (pairDual X) X ▷ B ≫
                  (β_ (tensor hA hB (pairDual X) X).X B).hom) ⊗≫
                  X.actRight ▷ (tensor hA hB (pairDual X) X).X := by
                simp only [pairRightFst]; monoidal
            _ = 𝟙 _ ⊗≫ (η_ X.X (X.Xᘁ : E) ▷ (X.X ⊗ B) ≫
                (X.X ⊗ (X.Xᘁ : E)) ◁ (β_ X.X B).hom) ⊗≫
                  X.X ◁ (β_ (X.Xᘁ : E) B).hom ▷ X.X ⊗≫
                    ((X.X ⊗ B) ◁ proj hA hB (pairDual X) X ≫
                      X.actRight ▷ (tensor hA hB (pairDual X) X).X) := by
                rw [braiding_naturality_left, braiding_tensor_left_hom]; monoidal
            _ = _ := by
                rw [← whisker_exchange (η_ X.X (X.Xᘁ : E)),
                  whisker_exchange X.actRight (proj hA hB (pairDual X) X)]
                simp only [pairRightFst]; monoidal

/-- The first zigzag. -/
theorem coevalHom_evalHom :
    tensorMap hA hB (coevalHom hA hB X) (𝟙 X) ≫ (assocIso hA hB X (pairDual X) X).hom ≫
        tensorMap hA hB (𝟙 X) (evalHom hA hB X) =
      (leftUnitIso hA hB X).hom ≫ (rightUnitIso hA hB X).inv := by
  rw [← Iso.inv_comp_eq, ← cancel_mono (rightUnitIso hA hB X).hom, Category.assoc, Iso.inv_hom_id]
  apply Bimod.hom_ext
  simp only [Bimod.comp_hom', Bimod.id_hom', Category.assoc]
  change ((λ_ X.X).inv ≫ pairUnitElement A B ▷ X.X ≫ proj hA hB (pairUnit A B) X) ≫ _ = _
  simp only [Category.assoc]
  rw [proj_tensorMap_assoc, Bimod.id_hom', tensorHom_id, ← comp_whiskerRight_assoc,
    pairUnitElement_coevalHom, comp_whiskerRight_assoc, proj_assocIso_assoc,
    proj_tensorMap_assoc, Bimod.id_hom', id_tensorHom, proj_rightUnitIso,
    evalHom, whiskerLeft_cofreeHom_actPairUnit]
  have h := coevaluation_whiskerRight_pairProjector hA hB X
  simp only [Category.assoc] at h
  rw [reassoc_of% h, ← whiskerLeft_comp_assoc, proj_incl_comp _ _ _ _ _ (evaluation_balanced X),
    ExactPairing.evaluation_coevaluation_assoc]
  simp

/-- The dual bimodule and the two maps form an exact pairing. -/
@[instance_reducible]
noncomputable def dualPairing :
    ExactPairing (C := BimodulesOverPair hA hB) X (pairDual X) where
  coevaluation' := coevalHom hA hB X
  evaluation' := evalHom hA hB X
  evaluation_coevaluation' := coevalHom_evalHom hA hB X
  coevaluation_evaluation' := by
    let Y : BimodulesOverPair hA hB := X
    let D : BimodulesOverPair hA hB := pairDual X
    let c : 𝟙_ (BimodulesOverPair hA hB) ⟶ Y ⊗ D := coevalHom hA hB X
    let e : D ⊗ Y ⟶ 𝟙_ (BimodulesOverPair hA hB) := evalHom hA hB X
    change D ◁ c ≫ (α_ D Y D).inv ≫ e ▷ D = (ρ_ D).hom ≫ (λ_ D).inv
    rw [← Iso.inv_comp_eq, ← cancel_mono (λ_ D).hom, Category.assoc, Category.assoc,
      Category.assoc, Iso.inv_hom_id]
    let φ : pairDual X ⟶ pairDual X :=
      (ρ_ D).inv ≫ D ◁ c ≫ (α_ D Y D).inv ≫ e ▷ D ≫ (λ_ D).hom
    apply Bimod.hom_ext
    refine dual_ext ?_
    have h := congrArg
      (fun t => proj hA hB (pairDual X) X ≫ Bimod.Hom.hom t ≫
        (ε[A] ⊗ₘ ε[B]) ≫ (λ_ (𝟙_ E)).hom)
      (zigzag_whiskerRight_evaluation c e (coevalHom_evalHom hA hB X))
    change proj hA hB (pairDual X) X ≫ ((tensorMap hA hB φ (𝟙 X)).hom ≫
      (evalHom hA hB X).hom) ≫ _ = proj hA hB (pairDual X) X ≫ (evalHom hA hB X).hom ≫ _ at h
    rw [Category.assoc, proj_tensorMap_assoc, Bimod.id_hom', tensorHom_id,
      proj_evalHom_counit] at h
    refine h.trans ?_
    change _ = 𝟙 (X.Xᘁ : E) ▷ X.X ≫ _
    simp

end DefectTQFT.BimodulesOverPair
