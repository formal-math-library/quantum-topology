import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.Absorption
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.GapFlip
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.CrossVertex
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.CrossedAbsorption
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.CornerTurns
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Weights.PageCoupons

/-!
# Contractions absorbed by a letter

With the coupons of the book, a letter with the left slit above absorbs the contraction at each of
its three gaps and at its right slot, and the saddle that at its left slot behind the middle gap.

## Main results

* `FieldTheoryResults.Orbifold.window_absorb_gap_left`, `window_absorb_gap_middle`,
  `window_absorb_gap_right`: the gaps.
* `FieldTheoryResults.Orbifold.window_absorb_slot`, `window_absorb_slit`: the slots.
-/

open CategoryTheory MonoidalCategory BraidedCategory MonObj ComonObj DefectTQFT
open DefectTQFT.SpecialOrbifoldDatum DefectTQFT.BookCells

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

section Ribbon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {A T : C}

/-- A crossed cap is balanced at its source for an action that its coupon moves from the first input
to the last output. -/
theorem crossedCap_balanced (hθ : TensorCat.IsRibbon θ) {r : T ⊗ A ⟶ T} {f : T ⊗ T ⟶ T ⊗ T}
    (hf : actFirstRight false r T ≫ f = f ▷ A ≫ actSecondRight r T) :
    IsBalancedPairing r (dualActRight θ r) (crossedCap θ f) := by
  let S : C := (Tᘁ : C)
  let ev : T ⊗ S ⟶ 𝟙_ C := evaluationTwisted θ T
  let η' : 𝟙_ C ⟶ T ⊗ S := η_ T (Tᘁ : C)
  have hd : T ◁ dualActRight θ r ≫ ev = (α_ T A S).inv ≫ r ▷ S ≫ ev :=
    dualActRight_evaluationTwisted hθ r
  have hd' : r ▷ S ≫ ev = (α_ T A S).hom ≫ T ◁ dualActRight θ r ≫ ev := by rw [hd]; simp
  have hη : A ◁ η' = (ρ_ A).hom ≫ (λ_ A).inv ≫ η' ▷ A ≫ (β_ (T ⊗ S) A).hom := by
    rw [braiding_naturality_left, braiding_tensorUnit_left]; simp
  have hcap : crossedCap θ f = T ◁ ((λ_ S).inv ≫ η' ▷ S) ⊗≫ f ▷ (S ⊗ S) ⊗≫
      T ◁ (β_ S T).inv ▷ S ⊗≫ (T ⊗ S) ◁ ev ≫ (ρ_ _).hom := rfl
  show r ▷ S ≫ crossedCap θ f = _
  rw [hcap]
  calc
    _ = 𝟙 _ ⊗≫ (r ▷ 𝟙_ C ≫ T ◁ η') ▷ S ⊗≫ f ▷ (S ⊗ S) ⊗≫
        T ◁ (β_ S T).inv ▷ S ⊗≫ (T ⊗ S) ◁ ev ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (A ◁ η') ▷ S ⊗≫ r ▷ T ▷ (S ⊗ S) ⊗≫ f ▷ (S ⊗ S) ⊗≫
        T ◁ (β_ S T).inv ▷ S ⊗≫ (T ⊗ S) ◁ ev ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (η' ▷ A) ▷ S ⊗≫ (T ⊗ T) ◁ (β_ S A).hom ▷ S ⊗≫
        (actFirstRight false r T ≫ f) ▷ (S ⊗ S) ⊗≫
        T ◁ (β_ S T).inv ▷ S ⊗≫ (T ⊗ S) ◁ ev ⊗≫ 𝟙 _ := by
      rw [hη, BraidedCategory.braiding_tensor_left_hom]
      simp only [actFirstRight, crossLeftwards]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (η' ▷ A) ▷ S ⊗≫ ((T ⊗ T) ◁ (β_ S A).hom ≫ f ▷ (A ⊗ S)) ▷ S ⊗≫
        T ◁ (r ▷ S ≫ (β_ S T).inv) ▷ S ⊗≫ (T ⊗ S) ◁ ev ⊗≫ 𝟙 _ := by
      rw [hf]; simp only [actSecondRight]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (η' ▷ A) ▷ S ⊗≫ f ▷ ((S ⊗ A) ⊗ S) ⊗≫
        T ◁ ((T ◁ ((β_ S A).hom ≫ (β_ S A).inv)) ⊗≫ (β_ S T).inv ▷ A) ▷ S ⊗≫
          (T ⊗ S) ◁ (r ▷ S ≫ ev) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, braiding_inv_naturality_left,
        BraidedCategory.braiding_tensor_right_inv]
      monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (η' ▷ A) ▷ S ⊗≫ f ▷ ((S ⊗ A) ⊗ S) ⊗≫
        T ◁ ((β_ S T).inv ▷ (A ⊗ S) ≫ (S ⊗ T) ◁ dualActRight θ r) ⊗≫
          (T ⊗ S) ◁ ev ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id, hd']; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (η' ▷ A) ▷ S ⊗≫
        (f ▷ (S ⊗ (A ⊗ S)) ≫ (T ⊗ T) ◁ (S ◁ dualActRight θ r)) ⊗≫
          T ◁ (β_ S T).inv ▷ S ⊗≫ (T ⊗ S) ◁ ev ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (η' ▷ (A ⊗ S) ≫ (T ⊗ S) ◁ dualActRight θ r) ⊗≫ f ▷ (S ⊗ S) ⊗≫
          T ◁ (β_ S T).inv ▷ S ⊗≫ (T ⊗ S) ◁ ev ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [← whisker_exchange]; monoidal

/-- The mate of a module map is a module map for the dual action. -/
theorem whiskerLeft_rightAdjointMate_dualActRight (hθ : TensorCat.IsRibbon θ) {r : T ⊗ A ⟶ T}
    {f : T ⟶ T} (hf : f ▷ A ≫ r = r ≫ f) :
    A ◁ fᘁ ≫ dualActRight θ r = dualActRight θ r ≫ fᘁ := by
  refine evaluation_hom_ext ?_
  let S : C := (Tᘁ : C)
  let a : A ⟶ A := θ.hom.app A
  have hr : dualActRight θ r ▷ T ≫ ε_ T S = (α_ A S T).hom ≫ a ▷ (S ⊗ T) ≫
      (β_ A (S ⊗ T)).hom ≫ (α_ S T A).hom ≫ S ◁ r ≫ ε_ T S := dualActRight_evaluation hθ r
  calc
    _ = 𝟙 _ ⊗≫ (A ◁ (fᘁ ▷ T) ≫ a ▷ (S ⊗ T)) ⊗≫ (β_ A (S ⊗ T)).hom ⊗≫ S ◁ r ⊗≫ ε_ T S := by
      rw [comp_whiskerRight, Category.assoc, hr]; monoidal
    _ = 𝟙 _ ⊗≫ a ▷ (S ⊗ T) ⊗≫ (A ◁ (fᘁ ▷ T) ≫ (β_ A (S ⊗ T)).hom) ⊗≫
        S ◁ r ⊗≫ ε_ T S := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ a ▷ (S ⊗ T) ⊗≫ (β_ A (S ⊗ T)).hom ⊗≫ (fᘁ ▷ (T ⊗ A) ≫ S ◁ r) ⊗≫ ε_ T S := by
      rw [braiding_naturality_right]; monoidal
    _ = 𝟙 _ ⊗≫ a ▷ (S ⊗ T) ⊗≫ (β_ A (S ⊗ T)).hom ⊗≫ S ◁ r ⊗≫ (fᘁ ▷ T ≫ ε_ T S) := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ a ▷ (S ⊗ T) ⊗≫ (β_ A (S ⊗ T)).hom ⊗≫ S ◁ (r ≫ f) ⊗≫ ε_ T S := by
      rw [rightAdjointMate_comp_evaluation]; monoidal
    _ = 𝟙 _ ⊗≫ a ▷ (S ⊗ T) ⊗≫ ((β_ A (S ⊗ T)).hom ≫ (S ◁ f) ▷ A) ⊗≫ S ◁ r ⊗≫ ε_ T S := by
      rw [← hf]; monoidal
    _ = 𝟙 _ ⊗≫ (a ▷ (S ⊗ T) ≫ A ◁ (S ◁ f)) ⊗≫ (β_ A (S ⊗ T)).hom ⊗≫ S ◁ r ⊗≫ ε_ T S := by
      rw [← braiding_naturality_right]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ S ◁ f ⊗≫ dualActRight θ r ▷ T ≫ ε_ T S := by
      rw [← whisker_exchange, hr]; monoidal
    _ = 𝟙 _ ⊗≫ ((A ⊗ S) ◁ f ≫ dualActRight θ r ▷ T) ⊗≫ ε_ T S := by monoidal
    _ = _ := by
      rw [whisker_exchange, comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation]
      monoidal

omit [RightRigidCategory C] in
/-- A contraction round two objects is absorbed when the coupon behind it carries it to a balanced
coupon. -/
theorem slitFlip_contraction [FrobeniusObj A] (hA : Δ[A] ≫ μ[A] = 𝟙 A) {H E G U W X Y : C}
    {r : H ⊗ A ⟶ H} {l : A ⊗ E ⟶ E} {l' : A ⊗ U ⟶ U} {g : E ⊗ G ⟶ U ⊗ W}
    {n : H ⊗ U ⟶ X ⊗ Y}
    (one_r : H ◁ η[A] ≫ r = (ρ_ H).hom) (mul_r : H ◁ μ[A] ≫ r = (α_ H A A).inv ≫ r ▷ A ≫ r)
    (hg : actFirstLeft l G ≫ g = A ◁ g ≫ actFirstLeft l' W) (hn : IsBalancedPairing r l' n)
    (I M R : C) :
    slitFlip (contraction r l) I M (G ⊗ R) ≫ H ◁ I ◁ M ◁ couponFront g R ≫
        H ◁ pullTwo I M U (W ⊗ R) ≫ couponFront n (I ⊗ (M ⊗ (W ⊗ R))) =
      H ◁ I ◁ M ◁ couponFront g R ≫ H ◁ pullTwo I M U (W ⊗ R) ≫
        couponFront n (I ⊗ (M ⊗ (W ⊗ R))) := by
  have mid : I ◁ M ◁ couponFront g R ≫ pullTwo I M U (W ⊗ R) =
      pullTwo I M E (G ⊗ R) ≫ E ◁ pullTwo I M G R ≫ couponFront g (I ⊗ (M ⊗ R)) ≫
        U ◁ pullTwoInv I M W R := by
    rw [← pullTwo_pair_assoc, ← MonoidalCategory.whiskerLeft_comp, pullTwo_inv]
    simp
  have post : ∀ {Z Z' : C} (t : Z ⟶ Z'), H ◁ U ◁ t ≫ couponFront n Z' =
      couponFront n Z ≫ X ◁ Y ◁ t := fun t => whisker_couponFront n t
  simp only [slitFlip, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, mid]
  rw [pullTwoInv_pullTwo_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [post, ← whisker_couponFront_assoc,
    reassoc_of% couponFront_contraction_left hA one_r mul_r hg hn]

/-- A saddle is balanced for an action that its coupon moves from the first input to the last
output. -/
theorem saddleTurnBack_balanced (hθ : TensorCat.IsRibbon θ) {r : T ⊗ A ⟶ T}
    {f : T ⊗ T ⟶ T ⊗ T} (hf : actFirstRight false r T ≫ f = f ▷ A ≫ actSecondRight r T) :
    IsBalancedPairing r (dualActRight θ r) (saddleTurnBack θ T f) :=
  (saddleTurnBack_eq_crossedCap f).symm ▸ crossedCap_balanced hθ hf



omit [RightRigidCategory C] in
/-- A contraction round the first slot, behind a coupon, is absorbed by the saddle programme. -/
theorem programme_absorb_slit [FrobeniusObj A] (hA : Δ[A] ≫ μ[A] = 𝟙 A)
    {A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ A₉ Aᵢ Aⱼ B₃ B₅ C₄ C₆ E G : C}
    (n₀ : A₄ ⊗ A₆ ⟶ C₆ ⊗ C₄) (n₁ : A₃ ⊗ A₅ ⟶ B₅ ⊗ B₃) {r : A₃ ⊗ A ⟶ A₃} {l : A ⊗ E ⟶ E}
    {l' : A ⊗ A₅ ⟶ A₅} {g : E ⊗ G ⟶ A₄ ⊗ A₅}
    (one_r : A₃ ◁ η[A] ≫ r = (ρ_ A₃).hom)
    (mul_r : A₃ ◁ μ[A] ≫ r = (α_ A₃ A A).inv ≫ r ▷ A ≫ r)
    (hg : actFirstLeft l G ≫ (g ≫ (β_ A₄ A₅).hom) =
      A ◁ (g ≫ (β_ A₄ A₅).hom) ≫ actFirstLeft l' A₄)
    (hn : IsBalancedPairing r l' n₁) (R : C) :
    let saddle := saddleProgrammeBack (A₀ := A₀) (A₁ := A₁) (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ)
      (A₂ := A₂) (A₈ := A₈) (A₉ := A₉) (NeutralBraiding.ofBraided C) n₀ n₁ trivial trivial
      trivial trivial R
    A₀ ◁ A₁ ◁ slitFlip (contraction r l) Aᵢ A₂ (G ⊗ (A₇ ⊗ (Aⱼ ⊗ (A₆ ⊗ (A₈ ⊗ (A₉ ⊗ R)))))) ≫
        A₀ ◁ A₁ ◁ A₃ ◁ Aᵢ ◁ A₂ ◁ couponFront g _ ≫ saddle =
      A₀ ◁ A₁ ◁ A₃ ◁ Aᵢ ◁ A₂ ◁ couponFront g _ ≫ saddle := by
  intro saddle
  have e : ∀ Q : C, couponFront g Q ≫ passFront A₄ A₅ Q =
      couponFront (g ≫ (β_ A₄ A₅).hom) Q := fun Q => by
    simp only [passFront, swapFront, NeutralBraiding.ofBraided, couponFront]; monoidal
  simp only [saddle, programme_eq, ← MonoidalCategory.whiskerLeft_comp A₀,
    ← MonoidalCategory.whiskerLeft_comp A₁]
  refine congrArg (fun x => A₀ ◁ A₁ ◁ x) ?_
  simp only [MonoidalCategory.whiskerLeft_comp]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc A₃ (Aᵢ ◁ A₂ ◁ couponFront g _),
    ← MonoidalCategory.whiskerLeft_comp Aᵢ, ← MonoidalCategory.whiskerLeft_comp A₂, e]
  rw [reassoc_of% slitFlip_contraction hA one_r mul_r hg hn]

end Ribbon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

attribute [local instance] linePairing

/-- The crossed coupon is linear on the left. -/
theorem crossVertex_left :
    actFirstLeft D.bimodule.actLeft D.T ≫ crossVertex D =
      D.A ◁ crossVertex D ≫ actFirstLeft D.bimodule.actLeft D.T := by
  simp only [crossVertex, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [actFirstLeft_natural_fst (D.actLeft_sheetWeight 1), ← reassoc_of% D.alpha_left,
    reassoc_of% actFirstLeft_natural_fst (D.actLeft_sheetWeight 0)]

/-- The crossed coupon takes the first sheet of its second input to the second sheet of its second
output. -/
theorem crossVertex_right_second :
    actSecondRight (D.actAt 0) D.T ≫ crossVertex D =
      crossVertex D ▷ D.A ≫ actSecondRight (D.actAt 1) D.T := by
  have e : actSecondRight (D.actAt 0) D.T ≫ D.alpha =
      D.alpha ▷ D.A ≫ actSecondRight (D.actAt 1) D.T := D.alpha_right_second
  simp only [crossVertex, comp_whiskerRight, Category.assoc]
  rw [actSecondRight_natural_fst, ← reassoc_of% e, reassoc_of% actSecondRight_natural_fst]

/-- The crossed coupon takes the first sheet of its first input to that of its second output. -/
theorem crossVertex_right_first :
    actFirstRight false (D.actAt 0) D.T ≫ crossVertex D =
      crossVertex D ▷ D.A ≫ actSecondRight (D.actAt 0) D.T := by
  have e : actFirstRight false (D.actAt 0) D.T ≫ D.alpha =
      D.alpha ▷ D.A ≫ actSecondRight (D.actAt 0) D.T := D.alpha_right_first
  simp only [crossVertex, comp_whiskerRight, Category.assoc]
  rw [actSecondRight_natural_fst, ← reassoc_of% e,
    reassoc_of% actFirstRight_natural_fst _ (D.actAt_sheetWeight 0 0)]

/-- The plain coupon is balanced at its source. -/
theorem vertexBar_isBalanced :
    IsBalancedPairing (D.actAt 0) D.bimodule.actLeft D.vertexBar := by
  rw [← contraction_vertexBar D]
  exact (contraction_isBalanced (D.actAt_mul 0) D.bimodule.mul_actLeft).comp _

/-- The plain coupon turned by a half is balanced at its source. -/
theorem halfTurn_vertexBar_isBalanced :
    IsBalancedPairing (dualActLeft D.bimodule.actLeft) (dualActRight θ (D.actAt 1))
      (halfTurn θ D.T D.vertexBar) := by
  have e : contraction (dualActLeft D.bimodule.actLeft) (dualActRight θ (D.actAt 1)) ≫
      halfTurn θ D.T D.vertexBar = halfTurn θ D.T D.vertexBar := by
    rw [halfTurn_eq_transpose]
    have e := transpose_transpose_comp D.vertexBar (contraction (D.actAt 1) D.bimodule.actLeft)
    rw [vertexBar_contraction D, transpose_transpose_contraction D.isRibbon D.symmetric] at e
    exact e.symm
  rw [← e]
  exact (contraction_isBalanced (dualActLeft_mul D.bimodule.mul_actLeft)
    (dualActRight_mul D.isRibbon (D.actAt_mul 1))).comp _

/-- The flip to the right at a gap is balanced at its source. -/
theorem gapFlip_isBalanced :
    IsBalancedPairing (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft
      (rightTurn θ D.T (sideVertexBar D)) := by
  have e : contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft ≫
      rightTurn θ D.T (sideVertexBar D) = rightTurn θ D.T (sideVertexBar D) :=
    (isCrossing_gapFlip D).below_comp
  rw [← e]
  exact (contraction_isBalanced (dualActLeft_mul D.bimodule.mul_actLeft)
    D.bimodule.mul_actLeft).comp _

/-- The flip to the left at a corner is balanced at its source. -/
theorem cornerFlip_isBalanced :
    IsBalancedPairing (D.actAt 1) (dualActRight θ (D.actAt 0))
      (leftTurn θ D.T (sideVertexBar D)) := by
  let g : (D.Tᘁ : C) ⟶ (D.Tᘁ : C) := ((turnWeight D).hom)ᘁ
  have hg : D.A ◁ g ≫ dualActRight θ (D.actAt 0) = dualActRight θ (D.actAt 0) ≫ g :=
    whiskerLeft_rightAdjointMate_dualActRight D.isRibbon ((turnWeight_linear D).1.2 0)
  have e : contraction (D.actAt 1) (dualActRight θ (D.actAt 0)) ≫
      leftTurn θ D.T (sideVertexBar D) = leftTurn θ D.T (sideVertexBar D) := by
    have hv : contraction (D.actAt 1) (dualActRight θ (D.actAt 0)) ≫
        dualStrandBar D (D.sheetBimodule 0) D.vertexBar =
          dualStrandBar D (D.sheetBimodule 0) D.vertexBar :=
      (isCrossingBar_dualLine D 0).above_comp
    have key : contraction (D.actAt 1) (dualActRight θ (D.actAt 0)) ≫ (D.T ◁ g ≫
        dualStrandBar D (D.sheetBimodule 0) D.vertexBar ≫ ((turnWeight D).inv)ᘁ ▷ D.T) =
        D.T ◁ g ≫ dualStrandBar D (D.sheetBimodule 0) D.vertexBar ≫
          ((turnWeight D).inv)ᘁ ▷ D.T := by
      rw [← reassoc_of% whiskerLeft_comp_contraction D hg, reassoc_of% hv]
    exact (congrArg (_ ≫ ·) (leftTurn_sideVertexBar_eq D)).trans
      (key.trans (leftTurn_sideVertexBar_eq D).symm)
  rw [← e]
  exact (contraction_isBalanced (D.actAt_mul 1)
    (dualActRight_mul D.isRibbon (D.actAt_mul 0))).comp _

/-- The flip at a gap and the crossing after it carry the first sheet of the dual line to the
front. -/
theorem gapFlip_crossed :
    actFirstLeft (dualActRight θ (D.actAt 0)) D.T ≫
        (rightTurn θ D.T (sideVertexBar D) ≫ (β_ D.T (D.Tᘁ : C)).hom) =
      D.A ◁ (rightTurn θ D.T (sideVertexBar D) ≫ (β_ D.T (D.Tᘁ : C)).hom) ≫
        actFirstLeft (dualActRight θ (D.actAt 0)) D.T := by
  let T := D.T
  let S : C := (D.Tᘁ : C)
  let d := dualActRight θ (D.actAt 0)
  let zi := (turnWeight D).inv
  have hβ : ∀ r : T ⊗ D.A ⟶ T, (β_ T T).inv ▷ D.A ≫ actSecondRight r T =
      actFirstRight false r T ≫ (β_ T T).inv := by
    intro r
    simp only [actFirstRight, actSecondRight, crossLeftwards, Category.assoc]
    rw [braiding_inv_naturality_left, BraidedCategory.braiding_tensor_right_inv]
    simp
  have hv : actSecondRight (D.actAt 0) T ≫ D.vertexBar =
      D.vertexBar ▷ D.A ≫ actFirstRight false (D.actAt 0) T := by
    have e : actSecondRight (D.actAt 0) T ≫ D.alphaBar =
        D.alphaBar ▷ D.A ≫ actFirstRight false (D.actAt 0) T := D.alphaBar_right_first
    simp only [SpecialOrbifoldDatum.vertexBar, comp_whiskerRight, Category.assoc, T] at e ⊢
    rw [actFirstRight_natural_fst _ (D.actAt_sheetWeight 1 0), ← reassoc_of% e,
      reassoc_of% actSecondRight_natural_fst]
  have ht : actSecondRight (D.actAt 0) T ≫ (D.vertexBar ≫ (β_ T T).inv) =
      (D.vertexBar ≫ (β_ T T).inv) ▷ D.A ≫ actSecondRight (D.actAt 0) T := by
    rw [comp_whiskerRight, Category.assoc, hβ, ← reassoc_of% hv]
  have u : d ▷ T ≫ transpose T S D.vertexBar =
      (α_ D.A S T).hom ≫ D.A ◁ transpose T S D.vertexBar ≫ (α_ D.A T S).inv ≫
        (β_ T D.A).inv ▷ S ≫ (α_ T D.A S).hom ≫ T ◁ d := by
    have h := transpose_cross_left D.isRibbon ht
    rwa [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
  have core : actFirstLeft d T ≫ (transpose T S D.vertexBar ≫ (β_ T S).hom) =
      D.A ◁ (transpose T S D.vertexBar ≫ (β_ T S).hom) ≫ actFirstLeft d T := by
    simp only [actFirstLeft, Category.assoc]
    rw [reassoc_of% u, braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom]
    simp
    rfl
  have eq₀ : (S ◁ (turnWeight D).hom ≫ transpose T S D.vertexBar ≫ zi ▷ S) ≫ (β_ T S).hom =
      S ◁ (turnWeight D).hom ≫ (transpose T S D.vertexBar ≫ (β_ T S).hom) ≫ S ◁ zi := by
    simp only [Category.assoc]
    exact congrArg (fun x => S ◁ (turnWeight D).hom ≫ transpose T S D.vertexBar ≫ x)
      (braiding_naturality_left zi S)
  have final : ∀ K, K = S ◁ (turnWeight D).hom ≫ (transpose T S D.vertexBar ≫ (β_ T S).hom) ≫
      S ◁ zi → actFirstLeft d T ≫ K = D.A ◁ K ≫ actFirstLeft d T := by
    rintro _ rfl
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at core ⊢
    rw [actFirstLeft_natural_snd, ← reassoc_of% core, reassoc_of% actFirstLeft_natural_snd]
  exact final _ ((congrArg (· ≫ _) (rightTurn_sideVertexBar_eq D)).trans eq₀)

section Programme

variable {A₂ A₇ Aᵢ Aⱼ : C}

/-- The back programme at the saddles of a window, on the turns of the datum. -/
abbrev saddlesBackAt (A₂ A₇ Aᵢ Aⱼ R : C) :=
  saddleProgrammeBack (A₀ := D.T) (A₁ := (D.Tᘁ : C)) (A₂ := A₂) (Aᵢ := Aᵢ) (A₇ := A₇) (Aⱼ := Aⱼ)
    (A₈ := D.T) (A₉ := (D.Tᘁ : C)) (NeutralBraiding.ofBraided C)
    (crossTurnBack θ D.T (windowCoupons D true 0)) (saddleTurnBack θ D.T (windowCoupons D true 1))
    trivial trivial trivial trivial R

/-- The back programme at the flips of a window, on the turns of the datum. -/
abbrev flipsBackAt (A₂ A₇ Aᵢ Aⱼ R : C) :=
  flipProgrammeBack (A₀ := D.T) (A₁ := (D.Tᘁ : C)) (A₂ := A₂) (Aᵢ := Aᵢ) (A₇ := A₇) (Aⱼ := Aⱼ)
    (A₈ := D.T) (A₉ := (D.Tᘁ : C)) (NeutralBraiding.ofBraided C)
    (rightTurn θ D.T (windowCoupons D true 2)) (rightTurn θ D.T (windowCoupons D true 3))
    (leftTurn θ D.T (windowCoupons D true 4)) (halfTurn θ D.T (windowCoupons D true 5))
    (leftTurn θ D.T (windowCoupons D true 6)) (windowCoupons D true 7)
    (leftTurn θ D.T (windowCoupons D true 8)) trivial trivial trivial trivial R

/-- The contraction of the left gap is absorbed by a letter. -/
theorem window_absorb_gap_left (R : C) :
    couponFront (leftTurn θ D.T (sideVertex D) ≫ rightTurn θ D.T (sideVertexBar D)) _ ≫
        saddlesBackAt D A₂ A₇ Aᵢ Aⱼ R ≫ flipsBackAt D A₂ A₇ Aᵢ Aⱼ R =
      saddlesBackAt D A₂ A₇ Aᵢ Aⱼ R ≫ flipsBackAt D A₂ A₇ Aᵢ Aⱼ R := by
  rw [gapFlip_comp]
  exact programme_absorb_left _ _ _ _ _ _ _ _ _ D.comul_mul (D.actAt_one 0) (D.actAt_mul 0)
    (isCrossing_gapFlip D).left (vertexBar_isBalanced D) R

/-- The contraction of the middle gap is absorbed by a letter. -/
theorem window_absorb_gap_middle (R : C) :
    D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ Aᵢ ◁ A₂ ◁
        couponFront (leftTurn θ D.T (sideVertex D) ≫ rightTurn θ D.T (sideVertexBar D)) _ ≫
          saddlesBackAt D A₂ A₇ Aᵢ Aⱼ R ≫ flipsBackAt D A₂ A₇ Aᵢ Aⱼ R =
      saddlesBackAt D A₂ A₇ Aᵢ Aⱼ R ≫ flipsBackAt D A₂ A₇ Aᵢ Aⱼ R := by
  rw [gapFlip_comp]
  exact programme_absorb_middle _ _ _ _ _ _ _ _ _ D.comul_mul (θ.app D.A) (D.actAt_one 0)
    (D.actAt_mul 0) (saddleTurnBack_cross D.isRibbon (crossVertex_right_second D))
    (crossTurnBack_cross D.isRibbon (crossVertex_right_second D)) (cornerFlip_isBalanced D) R

/-- The contraction of the right gap is absorbed by a letter. -/
theorem window_absorb_gap_right (R : C) :
    D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ Aᵢ ◁ A₂ ◁ D.T ◁ (D.Tᘁ : C) ◁ A₇ ◁ Aⱼ ◁ (D.Tᘁ : C) ◁
        couponFront (leftTurn θ D.T (sideVertex D) ≫ rightTurn θ D.T (sideVertexBar D)) R ≫
          saddlesBackAt D A₂ A₇ Aᵢ Aⱼ R ≫ flipsBackAt D A₂ A₇ Aᵢ Aⱼ R =
      saddlesBackAt D A₂ A₇ Aᵢ Aⱼ R ≫ flipsBackAt D A₂ A₇ Aᵢ Aⱼ R := by
  rw [gapFlip_comp]
  exact programme_absorb_right _ _ _ _ _ _ _ _ _ D.comul_mul (D.actAt_one 0) (D.actAt_mul 0)
    (isCrossing_gapFlip D).right (halfTurn_vertexBar_isBalanced D) R

/-- The contraction at the right slot is absorbed by a letter. -/
theorem window_absorb_slot (R : C) :
    D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ Aᵢ ◁ A₂ ◁ D.T ◁ (D.Tᘁ : C) ◁ A₇ ◁ Aⱼ ◁
        couponFront (contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft)
          ((D.Tᘁ : C) ⊗ R) ≫ saddlesBackAt D A₂ A₇ Aᵢ Aⱼ R ≫ flipsBackAt D A₂ A₇ Aᵢ Aⱼ R =
              saddlesBackAt D A₂ A₇ Aᵢ Aⱼ R ≫ flipsBackAt D A₂ A₇ Aᵢ Aⱼ R :=
  programme_absorb_slot _ _ _ _ _ _ _ _ _ D.comul_mul (dualActLeft_one D.bimodule.one_actLeft)
    (dualActLeft_mul D.bimodule.mul_actLeft)
    (crossTurnBack_right_dual (crossVertex_left D)) (gapFlip_isBalanced D) R

/-- The contraction round the left slot, behind the flip of the middle gap, is absorbed by the
saddle. -/
theorem window_absorb_slit (R : C) :
    D.T ◁ (D.Tᘁ : C) ◁ slitFlip (contraction (D.actAt 0) (dualActRight θ (D.actAt 0))) Aᵢ A₂
          (D.T ⊗ (A₇ ⊗ (Aⱼ ⊗ ((D.Tᘁ : C) ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗ R)))))) ≫
        D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ Aᵢ ◁ A₂ ◁
          couponFront (rightTurn θ D.T (sideVertexBar D)) _ ≫ saddlesBackAt D A₂ A₇ Aᵢ Aⱼ R =
      D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ Aᵢ ◁ A₂ ◁
          couponFront (rightTurn θ D.T (sideVertexBar D)) _ ≫ saddlesBackAt D A₂ A₇ Aᵢ Aⱼ R :=
  programme_absorb_slit D.comul_mul _ _ (D.actAt_one 0) (D.actAt_mul 0) (gapFlip_crossed D)
    (saddleTurnBack_balanced D.isRibbon (crossVertex_right_first D)) R

end Programme

end FieldTheoryResults.Orbifold
