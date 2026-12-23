/-
A triangle at the end of a row closes to a weight.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Average.BubbleLaws
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.DualMates
import Canon.Lemmas.Pivotal.AxisFubini
import Canon.Lemmas.TensorCat.ExactPairing

/-!
# The ears of a row

At the ends of the row of a book stand triangles with two sides on the rim.  Where such a line is
joined to the objects beside it over `A`, with the weights of the two sides, its loop is by the
law of the bubble `φ⁻²` times the weight `ψ²` of the common side on the object.

## Main results

* `FieldTheoryResults.Orbifold.unit_comul_central`: a central map passes the coproduct of the unit.
* `FieldTheoryResults.Orbifold.loop_weights_contraction`: the loop of a line beside an object.
* `FieldTheoryResults.Orbifold.ribbonTrace_weights_contraction`: the trace with such a line.
* `FieldTheoryResults.Orbifold.ribbonTrace_dual_eq`: a trace with a dual line on the left is the trace of
  its loop on the left.
* `FieldTheoryResults.Orbifold.ribbonTrace_dualWeights_contraction`: the trace with a dual line on the
  left.
* `FieldTheoryResults.Orbifold.ribbonTrace_rightEars`, `ribbonTrace_leftEars`: two lines at an end.
* `FieldTheoryResults.Orbifold.ribbonTrace_ears`: the four lines at the ends leave `φ⁻⁸` and the weights
  of the outer regions.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **A central map passes the coproduct of the unit.** -/
theorem unit_comul_central {A : C} [FrobeniusObj A] {f : A ⟶ A} (hf : IsCentralEnd f) :
    η[A] ≫ Δ[A] ≫ A ◁ f = η[A] ≫ f ≫ Δ[A] := by
  have h1 : (ρ_ A).inv ≫ A ◁ (η[A] ≫ f) ≫ μ[A] = f := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← hf.mul_left,
      MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]
  have h2 : f = (λ_ A).inv ≫ η[A] ▷ A ≫ A ◁ f ≫ μ[A] := by
    rw [← hf.mul_left, MonObj.one_mul_assoc, Iso.inv_hom_id_assoc]
  calc
    _ = η[A] ≫ Δ[A] ≫ A ◁ ((ρ_ A).inv ≫ A ◁ (η[A] ≫ f) ≫ μ[A]) := by rw [h1]
    _ = (η[A] ≫ Δ[A]) ⊗≫ (A ⊗ A) ◁ (η[A] ≫ f) ⊗≫ A ◁ μ[A] := by monoidal
    _ = η[A] ≫ (ρ_ A).inv ≫ (Δ[A] ▷ 𝟙_ C ≫ (A ⊗ A) ◁ (η[A] ≫ f)) ≫ (α_ A A A).hom ≫
        A ◁ μ[A] := by monoidal
    _ = η[A] ≫ (ρ_ A).inv ≫ A ◁ (η[A] ≫ f) ≫ μ[A] ≫ Δ[A] := by
      rw [← whisker_exchange, FrobeniusObj.mul_comul]; simp only [Category.assoc]
    _ = _ := by rw [← reassoc_of% h1]

/-- **A central map passes the coproduct of the unit on its other side.** -/
theorem unit_comul_central' {A : C} [FrobeniusObj A] {f : A ⟶ A} (hf : IsCentralEnd f) :
    η[A] ≫ Δ[A] ≫ f ▷ A = η[A] ≫ f ≫ Δ[A] := by
  have h1 : (λ_ A).inv ≫ (η[A] ≫ f) ▷ A ≫ μ[A] = f := by
    rw [comp_whiskerRight, Category.assoc, ← hf.mul_right, MonObj.one_mul_assoc,
      Iso.inv_hom_id_assoc]
  calc
    _ = η[A] ≫ Δ[A] ≫ ((λ_ A).inv ≫ (η[A] ≫ f) ▷ A ≫ μ[A]) ▷ A := by rw [h1]
    _ = (η[A] ≫ Δ[A]) ⊗≫ (η[A] ≫ f) ▷ (A ⊗ A) ⊗≫ μ[A] ▷ A := by monoidal
    _ = η[A] ≫ (λ_ A).inv ≫ (𝟙_ C ◁ Δ[A] ≫ (η[A] ≫ f) ▷ (A ⊗ A)) ≫ (α_ A A A).inv ≫
        μ[A] ▷ A := by monoidal
    _ = η[A] ≫ (λ_ A).inv ≫ (η[A] ≫ f) ▷ A ≫ μ[A] ≫ Δ[A] := by
      rw [whisker_exchange, FrobeniusObj.mul_comul']; simp only [Category.assoc]
    _ = _ := by rw [← reassoc_of% h1]

variable [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  (D : SpecialOrbifoldDatum k θ) {N : C}

/-- **The loop of a line beside an object**: with the weights of its two free sides it is `φ⁻²`
times the weight of the common side. -/
theorem loop_weights_contraction (r : N ⊗ D.A ⟶ N) :
    loop θ (N ◁ (D.weightAt 1 ≫ D.weightAt 0) ≫ contraction r D.bimodule.actLeft) =
      ((D.phi ^ (-2 : ℤ) : kˣ) : k) • actRightBy r (D.psi.hom ≫ D.psi.hom) := by
  let c := (ρ_ N).inv ≫ N ◁ (η[D.A] ≫ Δ[D.A]) ≫ (α_ N D.A D.A).inv ≫ r ▷ D.A
  let w := D.weightAt 1 ≫ D.weightAt 0
  let B := (ρ_ D.A).inv ≫ D.A ◁ (η_ D.T (D.Tᘁ : C) ≫ w ▷ (D.Tᘁ : C)) ≫
    (α_ D.A D.T (D.Tᘁ : C)).inv ≫ D.bimodule.actLeft ▷ (D.Tᘁ : C) ≫ evaluationTwisted θ D.T
  have hB : B = ((D.phi ^ (-2 : ℤ) : kˣ) : k) • (D.psi.hom ≫ D.psi.hom ≫ ε[D.A]) := by
    have h := D.bubble_fst_snd
    simp only [B, w, weightAt, Category.assoc]
    exact h
  have hl : loop θ ((α_ N D.A D.T).hom ≫ N ◁ (D.A ◁ w ≫ D.bimodule.actLeft)) =
      N ◁ B ≫ (ρ_ N).hom := by
    simp only [loop, B]
    monoidal
  rw [show N ◁ w ≫ contraction r D.bimodule.actLeft =
      c ▷ D.T ≫ (α_ N D.A D.T).hom ≫ N ◁ (D.A ◁ w ≫ D.bimodule.actLeft) by
    rw [contraction_eq, ← Category.assoc (N ◁ w)]
    rw [whisker_exchange, Category.assoc]
    simp [c], loop_whiskerRight_comp, hl, hB]
  simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
  congr 1
  calc
    _ = (ρ_ N).inv ≫ N ◁ ((η[D.A] ≫ Δ[D.A] ≫ D.A ◁ (D.psi.hom ≫ D.psi.hom)) ≫
        D.A ◁ ε[D.A] ≫ (ρ_ D.A).hom) ≫ r := by
      simp only [c, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc]
      monoidal
    _ = _ := by
      rw [unit_comul_central (D.isCentralEnd_psi.comp D.isCentralEnd_psi)]
      simp only [Category.assoc, ComonObj.comul_counit_assoc, Iso.inv_hom_id, Category.comp_id,
        actRightBy]

/-- **The trace with a line at the end**: it leaves `φ⁻²` times the weight of the common side. -/
theorem ribbonTrace_weights_contraction (r : N ⊗ D.A ⟶ N) (f : N ⟶ N) :
    TensorCat.ribbonTrace θ
        (f ▷ D.T ≫ N ◁ (D.weightAt 1 ≫ D.weightAt 0) ≫ contraction r D.bimodule.actLeft) =
      ((D.phi ^ (-2 : ℤ) : kˣ) : k) •
        TensorCat.ribbonTrace θ (f ≫ actRightBy r (D.psi.hom ≫ D.psi.hom)) := by
  rw [← ribbonTrace_loop θ D.isRibbon.1, loop_whiskerRight_comp, loop_weights_contraction,
    Linear.comp_smul, TensorCat.ribbonTrace_smul]

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **A trace with a dual line on the left** is the trace of its loop through the line. -/
theorem ribbonTrace_dual_eq (hθ : TensorCat.IsRibbon θ) {T V : C}
    (h : (Tᘁ : C) ⊗ V ⟶ (Tᘁ : C) ⊗ V) :
    TensorCat.ribbonTrace θ h = TensorCat.ribbonTrace θ
      ((λ_ V).inv ≫ η_ T (Tᘁ : C) ▷ V ≫ (α_ T (Tᘁ : C) V).hom ≫ T ◁ h ≫
        (α_ T (Tᘁ : C) V).inv ≫ evaluationTwisted θ T ▷ V ≫ (λ_ V).hom) := by
  let ip : ExactPairing T (Tᘁ : C) := inferInstance
  have hc := hθ.1.whiskerRight_app_comp_monodromy_comp_evaluation T (Tᘁ : C)
  let iT := TensorCat.twistedPairing θ T
  let iP := Pivotal.twistedSwap (Tᘁ : C) T (θ.app (Tᘁ : C))
  let iV := TensorCat.twistedPairing θ V
  let iU := @ExactPairing.tensor C _ _ (Tᘁ : C) V T (Vᘁ : C) iT _
  let iV' := @ExactPairing.tensor C _ _ (Vᘁ : C) T V (Tᘁ : C) iV iP
  have hε : @ExactPairing.evaluation C _ _ T (Tᘁ : C) iP =
      @ExactPairing.evaluation C _ _ T (Tᘁ : C) ip := by
    simp only [iP, iT, Pivotal.twistedSwap_evaluation, Pivotal.swapEvaluation, Iso.app_hom]
    rw [← BraidedCategory.braiding_naturality_right_assoc, ← whisker_exchange_assoc]
    simp only [Pivotal.monodromy, Category.assoc, Functor.id_obj] at hc ⊢
    rw [hc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id_app]
    simp
  have hη : @ExactPairing.coevaluation C _ _ T (Tᘁ : C) iP =
      @ExactPairing.coevaluation C _ _ T (Tᘁ : C) ip :=
    ExactPairing.coevaluation_eq_of_evaluation_eq iP ip hε
  have hm := Pivotal.matesAgree_twistedSwap_tensor (Tᘁ : C) T V (Vᘁ : C) ((Vᘁ : C) ⊗ T)
    (θ.app (Tᘁ : C)) (θ.app V) (θ.app ((Tᘁ : C) ⊗ V))
    (by simpa [Pivotal.monodromy] using hθ.1 (Tᘁ : C) V)
  calc
    _ = @Pivotal.leftTrace C _ _ ((Tᘁ : C) ⊗ V) ((Vᘁ : C) ⊗ T) iU iV' h := by
      rw [← @TensorCat.IsRibbon.leftTrace_eq_ribbonTrace C _ _ _ _ _ hθ _ _ iU h]
      exact @Pivotal.leftTrace_eq_of_matesAgree C _ _ _ _ _ iU
        (Pivotal.twistedSwap _ _ (θ.app _)) iU iV' hm h
    _ = @Pivotal.leftTrace C _ _ V (Vᘁ : C) _ iV
        (@Pivotal.leftPartialTrace C _ _ (Tᘁ : C) T iT iP V V h) :=
      @Pivotal.leftTrace_tensor C _ _ (Tᘁ : C) T iT iP V (Vᘁ : C) _ iV h
    _ = _ := by
      rw [hθ.leftTrace_eq_ribbonTrace V (Vᘁ : C)]
      refine congrArg _ ?_
      simp only [Pivotal.leftPartialTrace]
      rw [hη, evaluationTwisted_eq]

/-- **The trace with a dual line on the left end**: it leaves `φ⁻²` times the weight of the
common side. -/
theorem ribbonTrace_dualWeights_contraction (l : D.A ⊗ N ⟶ N) (f : N ⟶ N) :
    TensorCat.ribbonTrace θ ((D.Tᘁ : C) ◁ f ≫ ((D.weightAt 1 ≫ D.weightAt 0)ᘁ : _) ▷ N ≫
        contraction (dualActLeft D.bimodule.actLeft) l) =
      ((D.phi ^ (-2 : ℤ) : kˣ) : k) •
        TensorCat.ribbonTrace θ (f ≫ actLeftBy l (D.psi.hom ≫ D.psi.hom)) := by
  let w := D.weightAt 1 ≫ D.weightAt 0
  let B := (ρ_ D.A).inv ≫ D.A ◁ (η_ D.T (D.Tᘁ : C) ≫ w ▷ (D.Tᘁ : C)) ≫
    (α_ D.A D.T (D.Tᘁ : C)).inv ≫ D.bimodule.actLeft ▷ (D.Tᘁ : C) ≫ evaluationTwisted θ D.T
  have hB : B = ((D.phi ^ (-2 : ℤ) : kˣ) : k) • (D.psi.hom ≫ D.psi.hom ≫ ε[D.A]) := by
    have h := D.bubble_fst_snd
    simp only [B, w, weightAt, Category.assoc]
    exact h
  have hw : D.A ◁ w ≫ D.bimodule.actLeft = D.bimodule.actLeft ≫ w := by
    simp only [w, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [D.actLeft_weightAt, reassoc_of% D.actLeft_weightAt]
  rw [ribbonTrace_dual_eq D.isRibbon]
  rw [← TensorCat.ribbonTrace_smul]
  congr 1
  let x := η[D.A] ≫ Δ[D.A]
  have hd : (η_ D.T (D.Tᘁ : C) ≫ w ▷ (D.Tᘁ : C)) ▷ D.A ≫ (α_ D.T (D.Tᘁ : C) D.A).hom ≫
      D.T ◁ dualActLeft D.bimodule.actLeft ≫ evaluationTwisted θ D.T = (λ_ D.A).hom ≫ B := by
    have e : η_ D.T (D.Tᘁ : C) ▷ D.A ≫ (α_ D.T (D.Tᘁ : C) D.A).hom ≫
        D.T ◁ dualActLeft D.bimodule.actLeft = _ := coevaluation_dualActLeft D.bimodule.actLeft
    simp only [B, comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, reassoc_of% e,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      ← comp_whiskerRight_assoc, hw]
  calc
    _ = 𝟙 _ ⊗≫ (η_ D.T (D.Tᘁ : C) ▷ N ≫ (D.T ⊗ (D.Tᘁ : C)) ◁ f) ⊗≫
        D.T ◁ (wᘁ) ▷ N ⊗≫ (D.T ⊗ (D.Tᘁ : C)) ◁ (x ▷ N) ⊗≫
        ((D.T ◁ dualActLeft D.bimodule.actLeft) ▷ (D.A ⊗ N) ≫ (D.T ⊗ (D.Tᘁ : C)) ◁ l) ⊗≫
        evaluationTwisted θ D.T ▷ N ⊗≫ 𝟙 _ := by
      simp only [contraction, MonoidalCategory.tensorHom_def, x, w]
      monoidal
    _ = f ⊗≫ (𝟙 (𝟙_ C) ≫ η_ D.T (D.Tᘁ : C) ≫ D.T ◁ (wᘁ)) ▷ N ⊗≫
        (D.T ⊗ (D.Tᘁ : C)) ◁ (x ▷ N) ⊗≫
        (D.T ◁ dualActLeft D.bimodule.actLeft) ▷ (D.A ⊗ N) ⊗≫
        ((D.T ⊗ (D.Tᘁ : C)) ◁ l ≫ evaluationTwisted θ D.T ▷ N) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = f ⊗≫ ((η_ D.T (D.Tᘁ : C) ≫ w ▷ (D.Tᘁ : C)) ▷ N ≫
        (D.T ⊗ (D.Tᘁ : C)) ◁ ((λ_ N).inv ≫ x ▷ N)) ⊗≫
        ((D.T ◁ dualActLeft D.bimodule.actLeft ≫ evaluationTwisted θ D.T) ▷ (D.A ⊗ N)) ⊗≫
        l ⊗≫ 𝟙 _ := by
      rw [coevaluation_comp_rightAdjointMate, Category.id_comp, whisker_exchange]
      monoidal
    _ = f ⊗≫ x ▷ N ⊗≫ ((η_ D.T (D.Tᘁ : C) ≫ w ▷ (D.Tᘁ : C)) ▷ D.A ≫
        (α_ D.T (D.Tᘁ : C) D.A).hom ≫
        D.T ◁ dualActLeft D.bimodule.actLeft ≫ evaluationTwisted θ D.T) ▷ (D.A ⊗ N) ⊗≫
        l ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = f ≫ (λ_ N).inv ≫ (η[D.A] ≫ Δ[D.A] ≫ (B ▷ D.A) ≫ (λ_ D.A).hom) ▷ N ≫ l := by
      rw [hd]; simp only [x]; monoidal
    _ = _ := by
      have hg := unit_comul_central' (D.isCentralEnd_psi.comp D.isCentralEnd_psi)
      rw [hB, ← Category.assoc D.psi.hom D.psi.hom ε[D.A]]
      simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
      rw [comp_whiskerRight (D.psi.hom ≫ D.psi.hom), Category.assoc, reassoc_of% hg,
        ComonObj.counit_comul_assoc, Iso.inv_hom_id, Category.comp_id, actLeftBy]

/-- The dual of a map linear for the left action is linear for the dual action. -/
theorem whiskerRight_rightAdjointMate {f : D.T ⟶ D.T}
    (hf : D.A ◁ f ≫ D.bimodule.actLeft = D.bimodule.actLeft ≫ f) :
    (fᘁ : _) ▷ D.A ≫ dualActLeft D.bimodule.actLeft =
      dualActLeft D.bimodule.actLeft ≫ (fᘁ : _) := by
  refine evaluation_hom_ext ?_
  simp only [comp_whiskerRight, Category.assoc]
  rw [dualActLeft_evaluation, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc, dualActLeft_evaluation,
    associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hf]

/-- The weights of the two sheets of a line in either order. -/
theorem weightAt_rev_weightAt (i : Fin 2) :
    D.weightAt i.rev ≫ D.weightAt i = D.weightAt 1 ≫ D.weightAt 0 := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rfl
  · simp only [weightAt_eq_sheetWeight, Fin.isValue, show (1 : Fin 2).rev = 0 from rfl,
      Category.assoc]
    rw [reassoc_of% D.sheetWeight_comm 0 1, D.sheetWeight_comm 0 1,
      reassoc_of% D.sheetWeight_comm 0 1, reassoc_of% D.sheetWeight_comm 0 1]

/-- **Two lines at the right end**: joined at the sheet `i` of the inner one, with the weights
of their free sides, they leave `φ⁻⁴` and the weight of the right side of the object. -/
theorem ribbonTrace_rightEars (r : N ⊗ D.A ⟶ N) (f : N ⟶ N) (i : Fin 2) :
    TensorCat.ribbonTrace θ
        ((f ▷ D.T ≫ N ◁ D.weightAt i.rev ≫ contraction r D.bimodule.actLeft) ▷ D.T ≫
          (N ⊗ D.T) ◁ (D.weightAt 1 ≫ D.weightAt 0) ≫
            contraction (actSecondRight (D.actAt i) N) D.bimodule.actLeft) =
      ((D.phi ^ (-2 : ℤ) : kˣ) : k) ^ 2 •
        TensorCat.ribbonTrace θ (f ≫ actRightBy r (D.psi.hom ≫ D.psi.hom)) := by
  rw [ribbonTrace_weights_contraction, actRightBy_actSecondRight, ← weightAt_eq]
  simp only [Category.assoc]
  rw [← whiskerLeft_comp_contraction D (D.actLeft_weightAt i),
    ← MonoidalCategory.whiskerLeft_comp_assoc, weightAt_rev_weightAt,
    ribbonTrace_weights_contraction, smul_smul, sq]

/-- **Two dual lines at the left end**: joined at the sheet `j` of the inner one, they leave
`φ⁻⁴` and the weight of the left side of the object. -/
theorem ribbonTrace_leftEars (l : D.A ⊗ N ⟶ N) (g : N ⟶ N) (j : Fin 2) :
    TensorCat.ribbonTrace θ
        ((D.Tᘁ : C) ◁ ((D.Tᘁ : C) ◁ g ≫ ((D.weightAt j.rev)ᘁ : _) ▷ N ≫
            contraction (dualActLeft D.bimodule.actLeft) l) ≫
          ((D.weightAt 1 ≫ D.weightAt 0)ᘁ : _) ▷ ((D.Tᘁ : C) ⊗ N) ≫
            contraction (dualActLeft D.bimodule.actLeft)
              (actFirstLeft (dualActRight θ (D.actAt j)) N)) =
      ((D.phi ^ (-2 : ℤ) : kˣ) : k) ^ 2 •
        TensorCat.ribbonTrace θ (g ≫ actLeftBy l (D.psi.hom ≫ D.psi.hom)) := by
  rw [ribbonTrace_dualWeights_contraction, actLeftBy_actFirstLeft,
    ← rightAdjointMate_actRightBy D.isRibbon, ← weightAt_eq]
  simp only [Category.assoc]
  rw [← whiskerRight_comp_contraction D (whiskerRight_rightAdjointMate D (D.actLeft_weightAt j)),
    ← comp_whiskerRight_assoc, ← comp_rightAdjointMate]
  have e : D.weightAt j ≫ D.weightAt j.rev = D.weightAt 1 ≫ D.weightAt 0 := by
    have h := weightAt_rev_weightAt D j.rev
    rwa [Fin.rev_rev] at h
  rw [e, ribbonTrace_dualWeights_contraction, smul_smul, sq]

/-- **The four lines at the ends of a row**: they leave `φ⁻⁸` and the weights of the regions
outside the object. -/
theorem ribbonTrace_ears (l : D.A ⊗ N ⟶ N) (r : N ⊗ D.A ⟶ N) (f : N ⟶ N) (i j : Fin 2) :
    TensorCat.ribbonTrace θ
        ((D.Tᘁ : C) ◁ ((D.Tᘁ : C) ◁
            ((f ▷ D.T ≫ N ◁ D.weightAt i.rev ≫ contraction r D.bimodule.actLeft) ▷ D.T ≫
              (N ⊗ D.T) ◁ (D.weightAt 1 ≫ D.weightAt 0) ≫
                contraction (actSecondRight (D.actAt i) N) D.bimodule.actLeft) ≫
            ((D.weightAt j.rev)ᘁ : _) ▷ ((N ⊗ D.T) ⊗ D.T) ≫
              contraction (dualActLeft D.bimodule.actLeft)
                (actFirstLeft (actFirstLeft l D.T) D.T)) ≫
          ((D.weightAt 1 ≫ D.weightAt 0)ᘁ : _) ▷ ((D.Tᘁ : C) ⊗ ((N ⊗ D.T) ⊗ D.T)) ≫
            contraction (dualActLeft D.bimodule.actLeft)
              (actFirstLeft (dualActRight θ (D.actAt j)) ((N ⊗ D.T) ⊗ D.T))) =
      ((D.phi ^ (-2 : ℤ) : kˣ) : k) ^ 4 •
        TensorCat.ribbonTrace θ (f ≫ actRightBy r (D.psi.hom ≫ D.psi.hom) ≫
          actLeftBy l (D.psi.hom ≫ D.psi.hom)) := by
  rw [ribbonTrace_leftEars, actLeftBy_actFirstLeft, actLeftBy_actFirstLeft,
    TensorCat.ribbonTrace_comm, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
    ribbonTrace_rightEars, smul_smul, ← pow_add]
  congr 1
  rw [Category.assoc, TensorCat.ribbonTrace_comm]
  simp only [Category.assoc]

end FieldTheoryResults.Orbifold

end
