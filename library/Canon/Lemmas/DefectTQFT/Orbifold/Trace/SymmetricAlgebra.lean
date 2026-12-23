/-
Traces over a symmetric separable Frobenius algebra.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BendCoaction
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BubbleLoop
import Canon.Lemmas.Pivotal.AxisFubini

/-!
# Traces over a symmetric separable Frobenius algebra

For a symmetric `Δ`-separable Frobenius algebra `A` the cap of the second duality is the
copairing moved onto the dual, so traces over `A` are values of the counit.

* `DefectTQFT.coevaluationTwisted_eq_copairing`: that description of the cap.
* `DefectTQFT.ribbonTrace_centralEnd`: the trace of a central endomorphism `g` is `ε (g 1)`.
* `DefectTQFT.leftTrace_contraction`, `DefectTQFT.loop_contraction_mul`: the trace over `A` of
  the contraction with the multiplication is the identity of the module.
* `DefectTQFT.ribbonTrace_whiskerLeft_comp`: a factor beside a traced one.
-/

universe v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The left partial trace of a map of `T ⊗ X`, closed by the twisted cap. -/
def loopLeft (θ : 𝟭 C ≅ 𝟭 C) {T M N : C} (F : T ⊗ M ⟶ T ⊗ N) : M ⟶ N :=
  (λ_ M).inv ≫ TensorCat.coevaluationTwisted θ T ▷ M ≫ (α_ (Tᘁ : C) T M).hom ≫
    (Tᘁ : C) ◁ F ≫ (α_ (Tᘁ : C) T N).inv ≫ ε_ T (Tᘁ : C) ▷ N ≫ (λ_ N).hom

/-- A map after the left partial trace. -/
theorem loopLeft_comp_whiskerLeft {T M N N' : C} (F : T ⊗ M ⟶ T ⊗ N) (g : N ⟶ N') :
    loopLeft θ (F ≫ T ◁ g) = loopLeft θ F ≫ g := by
  simp only [loopLeft]
  calc
    _ = 𝟙 _ ⊗≫ TensorCat.coevaluationTwisted θ T ▷ M ⊗≫ (Tᘁ : C) ◁ F ⊗≫
        (((Tᘁ : C) ⊗ T) ◁ g ≫ ε_ T (Tᘁ : C) ▷ N') ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- A factor beside a traced one: the trace of `(T ◁ h) ≫ F` is that of `h` against the left
partial trace of `F`. -/
theorem ribbonTrace_whiskerLeft_comp (hθ : TensorCat.IsRibbon θ) {T X Y : C} (h : X ⟶ Y)
    (F : T ⊗ Y ⟶ T ⊗ X) : TensorCat.ribbonTrace θ (T ◁ h ≫ F) =
      TensorCat.ribbonTrace θ (h ≫ loopLeft θ F) := by
  let _ := TensorCat.twistedPairing θ T
  have hc : TensorCat.coevaluationTwisted θ T = η_ (Tᘁ : C) T :=
    ModifiedTrace.coevaluation_comp_braiding_comp_twist hθ T
  have e : ∀ {V W : C} (G : T ⊗ V ⟶ T ⊗ W),
      loopLeft θ G = Pivotal.leftPartialTrace T (Tᘁ : C) G := fun G => by
    rw [loopLeft, Pivotal.leftPartialTrace, hc]
  rw [hθ.ribbonTrace_eq_ribbonTrace_leftPartialTrace, e,
    Pivotal.leftPartialTrace_comp_left]

variable {A X : C} [FrobeniusObj A]

/-- The twisted cap of a symmetric Frobenius algebra is the copairing moved onto the dual. -/
theorem coevaluationTwisted_eq_copairing (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) :
    TensorCat.coevaluationTwisted θ A =
      (η[A] ≫ Δ[A]) ≫ TensorCat.pairingMapRight A ε[A] ▷ A := by
  rw [show TensorCat.pairingMapRight A ε[A] = TensorCat.pairingMapLeft A θ ε[A] from hs]
  unfold TensorCat.pairingMapLeft
  generalize hc : η[A] ≫ Δ[A] = c
  generalize TensorCat.coevaluationTwisted θ A = w
  symm
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ c ≫ w ▷ (A ⊗ A)) ⊗≫ (Aᘁ : C) ◁ (μ[A] ≫ ε[A]) ▷ A ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ w ⊗≫ (Aᘁ : C) ◁ ((ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫
          (μ[A] ≫ ε[A]) ▷ A ≫ (λ_ A).hom) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by subst hc; rw [copairing_form_left]; monoidal

omit [BraidedCategory C] in
/-- The pairing map followed by the evaluation is the pairing. -/
theorem pairingMapRight_evaluation :
    TensorCat.pairingMapRight A ε[A] ▷ A ≫ ε_ A (Aᘁ : C) = μ[A] ≫ ε[A] := by
  unfold TensorCat.pairingMapRight
  generalize μ[A] ≫ ε[A] = q
  calc _ = 𝟙 _ ⊗≫ A ◁ η_ A (Aᘁ : C) ▷ A ⊗≫
        (q ▷ ((Aᘁ : C) ⊗ A) ≫ 𝟙_ C ◁ ε_ A (Aᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (η_ A (Aᘁ : C) ▷ A ⊗≫ A ◁ ε_ A (Aᘁ : C)) ⊗≫ q := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- The trace of a central endomorphism of a symmetric separable Frobenius algebra. -/
theorem ribbonTrace_centralEnd (hθ : TensorCat.IsRibbon θ)
    (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) (hA : Δ[A] ≫ μ[A] = 𝟙 A) {g : A ⟶ A}
    (hg : IsCentralEnd g) : TensorCat.ribbonTrace θ g = η[A] ≫ g ≫ ε[A] := by
  let _ := TensorCat.twistedPairing θ A
  have h := (hθ.leftTrace_eq_ribbonTrace A (Aᘁ : C) g).symm
  refine h.trans ?_
  change @ExactPairing.coevaluation C _ _ (Aᘁ : C) A (TensorCat.twistedPairing θ A) ≫
    (Aᘁ : C) ◁ g ≫ ε_ A (Aᘁ : C) = _
  rw [show η_ (Aᘁ : C) A = TensorCat.coevaluationTwisted θ A from
      (ModifiedTrace.coevaluation_comp_braiding_comp_twist hθ A).symm,
    coevaluationTwisted_eq_copairing hs, Category.assoc, ← whisker_exchange_assoc,
    pairingMapRight_evaluation, ← reassoc_of% hg.mul_left, Category.assoc,
    reassoc_of% hA]

/-- The left partial trace over `A` of the contraction with the multiplication. -/
theorem leftTrace_contraction (hs : TensorCat.IsSymmetricAlgebra A θ ε[A])
    (hA : Δ[A] ≫ μ[A] = 𝟙 A) {l : A ⊗ X ⟶ X} (one_l : η[A] ▷ X ≫ l = (λ_ X).hom) :
    loopLeft θ (contraction μ[A] l) = 𝟙 X := by
  have hD : ∀ {Z : C} (m : A ⊗ Z ⟶ Z), contraction μ[A] m =
      Δ[A] ▷ Z ≫ (α_ A A Z).hom ≫ A ◁ m := fun {Z} m => by
    have h := congrArg (fun t => t ▷ Z ≫ (α_ A A Z).hom ≫ A ◁ m) (copairing_mul_left (A := A))
    rw [contraction_eq]
    simpa only [comp_whiskerRight, Category.assoc] using h
  have he : TensorCat.coevaluationTwisted θ A ≫ (Aᘁ : C) ◁ Δ[A] ≫
      (α_ (Aᘁ : C) A A).inv ≫ ε_ A (Aᘁ : C) ▷ A ≫ (λ_ A).hom = η[A] := by
    rw [coevaluationTwisted_eq_copairing hs, Category.assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
      pairingMapRight_evaluation, comp_whiskerRight_assoc, Category.assoc,
      ← reassoc_of% (FrobeniusObj.mul_comul' A), ← Category.assoc (Δ[A]) (ε[A] ▷ A),
      ComonObj.counit_comul, Iso.inv_hom_id, Category.comp_id, hA, Category.comp_id]
  rw [hD]
  unfold loopLeft
  calc
    _ = 𝟙 _ ⊗≫ (TensorCat.coevaluationTwisted θ A ≫ (Aᘁ : C) ◁ Δ[A] ≫
          (α_ (Aᘁ : C) A A).inv) ▷ X ⊗≫
        (((Aᘁ : C) ⊗ A) ◁ l ≫ ε_ A (Aᘁ : C) ▷ X) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (TensorCat.coevaluationTwisted θ A ≫ (Aᘁ : C) ◁ Δ[A] ≫
          (α_ (Aᘁ : C) A A).inv ≫ ε_ A (Aᘁ : C) ▷ A ≫ (λ_ A).hom) ▷ X ≫ l := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [he, one_l]; monoidal

omit [BraidedCategory C] in
/-- The coevaluation of the dual is the copairing moved onto it. -/
theorem coevaluation_eq_copairing :
    η_ A (Aᘁ : C) = (η[A] ≫ Δ[A]) ≫ A ◁ TensorCat.pairingMapRight A ε[A] := by
  unfold TensorCat.pairingMapRight
  generalize hc : η[A] ≫ Δ[A] = c
  generalize hw : η_ A (Aᘁ : C) = w
  symm
  calc
    _ = 𝟙 _ ⊗≫ (c ▷ 𝟙_ C ≫ (A ⊗ A) ◁ w) ⊗≫ A ◁ (μ[A] ≫ ε[A]) ▷ (Aᘁ : C) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ w ⊗≫ ((λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom ≫
          A ◁ (μ[A] ≫ ε[A]) ≫ (ρ_ A).hom) ▷ (Aᘁ : C) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by subst hc; rw [copairing_form_right]; monoidal

/-- The pairing map followed by the twisted evaluation is the pairing. -/
theorem pairingMapRight_evaluationTwisted (hθ : TensorCat.IsRibbon θ)
    (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) :
    A ◁ TensorCat.pairingMapRight A ε[A] ≫ evaluationTwisted θ A = μ[A] ≫ ε[A] := by
  rw [show TensorCat.pairingMapRight A ε[A] = TensorCat.pairingMapLeft A θ ε[A] from hs]
  unfold TensorCat.pairingMapLeft
  generalize μ[A] ≫ ε[A] = q
  calc _ = 𝟙 _ ⊗≫ A ◁ TensorCat.coevaluationTwisted θ A ▷ A ⊗≫
        ((A ⊗ (Aᘁ : C)) ◁ q ≫ evaluationTwisted θ A ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ TensorCat.coevaluationTwisted θ A ≫ (α_ A (Aᘁ : C) A).inv ≫
          evaluationTwisted θ A ▷ A) ▷ A ⊗≫ q := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [twisted_zigzag hθ]; monoidal

/-- The partial trace over `A` of the contraction with the multiplication on the right. -/
theorem loop_contraction_mul (hθ : TensorCat.IsRibbon θ)
    (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) (hA : Δ[A] ≫ μ[A] = 𝟙 A) {r : X ⊗ A ⟶ X}
    (one_r : X ◁ η[A] ≫ r = (ρ_ X).hom) :
    loop θ (contraction r μ[A]) = 𝟙 X := by
  have hD : contraction r μ[A] = X ◁ Δ[A] ≫ (α_ X A A).inv ≫ r ▷ A := by
    rw [← copairing_mul_right (A := A), contraction, MonoidalCategory.tensorHom_def']
    monoidal
  have he : η_ A (Aᘁ : C) ≫ Δ[A] ▷ (Aᘁ : C) ≫ (α_ A A (Aᘁ : C)).hom ≫
      A ◁ evaluationTwisted θ A ≫ (ρ_ A).hom = η[A] := by
    rw [coevaluation_eq_copairing, Category.assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      pairingMapRight_evaluationTwisted hθ hs, MonoidalCategory.whiskerLeft_comp_assoc,
      Category.assoc, ← reassoc_of% (FrobeniusObj.mul_comul A), ← Category.assoc (Δ[A]) (A ◁ ε[A]),
      ComonObj.comul_counit, Iso.inv_hom_id, Category.comp_id, hA, Category.comp_id]
  rw [hD, ← Category.assoc, loop_comp_whiskerRight]
  unfold loop
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (η_ A (Aᘁ : C) ≫ Δ[A] ▷ (Aᘁ : C) ≫ (α_ A A (Aᘁ : C)).hom ≫
          A ◁ evaluationTwisted θ A ≫ (ρ_ A).hom) ⊗≫ r := by monoidal
    _ = _ := by rw [he, ← Category.comp_id (𝟙 X)]; simp [monoidalComp, one_r]

end DefectTQFT

end
