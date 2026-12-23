/-
Parts of skeleta on the left of a line.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Combs

/-!
# Parts of skeleta on the left of a line

On the left of a line the way round a disc runs down, and a part of a skeleton there is drawn as the
mate of the same part on the right of the dual line.  It can also be drawn piece by piece: strands
begin with a coaction and a cap, end with a cup and an action, and other pieces are turned round.

## Main definitions

* `DefectTQFT.SkeletonPart.onLeft`: a part of a skeleton on the left of a line.
* `DefectTQFT.startLeft`, `DefectTQFT.stopLeft`: a strand begins or ends on the line.

## Main results

* `DefectTQFT.SkeletonPart.onLeft_comp`, `DefectTQFT.SkeletonPart.onLeft_start`,
  `DefectTQFT.SkeletonPart.onLeft_stop`, `DefectTQFT.SkeletonPart.onLeft_of_draw_eq`: its pieces.
-/

universe v u

open CategoryTheory MonoidalCategory BraidedCategory TensorCat ComonObj MonObj

noncomputable section

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {A M S Z : C}

/-- A map into strands on the left of a line is determined by its pairing with the dual line and
strands on its right. -/
theorem whiskerLeft_passBelow_injective : Function.Injective fun g : Z ⟶ (Sᘁ : C) ⊗ M =>
    ((Mᘁ : C) ⊗ S) ◁ g ≫ passBelow (evaluationTwisted θ S) (ε_ M (Mᘁ : C)) := by
  let _ := twistedPairing θ S
  have h : passBelow (evaluationTwisted θ S) (ε_ M (Mᘁ : C)) =
      ε_ ((Sᘁ : C) ⊗ M) ((Mᘁ : C) ⊗ S) := by
    rw [ExactPairing.tensor_evaluation, passBelow, evaluationTwisted_eq]
  intro g g' hg
  dsimp only at hg
  rw [h] at hg
  have key (g : Z ⟶ (Sᘁ : C) ⊗ M) := @tensorLeftHomEquiv_whiskerLeft_comp_evaluation C _ _ Z
    ((Mᘁ : C) ⊗ S) ⟨(Sᘁ : C) ⊗ M⟩ g
  exact (cancel_mono _).1 ((key g).symm.trans ((congrArg _ hg).trans (key g')))

variable [FrobeniusObj A] {l : A ⊗ M ⟶ M} (γ : A ⟶ A) {m n : ℕ}

/-- A part of a skeleton on the left of a line, where it runs down. -/
def SkeletonPart.onLeft (θ : 𝟭 C ≅ 𝟭 C) (P : SkeletonPart m n) (l : A ⊗ M ⟶ M) :
    ((strandRow A n)ᘁ : C) ⊗ M ⟶ ((strandRow A m)ᘁ : C) ⊗ M :=
  stripLeft l (turnedStrip θ (P.strip γ))

/-- On the left of a line a part of a skeleton is the mate of the part on the right of the dual
line. -/
theorem SkeletonPart.draw_passBelow (hθ : IsRibbon θ) (one_l : η[A] ▷ M ≫ l = (λ_ M).hom)
    (mul_l : μ[A] ▷ M ≫ l = (α_ A A M).hom ≫ A ◁ l ≫ l) (P : SkeletonPart m n) :
    P.draw γ (dualActLeft l) ▷ (((strandRow A n)ᘁ : C) ⊗ M) ≫
        passBelow (evaluationTwisted θ (strandRow A n)) (ε_ M (Mᘁ : C)) =
      ((Mᘁ : C) ⊗ strandRow A m) ◁ P.onLeft γ θ l ≫
        passBelow (evaluationTwisted θ (strandRow A m)) (ε_ M (Mᘁ : C)) := by
  rw [← P.stripRight_strip (dualActLeft_one one_l) (dualActLeft_mul mul_l)]
  exact turnedStrip_passBelow hθ (dualActLeft_evaluation l) _

theorem SkeletonPart.onLeft_eq_of (hθ : IsRibbon θ) (one_l : η[A] ▷ M ≫ l = (λ_ M).hom)
    (mul_l : μ[A] ▷ M ≫ l = (α_ A A M).hom ≫ A ◁ l ≫ l) {P : SkeletonPart m n}
    {g : ((strandRow A n)ᘁ : C) ⊗ M ⟶ ((strandRow A m)ᘁ : C) ⊗ M}
    (h : P.draw γ (dualActLeft l) ▷ (((strandRow A n)ᘁ : C) ⊗ M) ≫
        passBelow (evaluationTwisted θ (strandRow A n)) (ε_ M (Mᘁ : C)) =
      ((Mᘁ : C) ⊗ strandRow A m) ◁ g ≫
        passBelow (evaluationTwisted θ (strandRow A m)) (ε_ M (Mᘁ : C))) :
    P.onLeft γ θ l = g :=
  whiskerLeft_passBelow_injective ((P.draw_passBelow γ hθ one_l mul_l).symm.trans h)

theorem SkeletonPart.onLeft_of_draw_eq (hθ : IsRibbon θ) (one_l : η[A] ▷ M ≫ l = (λ_ M).hom)
    (mul_l : μ[A] ▷ M ≫ l = (α_ A A M).hom ≫ A ◁ l ≫ l) {P : SkeletonPart m n}
    {g : strandRow A m ⟶ strandRow A n} (h : P.draw γ (dualActLeft l) = (Mᘁ : C) ◁ g) :
    P.onLeft γ θ l = (gᘁ) ▷ M := by
  refine P.onLeft_eq_of γ hθ one_l mul_l ?_
  rw [h]
  simp only [passBelow]
  calc
    _ = 𝟙 _ ⊗≫ (Mᘁ : C) ◁ (g ▷ ((strandRow A n)ᘁ : C) ≫ evaluationTwisted θ (strandRow A n)) ▷ M ⊗≫
        ε_ M (Mᘁ : C) := by monoidal
    _ = _ := by rw [whiskerRight_evaluationTwisted]; monoidal

/-- A strand that begins on the left of a line and runs down: a coaction and a cap. -/
def startLeft (l : A ⊗ M ⟶ M) : (Aᘁ : C) ⊗ M ⟶ M :=
  (Aᘁ : C) ◁ coLeft l ≫ (α_ _ _ _).inv ≫ ε_ A (Aᘁ : C) ▷ M ≫ (λ_ M).hom

/-- A strand that runs down on the left of a line and ends on it: a cup and an action. -/
def stopLeft (θ : 𝟭 C ≅ 𝟭 C) (l : A ⊗ M ⟶ M) : M ⟶ (Aᘁ : C) ⊗ M :=
  (λ_ M).inv ≫ coevaluationTwisted θ A ▷ M ≫ (α_ _ _ _).hom ≫ (Aᘁ : C) ◁ l

/-- The copairing of a symmetric algebra turns a strand that runs down in the same way from both
sides. -/
theorem copairing_evaluation_eq (hθ : IsRibbon θ) (hs : IsSymmetricAlgebra A θ ε[A]) :
    (ρ_ (Aᘁ : C)).inv ≫ (Aᘁ : C) ◁ (η[A] ≫ Δ[A]) ≫ (α_ _ _ _).inv ≫ ε_ A (Aᘁ : C) ▷ A ≫
        (λ_ A).hom =
      (λ_ (Aᘁ : C)).inv ≫ (η[A] ≫ Δ[A]) ▷ (Aᘁ : C) ≫ (α_ _ _ _).hom ≫
        A ◁ evaluationTwisted θ A ≫ (ρ_ A).hom := by
  have h1 := coevaluation_eq_copairing (A := A)
  have h2 := coevaluationTwisted_eq_copairing (θ := θ) hs
  have h3 := pairingMapRight_evaluation (A := A)
  have h4 := copairing_form_left (A := A)
  generalize pairingMapRight A ε[A] = Φ at h1 h2 h3
  generalize η[A] ≫ Δ[A] = c at *
  have k1 : ((ρ_ (Aᘁ : C)).inv ≫ (Aᘁ : C) ◁ c ≫ (α_ _ _ _).inv ≫ ε_ A (Aᘁ : C) ▷ A ≫
      (λ_ A).hom) ≫ Φ = 𝟙 _ := by
    calc
      _ = 𝟙 _ ⊗≫ (Aᘁ : C) ◁ c ⊗≫ (ε_ A (Aᘁ : C) ▷ A ≫ 𝟙_ C ◁ Φ) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ ((Aᘁ : C) ◁ (c ≫ A ◁ Φ) ⊗≫ ε_ A (Aᘁ : C) ▷ (Aᘁ : C)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [← h1, ExactPairing.coevaluation_evaluation'']; monoidal
  have k2 : ((λ_ (Aᘁ : C)).inv ≫ c ▷ (Aᘁ : C) ≫ (α_ _ _ _).hom ≫
      A ◁ evaluationTwisted θ A ≫ (ρ_ A).hom) ≫ Φ = 𝟙 _ := by
    calc
      _ = 𝟙 _ ⊗≫ c ▷ (Aᘁ : C) ⊗≫ (A ◁ evaluationTwisted θ A ≫ Φ ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ ((c ≫ Φ ▷ A) ▷ (Aᘁ : C) ≫ (α_ _ _ _).hom ≫
          (Aᘁ : C) ◁ evaluationTwisted θ A) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = _ := by rw [← h2, twisted_zigzag' hθ]; monoidal
  have k3 : Φ ≫ ((ρ_ (Aᘁ : C)).inv ≫ (Aᘁ : C) ◁ c ≫ (α_ _ _ _).inv ≫ ε_ A (Aᘁ : C) ▷ A ≫
      (λ_ A).hom) = 𝟙 _ := by
    calc
      _ = 𝟙 _ ⊗≫ (Φ ▷ 𝟙_ C ≫ (Aᘁ : C) ◁ c) ⊗≫ ε_ A (Aᘁ : C) ▷ A ⊗≫ 𝟙 _ := by monoidal
      _ = (ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ (Φ ▷ A ≫ ε_ A (Aᘁ : C)) ▷ A ≫ (λ_ A).hom := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [h3, h4]
  have : IsIso Φ := ⟨_, k3, k1⟩
  exact (cancel_mono Φ).1 (k1.trans k2.symm)

/-- A strand that begins on the left of a line is the mate of one on the right of the dual line. -/
theorem coRight_dualActLeft_passBelow (hθ : IsRibbon θ) (hs : IsSymmetricAlgebra A θ ε[A]) :
    coRight (dualActLeft l) ▷ ((Aᘁ : C) ⊗ M) ≫
        passBelow (evaluationTwisted θ A) (ε_ M (Mᘁ : C)) =
      (Mᘁ : C) ◁ startLeft l ≫ ε_ M (Mᘁ : C) := by
  have h1 := copairing_evaluation_eq hθ hs
  have h2 := dualActLeft_evaluation l
  simp only [startLeft, coLeft, coRight, passBelow]
  generalize η[A] ≫ Δ[A] = c at *
  calc
    _ = 𝟙 _ ⊗≫ (Mᘁ : C) ◁ c ▷ ((Aᘁ : C) ⊗ M) ⊗≫
        (dualActLeft l ▷ (A ⊗ (Aᘁ : C)) ≫ (Mᘁ : C) ◁ evaluationTwisted θ A) ▷ M ⊗≫
        ε_ M (Mᘁ : C) := by monoidal
    _ = 𝟙 _ ⊗≫ (Mᘁ : C) ◁ ((λ_ (Aᘁ : C)).inv ≫ c ▷ (Aᘁ : C) ≫ (α_ _ _ _).hom ≫
        A ◁ evaluationTwisted θ A ≫ (ρ_ A).hom) ▷ M ⊗≫ (dualActLeft l ▷ M ≫ ε_ M (Mᘁ : C)) := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Mᘁ : C) ◁ (Aᘁ : C) ◁ c ▷ M ⊗≫ (Mᘁ : C) ◁ (ε_ A (Aᘁ : C) ▷ (A ⊗ M) ≫
        𝟙_ C ◁ l) ⊗≫ ε_ M (Mᘁ : C) := by rw [← h1, h2]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

omit [FrobeniusObj A] in
/-- A strand that ends on the left of a line is the mate of one on the right of the dual line. -/
theorem dualActLeft_passBelow (hθ : IsRibbon θ) :
    dualActLeft l ▷ M ≫ ε_ M (Mᘁ : C) =
      ((Mᘁ : C) ⊗ A) ◁ stopLeft θ l ≫ passBelow (evaluationTwisted θ A) (ε_ M (Mᘁ : C)) := by
  simp only [stopLeft, passBelow]
  rw [dualActLeft_evaluation]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (Mᘁ : C) ◁ A ◁ coevaluationTwisted θ A ▷ M ⊗≫
        (Mᘁ : C) ◁ ((A ⊗ (Aᘁ : C)) ◁ l ≫ evaluationTwisted θ A ▷ M) ⊗≫ ε_ M (Mᘁ : C) := by monoidal
    _ = 𝟙 _ ⊗≫ (Mᘁ : C) ◁ (A ◁ coevaluationTwisted θ A ≫ (α_ A (Aᘁ : C) A).inv ≫
        evaluationTwisted θ A ▷ A) ▷ M ⊗≫ (Mᘁ : C) ◁ l ≫ ε_ M (Mᘁ : C) := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [twisted_zigzag hθ]; monoidal

/-- A strand that begins on the left of a line, with other strands on its left. -/
theorem coRight_whiskerRight_passBelow (hθ : IsRibbon θ) (hs : IsSymmetricAlgebra A θ ε[A])
    (S : C) :
    (coRight (dualActLeft l) ▷ S ≫ (α_ _ _ _).hom) ▷ (((A ⊗ S)ᘁ : C) ⊗ M) ≫
        passBelow (evaluationTwisted θ (A ⊗ S)) (ε_ M (Mᘁ : C)) =
      ((Mᘁ : C) ⊗ S) ◁ ((rightDualTensorIso A S).hom ▷ M ≫ (α_ _ _ _).hom ≫
        (Sᘁ : C) ◁ startLeft l) ≫ passBelow (evaluationTwisted θ S) (ε_ M (Mᘁ : C)) := by
  have h1 := rightDualTensorIso_inv_evaluationTwisted hθ.1 A S
  have h2 := coRight_dualActLeft_passBelow (l := l) hθ hs
  rw [← cancel_epi ((A ⊗ S) ◁ (rightDualTensorIso A S).hom),
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp] at h1
  generalize (rightDualTensorIso A S).hom = K at *
  simp only [passBelow] at h2 ⊢
  calc
    _ = 𝟙 _ ⊗≫ (coRight (dualActLeft l) ▷ (S ⊗ ((A ⊗ S)ᘁ : C)) ≫
        ((Mᘁ : C) ⊗ A) ◁ (S ◁ K)) ▷ M ⊗≫ (Mᘁ : C) ◁ A ◁ (evaluationTwisted θ S ▷ (Aᘁ : C)) ▷ M ⊗≫
        (Mᘁ : C) ◁ evaluationTwisted θ A ▷ M ⊗≫ ε_ M (Mᘁ : C) := by rw [h1]; monoidal
    _ = 𝟙 _ ⊗≫ ((Mᘁ : C) ◁ (S ◁ K)) ▷ M ⊗≫ (coRight (dualActLeft l) ▷ ((S ⊗ (Sᘁ : C)) ⊗ (Aᘁ : C)) ≫
        ((Mᘁ : C) ⊗ A) ◁ (evaluationTwisted θ S ▷ (Aᘁ : C))) ▷ M ⊗≫
        (Mᘁ : C) ◁ evaluationTwisted θ A ▷ M ⊗≫ ε_ M (Mᘁ : C) := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((Mᘁ : C) ◁ (S ◁ K)) ▷ M ⊗≫ (Mᘁ : C) ◁ (evaluationTwisted θ S ▷ ((Aᘁ : C) ⊗ M)) ⊗≫
        (coRight (dualActLeft l) ▷ ((Aᘁ : C) ⊗ M) ≫
          (𝟙 _ ⊗≫ (Mᘁ : C) ◁ evaluationTwisted θ A ▷ M ⊗≫ ε_ M (Mᘁ : C))) := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((Mᘁ : C) ◁ (S ◁ K)) ▷ M ⊗≫ (Mᘁ : C) ◁ (evaluationTwisted θ S ▷ ((Aᘁ : C) ⊗ M) ≫
        𝟙_ C ◁ startLeft l) ⊗≫ ε_ M (Mᘁ : C) := by rw [h2]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

omit [FrobeniusObj A] in
/-- A strand that ends on the left of a line, with other strands on its left. -/
theorem dualActLeft_whiskerRight_passBelow (hθ : IsRibbon θ) (S : C) :
    ((α_ _ _ _).inv ≫ dualActLeft l ▷ S) ▷ ((Sᘁ : C) ⊗ M) ≫
        passBelow (evaluationTwisted θ S) (ε_ M (Mᘁ : C)) =
      ((Mᘁ : C) ⊗ A ⊗ S) ◁ ((Sᘁ : C) ◁ stopLeft θ l ≫ (α_ _ _ _).inv ≫
        (rightDualTensorIso A S).inv ▷ M) ≫
          passBelow (evaluationTwisted θ (A ⊗ S)) (ε_ M (Mᘁ : C)) := by
  have h1 := rightDualTensorIso_inv_evaluationTwisted hθ.1 A S
  have h2 := dualActLeft_passBelow (l := l) hθ
  generalize (rightDualTensorIso A S).inv = K at *
  simp only [passBelow] at h2 ⊢
  symm
  calc
    _ = 𝟙 _ ⊗≫ (Mᘁ : C) ◁ A ◁ ((S ⊗ (Sᘁ : C)) ◁ stopLeft θ l) ⊗≫
        (Mᘁ : C) ◁ ((A ⊗ S) ◁ K ≫ evaluationTwisted θ (A ⊗ S)) ▷ M ⊗≫ ε_ M (Mᘁ : C) := by
      monoidal
    _ = 𝟙 _ ⊗≫ (Mᘁ : C) ◁ A ◁ ((S ⊗ (Sᘁ : C)) ◁ stopLeft θ l ≫
        evaluationTwisted θ S ▷ ((Aᘁ : C) ⊗ M)) ⊗≫
        (Mᘁ : C) ◁ evaluationTwisted θ A ▷ M ⊗≫ ε_ M (Mᘁ : C) := by
      rw [h1]; monoidal
    _ = 𝟙 _ ⊗≫ (Mᘁ : C) ◁ A ◁ (evaluationTwisted θ S ▷ M) ⊗≫ (((Mᘁ : C) ⊗ A) ◁ stopLeft θ l ≫
        (𝟙 _ ⊗≫ (Mᘁ : C) ◁ evaluationTwisted θ A ▷ M ⊗≫ ε_ M (Mᘁ : C))) := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (((Mᘁ : C) ⊗ A) ◁ evaluationTwisted θ S ≫ dualActLeft l ▷ 𝟙_ C) ▷ M ⊗≫
        ε_ M (Mᘁ : C) := by rw [← h2]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

variable (hθ : IsRibbon θ) (hs : IsSymmetricAlgebra A θ ε[A]) (one_l : η[A] ▷ M ≫ l = (λ_ M).hom)
  (mul_l : μ[A] ▷ M ≫ l = (α_ A A M).hom ≫ A ◁ l ≫ l)

include hθ one_l mul_l

theorem SkeletonPart.onLeft_strands (n : ℕ) : (SkeletonPart.strands n).onLeft γ θ l = 𝟙 _ := by
  refine SkeletonPart.onLeft_eq_of γ hθ one_l mul_l ?_
  rw [SkeletonPart.draw, id_whiskerRight, MonoidalCategory.whiskerLeft_id]

theorem SkeletonPart.onLeft_comp {k : ℕ} (P : SkeletonPart k m) (Q : SkeletonPart m n) :
    (P.comp Q).onLeft γ θ l = Q.onLeft γ θ l ≫ P.onLeft γ θ l := by
  refine SkeletonPart.onLeft_eq_of γ hθ one_l mul_l ?_
  have hP := P.draw_passBelow γ hθ one_l mul_l
  have hQ := Q.draw_passBelow γ hθ one_l mul_l
  rw [SkeletonPart.draw, comp_whiskerRight, Category.assoc, hQ, ← whisker_exchange_assoc, hP,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]

include hs in
theorem SkeletonPart.onLeft_start (n : ℕ) : (SkeletonPart.start n).onLeft γ θ l =
    (rightDualTensorIso A (strandRow A n)).hom ▷ M ≫ (α_ _ _ _).hom ≫
      ((strandRow A n)ᘁ : C) ◁ startLeft l :=
  SkeletonPart.onLeft_eq_of γ hθ one_l mul_l (coRight_whiskerRight_passBelow hθ hs _)

theorem SkeletonPart.onLeft_stop (n : ℕ) : (SkeletonPart.stop n).onLeft γ θ l =
    ((strandRow A n)ᘁ : C) ◁ stopLeft θ l ≫ (α_ _ _ _).inv ≫
      (rightDualTensorIso A (strandRow A n)).inv ▷ M :=
  SkeletonPart.onLeft_eq_of γ hθ one_l mul_l (dualActLeft_whiskerRight_passBelow hθ _)

end DefectTQFT

end
