import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.WindowAbsorb
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.Part

/-!
# The other contractions of the slots absorbed by a letter

In the coordinates of the flips at the gaps, a letter with the left slit above also absorbs the
contraction of the first two lines of its left slot, and the saddle that of the left line of its
right slot with the line beyond the slot, with which it passes over the slot.

## Main results

* `FieldTheoryResults.Orbifold.window_absorb_slot_left`, `window_absorb_slot_cross`: the two contractions.
-/

open CategoryTheory MonoidalCategory BraidedCategory MonObj ComonObj DefectTQFT
open DefectTQFT.SpecialOrbifoldDatum DefectTQFT.BookCells

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

section Ribbon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {A T : C}

/-- A saddle is linear on the left when its coupon is. -/
theorem saddleTurnBack_left {l : A ⊗ T ⟶ T} {f : T ⊗ T ⟶ T ⊗ T}
    (hf : actFirstLeft l T ≫ f = A ◁ f ≫ actFirstLeft l T) :
    actFirstLeft l (Tᘁ : C) ≫ saddleTurnBack θ T f =
      A ◁ saddleTurnBack θ T f ≫ actFirstLeft l (Tᘁ : C) := by
  let S : C := (Tᘁ : C)
  have h : ∀ (η' : 𝟙_ C ⟶ T ⊗ S) (ev : T ⊗ S ⟶ 𝟙_ C) (n : T ⊗ S ⟶ T ⊗ S),
      n = T ◁ ((λ_ S).inv ≫ η' ▷ S) ⊗≫ f ▷ (S ⊗ S) ⊗≫ T ◁ (β_ S T).inv ▷ S ⊗≫
        (T ⊗ S) ◁ ev ≫ (ρ_ _).hom →
      actFirstLeft l S ≫ n = A ◁ n ≫ actFirstLeft l S := by
    rintro η' ev _ rfl
    calc
      _ = 𝟙 _ ⊗≫ (l ▷ (𝟙_ C) ≫ T ◁ η') ▷ S ⊗≫ f ▷ (S ⊗ S) ⊗≫ T ◁ (β_ S T).inv ▷ S ⊗≫
          (T ⊗ S) ◁ ev ⊗≫ 𝟙 _ := by simp only [actFirstLeft]; monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ T ◁ η') ▷ S ⊗≫ (actFirstLeft l T ≫ f) ▷ (S ⊗ S) ⊗≫
          T ◁ (β_ S T).inv ▷ S ⊗≫ (T ⊗ S) ◁ ev ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; simp only [actFirstLeft]; monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ T ◁ η') ▷ S ⊗≫ (A ◁ f) ▷ (S ⊗ S) ⊗≫
          (l ▷ ((T ⊗ S) ⊗ S) ≫ T ◁ ((β_ S T).inv ▷ S ≫ (α_ S T S).hom ≫ S ◁ ev)) ⊗≫
            𝟙 _ := by
        rw [hf]; simp only [actFirstLeft]; monoidal
      _ = _ := by rw [← whisker_exchange]; simp only [actFirstLeft]; monoidal
  exact h (η_ T (Tᘁ : C)) (evaluationTwisted θ T) _
    ((saddleTurnBack_eq_crossedCap f).trans rfl)

/-- A crossed turn is balanced for an action that its coupon moves from the second input over to
the first output. -/
theorem crossTurnBack_balanced (hθ : TensorCat.IsRibbon θ) {r : T ⊗ A ⟶ T}
    {t : T ⊗ T ⟶ T ⊗ T} (ht : actSecondRight r T ≫ t = t ▷ A ≫ actFirstRight true r T) :
    IsBalancedPairing r (dualActRight θ r) (crossTurnBack θ T t) := by
  let S : C := (Tᘁ : C)
  let P : C := S ⊗ T
  let u := transpose T S ((β_ T T).hom ≫ t)
  let d := dualActRight θ r
  let a : A ⟶ A := θ.hom.app A
  have hd : d ▷ T ≫ ε_ T S = (α_ A S T).hom ≫ a ▷ P ≫
      (β_ A P).hom ≫ (α_ S T A).hom ≫ S ◁ r ≫ ε_ T S := dualActRight_evaluation hθ r
  have he : u ▷ T ≫ (α_ T S T).hom ≫ T ◁ ε_ T S =
      (α_ S T T).hom ≫ S ◁ ((β_ T T).hom ≫ t) ≫ (α_ S T T).inv ≫ ε_ T S ▷ T ≫
        (λ_ T).hom ≫ (ρ_ T).inv := transpose_evaluation _
  have hf : r ▷ T ≫ (β_ T T).hom ≫ t = 𝟙 _ ⊗≫ T ◁ (β_ A T).hom ⊗≫ ((β_ T T).hom ≫ t) ▷ A ⊗≫
      T ◁ (β_ A T).inv ⊗≫ r ▷ T := by
    have ht' : T ◁ r ≫ t = 𝟙 _ ⊗≫ t ▷ A ⊗≫ T ◁ (β_ A T).inv ⊗≫ r ▷ T := by
      rw [← cancel_epi (α_ T T A).hom]
      have := ht
      simp only [actSecondRight, actFirstRight, crossLeftwards, Iso.symm_hom, Category.assoc]
        at this
      rw [this]; monoidal
    rw [braiding_naturality_left_assoc, ht', BraidedCategory.braiding_tensor_left_hom]
    monoidal
  have key : d ▷ T ≫ u = (α_ A S T).hom ≫ a ▷ P ≫ (β_ A P).hom ≫
      (α_ S T A).hom ≫ S ◁ r ≫ u := by
    refine transpose_hom_ext (X := T) ?_
    calc
      _ = 𝟙 _ ⊗≫ d ▷ (T ⊗ T) ⊗≫ (u ▷ T ≫ (α_ T S T).hom ≫ T ◁ ε_ T S) := by
        simp only [S]; monoidal
      _ = 𝟙 _ ⊗≫ (d ▷ (T ⊗ T) ≫ S ◁ ((β_ T T).hom ≫ t)) ⊗≫ ε_ T S ▷ T ⊗≫ 𝟙 _ := by
        rw [he]; monoidal
      _ = 𝟙 _ ⊗≫ (A ⊗ S) ◁ ((β_ T T).hom ≫ t) ⊗≫ (d ▷ T ≫ ε_ T S) ▷ T ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ ((A ⊗ S) ◁ ((β_ T T).hom ≫ t) ≫ (a ▷ S) ▷ (T ⊗ T)) ⊗≫ (β_ A P).hom ▷ T ⊗≫
          (S ◁ r ≫ ε_ T S) ▷ T ⊗≫ 𝟙 _ := by
        rw [hd]; simp only [P]; monoidal
      _ = 𝟙 _ ⊗≫ a ▷ (P ⊗ T) ⊗≫ A ◁ (S ◁ ((β_ T T).hom ≫ t)) ⊗≫
          (β_ A P).hom ▷ T ⊗≫ P ◁ ((β_ A T).hom ≫ (β_ A T).inv) ⊗≫
            (S ◁ r ≫ ε_ T S) ▷ T ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, Iso.hom_inv_id]; simp only [P]; monoidal
      _ = 𝟙 _ ⊗≫ a ▷ (P ⊗ T) ⊗≫
          (A ◁ ((α_ S T T).hom ≫ S ◁ ((β_ T T).hom ≫ t) ≫ (α_ S T T).inv) ≫
            (β_ A (P ⊗ T)).hom) ⊗≫
          P ◁ (β_ A T).inv ⊗≫ (S ◁ r ≫ ε_ T S) ▷ T ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_tensor_right_hom A P T]; simp only [P]; monoidal
      _ = 𝟙 _ ⊗≫ a ▷ P ▷ T ⊗≫ (β_ A P).hom ▷ T ⊗≫ S ◁ (T ◁ (β_ A T).hom ⊗≫
          ((β_ T T).hom ≫ t) ▷ A ⊗≫ T ◁ (β_ A T).inv ⊗≫ r ▷ T) ⊗≫ ε_ T S ▷ T ⊗≫ 𝟙 _ := by
        rw [braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom]
        simp only [P]; monoidal
      _ = 𝟙 _ ⊗≫ a ▷ P ▷ T ⊗≫ (β_ A P).hom ▷ T ⊗≫ S ◁ (r ▷ T ≫ (β_ T T).hom ≫ t) ⊗≫
          ε_ T S ▷ T ⊗≫ 𝟙 _ := by
        rw [hf]; simp only [P]; monoidal
      _ = 𝟙 _ ⊗≫ a ▷ P ▷ T ⊗≫ (β_ A P).hom ▷ T ⊗≫ S ◁ r ▷ T ⊗≫
          (u ▷ T ≫ (α_ T S T).hom ≫ T ◁ ε_ T S) ⊗≫ 𝟙 _ := by
        rw [he]; simp only [P]; monoidal
      _ = _ := by simp only [P, S]; monoidal
  obtain ⟨th, hth⟩ : ∃ f : T ⟶ T, f = θ.hom.app T := ⟨_, rfl⟩
  have hr : r ≫ th = T ◁ a ≫ th ▷ A ≫ (β_ T A).hom ≫ (β_ A T).hom ≫ r := by
    have e : θ.hom.app (T ⊗ A) = T ◁ a ≫ th ▷ A ≫ (β_ T A).hom ≫ (β_ A T).hom := by
      rw [hθ.1 T A, hth]
      simp only [a, Functor.id_obj, MonoidalCategory.tensorHom_def]
      rw [← braiding_naturality_right_assoc, ← braiding_naturality_left_assoc,
        ← braiding_naturality_left, ← braiding_naturality_right_assoc, whisker_exchange_assoc]
    rw [hth]
    exact ((θ.hom.naturality r).trans (by rw [e, hth]; simp))
  show r ▷ S ≫ crossTurnBack θ T t = _
  rw [crossTurnBack_eq]
  dsimp only [Functor.id_obj]
  erw [← hth]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (T ◁ d ≫ th ▷ S) ⊗≫ (β_ T S).hom ≫ u := by simp only [u, S, d]; monoidal
    _ = 𝟙 _ ⊗≫ th ▷ (A ⊗ S) ⊗≫ ((β_ T (A ⊗ S)).hom ≫ d ▷ T) ≫ u := by
      rw [whisker_exchange, ← braiding_naturality_right]; monoidal
    _ = 𝟙 _ ⊗≫ th ▷ (A ⊗ S) ⊗≫ ((β_ T (A ⊗ S)).hom ≫ (a ▷ S) ▷ T) ⊗≫
        (β_ A P).hom ⊗≫ S ◁ r ≫ u := by
      rw [Category.assoc, key]; simp only [P]; monoidal
    _ = 𝟙 _ ⊗≫ (th ▷ (A ⊗ S) ≫ T ◁ (a ▷ S)) ⊗≫ (β_ T (A ⊗ S)).hom ⊗≫
        (β_ A P).hom ⊗≫ S ◁ r ≫ u := by
      rw [← braiding_naturality_right]; monoidal
    _ = 𝟙 _ ⊗≫ (T ◁ a ≫ th ▷ A ≫ (β_ T A).hom) ▷ S ⊗≫
        (A ◁ (β_ T S).hom ≫ (α_ A S T).inv ≫ (β_ A S).hom ▷ T ≫ (α_ S A T).hom ≫
          S ◁ (β_ A T).hom) ⊗≫ S ◁ r ≫ u := by
      rw [← whisker_exchange, BraidedCategory.braiding_tensor_right_hom,
        BraidedCategory.braiding_tensor_right_hom]
      simp only [P]; monoidal
    _ = 𝟙 _ ⊗≫ (T ◁ a ≫ th ▷ A ≫ (β_ T A).hom) ▷ S ⊗≫
        ((β_ (A ⊗ T) S).hom ≫ S ◁ (β_ A T).hom) ⊗≫ S ◁ r ≫ u := by
      rw [BraidedCategory.braiding_tensor_left_hom]; monoidal
    _ = 𝟙 _ ⊗≫ (T ◁ a ≫ th ▷ A ≫ (β_ T A).hom ≫ (β_ A T).hom) ▷ S ⊗≫
        ((β_ (T ⊗ A) S).hom ≫ S ◁ r) ≫ u := by
      rw [← braiding_naturality_left]; monoidal
    _ = 𝟙 _ ⊗≫ (r ≫ th) ▷ S ⊗≫ (β_ T S).hom ≫ u := by
      rw [hr, ← braiding_naturality_left]; monoidal
    _ = _ := by simp only [u, S]; monoidal

end Ribbon

section Programme

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {A A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ A₉ Aᵢ Aⱼ B₃ B₅ C₄ C₆ D₁ D₅ E₄ E₈ F₃ F₆ G₄ G₉ H₄ H₆ I₀ I₅ J₀ J₃
    E K : C}
  [FrobeniusObj A]
  (n₀ : A₄ ⊗ A₆ ⟶ C₆ ⊗ C₄) (n₁ : A₃ ⊗ A₅ ⟶ B₅ ⊗ B₃) (n₂ : A₁ ⊗ B₅ ⟶ D₅ ⊗ D₁)
  (n₃ : C₄ ⊗ A₈ ⟶ E₈ ⊗ E₄) (n₄ : C₆ ⊗ B₃ ⟶ F₃ ⊗ F₆) (n₅ : E₄ ⊗ A₉ ⟶ G₄ ⊗ G₉)
  (n₆ : F₆ ⊗ G₄ ⟶ H₄ ⊗ H₆) (n₇ : A₀ ⊗ D₅ ⟶ I₅ ⊗ I₀) (n₈ : I₀ ⊗ F₃ ⟶ J₀ ⊗ J₃)

omit [BraidedCategory C] in
/-- A contraction is absorbed when a coupon carries its right action to a balanced map. -/
theorem couponFront_contraction_passed {L M N Q L' M' Z : C} (hA : Δ[A] ≫ μ[A] = 𝟙 A)
    {r : M ⊗ A ⟶ M} {l : A ⊗ N ⟶ N} {r' : M' ⊗ A ⟶ M'} {n : L ⊗ M ⟶ L' ⊗ M'}
    {F : L' ⊗ (M' ⊗ (N ⊗ Q)) ⟶ Z}
    (one_r : M ◁ η[A] ≫ r = (ρ_ M).hom) (mul_r : M ◁ μ[A] ≫ r = (α_ M A A).inv ≫ r ▷ A ≫ r)
    (hn : actSecondRight r L ≫ n = n ▷ A ≫ actSecondRight r' L')
    (hF : L' ◁ r' ▷ (N ⊗ Q) ≫ F =
      L' ◁ ((α_ M' A (N ⊗ Q)).hom ≫ M' ◁ actFirstLeft l Q) ≫ F) :
    L ◁ couponFront (contraction r l) Q ≫ couponFront n (N ⊗ Q) ≫ F =
      couponFront n (N ⊗ Q) ≫ F := by
  refine couponFront_contraction_comp hA one_r mul_r ?_
  calc
    _ = 𝟙 _ ⊗≫ (actSecondRight r L ≫ n) ▷ (N ⊗ Q) ⊗≫ F := by
      simp only [couponFront, actSecondRight]; monoidal
    _ = 𝟙 _ ⊗≫ (n ▷ A) ▷ (N ⊗ Q) ⊗≫ (L' ◁ r' ▷ (N ⊗ Q) ≫ F) := by
      rw [hn]; simp only [actSecondRight]; monoidal
    _ = 𝟙 _ ⊗≫ (n ▷ (A ⊗ (N ⊗ Q)) ≫ (L' ⊗ M') ◁ actFirstLeft l Q) ⊗≫ F := by
      rw [hF]; simp only [actFirstLeft]; monoidal
    _ = _ := by rw [← whisker_exchange]; simp only [couponFront, actFirstLeft]; monoidal

/-- The contraction behind the left pair is absorbed by the programme. -/
theorem programme_absorb_front (hA : Δ[A] ≫ μ[A] = 𝟙 A) {L M : C} {r : M ⊗ A ⟶ M}
    {r₁ : A₁ ⊗ A ⟶ A₁} {l₃ : A ⊗ A₃ ⟶ A₃} {l' : A ⊗ B₅ ⟶ B₅} {k : L ⊗ M ⟶ A₀ ⊗ A₁}
    (one_r : M ◁ η[A] ≫ r = (ρ_ M).hom) (mul_r : M ◁ μ[A] ≫ r = (α_ M A A).inv ≫ r ▷ A ≫ r)
    (hk : actSecondRight r L ≫ k = k ▷ A ≫ actSecondRight r₁ A₀)
    (h₁ : actFirstLeft l₃ A₅ ≫ n₁ = A ◁ n₁ ≫ actFirstLeft l' B₃)
    (h₂ : IsBalancedPairing r₁ l' n₂) (R : C) :
    L ◁ couponFront (contraction r l₃)
          (Aᵢ ⊗ (A₂ ⊗ (A₄ ⊗ (A₅ ⊗ (A₇ ⊗ (Aⱼ ⊗ (A₆ ⊗ (A₈ ⊗ (A₉ ⊗ R))))))))) ≫
        couponFront k _ ≫ (saddleProgrammeBack (A₀ := A₀) (A₁ := A₁) (A₇ := A₇) (Aⱼ := Aⱼ)
            (Aᵢ := Aᵢ) (A₂ := A₂) (A₈ := A₈) (A₉ := A₉) (NeutralBraiding.ofBraided C) n₀ n₁ trivial
            trivial trivial trivial R) ≫ (flipProgrammeBack (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ)
            (A₂ := A₂) (NeutralBraiding.ofBraided C) n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial trivial
            trivial R) =
      couponFront k _ ≫ (saddleProgrammeBack (A₀ := A₀) (A₁ := A₁) (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ)
          (A₂ := A₂) (A₈ := A₈) (A₉ := A₉) (NeutralBraiding.ofBraided C) n₀ n₁ trivial trivial
          trivial trivial R) ≫ (flipProgrammeBack (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂)
            (NeutralBraiding.ofBraided C) n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial trivial trivial
              R) := by
  refine couponFront_contraction_passed hA one_r mul_r hk ?_
  let W := Aᵢ ⊗ (A₂ ⊗ (A₄ ⊗ (A₅ ⊗ (A₇ ⊗ (Aⱼ ⊗ (A₆ ⊗ (A₈ ⊗ (A₉ ⊗ R))))))))
  let W' := Aᵢ ⊗ (A₂ ⊗ (A₄ ⊗ (A₇ ⊗ (Aⱼ ⊗ (A₆ ⊗ (A₈ ⊗ (A₉ ⊗ R)))))))
  let pre : W ⟶ A₅ ⊗ W' := Aᵢ ◁ A₂ ◁ passFront A₄ A₅ _ ≫ pullTwo Aᵢ A₂ A₅ _
  let G : A₁ ⊗ (A₃ ⊗ W) ⟶ D₅ ⊗ (D₁ ⊗ (B₃ ⊗ W')) :=
    A₁ ◁ (A₃ ◁ pre ≫ couponFront n₁ W') ≫ couponFront n₂ (B₃ ⊗ W')
  have hb : r₁ ▷ (A₃ ⊗ W) ≫ G = ((α_ A₁ A (A₃ ⊗ W)).hom ≫ A₁ ◁ actFirstLeft l₃ W) ≫ G := by
    have h₂' : r₁ ▷ B₅ ≫ n₂ = (α_ A₁ A B₅).hom ≫ A₁ ◁ l' ≫ n₂ := h₂
    calc
      _ = 𝟙 _ ⊗≫ (r₁ ▷ (A₃ ⊗ W) ≫ A₁ ◁ (A₃ ◁ pre ≫ couponFront n₁ W')) ⊗≫
          n₂ ▷ (B₃ ⊗ W') ⊗≫ 𝟙 _ := by simp only [G, couponFront]; monoidal
      _ = 𝟙 _ ⊗≫ (A₁ ⊗ A) ◁ (A₃ ◁ pre ≫ couponFront n₁ W') ⊗≫
          (r₁ ▷ B₅ ≫ n₂) ▷ (B₃ ⊗ W') ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ A₁ ◁ A ◁ A₃ ◁ pre ⊗≫ A₁ ◁ ((A ◁ n₁ ≫ actFirstLeft l' B₃) ▷ W') ⊗≫
          n₂ ▷ (B₃ ⊗ W') ⊗≫ 𝟙 _ := by
        rw [h₂']; simp only [couponFront, actFirstLeft]; monoidal
      _ = 𝟙 _ ⊗≫ A₁ ◁ ((A ⊗ A₃) ◁ pre ≫ l₃ ▷ (A₅ ⊗ W')) ⊗≫ A₁ ◁ n₁ ▷ W' ⊗≫
          n₂ ▷ (B₃ ⊗ W') ⊗≫ 𝟙 _ := by
        rw [← h₁]; simp only [actFirstLeft]; monoidal
      _ = _ := by
        rw [whisker_exchange]; simp only [G, couponFront, actFirstLeft]; monoidal
  have split : ∃ rest, (saddleProgrammeBack (A₀ := A₀) (A₁ := A₁) (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ)
      (A₂ := A₂) (A₈ := A₈) (A₉ := A₉) (NeutralBraiding.ofBraided C) n₀ n₁ trivial trivial trivial
      trivial R) ≫ (flipProgrammeBack (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂)
      (NeutralBraiding.ofBraided C) n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial trivial trivial R) =
      A₀ ◁ G ≫ rest := by
    refine ⟨?_, ?_⟩
    rotate_left
    · simp only [programme_eq, flips_eq, G, pre, W, W', MonoidalCategory.whiskerLeft_comp,
        Category.assoc]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc A₀
          (A₁ ◁ B₅ ◁ A₇ ◁ Aⱼ ◁ pullThree B₃ Aᵢ A₂ C₆ _),
        whisker_couponFront, MonoidalCategory.whiskerLeft_comp_assoc]
      simp only [← MonoidalCategory.whiskerLeft_comp_assoc A₀ (A₁ ◁ B₅ ◁ _), whisker_couponFront,
        MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rfl
  obtain ⟨rest, hrest⟩ := split
  rw [hrest, ← MonoidalCategory.whiskerLeft_comp_assoc, hb,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]

omit [FrobeniusObj A] in
/-- A balanced coupon behind a crossing is balanced for the action that goes over the crossed
objects. -/
theorem braiding_balanced {M N X Y : C} {r : A₄ ⊗ A ⟶ A₄} {l : A ⊗ N ⟶ N}
    {n : A₄ ⊗ N ⟶ X ⊗ Y} (hn : IsBalancedPairing r l n) :
    IsBalancedPairing (actFirstRight true r M) l
      ((β_ A₄ M).hom ▷ N ≫ (α_ M A₄ N).hom ≫ M ◁ n) := by
  have hn' : r ▷ N ≫ n = (α_ A₄ A N).hom ≫ A₄ ◁ l ≫ n := hn
  show actFirstRight true r M ▷ N ≫ _ = _
  calc
    _ = 𝟙 _ ⊗≫ (A₄ ◁ (β_ A M).inv) ▷ N ⊗≫ (r ▷ M ≫ (β_ A₄ M).hom) ▷ N ⊗≫ M ◁ n := by
      simp only [actFirstRight, crossLeftwards, Iso.symm_hom]; monoidal
    _ = 𝟙 _ ⊗≫ A₄ ◁ ((β_ A M).inv ▷ N) ⊗≫ (A₄ ◁ (β_ A M).hom) ▷ N ⊗≫
        (β_ A₄ M).hom ▷ (A ⊗ N) ⊗≫ M ◁ (r ▷ N ≫ n) := by
      rw [braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom]; monoidal
    _ = 𝟙 _ ⊗≫ A₄ ◁ ((β_ A M).inv ≫ (β_ A M).hom) ▷ N ⊗≫
        ((β_ A₄ M).hom ▷ (A ⊗ N) ≫ (M ⊗ A₄) ◁ l) ⊗≫ M ◁ n := by
      rw [hn']; monoidal
    _ = _ := by rw [Iso.inv_hom_id, ← whisker_exchange]; monoidal

/-- A contraction over the middle objects behind the middle pair is absorbed by the saddle
programme. -/
theorem programme_absorb_cross (hA : Δ[A] ≫ μ[A] = 𝟙 A) {r : K ⊗ A ⟶ K}
    {r₄ : A₄ ⊗ A ⟶ A₄} {l₆ : A ⊗ A₆ ⟶ A₆} {g : E ⊗ K ⟶ A₄ ⊗ A₅}
    (one_r : (K ⊗ (A₇ ⊗ Aⱼ)) ◁ η[A] ≫ actFirstRight true r (A₇ ⊗ Aⱼ) = (ρ_ _).hom)
    (mul_r : (K ⊗ (A₇ ⊗ Aⱼ)) ◁ μ[A] ≫ actFirstRight true r (A₇ ⊗ Aⱼ) =
      (α_ (K ⊗ (A₇ ⊗ Aⱼ)) A A).inv ≫ actFirstRight true r (A₇ ⊗ Aⱼ) ▷ A ≫
        actFirstRight true r (A₇ ⊗ Aⱼ))
    (hg : actSecondRight r E ≫ g = g ▷ A ≫ actFirstRight true r₄ A₅)
    (h₀ : IsBalancedPairing r₄ l₆ n₀) (R : C) :
    A₀ ◁ A₁ ◁ A₃ ◁ Aᵢ ◁ A₂ ◁ E ◁ (𝟙 _ ⊗≫
          contraction (actFirstRight true r (A₇ ⊗ Aⱼ)) l₆ ▷ (A₈ ⊗ (A₉ ⊗ R)) ⊗≫
            𝟙 (K ⊗ (A₇ ⊗ (Aⱼ ⊗ (A₆ ⊗ (A₈ ⊗ (A₉ ⊗ R))))))) ≫
        A₀ ◁ A₁ ◁ A₃ ◁ Aᵢ ◁ A₂ ◁ couponFront g _ ≫ (saddleProgrammeBack (A₀ := A₀) (A₁ := A₁)
            (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (A₈ := A₈) (A₉ := A₉)
            (NeutralBraiding.ofBraided C) n₀ n₁ trivial trivial trivial trivial R) =
      A₀ ◁ A₁ ◁ A₃ ◁ Aᵢ ◁ A₂ ◁ couponFront g _ ≫ (saddleProgrammeBack (A₀ := A₀) (A₁ := A₁)
          (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (A₈ := A₈) (A₉ := A₉)
          (NeutralBraiding.ofBraided C) n₀ n₁ trivial trivial trivial trivial R) := by
  let M := Aᵢ ⊗ A₂
  let L := A₃ ⊗ M
  let P := A₇ ⊗ Aⱼ
  let Q := A₅ ⊗ P
  let W := A₈ ⊗ (A₉ ⊗ R)
  let n' := 𝟙 (L ⊗ A₅) ⊗≫ A₃ ◁ (β_ M A₅).hom ⊗≫ n₁ ▷ M ⊗≫ 𝟙 (B₅ ⊗ (B₃ ⊗ M))
  let H : (A₄ ⊗ Q) ⊗ A₆ ⟶ Q ⊗ (C₆ ⊗ C₄) :=
    (β_ A₄ Q).hom ▷ A₆ ≫ (α_ Q A₄ A₆).hom ≫ Q ◁ n₀
  have hB : actFirstRight true r₄ Q ▷ A₆ ≫ H =
      (α_ (A₄ ⊗ Q) A A₆).hom ≫ (A₄ ⊗ Q) ◁ l₆ ≫ H :=
    braiding_balanced h₀
  let G0 := A₃ ◁ Aᵢ ◁ A₂ ◁ passFront A₄ A₅ (A₇ ⊗ (Aⱼ ⊗ (A₆ ⊗ W))) ≫
    A₃ ◁ pullTwo Aᵢ A₂ A₅ _ ≫ couponFront n₁ _ ≫
      B₅ ◁ (pullFour B₃ Aᵢ A₂ A₄ A₇ _ ≫ A₇ ◁ (pullFour B₃ Aᵢ A₂ A₄ Aⱼ _ ≫
        Aⱼ ◁ (B₃ ◁ Aᵢ ◁ A₂ ◁ couponFront n₀ W ≫ pullThree B₃ Aᵢ A₂ C₆ _)))
  have hG : ∃ rest : L ⊗ ((Q ⊗ (C₆ ⊗ C₄)) ⊗ W) ⟶
      B₅ ⊗ (A₇ ⊗ (Aⱼ ⊗ (C₆ ⊗ (B₃ ⊗ (Aᵢ ⊗ (A₂ ⊗ (C₄ ⊗ W))))))),
      G0 = 𝟙 _ ⊗≫ L ◁ (H ▷ W) ⊗≫ rest := by
    refine ⟨𝟙 _ ⊗≫ n' ▷ (P ⊗ ((C₆ ⊗ C₄) ⊗ W)) ⊗≫
      B₅ ◁ (β_ (B₃ ⊗ M) P).hom ▷ ((C₆ ⊗ C₄) ⊗ W) ⊗≫
        (B₅ ⊗ P) ◁ (β_ (B₃ ⊗ M) C₆).hom ▷ (C₄ ⊗ W) ⊗≫ 𝟙 _, ?_⟩
    calc
      _ = 𝟙 _ ⊗≫ (L ◁ (β_ A₄ A₅).hom) ▷ (P ⊗ (A₆ ⊗ W)) ⊗≫
          n' ▷ (A₄ ⊗ P) ▷ (A₆ ⊗ W) ⊗≫
            B₅ ◁ (β_ ((B₃ ⊗ M) ⊗ A₄) P).hom ▷ (A₆ ⊗ W) ⊗≫
              ((B₅ ⊗ P) ⊗ (B₃ ⊗ M)) ◁ n₀ ▷ W ⊗≫
                (B₅ ⊗ P) ◁ (β_ (B₃ ⊗ M) C₆).hom ▷ (C₄ ⊗ W) ⊗≫ 𝟙 _ := by
        simp only [G0, n', M, L, P, W, pullFour, pullThree, pullTwo, passFront, swapFront,
          couponFront, NeutralBraiding.ofBraided, BraidedCategory.braiding_tensor_left_hom,
          BraidedCategory.braiding_tensor_right_hom]
        monoidal
      _ = 𝟙 _ ⊗≫ (L ◁ (β_ A₄ A₅).hom) ▷ (P ⊗ (A₆ ⊗ W)) ⊗≫
          (n' ▷ (A₄ ⊗ P) ≫ (B₅ ⊗ (B₃ ⊗ M)) ◁ (β_ A₄ P).hom) ▷ (A₆ ⊗ W) ⊗≫
            B₅ ◁ ((β_ (B₃ ⊗ M) P).hom ▷ (A₄ ⊗ A₆) ≫ (P ⊗ (B₃ ⊗ M)) ◁ n₀) ▷ W ⊗≫
              (B₅ ⊗ P) ◁ (β_ (B₃ ⊗ M) C₆).hom ▷ (C₄ ⊗ W) ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_tensor_left_hom (B₃ ⊗ M) A₄ P]; monoidal
      _ = 𝟙 _ ⊗≫ (L ◁ (β_ A₄ A₅).hom) ▷ (P ⊗ (A₆ ⊗ W)) ⊗≫
          (L ⊗ A₅) ◁ (β_ A₄ P).hom ▷ (A₆ ⊗ W) ⊗≫
          (n' ▷ (P ⊗ (A₄ ⊗ A₆)) ≫ (B₅ ⊗ (B₃ ⊗ M)) ◁ (P ◁ n₀)) ▷ W ⊗≫
            B₅ ◁ (β_ (B₃ ⊗ M) P).hom ▷ ((C₆ ⊗ C₄) ⊗ W) ⊗≫
              (B₅ ⊗ P) ◁ (β_ (B₃ ⊗ M) C₆).hom ▷ (C₄ ⊗ W) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, ← whisker_exchange]; monoidal
      _ = _ := by
        rw [← whisker_exchange]
        simp only [H, Q, BraidedCategory.braiding_tensor_right_hom A₄ A₅ P]
        monoidal
  obtain ⟨rest, hrest⟩ := hG
  have absorbed : (A₃ ⊗ (M ⊗ E)) ◁ couponFront (contraction (actFirstRight true r P) l₆) W ≫
      (𝟙 _ ⊗≫ A₃ ◁ Aᵢ ◁ A₂ ◁ couponFront g (A₇ ⊗ (Aⱼ ⊗ (A₆ ⊗ W))) ≫ G0) =
      (𝟙 _ ⊗≫ A₃ ◁ Aᵢ ◁ A₂ ◁ couponFront g (A₇ ⊗ (Aⱼ ⊗ (A₆ ⊗ W))) ≫ G0) := by
    refine couponFront_contraction_comp hA one_r mul_r ?_
    rw [hrest]
    calc
      _ = 𝟙 _ ⊗≫ L ◁ ((E ◁ K ◁ (β_ A P).inv) ▷ A₆ ⊗≫
          ((actSecondRight r E ≫ g) ▷ (P ⊗ A₆)) ⊗≫ H) ▷ W ⊗≫ rest := by
        simp only [actFirstRight, actSecondRight, crossLeftwards, Iso.symm_hom, L, M, P, Q, W,
          couponFront]
        monoidal
      _ = 𝟙 _ ⊗≫ L ◁ (((E ⊗ K) ◁ (β_ A P).inv ≫ g ▷ (A ⊗ P)) ▷ A₆ ⊗≫
          actFirstRight true r₄ A₅ ▷ P ▷ A₆ ⊗≫ H) ▷ W ⊗≫ rest := by
        rw [hg]; monoidal
      _ = 𝟙 _ ⊗≫ L ◁ (g ▷ (P ⊗ (A ⊗ A₆)) ⊗≫
          (actFirstRight true r₄ Q ▷ A₆ ≫ H)) ▷ W ⊗≫ rest := by
        rw [whisker_exchange]
        simp only [actFirstRight, crossLeftwards, Iso.symm_hom, Q,
          BraidedCategory.braiding_tensor_right_inv A A₅ P]
        monoidal
      _ = 𝟙 _ ⊗≫ L ◁ ((g ▷ (P ⊗ (A ⊗ A₆)) ≫ (A₄ ⊗ A₅) ◁ P ◁ l₆) ⊗≫ H) ▷ W ⊗≫ rest := by
        rw [hB]; simp only [Q]; monoidal
      _ = _ := by
        rw [← whisker_exchange]
        simp only [L, M, P, Q, W, couponFront, actFirstLeft]
        monoidal
  simp only [programme_eq, ← MonoidalCategory.whiskerLeft_comp A₀,
    ← MonoidalCategory.whiskerLeft_comp A₁]
  refine congrArg (fun x => A₀ ◁ A₁ ◁ x) ?_
  calc
    _ = 𝟙 _ ⊗≫ ((A₃ ⊗ (M ⊗ E)) ◁ couponFront (contraction (actFirstRight true r P) l₆) W ≫
        (𝟙 _ ⊗≫ A₃ ◁ Aᵢ ◁ A₂ ◁ couponFront g (A₇ ⊗ (Aⱼ ⊗ (A₆ ⊗ W))) ≫ G0)) := by
      simp only [G0, M, P, W, couponFront]; monoidal
    _ = _ := by
      rw [absorbed]; simp only [G0, M, W]; monoidal
end Programme

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The crossed coupon takes the second sheet of its second input over to the first output. -/
theorem crossVertex_right_third :
    actSecondRight (D.actAt 1) D.T ≫ crossVertex D =
      crossVertex D ▷ D.A ≫ actFirstRight true (D.actAt 1) D.T := by
  have e : actSecondRight (D.actAt 1) D.T ≫ D.alpha =
      D.alpha ▷ D.A ≫ actFirstRight true (D.actAt 1) D.T := D.alpha_right_third
  simp only [crossVertex, comp_whiskerRight, Category.assoc]
  rw [actFirstRight_natural_fst _ (D.actAt_sheetWeight 1 1), ← reassoc_of% e,
    reassoc_of% actSecondRight_natural_fst]

section Window

variable {A₂ A₇ Aᵢ Aⱼ : C}

/-- The contraction of the left line of the left slot with the line beside it is absorbed by a
letter. -/
theorem window_absorb_slot_left (R : C) :
    (D.Tᘁ : C) ◁ couponFront (contraction (D.actAt 0) D.bimodule.actLeft)
          (Aᵢ ⊗ (A₂ ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗ (A₇ ⊗ (Aⱼ ⊗
            ((D.Tᘁ : C) ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗ R))))))))) ≫
        couponFront (rightTurn θ D.T (sideVertexBar D)) _ ≫ saddlesBackAt D A₂ A₇ Aᵢ Aⱼ R ≫
            flipsBackAt D A₂ A₇ Aᵢ Aⱼ R =
      couponFront (rightTurn θ D.T (sideVertexBar D)) _ ≫ saddlesBackAt D A₂ A₇ Aᵢ Aⱼ R ≫
          flipsBackAt D A₂ A₇ Aᵢ Aⱼ R :=
  programme_absorb_front _ _ _ _ _ _ _ _ _ D.comul_mul (D.actAt_one 0) (D.actAt_mul 0)
    (isCrossing_gapFlip D).right (saddleTurnBack_left (crossVertex_left D)) (gapFlip_isBalanced D)
    R

/-- The contraction of the left line of the right slot across the slot is absorbed by the saddle. -/
theorem window_absorb_slot_cross (R : C) :
    D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ Aᵢ ◁ A₂ ◁ (D.Tᘁ : C) ◁
          (𝟙 (D.T ⊗ (A₇ ⊗ (Aⱼ ⊗ ((D.Tᘁ : C) ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗ R)))))) ⊗≫
          contraction (actFirstRight true (D.actAt 1) (A₇ ⊗ Aⱼ)) (dualActRight θ (D.actAt 1)) ▷
              (D.T ⊗ ((D.Tᘁ : C) ⊗ R)) ⊗≫
            𝟙 (D.T ⊗ (A₇ ⊗ (Aⱼ ⊗ ((D.Tᘁ : C) ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗ R))))))) ≫
        D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ Aᵢ ◁ A₂ ◁
          couponFront (rightTurn θ D.T (sideVertexBar D)) _ ≫ saddlesBackAt D A₂ A₇ Aᵢ Aⱼ R =
      D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ Aᵢ ◁ A₂ ◁
          couponFront (rightTurn θ D.T (sideVertexBar D)) _ ≫ saddlesBackAt D A₂ A₇ Aᵢ Aⱼ R :=
  let P := passBimodule true (D.sheetBimodule 1) (A₇ ⊗ Aⱼ)
  programme_absorb_cross _ _ D.comul_mul P.actRight_one P.actRight_mul
    (isCrossing_gapFlip D).rightOther
    (crossTurnBack_balanced D.isRibbon (crossVertex_right_third D)) R

end Window

end FieldTheoryResults.Orbifold
