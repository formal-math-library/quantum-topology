import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Passing
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Balanced
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.CrossedLaws

/-!
# Absorption of contractions at the source of a crossed column

The source of a crossed column carries a contraction over the acting object on
each of four pairs of neighbouring strands. Each contraction is absorbed by
`saddleProgrammeBack` followed by `flipProgrammeBack`: the coupons move the
acting object until a balanced coupon absorbs it. For the left pair this is
`n₂` then `n₇`, for the right pair `n₃` then `n₅`, for the pair of a gap and
the right slot `n₀` then `n₃`. The middle pair passes both crossings, each of
which turns the acting object by the same automorphism, and is balanced at `n₄`.
-/

open CategoryTheory MonoidalCategory BraidedCategory MonObj ComonObj DefectTQFT DefectTQFT.BookCells

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A M M' N N' B B' L L' Q X Y Z : C} [FrobeniusObj A] {r : M ⊗ A ⟶ M} {l : A ⊗ N ⟶ N}

/-- A contraction is absorbed by any map balanced for the two actions. -/
theorem couponFront_contraction_comp (hA : Δ[A] ≫ μ[A] = 𝟙 A)
    (one_r : M ◁ η[A] ≫ r = (ρ_ M).hom) (mul_r : M ◁ μ[A] ≫ r = (α_ M A A).inv ≫ r ▷ A ≫ r)
    {F : L ⊗ (M ⊗ (N ⊗ Q)) ⟶ Z}
    (hF : L ◁ r ▷ (N ⊗ Q) ≫ F =
      L ◁ ((α_ M A (N ⊗ Q)).hom ≫ M ◁ actFirstLeft l Q) ≫ F) :
    L ◁ couponFront (contraction r l) Q ≫ F = F := by
  have e := contraction_comp (r := actSecondRight r L) (l := actFirstLeft l Q)
    (h := (α_ L M (N ⊗ Q)).hom ≫ F) hA
    (by
      calc
        _ = 𝟙 _ ⊗≫ L ◁ (M ◁ η[A] ≫ r) := by simp only [actSecondRight]; monoidal
        _ = _ := by rw [one_r]; monoidal)
    (by
      calc
        _ = 𝟙 _ ⊗≫ L ◁ (M ◁ μ[A] ≫ r) := by simp only [actSecondRight]; monoidal
        _ = _ := by rw [mul_r]; simp only [actSecondRight]; monoidal)
    (by
      calc
        _ = 𝟙 _ ⊗≫ (L ◁ r ▷ (N ⊗ Q) ≫ F) := by simp only [actSecondRight]; monoidal
        _ = _ := by rw [hF]; simp only [actFirstLeft]; monoidal)
  rw [← cancel_epi (α_ L M (N ⊗ Q)).hom]
  refine Eq.trans ?_ e
  simp only [couponFront, contraction, actFirstLeft, actSecondRight, MonoidalCategory.tensorHom_def]
  monoidal

/-- A contraction is absorbed when a coupon on its right carries the left action to a coupon
balanced for it. -/
theorem couponFront_contraction_left (hA : Δ[A] ≫ μ[A] = 𝟙 A)
    (one_r : M ◁ η[A] ≫ r = (ρ_ M).hom) (mul_r : M ◁ μ[A] ≫ r = (α_ M A A).inv ≫ r ▷ A ≫ r)
    {l' : A ⊗ N' ⟶ N'} {n : N ⊗ B ⟶ N' ⊗ B'} {h : M ⊗ N' ⟶ X ⊗ Y}
    (hn : actFirstLeft l B ≫ n = A ◁ n ≫ actFirstLeft l' B') (hh : IsBalancedPairing r l' h)
    (R : C) :
    couponFront (contraction r l) (B ⊗ R) ≫ M ◁ couponFront n R ≫ couponFront h (B' ⊗ R) =
      M ◁ couponFront n R ≫ couponFront h (B' ⊗ R) := by
  have hh' : r ▷ N' ≫ h = (α_ M A N').hom ≫ M ◁ l' ≫ h := hh
  have key := couponFront_contraction_comp (L := 𝟙_ C) (Q := B ⊗ R) (l := l)
    (F := (λ_ _).hom ≫ M ◁ couponFront n R ≫ couponFront h (B' ⊗ R)) hA one_r mul_r ?_
  · calc
      _ = (λ_ _).inv ≫ (𝟙_ C ◁ couponFront (contraction r l) (B ⊗ R) ≫
          ((λ_ _).hom ≫ M ◁ couponFront n R ≫ couponFront h (B' ⊗ R))) := by simp
      _ = _ := by rw [key]; simp
  · calc
      _ = 𝟙 _ ⊗≫ (r ▷ (N ⊗ B) ≫ M ◁ n) ▷ R ⊗≫ h ▷ (B' ⊗ R) ⊗≫ 𝟙 _ := by
        simp only [couponFront]; monoidal
      _ = 𝟙 _ ⊗≫ (M ⊗ A) ◁ n ▷ R ⊗≫ (r ▷ N' ≫ h) ▷ (B' ⊗ R) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ M ◁ ((A ◁ n ≫ actFirstLeft l' B') ▷ R) ⊗≫ h ▷ (B' ⊗ R) ⊗≫ 𝟙 _ := by
        rw [hh']; simp only [actFirstLeft]; monoidal
      _ = _ := by rw [← hn]; simp only [couponFront, actFirstLeft]; monoidal

/-- A contraction is absorbed when a coupon on its left carries the right action to a coupon
balanced for it. -/
theorem couponFront_contraction_right (hA : Δ[A] ≫ μ[A] = 𝟙 A)
    (one_r : M ◁ η[A] ≫ r = (ρ_ M).hom) (mul_r : M ◁ μ[A] ≫ r = (α_ M A A).inv ≫ r ▷ A ≫ r)
    {r' : M' ⊗ A ⟶ M'} {n : L ⊗ M ⟶ L' ⊗ M'} {h : M' ⊗ N ⟶ X ⊗ Y}
    (hn : actSecondRight r L ≫ n = n ▷ A ≫ actSecondRight r' L')
    (hh : IsBalancedPairing r' l h) (R : C) :
    L ◁ couponFront (contraction r l) R ≫ couponFront n (N ⊗ R) ≫ L' ◁ couponFront h R =
      couponFront n (N ⊗ R) ≫ L' ◁ couponFront h R := by
  have hh' : r' ▷ N ≫ h = (α_ M' A N).hom ≫ M' ◁ l ≫ h := hh
  refine couponFront_contraction_comp hA one_r mul_r ?_
  calc
    _ = 𝟙 _ ⊗≫ (actSecondRight r L ≫ n) ▷ (N ⊗ R) ⊗≫ L' ◁ h ▷ R ⊗≫ 𝟙 _ := by
      simp only [couponFront, actSecondRight]; monoidal
    _ = 𝟙 _ ⊗≫ (n ▷ A) ▷ (N ⊗ R) ⊗≫ L' ◁ (r' ▷ N ≫ h) ▷ R ⊗≫ 𝟙 _ := by
      rw [hn]; simp only [actSecondRight]; monoidal
    _ = 𝟙 _ ⊗≫ (n ▷ (A ⊗ (N ⊗ R)) ≫ (L' ⊗ M') ◁ actFirstLeft l R) ⊗≫ L' ◁ h ▷ R ⊗≫ 𝟙 _ := by
      rw [hh']; simp only [actFirstLeft]; monoidal
    _ = _ := by
      rw [← whisker_exchange]; simp only [couponFront, actFirstLeft]; monoidal

section Middle

variable [BraidedCategory C] {A₃ A₄ A₅ A₆ B₅ C₆ C₄ : C}

omit [FrobeniusObj A] in
/-- The crossed law of a coupon extends to one with a strand passing it. -/
theorem crossed_past {B₃ : C} {l : A ⊗ A₅ ⟶ A₅} {l' : A ⊗ B₃ ⟶ B₃}
    {n : A₃ ⊗ A₅ ⟶ B₅ ⊗ B₃}
    (hn : A₃ ◁ l ≫ n = 𝟙 _ ⊗≫ A₃ ◁ (β_ A A₅).hom ⊗≫ n ▷ A ⊗≫ B₅ ◁ (β_ B₃ A).hom ⊗≫ B₅ ◁ l')
    (M : C) :
    let n' := 𝟙 ((A₃ ⊗ M) ⊗ A₅) ⊗≫ A₃ ◁ (β_ M A₅).hom ⊗≫ n ▷ M ⊗≫ 𝟙 (B₅ ⊗ (B₃ ⊗ M))
    (A₃ ⊗ M) ◁ l ≫ n' = 𝟙 _ ⊗≫ (A₃ ⊗ M) ◁ (β_ A A₅).hom ⊗≫ n' ▷ A ⊗≫
      B₅ ◁ (β_ (B₃ ⊗ M) A).hom ⊗≫ B₅ ◁ actFirstLeft l' M := by
  intro n'
  simp only [n']
  calc
    _ = 𝟙 _ ⊗≫ A₃ ◁ (M ◁ l ≫ (β_ M A₅).hom) ⊗≫ n ▷ M ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ A₃ ◁ (β_ M (A ⊗ A₅)).hom ⊗≫ (A₃ ◁ l ≫ n) ▷ M ⊗≫ 𝟙 _ := by
      rw [braiding_naturality_right]; monoidal
    _ = 𝟙 _ ⊗≫ A₃ ◁ ((β_ M (A ⊗ A₅)).hom ≫ (β_ A A₅).hom ▷ M) ⊗≫ n ▷ A ▷ M ⊗≫
        B₅ ◁ ((β_ B₃ A).hom ▷ M) ⊗≫ B₅ ◁ l' ▷ M ⊗≫ 𝟙 _ := by
      rw [hn]; monoidal
    _ = 𝟙 _ ⊗≫ A₃ ◁ M ◁ (β_ A A₅).hom ⊗≫ A₃ ◁ (β_ M A₅).hom ▷ A ⊗≫
        ((A₃ ⊗ A₅) ◁ (β_ M A).hom ≫ n ▷ (A ⊗ M)) ⊗≫ B₅ ◁ ((β_ B₃ A).hom ▷ M) ⊗≫
          B₅ ◁ l' ▷ M ⊗≫ 𝟙 _ := by
      rw [← braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom]; monoidal
    _ = _ := by
      rw [whisker_exchange, BraidedCategory.braiding_tensor_left_hom]
      simp only [actFirstLeft]; monoidal

omit [FrobeniusObj A] in
/-- Two crossed coupons followed by a balanced coupon are balanced for the middle pair at the
source. -/
theorem balanced_passed {r : A₄ ⊗ A ⟶ A₄} {l : A ⊗ A₅ ⟶ A₅} {r' : C₆ ⊗ A ⟶ C₆}
    {l' : A ⊗ X ⟶ X} {n : A₃ ⊗ A₅ ⟶ B₅ ⊗ X} {m : A₄ ⊗ A₆ ⟶ C₆ ⊗ C₄} {h : C₆ ⊗ X ⟶ Z}
    (hn : A₃ ◁ l ≫ n = 𝟙 _ ⊗≫ A₃ ◁ (β_ A A₅).hom ⊗≫ n ▷ A ⊗≫ B₅ ◁ (β_ X A).hom ⊗≫ B₅ ◁ l')
    (hm : r ▷ A₆ ≫ m = 𝟙 _ ⊗≫ (β_ A₄ A).hom ▷ A₆ ⊗≫ A ◁ m ⊗≫ (β_ A C₆).hom ▷ C₄ ⊗≫ r' ▷ C₄)
    (hh : IsBalancedPairing r' l' h) (P : C) :
    let F := 𝟙 (A₃ ⊗ ((A₄ ⊗ A₅) ⊗ (P ⊗ A₆))) ⊗≫ A₃ ◁ (β_ A₄ A₅).hom ▷ (P ⊗ A₆) ⊗≫
      n ▷ (A₄ ⊗ (P ⊗ A₆)) ⊗≫ B₅ ◁ (β_ (X ⊗ A₄) P).hom ▷ A₆ ⊗≫ ((B₅ ⊗ P) ⊗ X) ◁ m ⊗≫
        (B₅ ⊗ P) ◁ (β_ X C₆).hom ▷ C₄ ⊗≫ (B₅ ⊗ P) ◁ h ▷ C₄
    A₃ ◁ (r ▷ A₅ ▷ (P ⊗ A₆)) ≫ F =
      A₃ ◁ (((α_ A₄ A A₅).hom ≫ A₄ ◁ l) ▷ (P ⊗ A₆)) ≫ F := by
  intro F
  simp only [F]
  have hh' : r' ▷ X ≫ h = (α_ C₆ A X).hom ≫ C₆ ◁ l' ≫ h := hh
  calc
    _ = 𝟙 _ ⊗≫ A₃ ◁ (r ▷ A₅ ≫ (β_ A₄ A₅).hom) ▷ (P ⊗ A₆) ⊗≫
      n ▷ (A₄ ⊗ (P ⊗ A₆)) ⊗≫ B₅ ◁ (β_ (X ⊗ A₄) P).hom ▷ A₆ ⊗≫ ((B₅ ⊗ P) ⊗ X) ◁ m ⊗≫
        (B₅ ⊗ P) ◁ (β_ X C₆).hom ▷ C₄ ⊗≫ (B₅ ⊗ P) ◁ h ▷ C₄ ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ A₃ ◁ (β_ (A₄ ⊗ A) A₅).hom ▷ (P ⊗ A₆) ⊗≫
      ((A₃ ⊗ A₅) ◁ (r ▷ (P ⊗ A₆)) ≫ n ▷ (A₄ ⊗ (P ⊗ A₆))) ⊗≫
      B₅ ◁ (β_ (X ⊗ A₄) P).hom ▷ A₆ ⊗≫ ((B₅ ⊗ P) ⊗ X) ◁ m ⊗≫
        (B₅ ⊗ P) ◁ (β_ X C₆).hom ▷ C₄ ⊗≫ (B₅ ⊗ P) ◁ h ▷ C₄ ⊗≫ 𝟙 _ := by
      rw [braiding_naturality_left]; monoidal
    _ = 𝟙 _ ⊗≫ A₃ ◁ (β_ (A₄ ⊗ A) A₅).hom ▷ (P ⊗ A₆) ⊗≫ n ▷ ((A₄ ⊗ A) ⊗ (P ⊗ A₆)) ⊗≫
      B₅ ◁ ((X ◁ r) ▷ P ≫ (β_ (X ⊗ A₄) P).hom) ▷ A₆ ⊗≫ ((B₅ ⊗ P) ⊗ X) ◁ m ⊗≫
        (B₅ ⊗ P) ◁ (β_ X C₆).hom ▷ C₄ ⊗≫ (B₅ ⊗ P) ◁ h ▷ C₄ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ A₃ ◁ (β_ (A₄ ⊗ A) A₅).hom ▷ (P ⊗ A₆) ⊗≫ n ▷ ((A₄ ⊗ A) ⊗ (P ⊗ A₆)) ⊗≫
      B₅ ◁ (β_ (X ⊗ (A₄ ⊗ A)) P).hom ▷ A₆ ⊗≫ ((B₅ ⊗ P) ⊗ X) ◁ (r ▷ A₆ ≫ m) ⊗≫
        (B₅ ⊗ P) ◁ (β_ X C₆).hom ▷ C₄ ⊗≫ (B₅ ⊗ P) ◁ h ▷ C₄ ⊗≫ 𝟙 _ := by
      rw [braiding_naturality_left]; monoidal
    _ = 𝟙 _ ⊗≫ A₃ ◁ (β_ (A₄ ⊗ A) A₅).hom ▷ (P ⊗ A₆) ⊗≫ n ▷ ((A₄ ⊗ A) ⊗ (P ⊗ A₆)) ⊗≫
      B₅ ◁ ((β_ (X ⊗ (A₄ ⊗ A)) P).hom ≫ P ◁ (X ◁ (β_ A₄ A).hom)) ▷ A₆ ⊗≫
      ((B₅ ⊗ P) ⊗ X) ◁ A ◁ m ⊗≫
        (B₅ ⊗ P) ◁ (X ◁ (β_ A C₆).hom) ▷ C₄ ⊗≫ (B₅ ⊗ P) ◁ (X ◁ r' ≫ (β_ X C₆).hom) ▷ C₄ ⊗≫
        (B₅ ⊗ P) ◁ h ▷ C₄ ⊗≫ 𝟙 _ := by
      rw [hm]; monoidal
    _ = 𝟙 _ ⊗≫ A₃ ◁ (β_ (A₄ ⊗ A) A₅).hom ▷ (P ⊗ A₆) ⊗≫
      (n ▷ ((A₄ ⊗ A) ⊗ (P ⊗ A₆)) ≫ (B₅ ⊗ X) ◁ ((β_ A₄ A).hom ▷ (P ⊗ A₆))) ⊗≫
      B₅ ◁ (β_ (X ⊗ (A ⊗ A₄)) P).hom ▷ A₆ ⊗≫ ((B₅ ⊗ P) ⊗ X) ◁ A ◁ m ⊗≫
        (B₅ ⊗ P) ◁ (X ◁ (β_ A C₆).hom ⊗≫ (β_ X (C₆ ⊗ A)).hom) ▷ C₄ ⊗≫
        (B₅ ⊗ P) ◁ (r' ▷ X ≫ h) ▷ C₄ ⊗≫ 𝟙 _ := by
      rw [← braiding_naturality_left, braiding_naturality_right]; monoidal
    _ = 𝟙 _ ⊗≫ A₃ ◁ ((β_ (A₄ ⊗ A) A₅).hom ≫ A₅ ◁ (β_ A₄ A).hom) ▷ (P ⊗ A₆) ⊗≫
      n ▷ ((A ⊗ A₄) ⊗ (P ⊗ A₆)) ⊗≫
      B₅ ◁ (β_ (X ⊗ (A ⊗ A₄)) P).hom ▷ A₆ ⊗≫ ((B₅ ⊗ P) ⊗ X) ◁ A ◁ m ⊗≫
        (B₅ ⊗ P) ◁ (X ◁ (β_ A C₆).hom ⊗≫ (β_ X (C₆ ⊗ A)).hom) ▷ C₄ ⊗≫
        (B₅ ⊗ P) ◁ ((α_ C₆ A X).hom ≫ C₆ ◁ l' ≫ h) ▷ C₄ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, hh']; monoidal
    _ = 𝟙 _ ⊗≫ A₃ ◁ ((β_ A₄ (A ⊗ A₅)).hom ≫ (β_ A A₅).hom ▷ A₄) ▷ (P ⊗ A₆) ⊗≫
      n ▷ ((A ⊗ A₄) ⊗ (P ⊗ A₆)) ⊗≫
      B₅ ◁ (β_ (X ⊗ (A ⊗ A₄)) P).hom ▷ A₆ ⊗≫ ((B₅ ⊗ P) ⊗ X) ◁ A ◁ m ⊗≫
        (B₅ ⊗ P) ◁ ((β_ X A).hom ▷ C₆ ⊗≫ (β_ (A ⊗ X) C₆).hom) ▷ C₄ ⊗≫
        (B₅ ⊗ P) ◁ (C₆ ◁ l' ≫ h) ▷ C₄ ⊗≫ 𝟙 _ := by
      rw [show (β_ (A₄ ⊗ A) A₅).hom ≫ A₅ ◁ (β_ A₄ A).hom =
          (α_ A₄ A A₅).hom ≫ ((β_ A₄ (A ⊗ A₅)).hom ≫ (β_ A A₅).hom ▷ A₄) ≫ (α_ A₅ A A₄).hom by
        rw [← braiding_naturality_right, braiding_tensor_left_hom, braiding_tensor_right_hom]
        simp,
        show X ◁ (β_ A C₆).hom ⊗≫ (β_ X (C₆ ⊗ A)).hom =
          (𝟙 _ : X ⊗ (A ⊗ C₆) ⟶ _) ⊗≫ ((β_ X A).hom ▷ C₆ ⊗≫ (β_ (A ⊗ X) C₆).hom) ⊗≫
            (𝟙 _ : _ ⟶ (C₆ ⊗ A) ⊗ X) by
        rw [braiding_tensor_left_hom, braiding_tensor_right_hom]
        have y := yang_baxter X A C₆
        simp only [monoidalComp] at *
        simp only [Category.assoc] at *
        rw [← cancel_mono (α_ C₆ A X).hom]
        simp [y]]
      monoidal
    _ = 𝟙 _ ⊗≫ A₃ ◁ ((β_ A₄ (A ⊗ A₅)).hom ≫ (β_ A A₅).hom ▷ A₄) ▷ (P ⊗ A₆) ⊗≫
      n ▷ ((A ⊗ A₄) ⊗ (P ⊗ A₆)) ⊗≫
      B₅ ◁ (β_ (X ⊗ (A ⊗ A₄)) P).hom ▷ A₆ ⊗≫
      (B₅ ⊗ P) ◁ ((X ⊗ A) ◁ m ≫ (β_ X A).hom ▷ (C₆ ⊗ C₄)) ⊗≫
        (B₅ ⊗ P) ◁ (β_ (A ⊗ X) C₆).hom ▷ C₄ ⊗≫ (B₅ ⊗ P) ◁ (C₆ ◁ l' ≫ h) ▷ C₄ ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ A₃ ◁ ((β_ A₄ (A ⊗ A₅)).hom ≫ (β_ A A₅).hom ▷ A₄) ▷ (P ⊗ A₆) ⊗≫
      n ▷ ((A ⊗ A₄) ⊗ (P ⊗ A₆)) ⊗≫
      B₅ ◁ (((β_ X A).hom ▷ A₄ ▷ P) ≫ (β_ ((A ⊗ X) ⊗ A₄) P).hom) ▷ A₆ ⊗≫
      (B₅ ⊗ P) ◁ (A ⊗ X) ◁ m ⊗≫
        (B₅ ⊗ P) ◁ ((β_ (A ⊗ X) C₆).hom ≫ C₆ ◁ l') ▷ C₄ ⊗≫ (B₅ ⊗ P) ◁ h ▷ C₄ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, braiding_naturality_left]
      simp only [braiding_tensor_left_hom]
      monoidal
    _ = 𝟙 _ ⊗≫ A₃ ◁ ((β_ A₄ (A ⊗ A₅)).hom ≫ (β_ A A₅).hom ▷ A₄) ▷ (P ⊗ A₆) ⊗≫
      n ▷ ((A ⊗ A₄) ⊗ (P ⊗ A₆)) ⊗≫
      B₅ ◁ (((β_ X A).hom ▷ A₄ ▷ P) ≫ (β_ ((A ⊗ X) ⊗ A₄) P).hom ≫ P ◁ (l' ▷ A₄)) ▷ A₆ ⊗≫
      (B₅ ⊗ P) ◁ X ◁ m ⊗≫
        (B₅ ⊗ P) ◁ (β_ X C₆).hom ▷ C₄ ⊗≫ (B₅ ⊗ P) ◁ h ▷ C₄ ⊗≫ 𝟙 _ := by
      rw [← braiding_naturality_left]
      calc
        _ = 𝟙 _ ⊗≫ A₃ ◁ ((β_ A₄ (A ⊗ A₅)).hom ≫ (β_ A A₅).hom ▷ A₄) ▷ (P ⊗ A₆) ⊗≫
          n ▷ ((A ⊗ A₄) ⊗ (P ⊗ A₆)) ⊗≫
          B₅ ◁ (((β_ X A).hom ▷ A₄ ▷ P) ≫ (β_ ((A ⊗ X) ⊗ A₄) P).hom) ▷ A₆ ⊗≫
          (B₅ ⊗ P) ◁ ((A ⊗ X) ◁ m ≫ l' ▷ (C₆ ⊗ C₄)) ⊗≫
            (B₅ ⊗ P) ◁ (β_ X C₆).hom ▷ C₄ ⊗≫ (B₅ ⊗ P) ◁ h ▷ C₄ ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ A₃ ◁ ((β_ A₄ (A ⊗ A₅)).hom) ▷ (P ⊗ A₆) ⊗≫
      (A₃ ◁ (β_ A A₅).hom ⊗≫ n ▷ A ⊗≫ B₅ ◁ (β_ X A).hom ⊗≫ B₅ ◁ l') ▷ (A₄ ⊗ (P ⊗ A₆)) ⊗≫
      B₅ ◁ (β_ (X ⊗ A₄) P).hom ▷ A₆ ⊗≫ ((B₅ ⊗ P) ⊗ X) ◁ m ⊗≫
        (B₅ ⊗ P) ◁ (β_ X C₆).hom ▷ C₄ ⊗≫ (B₅ ⊗ P) ◁ h ▷ C₄ ⊗≫ 𝟙 _ := by
      rw [← braiding_naturality_left]; monoidal
    _ = 𝟙 _ ⊗≫ A₃ ◁ ((β_ A₄ (A ⊗ A₅)).hom ≫ l ▷ A₄) ▷ (P ⊗ A₆) ⊗≫
      n ▷ (A₄ ⊗ (P ⊗ A₆)) ⊗≫ B₅ ◁ (β_ (X ⊗ A₄) P).hom ▷ A₆ ⊗≫ ((B₅ ⊗ P) ⊗ X) ◁ m ⊗≫
        (B₅ ⊗ P) ◁ (β_ X C₆).hom ▷ C₄ ⊗≫ (B₅ ⊗ P) ◁ h ▷ C₄ ⊗≫ 𝟙 _ := by
      have e : (A₃ ◁ (β_ A A₅).hom ⊗≫ n ▷ A ⊗≫ B₅ ◁ (β_ X A).hom ⊗≫ B₅ ◁ l') =
          A₃ ◁ l ≫ n := by rw [hn]; monoidal
      rw [e]; monoidal
    _ = _ := by
      rw [← braiding_naturality_right]; monoidal

omit [FrobeniusObj A] in
/-- The same balance when both crossed laws carry the same automorphism of the acting object. -/
theorem balanced_passed_twisted (a : A ≅ A) {r : A₄ ⊗ A ⟶ A₄} {l : A ⊗ A₅ ⟶ A₅}
    {r' : C₆ ⊗ A ⟶ C₆} {l' : A ⊗ X ⟶ X} {n : A₃ ⊗ A₅ ⟶ B₅ ⊗ X} {m : A₄ ⊗ A₆ ⟶ C₆ ⊗ C₄}
    {h : C₆ ⊗ X ⟶ Z}
    (hn : A₃ ◁ l ≫ n = A₃ ◁ a.hom ▷ A₅ ≫
      (𝟙 _ ⊗≫ A₃ ◁ (β_ A A₅).hom ⊗≫ n ▷ A ⊗≫ B₅ ◁ (β_ X A).hom ⊗≫ B₅ ◁ l'))
    (hm : r ▷ A₆ ≫ m = (A₄ ◁ a.hom) ▷ A₆ ≫
      (𝟙 _ ⊗≫ (β_ A₄ A).hom ▷ A₆ ⊗≫ A ◁ m ⊗≫ (β_ A C₆).hom ▷ C₄ ⊗≫ r' ▷ C₄))
    (hh : IsBalancedPairing r' l' h) (P : C) :
    let F := 𝟙 (A₃ ⊗ ((A₄ ⊗ A₅) ⊗ (P ⊗ A₆))) ⊗≫ A₃ ◁ (β_ A₄ A₅).hom ▷ (P ⊗ A₆) ⊗≫
      n ▷ (A₄ ⊗ (P ⊗ A₆)) ⊗≫ B₅ ◁ (β_ (X ⊗ A₄) P).hom ▷ A₆ ⊗≫ ((B₅ ⊗ P) ⊗ X) ◁ m ⊗≫
        (B₅ ⊗ P) ◁ (β_ X C₆).hom ▷ C₄ ⊗≫ (B₅ ⊗ P) ◁ h ▷ C₄
    A₃ ◁ (r ▷ A₅ ▷ (P ⊗ A₆)) ≫ F =
      A₃ ◁ (((α_ A₄ A A₅).hom ≫ A₄ ◁ l) ▷ (P ⊗ A₆)) ≫ F := by
  intro F
  have e := balanced_passed (r := A₄ ◁ a.inv ≫ r) (l := a.inv ▷ A₅ ≫ l) (n := n) (m := m)
    (by rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hn,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_whiskerRight, Iso.inv_hom_id]; simp)
    (by rw [comp_whiskerRight, Category.assoc, hm, ← comp_whiskerRight_assoc,
      ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id]; simp) hh P
  have e' := congrArg (A₃ ◁ ((A₄ ◁ a.hom) ▷ A₅ ▷ (P ⊗ A₆)) ≫ ·) e
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_whiskerRight] at e'
  rw [Iso.hom_inv_id, associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp A₄,
    ← comp_whiskerRight_assoc a.hom, Iso.hom_inv_id] at e'
  simp only [MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp] at e'
  exact e'

end Middle

section Programme
variable [BraidedCategory C] {A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ A₉ Aᵢ Aⱼ B₃ B₅ C₄ C₆ D₁ D₅ E₄ E₈ F₃ F₆ G₄
    G₉
    H₄ H₆ I₀ I₅ J₀ J₃ : C}
  (n₀ : A₄ ⊗ A₆ ⟶ C₆ ⊗ C₄) (n₁ : A₃ ⊗ A₅ ⟶ B₅ ⊗ B₃) (n₂ : A₁ ⊗ B₅ ⟶ D₅ ⊗ D₁)
  (n₃ : C₄ ⊗ A₈ ⟶ E₈ ⊗ E₄) (n₄ : C₆ ⊗ B₃ ⟶ F₃ ⊗ F₆) (n₅ : E₄ ⊗ A₉ ⟶ G₄ ⊗ G₉)
  (n₆ : F₆ ⊗ G₄ ⟶ H₄ ⊗ H₆) (n₇ : A₀ ⊗ D₅ ⟶ I₅ ⊗ I₀) (n₈ : I₀ ⊗ F₃ ⟶ J₀ ⊗ J₃)

/-- The left pair's contraction is absorbed by the programme. -/
theorem programme_absorb_left (hA : Δ[A] ≫ μ[A] = 𝟙 A) {r₀ : A₀ ⊗ A ⟶ A₀}
    {l₁ : A ⊗ A₁ ⟶ A₁} {l' : A ⊗ D₅ ⟶ D₅}
    (one_r : A₀ ◁ η[A] ≫ r₀ = (ρ_ A₀).hom)
    (mul_r : A₀ ◁ μ[A] ≫ r₀ = (α_ A₀ A A).inv ≫ r₀ ▷ A ≫ r₀)
    (h₂ : actFirstLeft l₁ B₅ ≫ n₂ = A ◁ n₂ ≫ actFirstLeft l' D₁)
    (h₇ : IsBalancedPairing r₀ l' n₇) (R : C) :
    couponFront (contraction r₀ l₁) _ ≫ (saddleProgrammeBack (A₀ := A₀) (A₁ := A₁) (A₇ := A₇) (Aⱼ
        := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (A₈ := A₈) (A₉ := A₉) (NeutralBraiding.ofBraided C) n₀ n₁
            trivial trivial trivial trivial) R ≫ (flipProgrammeBack (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ :=
                Aᵢ) (A₂ := A₂) (NeutralBraiding.ofBraided C) n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial
                    trivial trivial) R = (saddleProgrammeBack (A₀ := A₀) (A₁ := A₁) (A₇ := A₇) (Aⱼ
                        := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (A₈ := A₈) (A₉ := A₉)
                            (NeutralBraiding.ofBraided C) n₀ n₁ trivial trivial trivial trivial) R
                                ≫ (flipProgrammeBack (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂)
                                    (NeutralBraiding.ofBraided C) n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial
                                        trivial trivial trivial) R := by
  have hs : ∃ S, (saddleProgrammeBack (A₀ := A₀) (A₁ := A₁) (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ :=
      A₂) (A₈ := A₈) (A₉ := A₉) (NeutralBraiding.ofBraided C) n₀ n₁ trivial trivial trivial
          trivial) R = A₀ ◁ A₁ ◁ S := by
    refine ⟨?_, ?_⟩
    rotate_left
    simp only [saddleProgrammeBack, ← MonoidalCategory.whiskerLeft_comp]
    rfl
  obtain ⟨S, hs⟩ := hs
  rw [hs, ← whisker_couponFront_assoc]
  congr 1
  simp only [flipProgrammeBack, whisker_couponFront_assoc n₇]
  rw [reassoc_of% couponFront_contraction_left hA one_r mul_r h₂ h₇]

/-- The saddle programme with its composites grouped by strand. -/
theorem programme_eq (R : C) : (saddleProgrammeBack (A₀ := A₀) (A₁ := A₁) (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ
    := Aᵢ) (A₂ := A₂) (A₈ := A₈) (A₉ := A₉) (NeutralBraiding.ofBraided C) n₀ n₁ trivial trivial
        trivial trivial) R =
    A₀ ◁ A₁ ◁ (A₃ ◁ Aᵢ ◁ A₂ ◁ passFront A₄ A₅ _ ≫ A₃ ◁ pullTwo Aᵢ A₂ A₅ _ ≫
      couponFront n₁ _ ≫ B₅ ◁ (pullFour B₃ Aᵢ A₂ A₄ A₇ _ ≫ A₇ ◁ (pullFour B₃ Aᵢ A₂ A₄ Aⱼ _ ≫
        Aⱼ ◁ (B₃ ◁ Aᵢ ◁ A₂ ◁ couponFront n₀ (A₈ ⊗ (A₉ ⊗ R)) ≫ pullThree B₃ Aᵢ A₂ C₆ _)))) := by
  simp only [saddleProgrammeBack, pullFour, pullThree, pullTwo,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The flip programme with its composites grouped by strand. -/
theorem flips_eq (R : C) : (flipProgrammeBack (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂)
    (NeutralBraiding.ofBraided C) n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial trivial trivial) R =
    A₀ ◁ couponFront n₂ _ ≫ A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁
        (C₆ ◁ B₃ ◁ Aᵢ ◁ A₂ ◁ couponFront n₃ _ ≫ couponFront n₄ _ ≫
          F₃ ◁ (F₆ ◁ Aᵢ ◁ A₂ ◁ (E₈ ◁ couponFront n₅ R ≫ passFront E₈ G₄ _) ≫
            F₆ ◁ pullTwo Aᵢ A₂ G₄ _ ≫ couponFront n₆ _)) ≫
      couponFront n₇ _ ≫ I₅ ◁ passFront I₀ D₁ _ ≫ I₅ ◁ D₁ ◁ (passFront I₀ A₇ _ ≫
        A₇ ◁ (passFront I₀ Aⱼ _ ≫ Aⱼ ◁ couponFront n₈ _)) := by
  simp only [flipProgrammeBack, pullTwo, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- A map of the right strands commutes with the saddle programme. -/
theorem programme_natural {R : C} (t : A₈ ⊗ (A₉ ⊗ R) ⟶ A₈ ⊗ (A₉ ⊗ R)) :
    A₀ ◁ A₁ ◁ A₃ ◁ Aᵢ ◁ A₂ ◁ A₄ ◁ A₅ ◁ A₇ ◁ Aⱼ ◁ A₆ ◁ t ≫ (saddleProgrammeBack (A₀ := A₀) (A₁ :=
        A₁) (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (A₈ := A₈) (A₉ := A₉)
            (NeutralBraiding.ofBraided C) n₀ n₁ trivial trivial trivial trivial) R =
      (saddleProgrammeBack (A₀ := A₀) (A₁ := A₁) (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (A₈ :=
          A₈) (A₉ := A₉) (NeutralBraiding.ofBraided C) n₀ n₁ trivial trivial trivial trivial) R ≫
              A₀ ◁ A₁ ◁ B₅ ◁ A₇ ◁ Aⱼ ◁ C₆ ◁ B₃ ◁ Aᵢ ◁ A₂ ◁ C₄ ◁ t := by
  rw [programme_eq]
  simp only [← MonoidalCategory.whiskerLeft_comp A₀, ← MonoidalCategory.whiskerLeft_comp A₁]
  refine congrArg (fun x => A₀ ◁ A₁ ◁ x) ?_
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc A₃ (Aᵢ ◁ A₂ ◁ A₄ ◁ _),
    ← MonoidalCategory.whiskerLeft_comp Aᵢ, ← MonoidalCategory.whiskerLeft_comp A₂,
    whisker_passFront]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc A₃ (Aᵢ ◁ A₂ ◁ A₅ ◁ _), whisker_pullTwo,
    MonoidalCategory.whiskerLeft_comp_assoc, whisker_couponFront_assoc]
  simp only [← MonoidalCategory.whiskerLeft_comp B₅]
  refine congrArg (fun x => A₃ ◁ Aᵢ ◁ A₂ ◁ _ ≫ A₃ ◁ _ ≫ couponFront n₁ _ ≫ B₅ ◁ x) ?_
  rw [whisker_pullFour_assoc]
  simp only [← MonoidalCategory.whiskerLeft_comp A₇]
  rw [whisker_pullFour_assoc]
  simp only [← MonoidalCategory.whiskerLeft_comp Aⱼ]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc B₃, ← MonoidalCategory.whiskerLeft_comp Aᵢ,
    ← MonoidalCategory.whiskerLeft_comp A₂, whisker_couponFront]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  simp only [← MonoidalCategory.whiskerLeft_comp A₇, ← MonoidalCategory.whiskerLeft_comp Aⱼ,
    whisker_pullThree]

/-- The right pair's contraction is absorbed by the programme. -/
theorem programme_absorb_right (hA : Δ[A] ≫ μ[A] = 𝟙 A) {r₈ : A₈ ⊗ A ⟶ A₈}
    {l₉ : A ⊗ A₉ ⟶ A₉} {r' : E₄ ⊗ A ⟶ E₄}
    (one_r : A₈ ◁ η[A] ≫ r₈ = (ρ_ A₈).hom)
    (mul_r : A₈ ◁ μ[A] ≫ r₈ = (α_ A₈ A A).inv ≫ r₈ ▷ A ≫ r₈)
    (h₃ : actSecondRight r₈ C₄ ≫ n₃ = n₃ ▷ A ≫ actSecondRight r' E₈)
    (h₅ : IsBalancedPairing r' l₉ n₅) (R : C) :
    A₀ ◁ A₁ ◁ A₃ ◁ Aᵢ ◁ A₂ ◁ A₄ ◁ A₅ ◁ A₇ ◁ Aⱼ ◁ A₆ ◁ couponFront (contraction r₈ l₉) R ≫
      (saddleProgrammeBack (A₀ := A₀) (A₁ := A₁) (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (A₈ :=
          A₈) (A₉ := A₉) (NeutralBraiding.ofBraided C) n₀ n₁ trivial trivial trivial trivial) R ≫
              (flipProgrammeBack (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂)
                  (NeutralBraiding.ofBraided C) n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial trivial
                      trivial) R = (saddleProgrammeBack (A₀ := A₀) (A₁ := A₁) (A₇ := A₇) (Aⱼ := Aⱼ)
                          (Aᵢ := Aᵢ) (A₂ := A₂) (A₈ := A₈) (A₉ := A₉) (NeutralBraiding.ofBraided C)
                              n₀ n₁ trivial trivial trivial trivial) R ≫ (flipProgrammeBack (A₇ :=
                                  A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (NeutralBraiding.ofBraided
                                      C) n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial trivial trivial) R :=
                                          by
  rw [reassoc_of% programme_natural]
  refine congrArg ((saddleProgrammeBack (A₀ := A₀) (A₁ := A₁) (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂
      := A₂) (A₈ := A₈) (A₉ := A₉) (NeutralBraiding.ofBraided C) n₀ n₁ trivial trivial trivial
          trivial) R ≫ ·) ?_
  rw [flips_eq, ← MonoidalCategory.whiskerLeft_comp_assoc A₀ (A₁ ◁ B₅ ◁ _), whisker_couponFront,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  refine congrArg (A₀ ◁ couponFront n₂ _ ≫ ·) ?_
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc A₀, ← MonoidalCategory.whiskerLeft_comp D₅,
    ← MonoidalCategory.whiskerLeft_comp D₁, ← MonoidalCategory.whiskerLeft_comp A₇,
    ← MonoidalCategory.whiskerLeft_comp Aⱼ]
  refine congrArg (fun x => A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ x ≫ _) ?_
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have inner := couponFront_contraction_right hA one_r mul_r h₃ h₅ R
  have past : ∀ {Y Y' : C} (t : Y ⟶ Y'), C₆ ◁ B₃ ◁ Aᵢ ◁ A₂ ◁ t ≫ couponFront n₄ _ =
      couponFront n₄ _ ≫ F₃ ◁ F₆ ◁ Aᵢ ◁ A₂ ◁ t := fun t => whisker_couponFront n₄ _
  rw [← reassoc_of% past, ← reassoc_of% past]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc C₆, ← MonoidalCategory.whiskerLeft_comp B₃,
    ← MonoidalCategory.whiskerLeft_comp Aᵢ, ← MonoidalCategory.whiskerLeft_comp A₂]
  rw [reassoc_of% inner]

/-- The contraction of the last gap and the right slot is absorbed by the programme. -/
theorem programme_absorb_slot (hA : Δ[A] ≫ μ[A] = 𝟙 A) {r₆ : A₆ ⊗ A ⟶ A₆}
    {l₈ : A ⊗ A₈ ⟶ A₈} {r' : C₄ ⊗ A ⟶ C₄}
    (one_r : A₆ ◁ η[A] ≫ r₆ = (ρ_ A₆).hom)
    (mul_r : A₆ ◁ μ[A] ≫ r₆ = (α_ A₆ A A).inv ≫ r₆ ▷ A ≫ r₆)
    (h₀ : actSecondRight r₆ A₄ ≫ n₀ = n₀ ▷ A ≫ actSecondRight r' C₆)
    (h₃ : IsBalancedPairing r' l₈ n₃) (R : C) :
    A₀ ◁ A₁ ◁ A₃ ◁ Aᵢ ◁ A₂ ◁ A₄ ◁ A₅ ◁ A₇ ◁ Aⱼ ◁ couponFront (contraction r₆ l₈) (A₉ ⊗ R) ≫
      (saddleProgrammeBack (A₀ := A₀) (A₁ := A₁) (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (A₈ :=
          A₈) (A₉ := A₉) (NeutralBraiding.ofBraided C) n₀ n₁ trivial trivial trivial trivial) R ≫
              (flipProgrammeBack (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂)
                  (NeutralBraiding.ofBraided C) n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial trivial
                      trivial) R = (saddleProgrammeBack (A₀ := A₀) (A₁ := A₁) (A₇ := A₇) (Aⱼ := Aⱼ)
                          (Aᵢ := Aᵢ) (A₂ := A₂) (A₈ := A₈) (A₉ := A₉) (NeutralBraiding.ofBraided C)
                              n₀ n₁ trivial trivial trivial trivial) R ≫ (flipProgrammeBack (A₇ :=
                                  A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (NeutralBraiding.ofBraided
                                      C) n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial trivial trivial) R :=
                                          by
  generalize ht : couponFront (contraction r₆ l₈) (A₉ ⊗ R) = t
  have inner : A₄ ◁ t ≫ couponFront n₀ _ ≫ C₆ ◁ couponFront n₃ (A₉ ⊗ R) =
      couponFront n₀ _ ≫ C₆ ◁ couponFront n₃ (A₉ ⊗ R) :=
    ht ▸ couponFront_contraction_right hA one_r mul_r h₀ h₃ (A₉ ⊗ R)
  have saddle : A₀ ◁ A₁ ◁ A₃ ◁ Aᵢ ◁ A₂ ◁ A₄ ◁ A₅ ◁ A₇ ◁ Aⱼ ◁ t ≫ (saddleProgrammeBack (A₀ := A₀)
      (A₁ := A₁) (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (A₈ := A₈) (A₉ := A₉)
          (NeutralBraiding.ofBraided C) n₀ n₁ trivial trivial trivial trivial) R =
      A₀ ◁ A₁ ◁ (A₃ ◁ Aᵢ ◁ A₂ ◁ passFront A₄ A₅ _ ≫ A₃ ◁ pullTwo Aᵢ A₂ A₅ _ ≫
        couponFront n₁ _ ≫ B₅ ◁ (pullFour B₃ Aᵢ A₂ A₄ A₇ _ ≫ A₇ ◁ (pullFour B₃ Aᵢ A₂ A₄ Aⱼ _ ≫
          Aⱼ ◁ (B₃ ◁ Aᵢ ◁ A₂ ◁ (A₄ ◁ t ≫ couponFront n₀ _) ≫ pullThree B₃ Aᵢ A₂ C₆ _)))) := by
    rw [programme_eq]
    simp only [← MonoidalCategory.whiskerLeft_comp A₀, ← MonoidalCategory.whiskerLeft_comp A₁]
    refine congrArg (fun x => A₀ ◁ A₁ ◁ x) ?_
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc A₃ (Aᵢ ◁ A₂ ◁ A₄ ◁ _),
      ← MonoidalCategory.whiskerLeft_comp Aᵢ, ← MonoidalCategory.whiskerLeft_comp A₂,
      whisker_passFront]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc A₃ (Aᵢ ◁ A₂ ◁ A₅ ◁ _), whisker_pullTwo,
      MonoidalCategory.whiskerLeft_comp_assoc, whisker_couponFront_assoc]
    simp only [← MonoidalCategory.whiskerLeft_comp B₅]
    refine congrArg (fun x => A₃ ◁ Aᵢ ◁ A₂ ◁ _ ≫ A₃ ◁ _ ≫ couponFront n₁ _ ≫ B₅ ◁ x) ?_
    rw [whisker_pullFour_assoc]
    simp only [← MonoidalCategory.whiskerLeft_comp A₇]
    rw [whisker_pullFour_assoc]
  rw [reassoc_of% saddle, programme_eq, flips_eq]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc A₀ (A₁ ◁ _), whisker_couponFront]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc A₀, ← MonoidalCategory.whiskerLeft_comp D₅,
    ← MonoidalCategory.whiskerLeft_comp D₁, ← MonoidalCategory.whiskerLeft_comp A₇,
    ← MonoidalCategory.whiskerLeft_comp Aⱼ]
  rw [← whisker_pullThree_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc A₀ (couponFront n₂ _), ← whisker_couponFront,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have deep := congrArg (fun x => A₀ ◁ A₁ ◁ B₅ ◁ A₇ ◁ Aⱼ ◁ B₃ ◁ Aᵢ ◁ A₂ ◁ x) inner
  simp only [MonoidalCategory.whiskerLeft_comp] at deep
  rw [reassoc_of% deep]

/-- The middle pair's contraction is absorbed by the programme. -/
theorem programme_absorb_middle (hA : Δ[A] ≫ μ[A] = 𝟙 A) (a : A ≅ A) {r₄ : A₄ ⊗ A ⟶ A₄}
    {l₅ : A ⊗ A₅ ⟶ A₅} {r' : C₆ ⊗ A ⟶ C₆} {l' : A ⊗ B₃ ⟶ B₃}
    (one_r : A₄ ◁ η[A] ≫ r₄ = (ρ_ A₄).hom)
    (mul_r : A₄ ◁ μ[A] ≫ r₄ = (α_ A₄ A A).inv ≫ r₄ ▷ A ≫ r₄)
    (h₁ : A₃ ◁ l₅ ≫ n₁ = A₃ ◁ a.hom ▷ A₅ ≫
      (𝟙 _ ⊗≫ A₃ ◁ (β_ A A₅).hom ⊗≫ n₁ ▷ A ⊗≫ B₅ ◁ (β_ B₃ A).hom ⊗≫ B₅ ◁ l'))
    (h₀ : r₄ ▷ A₆ ≫ n₀ = (A₄ ◁ a.hom) ▷ A₆ ≫
      (𝟙 _ ⊗≫ (β_ A₄ A).hom ▷ A₆ ⊗≫ A ◁ n₀ ⊗≫ (β_ A C₆).hom ▷ C₄ ⊗≫ r' ▷ C₄))
    (h₄ : IsBalancedPairing r' l' n₄) (R : C) :
    A₀ ◁ A₁ ◁ A₃ ◁ Aᵢ ◁ A₂ ◁ couponFront (contraction r₄ l₅) _ ≫ (saddleProgrammeBack (A₀ := A₀)
        (A₁ := A₁) (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (A₈ := A₈) (A₉ := A₉)
            (NeutralBraiding.ofBraided C) n₀ n₁ trivial trivial trivial trivial) R ≫
                (flipProgrammeBack (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂)
                    (NeutralBraiding.ofBraided C) n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial trivial
                        trivial) R =
      (saddleProgrammeBack (A₀ := A₀) (A₁ := A₁) (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (A₈ :=
          A₈) (A₉ := A₉) (NeutralBraiding.ofBraided C) n₀ n₁ trivial trivial trivial trivial) R ≫
              (flipProgrammeBack (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂)
                  (NeutralBraiding.ofBraided C) n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial trivial
                      trivial) R := by
  let M := Aᵢ ⊗ A₂
  let W := A₈ ⊗ (A₉ ⊗ R)
  let P := A₇ ⊗ Aⱼ
  let n' := 𝟙 ((A₃ ⊗ M) ⊗ A₅) ⊗≫ A₃ ◁ (β_ M A₅).hom ⊗≫ n₁ ▷ M ⊗≫ 𝟙 (B₅ ⊗ (B₃ ⊗ M))
  let h := (α_ C₆ B₃ M).inv ≫ n₄ ▷ M
  let G := A₃ ◁ Aᵢ ◁ A₂ ◁ passFront A₄ A₅ _ ≫ A₃ ◁ pullTwo Aᵢ A₂ A₅ _ ≫ couponFront n₁ _ ≫
    B₅ ◁ (pullFour B₃ Aᵢ A₂ A₄ A₇ _ ≫ A₇ ◁ (pullFour B₃ Aᵢ A₂ A₄ Aⱼ _ ≫
      Aⱼ ◁ (B₃ ◁ Aᵢ ◁ A₂ ◁ couponFront n₀ W ≫ pullThree B₃ Aᵢ A₂ C₆ _ ≫ couponFront n₄ _)))
  let F := 𝟙 ((A₃ ⊗ M) ⊗ ((A₄ ⊗ A₅) ⊗ (P ⊗ A₆))) ⊗≫ (A₃ ⊗ M) ◁ (β_ A₄ A₅).hom ▷ (P ⊗ A₆) ⊗≫
    n' ▷ (A₄ ⊗ (P ⊗ A₆)) ⊗≫ B₅ ◁ (β_ ((B₃ ⊗ M) ⊗ A₄) P).hom ▷ A₆ ⊗≫
      ((B₅ ⊗ P) ⊗ (B₃ ⊗ M)) ◁ n₀ ⊗≫ (B₅ ⊗ P) ◁ (β_ (B₃ ⊗ M) C₆).hom ▷ C₄ ⊗≫
        (B₅ ⊗ P) ◁ h ▷ C₄
  have hG : G = 𝟙 _ ⊗≫ F ▷ W ⊗≫ 𝟙 _ := by
    simp only [G, F, n', h, M, P, W, pullFour, pullThree, pullTwo, passFront, swapFront,
      couponFront, NeutralBraiding.ofBraided, BraidedCategory.braiding_tensor_left_hom,
      BraidedCategory.braiding_tensor_right_hom]
    monoidal
  have hh : IsBalancedPairing r' (actFirstLeft l' M) h := by
    have h₄' : r' ▷ B₃ ≫ n₄ = (α_ C₆ A B₃).hom ≫ C₆ ◁ l' ≫ n₄ := h₄
    show r' ▷ (B₃ ⊗ M) ≫ h = _
    calc
      _ = 𝟙 _ ⊗≫ (r' ▷ B₃ ≫ n₄) ▷ M ⊗≫ 𝟙 _ := by simp only [h]; monoidal
      _ = _ := by rw [h₄']; simp only [h, actFirstLeft]; monoidal
  have hn' : (A₃ ⊗ M) ◁ l₅ ≫ n' = (A₃ ⊗ M) ◁ a.hom ▷ A₅ ≫ (𝟙 _ ⊗≫
      (A₃ ⊗ M) ◁ (β_ A A₅).hom ⊗≫ n' ▷ A ⊗≫ B₅ ◁ (β_ (B₃ ⊗ M) A).hom ⊗≫
        B₅ ◁ actFirstLeft l' M) := by
    have e := crossed_past (n := n₁) (l := a.inv ▷ A₅ ≫ l₅) (l' := l')
      (by rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, h₁,
        ← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_whiskerRight, Iso.inv_hom_id]; simp) M
    dsimp only at e
    rw [← e, ← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id]
    simp [n']
  have hb : (A₃ ⊗ M) ◁ (r₄ ▷ A₅ ▷ (P ⊗ A₆)) ≫ F =
      (A₃ ⊗ M) ◁ (((α_ A₄ A A₅).hom ≫ A₄ ◁ l₅) ▷ (P ⊗ A₆)) ≫ F :=
    by
    have e := balanced_passed_twisted (A₃ := A₃ ⊗ M) (A₅ := A₅) (B₅ := B₅) (n := n') (l := l₅) a
      (hn'.trans (by monoidal)) h₀ hh P
    dsimp only at e
    convert e using 2 <;> (simp only [F]; monoidal)
  have absorbed : A₃ ◁ Aᵢ ◁ A₂ ◁ couponFront (contraction r₄ l₅) _ ≫ G = G := by
    have key := couponFront_contraction_comp (L := A₃ ⊗ M) (Q := (A₇ ⊗ (Aⱼ ⊗ (A₆ ⊗ W))))
      (l := l₅) (F := 𝟙 _ ⊗≫ G) hA one_r mul_r ?_
    · calc
        _ = 𝟙 _ ⊗≫ ((A₃ ⊗ M) ◁ couponFront (contraction r₄ l₅) (A₇ ⊗ (Aⱼ ⊗ (A₆ ⊗ W))) ≫
            (𝟙 _ ⊗≫ G)) := by simp only [M, W, couponFront]; monoidal
        _ = _ := by rw [key]; simp only [M, W]; monoidal
    · rw [hG]
      calc
        _ = 𝟙 _ ⊗≫ ((A₃ ⊗ M) ◁ (r₄ ▷ A₅ ▷ (P ⊗ A₆)) ≫ F) ▷ W ⊗≫ 𝟙 _ := by
          simp only [P, W]; monoidal
        _ = _ := by rw [hb]; simp only [P, W, actFirstLeft]; monoidal
  have split : ∃ rest, (flipProgrammeBack (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂)
      (NeutralBraiding.ofBraided C) n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial trivial trivial) R = A₀ ◁
          A₁ ◁ B₅ ◁ A₇ ◁ Aⱼ ◁ couponFront n₄ _ ≫ rest := by
    refine ⟨?_, ?_⟩
    rotate_left
    · rw [flips_eq, reassoc_of% whisker_couponFront n₄ (Aᵢ ◁ A₂ ◁ couponFront n₃ _)]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc A₀ (couponFront n₂ _), ← whisker_couponFront,
        MonoidalCategory.whiskerLeft_comp, Category.assoc]
  obtain ⟨rest, hrest⟩ := split
  have hG' : (saddleProgrammeBack (A₀ := A₀) (A₁ := A₁) (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂)
      (A₈ := A₈) (A₉ := A₉) (NeutralBraiding.ofBraided C) n₀ n₁ trivial trivial trivial trivial) R
          ≫ A₀ ◁ A₁ ◁ B₅ ◁ A₇ ◁ Aⱼ ◁ couponFront n₄ _ = A₀ ◁ A₁ ◁ G := by
    simp only [programme_eq, G, W, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hrest, reassoc_of% hG']
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc A₀, ← MonoidalCategory.whiskerLeft_comp A₁]
  simp only [W] at absorbed
  rw [absorbed]

end Programme

end FieldTheoryResults.Orbifold
