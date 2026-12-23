/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.BindingWeights
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.CornerClose
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.ExcursionTarget

/-!
# A book absorbs at its target the contraction of each inner gap

The excursions of a book absorb after them the contraction of the lines of each gap.  In the
order of the sweep the two corners and the weights of the binding do not meet the gaps between the
first and the last, so the operator of a book with the weights of its binding absorbs the
contraction at each of these.

## Main results

* `FieldTheoryResults.Orbifold.bookOp_gapsContract`: **the book absorbs the contraction of an inner gap**.
-/

open CategoryTheory MonoidalCategory BraidedCategory Autonomous
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookWord excursion allLetters)
open DefectTQFT.BookCells (couponFront)
open TangleB.RibbonCat (signedObj)
open ReshetikhinTuraev (Component)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

section Words

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] {A X : E}

/-- Commuting endomorphisms commute behind one more object. -/
theorem whiskerLeft_commute {f g : X ⟶ X} (h : f ≫ g = g ≫ f) :
    A ◁ f ≫ A ◁ g = A ◁ g ≫ A ◁ f := by
  rw [← MonoidalCategory.whiskerLeft_comp, h, MonoidalCategory.whiskerLeft_comp]

/-- An endomorphism of one more object does not meet what happens behind it. -/
theorem tensorHom_commute_whiskerLeft (u : A ⟶ A) {f g : X ⟶ X} (h : f ≫ g = g ≫ f) :
    (u ⊗ₘ f) ≫ A ◁ g = A ◁ g ≫ (u ⊗ₘ f) := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h, Category.comp_id,
    Category.id_comp]

omit [MonoidalCategory E] in
/-- What does not meet an endomorphism passes it on to what absorbs it. -/
theorem absorb_through {Y U W : E} {z : Y ⟶ U} {R L F : U ⟶ U} {S : U ⟶ W} {r l f c : W ⟶ W}
    (hR : R ≫ S = S ≫ r) (hL : L ≫ S = S ≫ l) (hF : F ≫ S = S ≫ f) (cr : r ≫ c = c ≫ r)
    (cl : l ≫ c = c ≫ l) (cf : f ≫ c = c ≫ f) (hz : z ≫ S ≫ c = z ≫ S) :
    ((z ≫ R ≫ L) ≫ F) ≫ S ≫ c = ((z ≫ R ≫ L) ≫ F) ≫ S := by
  simp only [Category.assoc]
  rw [reassoc_of% hF, cf, reassoc_of% hL, reassoc_of% cl, reassoc_of% hR, reassoc_of% cr,
    reassoc_of% hz, hF, reassoc_of% hL, reassoc_of% hR]

end Words

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The right corner does not meet the gaps before the last. -/
theorem gapsRight_gapsContract : ∀ {n : ℕ} (sl : Fin n → C) (j : ℕ), j < n →
    gapsRight D sl ≫ gapsContract D sl j = gapsContract D sl j ≫ gapsRight D sl
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _ + 1, sl, 0, _ => whisker_couponFront _ _
  | n + 1, sl, j + 1, hj => by
    exact whiskerLeft_commute (whiskerLeft_commute (whiskerLeft_commute (whiskerLeft_commute
      (whiskerLeft_commute (gapsRight_gapsContract (fun s => sl s.succ) j (by omega))))))

/-- Weights with the slit weights do not meet the gaps before the last, nor the first when the
weights there are trivial. -/
theorem tailLines_gapsContract : ∀ {n : ℕ} (sl : Fin n → C) (b : Fin n → Bool) (j : ℕ)
    (a : D.T ⟶ D.T) (a' : (D.Tᘁ : C) ⟶ (D.Tᘁ : C)), j < n → (j = 0 → a = 𝟙 _ ∧ a' = 𝟙 _) →
    (a ⊗ₘ a' ⊗ₘ tailLines D sl b) ≫ gapsContract D sl j =
      gapsContract D sl j ≫ (a ⊗ₘ a' ⊗ₘ tailLines D sl b)
  | 0, _, _, _, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | _ + 1, sl, b, 0, a, a', _, h => by
    obtain ⟨rfl, rfl⟩ := h rfl
    have gen : ∀ {A B R : C} (t : R ⟶ R) (g : A ⊗ B ⟶ A ⊗ B),
        (𝟙 A ⊗ₘ 𝟙 B ⊗ₘ t) ≫ couponFront g R = couponFront g R ≫ (𝟙 A ⊗ₘ 𝟙 B ⊗ₘ t) :=
      fun t g => by
        simp only [id_tensorHom]
        exact whisker_couponFront g t
    exact gen _ _
  | n + 1, sl, b, j + 1, a, a', hj, _ => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have ih := tailLines_gapsContract (fun s => sl s.succ) (fun s => b s.succ) j
      (endLine D (m + 1)) (𝟙 _) (by omega) fun _ => ⟨rfl, rfl⟩
    exact tensorHom_commute_whiskerLeft a (tensorHom_commute_whiskerLeft a'
      (tensorHom_commute_whiskerLeft _ (tensorHom_commute_whiskerLeft _
        (tensorHom_commute_whiskerLeft _ ih))))

/-- The weights behind the left corner do not meet the inner gaps. -/
theorem gapsWeights_gapsContract {n : ℕ} (sl : Fin n → C) (b : Fin n → Bool) {j : ℕ}
    (h₀ : 0 < j) (hj : j < n) :
    gapsWeights D sl b ≫ gapsContract D sl j = gapsContract D sl j ≫ gapsWeights D sl b :=
  tailLines_gapsContract D sl b j _ _ hj fun h => absurd h h₀.ne'

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- **A book absorbs at its target the contraction of each inner gap.** -/
theorem bookOp_gapsContract (hn : 2 ≤ n) {s : Component w → Fin n}
    (hs : ∀ c, Component.mk w (s c) = c) (sl : Fin n → C)
    (h : ∀ i, sl (Braid.strandPerm w i) = sl i) {j : ℕ} (h₀ : 0 < j) (hj : j < n) :
    (bookOp θ D.T sl h (pageFlips D w) ≫ rowLines (bindingWeight w D (rowChoice w s)) sl) ≫
        sweepMap D.T sl ≫ sweepContract D sl j =
      (bookOp θ D.T sl h (pageFlips D w) ≫ rowLines (bindingWeight w D (rowChoice w s)) sl) ≫
        sweepMap D.T sl := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 2 := ⟨n - 2, by omega⟩
  let J := (excursion (allLetters (p + 2))).length
  have hJ : J ≤ (bookWord w).length := by
    simp only [J, bookWord, List.length_append]
    omega
  have htarget := lettersOp_gapsContract (w := w) D hn sl j hj.le hJ
  have hall : ∀ m (hm : m ≤ (bookWord w).length), J ≤ m →
      lettersOp θ D.T sl (pageFlips D w) m hm ≫ sweepMap D.T sl ≫ sweepContract D sl j =
        lettersOp θ D.T sl (pageFlips D w) m hm ≫ sweepMap D.T sl := by
    intro m hm hle
    induction m, hle using Nat.le_induction with
    | base => exact htarget
    | succ m _ ih =>
      rw [lettersOp]
      simp only [Category.assoc, ih (Nat.le_of_succ_le hm)]
  obtain ⟨c₀, c₁, c₂, c₃⟩ := restCoupons_pageFlips D (w := w)
  obtain ⟨f, hf⟩ : ∃ f, gapsContract D sl j = (by exact D.T ◁ (D.Tᘁ : C) ◁ f) := by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact exists_gapsContract_succ D sl i
  have hcast : ((castIso signedObj
      (congrArg (rowWord D.T) (stageSlots_length h).symm)).hom ≫
        lettersOp θ D.T sl (pageFlips D w) _ le_rfl) ≫ sweepMap D.T sl ≫ sweepContract D sl j =
      ((castIso signedObj (congrArg (rowWord D.T) (stageSlots_length h).symm)).hom ≫
        lettersOp θ D.T sl (pageFlips D w) _ le_rfl) ≫ sweepMap D.T sl := by
    simp only [Category.assoc, hall _ le_rfl (by omega)]
  have key := absorb_through (rightCornerOp_sweepMap D sl) (leftCornerOp_sweepMap D sl)
    (bindingWeight_sweepMap D hs sl) (c := sweepContract D sl j)
    (whiskerLeft_commute (gapsRight_gapsContract D sl j hj))
    (by rw [sweepContract, hf]; exact (whisker_couponFront _ _).symm)
    (tensorHom_commute_whiskerLeft _ (gapsWeights_gapsContract D sl _ h₀ hj))
    hcast
  simp only [bookOp, restOp, c₀, c₁, c₂, c₃, Category.assoc] at key ⊢
  exact key

end FieldTheoryResults.Orbifold

end
