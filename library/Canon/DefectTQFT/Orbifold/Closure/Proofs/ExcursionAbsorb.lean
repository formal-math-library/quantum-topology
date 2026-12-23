/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.Excursion.RowExcursion
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Weights.PageCoupons

/-!
# The excursions of a book absorb the closing of the row

In the order of the sweep the operator of the excursions of a book is the excursions of its
windows, one behind the other.  With at least two slots every gap and segment lies in a window, so
that operator is the row closed and opened, and it absorbs this idempotent.

## Main results

* `FurtherProofs.Orbifold.excursion_absorb`: **the excursions absorb the closing of a row.**
-/

open CategoryTheory MonoidalCategory BraidedCategory Autonomous DefectTQFT
open Braid.BraidGroup (adjSwap)
open DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookWord excursion allLetters)
open TangleB.RibbonCat (signedObj)
open FieldTheoryResults.Orbifold

universe w v u

noncomputable section

namespace FurtherProofs.Orbifold

attribute [local instance] CrossingObject.monoidalCategory

/-- The word of a book begins with four letters at each window in turn. -/
theorem bookWord_window {n : ℕ} (w : List (Fin (n - 1) × Bool)) {m : ℕ} (hm : m < n - 1) :
    (excursion (allLetters n)).length = 4 * (n - 1) ∧
      (bookWord w)[4 * m]? = some (⟨m, hm⟩, true) ∧
      (bookWord w)[4 * m + 1]? = some (⟨m, hm⟩, false) ∧
      (bookWord w)[4 * m + 2]? = some (⟨m, hm⟩, false) ∧
      (bookWord w)[4 * m + 3]? = some (⟨m, hm⟩, true) := by
  have gen : ∀ (l : List (Fin (n - 1))) (v : List (Fin (n - 1) × Bool)) (m : ℕ)
      (hm : m < l.length),
      (excursion (l.flatMap fun i => [(i, true), (i, false)])).length = 4 * l.length ∧
      (excursion (l.flatMap fun i => [(i, true), (i, false)]) ++ v)[4 * m]? =
          some (l[m], true) ∧
      (excursion (l.flatMap fun i => [(i, true), (i, false)]) ++ v)[4 * m + 1]? =
          some (l[m], false) ∧
      (excursion (l.flatMap fun i => [(i, true), (i, false)]) ++ v)[4 * m + 2]? =
          some (l[m], false) ∧
      (excursion (l.flatMap fun i => [(i, true), (i, false)]) ++ v)[4 * m + 3]? =
          some (l[m], true) := by
    intro l v
    induction l with
    | nil => exact fun m hm => absurd hm (Nat.not_lt_zero m)
    | cons i l ih =>
      intro m hm
      have hlen : (excursion (l.flatMap fun i => [(i, true), (i, false)])).length =
          4 * l.length := by
        simp [excursion, List.length_flatMap]
        omega
      refine ⟨by simp [Stages.excursion_cons, hlen]; omega, ?_⟩
      obtain _ | m := m
      · simp [Stages.excursion_cons]
      · simpa [Stages.excursion_cons, mul_add] using (ih m (Nat.succ_lt_succ_iff.1 hm)).2
  have hm' : m < (List.finRange (n - 1)).length := by simpa using hm
  have e : (List.finRange (n - 1))[m] = (⟨m, hm⟩ : Fin (n - 1)) := Fin.ext (by simp)
  have h := gen (List.finRange (n - 1)) w m hm'
  rw [e] at h
  simpa [allLetters, bookWord] using h

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)
  {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- The operator of the first letters in the order of the sweep. -/
def SweepsTo (sl u : Fin n → C) (j : ℕ) (hj : j ≤ (bookWord w).length)
    (F : listObj sweepObj (gapsWord D.T u) ⟶ listObj sweepObj (gapsWord D.T sl)) : Prop :=
  ∃ h : stageSlots w sl j = u,
    lettersOp θ D.T sl (pageFlips D w) j hj ≫ sweepMap D.T sl =
      (castIso signedObj (congrArg (rowWord D.T) h)).hom ≫ sweepMap D.T u ≫ (D.Tᘁ : C) ◁ F

/-- Before the letters nothing happens. -/
theorem sweepsTo_zero (sl : Fin n → C) :
    SweepsTo (w := w) D sl sl 0 (Nat.zero_le _) (𝟙 _) :=
  ⟨stageSlots_zero sl, by
    simp only [lettersOp, MonoidalCategory.whiskerLeft_id]
    exact congrArg (_ ≫ ·) (Category.comp_id _).symm⟩

/-- A letter with the left slit above, in the order of the sweep. -/
theorem SweepsTo.letter {sl u v : Fin n → C} {j : ℕ} {hj : j ≤ (bookWord w).length}
    {F : listObj sweepObj (gapsWord D.T v) ⟶ listObj sweepObj (gapsWord D.T sl)}
    (hF : SweepsTo D sl v j hj F) (hj' : j + 1 ≤ (bookWord w).length) {i : Fin (n - 1)}
    (ha : (bookWord w)[j]? = some (i, true)) (h : ∀ s, u s = v (adjSwap n i s)) :
    SweepsTo D sl u (j + 1) hj' (gapsLetter D i h ≫ F) := by
  obtain ⟨rfl, hF⟩ := hF
  obtain rfl : u = stageSlots w sl j ∘ adjSwap n i := funext h
  have ha' : (bookWord w)[j] = (i, true) :=
    Option.some.inj ((List.getElem?_eq_getElem hj').symm.trans ha)
  have key : ∀ (a : Fin (n - 1) × Bool) (_ : a = (i, true))
      (e : rowWord D.T (stageSlots w sl (j + 1)) = rowWord D.T (stageSlots w sl j ∘ adjSwap n a.1))
      (e' : rowWord D.T (stageSlots w sl (j + 1)) =
        rowWord D.T (stageSlots w sl j ∘ adjSwap n i)),
      ((castIso signedObj e).hom ≫
          letterOp θ D.T a (stageSlots w sl j) (windowCoupons D a.2)) ≫
          sweepMap D.T (stageSlots w sl j) ≫ (D.Tᘁ : C) ◁ F =
        (castIso signedObj e').hom ≫ sweepMap D.T (stageSlots w sl j ∘ adjSwap n i) ≫
          (D.Tᘁ : C) ◁ (gapsLetter D i (sl' := stageSlots w sl j ∘ adjSwap n i) h ≫ F) := by
    rintro a rfl e e'
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    refine congrArg (_ ≫ ·) ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((letterOp_sweepMap θ D.T i _ _).trans (congrArg (_ ≫ ·) (letterSweep_eq D i _)))).trans
        (Category.assoc _ _ _))
  have e : stageSlots w sl (j + 1) = stageSlots w sl j ∘ adjSwap n i := by
    rw [stageSlots_succ sl hj', ha']
  refine ⟨e, ?_⟩
  simp only [lettersOp, letterCoupons_pageFlips D hj', Category.assoc, hF, castIso_refl,
    Iso.refl_hom, Category.id_comp]
  exact (Category.assoc _ _ _).symm.trans (key _ ha' _ _)

/-- A letter with the left slit below, in the order of the sweep. -/
theorem SweepsTo.letterBar {sl u v : Fin n → C} {j : ℕ} {hj : j ≤ (bookWord w).length}
    {F : listObj sweepObj (gapsWord D.T v) ⟶ listObj sweepObj (gapsWord D.T sl)}
    (hF : SweepsTo D sl v j hj F) (hj' : j + 1 ≤ (bookWord w).length) {i : Fin (n - 1)}
    (ha : (bookWord w)[j]? = some (i, false)) (h : ∀ s, u s = v (adjSwap n i s)) :
    SweepsTo D sl u (j + 1) hj' (gapsLetterBar D i h ≫ F) := by
  obtain ⟨rfl, hF⟩ := hF
  obtain rfl : u = stageSlots w sl j ∘ adjSwap n i := funext h
  have ha' : (bookWord w)[j] = (i, false) :=
    Option.some.inj ((List.getElem?_eq_getElem hj').symm.trans ha)
  have key : ∀ (a : Fin (n - 1) × Bool) (_ : a = (i, false))
      (e : rowWord D.T (stageSlots w sl (j + 1)) = rowWord D.T (stageSlots w sl j ∘ adjSwap n a.1))
      (e' : rowWord D.T (stageSlots w sl (j + 1)) =
        rowWord D.T (stageSlots w sl j ∘ adjSwap n i)),
      ((castIso signedObj e).hom ≫
          letterOp θ D.T a (stageSlots w sl j) (windowCoupons D a.2)) ≫
          sweepMap D.T (stageSlots w sl j) ≫ (D.Tᘁ : C) ◁ F =
        (castIso signedObj e').hom ≫ sweepMap D.T (stageSlots w sl j ∘ adjSwap n i) ≫
          (D.Tᘁ : C) ◁ (gapsLetterBar D i (sl' := stageSlots w sl j ∘ adjSwap n i) h ≫ F) := by
    rintro a rfl e e'
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    refine congrArg (_ ≫ ·) ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((letterOpBelow_sweepMap D.T θ i _ _).trans
        (congrArg (_ ≫ ·) (letterSweepBar_eq D i _)))).trans (Category.assoc _ _ _))
  have e : stageSlots w sl (j + 1) = stageSlots w sl j ∘ adjSwap n i := by
    rw [stageSlots_succ sl hj', ha']
  refine ⟨e, ?_⟩
  simp only [lettersOp, letterCoupons_pageFlips D hj', Category.assoc, hF, castIso_refl,
    Iso.refl_hom, Category.id_comp]
  exact (Category.assoc _ _ _).symm.trans (key _ ha' _ _)

/-- **The first excursions in the order of the sweep** are those of the first windows. -/
theorem sweepsTo_gapsWindows (sl : Fin n → C) : ∀ (m : ℕ) (hm : m ≤ n - 1)
    (hj : 4 * m ≤ (bookWord w).length),
    SweepsTo (w := w) D sl sl (4 * m) hj (gapsWindows D sl m hm)
  | 0, _, _ => sweepsTo_zero D sl
  | m + 1, hm, hj => by
    obtain ⟨-, a₀, a₁, a₂, a₃⟩ := bookWord_window w (m := m) hm
    have h := sweepsTo_gapsWindows sl m (Nat.le_of_succ_le hm) (by omega)
    have h' : ∀ s, sl s = (sl ∘ adjSwap n ⟨m, hm⟩) (adjSwap n ⟨m, hm⟩ s) :=
      fun s => by simp [adjSwap]
    have h₁ := h.letter D (u := sl ∘ adjSwap n ⟨m, hm⟩) (by omega) a₀ (fun _ => rfl)
    have h₂ := h₁.letterBar D (by omega) a₁ h'
    have h₃ := h₂.letterBar D (u := sl ∘ adjSwap n ⟨m, hm⟩) (by omega) a₂ (fun _ => rfl)
    have h₄ := h₃.letter D (by omega) a₃ h'
    simp only [gapsWindows, windowLetters, Category.assoc]
    exact h₄

variable [IsIdempotentComplete C]

/-- **The excursions of a book absorb the closing of its row**, with at least two slots. -/
theorem excursion_absorb {n : ℕ} (hn : 2 ≤ n) (w : List (Fin (n - 1) × Bool)) (sl : Fin n → C)
    (hj : (Stages.excursion (Stages.allLetters n)).length ≤ (bookWord w).length) :
    rowClose D (stageSlots w sl (Stages.excursion (Stages.allLetters n)).length) ≫ rowOpen D _ ≫
        lettersOp θ D.T sl (pageFlips D w) _ hj =
      lettersOp θ D.T sl (pageFlips D w) _ hj := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hlen := (bookWord_window w (m := 0) (by omega)).1
  have main : ∀ (j : ℕ) (hj : j ≤ (bookWord w).length), j = 4 * (n + 1) →
      rowClose D (stageSlots w sl j) ≫ rowOpen D _ ≫ lettersOp θ D.T sl (pageFlips D w) j hj =
        lettersOp θ D.T sl (pageFlips D w) j hj := by
    rintro j hj rfl
    obtain ⟨h, hop⟩ := sweepsTo_gapsWindows (w := w) D sl (n + 1) le_rfl hj
    refine (?_ : ∀ (u : Fin (n + 2) → C) (h : u = sl)
      (f : listObj signedObj (rowWord D.T u) ⟶ listObj signedObj (rowWord D.T sl)),
      f ≫ sweepMap D.T sl = (castIso signedObj (congrArg (rowWord D.T) h)).hom ≫
          sweepMap D.T sl ≫ (D.Tᘁ : C) ◁ gapsWindows D sl (n + 1) le_rfl →
        rowClose D u ≫ rowOpen D u ≫ f = f) _ h _ hop
    rintro u rfl f hop
    rw [gapsWindows_eq] at hop
    simp only [castIso_refl, Iso.refl_hom, Category.id_comp] at hop
    have inv : ∀ {A B : C} (i : A ≅ B) {M : C} (p : B ⟶ M) (q : M ⟶ B), q ≫ p = 𝟙 M →
        p ≫ q = 𝟙 B → ∀ (G : M ⟶ M), G ≫ G = G → ∀ (x : A ⟶ A),
          x ≫ i.hom ≫ p = (i.hom ≫ p) ≫ G →
            ((i.hom ≫ p) ≫ G ≫ q ≫ i.inv) ≫ x = x := by
      intro A B i M p q hqp hpq G hG x hx
      have hx' : x = i.hom ≫ p ≫ G ≫ q ≫ i.inv := by
        have := congrArg (· ≫ q ≫ i.inv) hx
        simpa [reassoc_of% hpq] using this
      rw [hx']
      simp [reassoc_of% hqp, reassoc_of% hG]
    have hG : (D.Tᘁ : C) ◁ (gapsClose D u ≫ gapsOpen D u) ≫
        (D.Tᘁ : C) ◁ (gapsClose D u ≫ gapsOpen D u) =
          (D.Tᘁ : C) ◁ (gapsClose D u ≫ gapsOpen D u) := by
      rw [← MonoidalCategory.whiskerLeft_comp, gapsCloseOpen_idem]
    refine Eq.trans ?_ (inv (BookPicture.signedIso sweepObj (signedObj_rowWord D.T u))
      (layerMap sweepObj (layerPath_sweepBlocks _))
      (layerMap sweepObj (layerPath_toBlocks (sweepWord D.T u)))
      ((layerMap_trans sweepObj _ _ (LayerPath.refl _)).trans (layerMap_refl sweepObj _))
      ((layerMap_trans sweepObj _ _ (LayerPath.refl _)).trans (layerMap_refl sweepObj _))
      _ hG f hop)
    have e : ∀ {A B M N : C} (a : A ⟶ B) (b : B ⟶ M) (c : M ⟶ N) (d : N ⟶ M) (e : M ⟶ B)
        (g : B ⟶ A) (x : A ⟶ A),
        ((a ≫ b) ≫ c) ≫ (d ≫ e ≫ g) ≫ x = ((a ≫ b) ≫ (c ≫ d) ≫ e ≫ g) ≫ x := by
      simp
    refine (e (M := (D.Tᘁ : C) ⊗ listObj sweepObj (gapsWord D.T u)) _ _ _ _ _ _ f).trans ?_
    rw [← MonoidalCategory.whiskerLeft_comp]
    rfl
  exact main _ hj hlen

end FurtherProofs.Orbifold

end
