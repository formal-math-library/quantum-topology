import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.LevelsCartesian

/-!
# Homotopy fibre products over a pinned first vertex

In a homotopy pullback `P = M ×_R B`, pinning the first factor along a map `N ⟶ M` gives the
homotopy fibre product of `B` with `N` over `R`. So pinned products move with their second factor
along maps which are weak equivalences on `R`.

## Main results

* `FusionFieldTheory.CosliceTwo.isHomotopyPullback_hoPullback_map_pin`
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {P M B R N : SSet.{0}} [SSet.KanComplex P] [SSet.KanComplex M] [SSet.KanComplex B]
  [SSet.KanComplex R] [SSet.KanComplex N] {v : P ⟶ M} {b : P ⟶ B} {p : M ⟶ R} {q : B ⟶ R}

variable {B₁ R₁ : SSet.{0}} [SSet.KanComplex B₁] [SSet.KanComplex R₁] {q₁ : B₁ ⟶ R₁}

/-- A homotopy fibre product over a base moved by a weak equivalence moves with its first
factor. -/
theorem isHomotopyPullback_hoPullback_map_base {eB : B₁ ⟶ B} {eR : R₁ ⟶ R}
    (he : IsWeakEquivalence eR) (n : N ⟶ R₁) {n₀ : N ⟶ R} (hn : n ≫ eR = n₀)
    (w : q₁ ≫ eR = eB ≫ q) :
    IsHomotopyPullback
      (hoPullback.map (f := q₁) (g := n) (f' := q) (g' := n₀) eB (𝟙 N) eR w
        (hn.trans (Category.id_comp _).symm))
      (hoPullback.fst q₁ n) (hoPullback.fst q n₀) eB := by
  subst hn
  have := kanComplex_hoPullback q₁ n
  have := kanComplex_hoPullback q (n ≫ eR)
  have := kanComplex_hoPullback q₁ (𝟙 R₁)
  have := kanComplex_hoPullback q (𝟙 R)
  have hX : IsWeakEquivalence (hoPullback.lift (show eB ≫ 𝟙 B = 𝟙 B₁ ≫ eB by simp)) :=
    ((isHomotopyPullback_flip_iff _ _ _ _).1 (isHomotopyPullback_id_left eB)).isWeakEquivalence_lift
  have hZ : IsWeakEquivalence (hoPullback.lift (show eR ≫ 𝟙 R = 𝟙 R₁ ≫ eR by simp)) :=
    ((isHomotopyPullback_flip_iff _ _ _ _).1 (isHomotopyPullback_id_left eR)).isWeakEquivalence_lift
  have hY : IsWeakEquivalence (hoPullback.lift (show 𝟙 N ≫ (n ≫ eR) = n ≫ eR by simp)) := by
    refine IsWeakEquivalence.of_comp_right
      (isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence (f := n ≫ eR) he) ?_
    rw [hoPullback.lift_fst]
    exact isWeakEquivalence_id N
  have w' : hoPullback.map (f := q₁) (g := n) (f' := q) (g' := n ≫ eR) eB (𝟙 N) eR w
        (Category.id_comp _).symm ≫
      hoPullback.map (f := q) (g := n ≫ eR) (f' := q) (g' := 𝟙 R) (𝟙 B) (n ≫ eR) (𝟙 R) (by simp)
        (by simp) =
      hoPullback.map (f := q₁) (g := n) (f' := q₁) (g' := 𝟙 R₁) (𝟙 B₁) n (𝟙 R₁) (by simp)
        (by simp) ≫
      hoPullback.map (f := q₁) (g := 𝟙 R₁) (f' := q) (g' := 𝟙 R) eB eR eR w (by simp) := by
    rw [hoPullback.map_comp, hoPullback.map_comp]
    exact hoPullback.map_congr _ _ (by simp) (by simp) (by simp)
  have key := IsHomotopyPullback.of_isWeakEquivalence_lift w'
    (Bridge.isWeakEquivalence_lift_hoPullback_map _ _ _ _ _ _ _ _ hX hY hZ w')
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) (isWeakEquivalence_hoPullback_fst_of_isIso q₁ (𝟙 R₁))
    (isWeakEquivalence_hoPullback_fst_of_isIso q (𝟙 R)) ?_ ?_ ?_ ?_ key.w ?_).1 key
  all_goals simp

variable {P₁ M₁ : SSet.{0}} [SSet.KanComplex P₁] [SSet.KanComplex M₁] {v₁ : P₁ ⟶ M₁} {b₁ : P₁ ⟶ B₁}
  {p₁ : M₁ ⟶ R₁}

/-- Pinned first vertices do not change the squares over the second factor. -/
theorem isHomotopyPullback_hoPullback_map_pin (h : IsHomotopyPullback v b p q)
    (h₁ : IsHomotopyPullback v₁ b₁ p₁ q₁) {eP : P₁ ⟶ P} {eM : M₁ ⟶ M} {eB : B₁ ⟶ B} {eR : R₁ ⟶ R}
    (wv : v₁ ≫ eM = eP ≫ v) (wb : b₁ ≫ eB = eP ≫ b) (wp : p₁ ≫ eR = eM ≫ p)
    (wq : q₁ ≫ eR = eB ≫ q) (he : IsWeakEquivalence eR) (z : N ⟶ M₁) {z₀ : N ⟶ M}
    (hz : z ≫ eM = z₀) :
    IsHomotopyPullback
      (hoPullback.map (f := v₁) (g := z) (f' := v) (g' := z₀) eP (𝟙 N) eM wv
        (hz.trans (Category.id_comp _).symm))
      (hoPullback.fst v₁ z ≫ b₁) (hoPullback.fst v z₀ ≫ b) eB := by
  subst hz
  have hn : (z ≫ p₁) ≫ eR = (z ≫ eM) ≫ p := by rw [Category.assoc, wp, Category.assoc]
  have := kanComplex_hoPullback v₁ z
  have := kanComplex_hoPullback v (z ≫ eM)
  have := kanComplex_hoPullback q₁ (z ≫ p₁)
  have := kanComplex_hoPullback q ((z ≫ eM) ≫ p)
  have key := isHomotopyPullback_hoPullback_map_base (q := q) (q₁ := q₁) (eB := eB) he (z ≫ p₁) hn
    wq
  refine (isHomotopyPullback_iff_of_isWeakEquivalence
    (isWeakEquivalence_hoPullback_map_of_isHomotopyPullback
      ((isHomotopyPullback_flip_iff _ _ _ _).1 h₁) (Category.id_comp (z ≫ p₁)).symm)
    (isWeakEquivalence_hoPullback_map_of_isHomotopyPullback
      ((isHomotopyPullback_flip_iff _ _ _ _).1 h) (Category.id_comp ((z ≫ eM) ≫ p)).symm)
    (isWeakEquivalence_id _) (isWeakEquivalence_id _) ?_ ?_ ?_ ?_ ?_ key.w).2 key
  · rw [hoPullback.map_comp, hoPullback.map_comp]
    exact hoPullback.map_congr _ _ wb.symm rfl wp.symm
  · simp [hoPullback.map_fst]
  · simp [hoPullback.map_fst]
  · simp
  · rw [hoPullback.map_fst_assoc, Category.assoc, wb]

end FusionFieldTheory.CosliceTwo
