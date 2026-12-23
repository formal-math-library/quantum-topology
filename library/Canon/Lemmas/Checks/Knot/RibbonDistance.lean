/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Diagram.MoveLink
import Canon.Lemmas.Knot.RibbonMovie
import Canon.Lemmas.Knot.Sphere

/-!
# Knots at ribbon distance zero

Sarkar's ribbon distance vanishes exactly on isotopic knots (Juhász, Miller and Zemke, Section 6).
A ribbon concordance without saddles has no births either, since the Euler characteristic of an
annulus is zero; so all levels of its movie are diagrams of one knot.

## Main results

* `Checks.isotopicB_of_isRibbonConcordanceWith_zero`: a ribbon concordance without saddles joins
  isotopic knots.
* `Checks.ribbonDistance_eq_zero_iff`: knots in the 3-sphere have ribbon distance zero exactly when
  they are isotopic.
-/

open Diagram Knot Set
open scoped ContDiff Manifold

namespace Checks

/-- A step of a movie without births, deaths and saddles consists of Reidemeister moves. -/
theorem exists_numberedEquivalentWithin_of_euler {X Y : PlaneLevel} (s : PlaneStep X Y)
    (hs : s.euler = 0) {n : ℕ} {D : PlaneDiagram n} (hX : X = ⟨n, D⟩) :
    ∃ D' : PlaneDiagram n, Y = ⟨n, D'⟩ ∧ D.NumberedEquivalentWithin univ D' := by
  cases s with
  | chain h =>
    cases hX
    exact ⟨_, rfl, h⟩
  | birth | death => exact absurd hs one_ne_zero
  | saddle => exact absurd hs (neg_ne_zero.2 one_ne_zero)

/-- A step that is no saddle does not lower the Euler characteristic. -/
theorem euler_nonneg {X Y : PlaneLevel} (s : PlaneStep X Y) (hs : s.euler ≠ -1) : 0 ≤ s.euler := by
  cases s with
  | chain => exact le_rfl
  | birth | death => exact zero_le_one
  | saddle => exact absurd rfl hs

/-- All levels of a movie without births, deaths and saddles are diagrams of one link, up to
Reidemeister moves. -/
theorem exists_level_eq_of_euler (M : PlaneMovie) (hM : ∀ i, (M.step i).euler = 0) {n : ℕ}
    {D₀ : PlaneDiagram n} (h₀ : M.level 0 = ⟨n, D₀⟩) (i : Fin (M.length + 1)) :
    ∃ D : PlaneDiagram n, M.level i = ⟨n, D⟩ ∧ D₀.NumberedEquivalentWithin univ D := by
  induction i using Fin.induction with
  | zero => exact ⟨D₀, h₀, .refl _ _⟩
  | succ i ih =>
    obtain ⟨D, hD, h⟩ := ih
    obtain ⟨D', hD', h'⟩ := exists_numberedEquivalentWithin_of_euler (M.step i) (hM i) hD
    exact ⟨D', hD', h.trans h'⟩

variable {K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **Ribbon concordances without saddles.**  Two knots in the 3-sphere that are joined by a ribbon
concordance without saddles are isotopic. -/
theorem isotopicB_of_isRibbonConcordanceWith_zero
    {F : ℝ × ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ}
    (h : IsRibbonConcordanceWith K K' F 0) : K.IsotopicB K' := by
  obtain ⟨j, j', M, D₀, D₁, hj, hj', h0, h1, hD₀, hD₁, he, -, -, hs⟩ := h.exists_planeMovie
  have hsad : ∀ i, (M.step i).euler ≠ -1 := fun i hi =>
    (Finite.card_eq_zero_iff.1 (Nat.le_zero.1 hs)).false ⟨i, hi⟩
  have hzero : ∀ i, (M.step i).euler = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => euler_nonneg _ (hsad i)).1 he i (Finset.mem_univ i)
  obtain ⟨D, hD, hmoves⟩ := exists_level_eq_of_euler M hzero h0 (Fin.last _)
  rw [h1] at hD
  cases hD
  exact hj.trans ((hmoves.orientedReidemeisterEquivalent.isotopic hD₀ hD₁).toSphere.trans hj'.symm)

/-- Isotopic knots are joined by a ribbon concordance without critical points. -/
theorem exists_isRibbonConcordanceWith_zero (h : K.IsotopicB K') :
    ∃ F, IsRibbonConcordanceWith K K' F 0 := by
  obtain ⟨Φ, hΦ, rfl, rfl⟩ := h
  have hφ : ContDiff ℝ ∞ fun u : ℝ => Real.smoothTransition (3 * u - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hd : ∀ r, fderiv ℝ (fun q : ℝ × ℝ => q.2) r ≠ 0 := fun r h0 => by
    have h1 := DFunLike.congr_fun h0 ((0 : ℝ), (1 : ℝ))
    rw [fderiv_snd] at h1
    exact one_ne_zero h1
  refine ⟨_, isConcordance_track (Φ := Φ) (hΦ 0) hφ (a := 0) (b := 1) (ε := 1 / 3) (by norm_num)
    (fun u hu => Real.smoothTransition.zero_of_nonpos (by linarith))
    (fun u hu => Real.smoothTransition.one_of_one_le (by linarith)), fun r hr => absurd hr (hd r),
    ?_⟩
  rw [Nat.cast_zero, encard_eq_zero]
  exact eq_empty_iff_forall_notMem.2 fun r hr => hd r hr.2.1

/-- **Isotopic knots.**  Two knots in the 3-sphere have ribbon distance zero exactly when they are
isotopic. -/
theorem ribbonDistance_eq_zero_iff : ribbonDistance K K' = 0 ↔ K.IsotopicB K' := by
  rw [ribbonDistance, ENat.sInf_eq_zero]
  constructor
  · rintro ⟨k, hk, h0⟩
    rw [Nat.cast_eq_zero] at h0
    subst h0
    induction hk with
    | refl => exact .refl _
    | tail _ h ih =>
      obtain ⟨F, b, hb, hF⟩ := h
      obtain rfl := Nat.le_zero.1 hb
      exact ih.trans (hF.elim isotopicB_of_isRibbonConcordanceWith_zero fun h =>
        (isotopicB_of_isRibbonConcordanceWith_zero h).symm)
  · intro h
    obtain ⟨F, hF⟩ := exists_isRibbonConcordanceWith_zero h
    exact ⟨0, .single ⟨F, 0, mem_Iic.2 le_rfl, Or.inl hF⟩, rfl⟩

end Checks
