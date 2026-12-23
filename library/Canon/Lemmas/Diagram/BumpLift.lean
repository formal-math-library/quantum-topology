/-
Lifting a plane diagram to a link by bumps of the height at its crossings.
-/
import Canon.Lemmas.Analysis.PeriodicBump
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.GaussDiagram.PlaneDiagram

/-!
# Lifting a plane diagram by bumps at the crossings

A plane diagram is the vertical projection of a link which lies in the plane of the diagram away
from the crossings: near a crossing parameter `s` the height is a prescribed bump
`ϑ ↦ ζ (ϑ / l)` of the parameter `s + ϑ`, with one profile `ζo` on the overcrossings and another
one `ζu` on the undercrossings, `ζu 0 < ζo 0`.

## Main results

* `Diagram.PlaneDiagram.exists_isProjectionOf_of_bumps`: the link with these heights.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ}

/-- A parameter of a crossing, shifted by a multiple of the period, is a parameter of a
crossing. -/
theorem exists_crossing_add_int_mul (D : PlaneDiagram n) {i : Fin n} {p : ℝ}
    (h : ∃ j u, D i p = D j u ∧ ¬ SameParam i j p u) (k : ℤ) :
    ∃ j u, D i (p + k * (2 * Real.pi)) = D j u ∧ ¬ SameParam i j (p + k * (2 * Real.pi)) u := by
  obtain ⟨j, u, hpu, hne⟩ := h
  refine ⟨j, u, by rw [(D.periodic i).int_mul k p]; exact hpu, ?_⟩
  rintro ⟨rfl, k', hk'⟩
  exact hne ⟨rfl, k' - k, by push_cast; linarith⟩

open Classical in
/-- **Lifting a plane diagram by bumps at the crossings.**  Let `ζo` and `ζu` be smooth
functions which vanish at the points `y` with `3/4 ≤ |y|`, with `ζu 0 < ζo 0`, and let
`0 < l < π` be so small that the parameters of different crossing points of one circle are at
distance at least `2 l`.  Then the diagram is the vertical projection of a link whose height at
the parameter `s + ϑ`, for a crossing parameter `s` and `|ϑ| ≤ l`, is `ζo (ϑ / l)` if `s` is an
overcrossing and `ζu (ϑ / l)` otherwise, and whose height is `0` at every parameter at distance
at least `l` from all the crossing parameters. -/
theorem exists_isProjectionOf_of_bumps (D : PlaneDiagram n) {ζo ζu : ℝ → ℝ} {l : ℝ}
    (hζo : ContDiff ℝ ∞ ζo) (hζu : ContDiff ℝ ∞ ζu)
    (hζo0 : ∀ y, 3 / 4 ≤ |y| → ζo y = 0) (hζu0 : ∀ y, 3 / 4 ≤ |y| → ζu y = 0)
    (hlt : ζu 0 < ζo 0) (hl : 0 < l) (hlπ : l < Real.pi)
    (hsep : ∀ i s t, (∃ j u, D i s = D j u ∧ ¬ SameParam i j s u) →
      (∃ j u, D i t = D j u ∧ ¬ SameParam i j t u) → ¬ SameParam i i s t →
      ∀ k : ℤ, 2 * l ≤ |s - t - k * (2 * Real.pi)|) :
    ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      D.IsProjectionOf L ∧
      (∀ i s, (∃ j u, D i s = D j u ∧ ¬ SameParam i j s u) → ∀ ϑ, |ϑ| ≤ l →
        L i (s + ϑ) 2 = if D.IsOver i s then ζo (ϑ / l) else ζu (ϑ / l)) ∧
      ∀ i t, (∀ s, (∃ j u, D i s = D j u ∧ ¬ SameParam i j s u) → l ≤ |t - s|) →
        L i t 2 = 0 := by
  classical
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have hfin : ∀ i : Fin n, {s : ℝ | s ∈ Set.Ico 0 (2 * Real.pi) ∧
      ∃ j t, D i s = D j t ∧ ¬ SameParam i j s t}.Finite := fun i =>
    D.finite_crossingParams.preimage (f := fun s : ℝ => (i, s))
      (fun s _ s' _ hss => (Prod.mk.inj hss).2)
  -- the bump at the parameter `p` of the circle `i`
  have hb : ∀ (i : Fin n) (p : ℝ), ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧
      Function.Periodic b (2 * Real.pi) ∧
      (∀ ϑ, |ϑ| ≤ l → b (p + ϑ) = if D.IsOver i p then ζo (ϑ / l) else ζu (ϑ / l)) ∧
      ∀ t, (∀ k : ℤ, l ≤ |t - p - k * (2 * Real.pi)|) → b t = 0 := by
    intro i p
    by_cases ho : D.IsOver i p
    · obtain ⟨b, h1, h2, h3, h4⟩ :=
        PeriodicBump.exists_contDiff_periodic_bump hζo (by norm_num : (3 / 4 : ℝ) < 1) hζo0 p hl hlπ
      exact ⟨b, h1, h2, fun ϑ hϑ => by rw [if_pos ho]; exact h3 ϑ hϑ, h4⟩
    · obtain ⟨b, h1, h2, h3, h4⟩ :=
        PeriodicBump.exists_contDiff_periodic_bump hζu (by norm_num : (3 / 4 : ℝ) < 1) hζu0 p hl hlπ
      exact ⟨b, h1, h2, fun ϑ hϑ => by rw [if_neg ho]; exact h3 ϑ hϑ, h4⟩
  choose b hb1 hb2 hb3 hb4 using hb
  -- the heights: the sum of the bumps at the crossing parameters of one period
  have h1 : ∀ i, ContDiff ℝ ∞ fun t => ∑ p ∈ (hfin i).toFinset, b i p t := fun i =>
    ContDiff.sum fun p _ => hb1 i p
  have h2 : ∀ i, Function.Periodic (fun t => ∑ p ∈ (hfin i).toFinset, b i p t)
      (2 * Real.pi) := fun i t => Finset.sum_congr rfl fun p _ => hb2 i p t
  have hval : ∀ i s, (∃ j u, D i s = D j u ∧ ¬ SameParam i j s u) → ∀ ϑ, |ϑ| ≤ l →
      ∑ p ∈ (hfin i).toFinset, b i p (s + ϑ) =
        if D.IsOver i s then ζo (ϑ / l) else ζu (ϑ / l) := by
    rintro i s ⟨j, u, hsu, hne⟩ ϑ hϑ
    have hmem := sub_toIcoDiv_zsmul_mem_Ico hp 0 s
    rw [zero_add] at hmem
    have hpc : ∃ j t, D i (s - toIcoDiv hp 0 s • (2 * Real.pi)) = D j t ∧
        ¬ SameParam i j (s - toIcoDiv hp 0 s • (2 * Real.pi)) t :=
      ⟨j, u, by rw [(D.periodic i).sub_zsmul_eq]; exact hsu, by
        rwa [sameParam_sub_zsmul_left]⟩
    have hpP := (hfin i).mem_toFinset.2 ⟨hmem, hpc⟩
    rw [Finset.sum_eq_single_of_mem _ hpP]
    · have e : s + ϑ = s - toIcoDiv hp 0 s • (2 * Real.pi) + ϑ +
          toIcoDiv hp 0 s • (2 * Real.pi) := by ring
      rw [e, (hb2 i _).zsmul (toIcoDiv hp 0 s) _, hb3 i _ ϑ hϑ]
      simp only [D.isOver_sub_zsmul]
    · intro q hq hqp
      have hqc := (hfin i).mem_toFinset.1 hq
      apply hb4 i q
      intro k
      have hns : ¬ SameParam i i (s - toIcoDiv hp 0 s • (2 * Real.pi)) q := fun hsame =>
        hqp (eq_of_sameParam_of_mem_Ico hsame hmem hqc.1).2.symm
      have h3 := hsep i _ q hpc hqc.2 hns (k - toIcoDiv hp 0 s)
      have e : s + ϑ - q - k * (2 * Real.pi) =
          s - toIcoDiv hp 0 s • (2 * Real.pi) - q -
            ((k - toIcoDiv hp 0 s : ℤ) : ℝ) * (2 * Real.pi) + ϑ := by
        rw [zsmul_eq_mul]
        push_cast
        ring
      rw [e]
      have h4 := abs_le.1 hϑ
      rcases le_abs'.1 h3 with h5 | h5
      · exact le_abs'.2 (Or.inl (by linarith))
      · exact le_abs'.2 (Or.inr (by linarith))
  have hzero : ∀ i t, (∀ s, (∃ j u, D i s = D j u ∧ ¬ SameParam i j s u) → l ≤ |t - s|) →
      ∑ p ∈ (hfin i).toFinset, b i p t = 0 := by
    intro i t ht
    refine Finset.sum_eq_zero fun p hpP => hb4 i p t fun k => ?_
    have h3 := ht _ (D.exists_crossing_add_int_mul ((hfin i).mem_toFinset.1 hpP).2 k)
    rwa [← sub_sub] at h3
  have h3 : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
      (D.IsOver i s ↔ ∑ p ∈ (hfin j).toFinset, b j p t < ∑ p ∈ (hfin i).toFinset, b i p s) := by
    intro i j s t hst hne
    have hne' : ¬ SameParam j i t s := by
      rintro ⟨rfl, k, hk⟩
      exact hne ⟨rfl, -k, by push_cast; linarith⟩
    have hi := hval i s ⟨j, t, hst, hne⟩ 0 (by rw [abs_zero]; exact hl.le)
    have hj := hval j t ⟨i, s, hst.symm, hne'⟩ 0 (by rw [abs_zero]; exact hl.le)
    rw [add_zero, zero_div] at hi hj
    rw [hi, hj]
    by_cases ho : D.IsOver i s
    · have ho' : ¬ D.IsOver j t := (D.isOver_xor hst hne).1 ho
      rw [if_pos ho, if_neg ho']
      exact ⟨fun _ => hlt, fun _ => ho⟩
    · have ho' : D.IsOver j t := by
        by_contra hc
        exact ho ((D.isOver_xor hst hne).2 hc)
      rw [if_neg ho, if_pos ho']
      exact ⟨fun h => absurd h ho, fun h => absurd h (not_lt.2 hlt.le)⟩
  obtain ⟨L, hL, hLz⟩ := D.exists_isProjectionOf_of_height
    (fun i t => ∑ p ∈ (hfin i).toFinset, b i p t) h1 h2 h3
  exact ⟨L, hL, fun i s hc ϑ hϑ => by rw [hLz]; exact hval i s hc ϑ hϑ,
    fun i t ht => by rw [hLz]; exact hzero i t ht⟩

end PlaneDiagram

end Diagram
