/-
Markings of a diagram with the parameters of the darts of one component in one window.
-/
import Canon.Lemmas.Diagram.MarkedArcs

/-!
# Markings in a window

A marking of a code on a plane diagram places every dart at a parameter of a curve, and the
parameter only matters modulo `2π`.  This file moves the parameters.

## Main results

* `Diagram.PD.IsMarking.congr_par`: the parameters of a marking may be changed by multiples of
  `2π`.
* `Diagram.PD.IsMarking.of_agree`: a marking of a code on a plane diagram is a marking on every
  plane diagram with the same crossing parameters that agrees with the first one, to first order
  and in its overcrossings, at these parameters.
* `Diagram.PD.IsMarking.exists_window`: if the crossings on one component are met at parameters of a
  window `(ω, ω + π)`, a marking has the parameters of the darts of this component in this window;
  the arcs on the component then run from a smaller to a larger parameter, except the arc that
  leaves the last crossing of the window, which runs once around to the first one.
-/

namespace Diagram

/-- An integer multiple of `2π` of absolute value less than `2π` vanishes. -/
theorem int_eq_zero_of_abs_mul_two_pi_lt {m : ℤ}
    (h : |(m : ℝ) * (2 * Real.pi)| < 2 * Real.pi) : m = 0 := by
  have h2 : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  rw [abs_mul, abs_of_pos h2, mul_lt_iff_lt_one_left h2] at h
  exact Int.abs_lt_one_iff.1 (by exact_mod_cast h)

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation}

/-- The parameters of a marking may be changed by multiples of `2π`, alike for the two darts of
each strand through a crossing. -/
theorem IsMarking.congr_par {D : PlaneDiagram k} {comp : P.Dart → Fin k} {par par' : P.Dart → ℝ}
    (h : P.IsMarking o D comp par)
    (hpar : ∀ d, SameParam (comp d) (comp d) (par' d) (par d))
    (hopp : ∀ d, par' (P.opp d) = par' d) : P.IsMarking o D comp par' := by
  refine ⟨fun d => ⟨h.comp_opp d, hopp d⟩, fun c => ⟨?_, fun hs => ?_⟩, fun c => ?_, fun c => ?_,
    ?_, fun d hd => ?_, h.loops_eq⟩
  · rw [D.apply_eq_of_sameParam (hpar (c, 0)), D.apply_eq_of_sameParam (hpar (c, 1))]
    exact h.apply_eq c
  · exact h.not_sameParam c (((hpar (c, 0)).symm.trans hs).trans (hpar (c, 1)))
  · rw [D.over_iff_of_sameParam (hpar (c, 1))]
    exact h.oddOver_iff c
  · rw [D.deriv_eq_of_sameParam (hpar (c, 0)), D.deriv_eq_of_sameParam (hpar (c, 1))]
    exact h.out_eq_iff c
  · exact h.bijOn.congr fun c _ => (D.apply_eq_of_sameParam (hpar (c, 0))).symm
  · obtain ⟨δ, hδ, hs, hfree⟩ := h.2.2.2.2.2.1 d hd
    refine ⟨δ, hδ, ((hpar (P.edge d)).trans hs).trans ((hpar d).symm.add_right δ), fun θ hθ => ?_⟩
    rw [D.apply_eq_of_sameParam ((hpar d).add_right θ)]
    exact hfree θ hθ

/-- A marking of a code on the plane diagram `D` is a marking on every plane diagram `D'` that has
its crossings at the same parameters and agrees with `D` at these parameters: in its points, its
tangent vectors and its overcrossings. -/
theorem IsMarking.of_agree {D D' : PlaneDiagram k} {comp : P.Dart → Fin k} {par : P.Dart → ℝ}
    (h : P.IsMarking o D comp par)
    (hag : ∀ i t, D i t ∈ D.crossings → D' i t = D i t ∧ deriv (D' i) t = deriv (D i) t ∧
      (D'.IsOver i t ↔ D.IsOver i t))
    (hcr : ∀ i t, D' i t ∈ D'.crossings ↔ D i t ∈ D.crossings) : P.IsMarking o D' comp par := by
  have hcross : D'.crossings = D.crossings := by
    ext p
    constructor
    · rintro ⟨i, j, s, t, h1, h2, hne⟩
      have hp : D' i s ∈ D'.crossings := h1 ▸ ⟨i, j, s, t, h1, h2, hne⟩
      rw [← h1, (hag i s ((hcr i s).1 hp)).1]
      exact (hcr i s).1 hp
    · rintro ⟨i, j, s, t, h1, h2, hne⟩
      have hp : D i s ∈ D.crossings := h1 ▸ ⟨i, j, s, t, h1, h2, hne⟩
      rw [← h1, ← (hag i s hp).1]
      exact (hcr i s).2 hp
  have e : ∀ d, D' (comp d) (par d) = D (comp d) (par d) := fun d =>
    (hag _ _ (h.mem_crossings d)).1
  refine ⟨h.1, fun c => ⟨?_, h.not_sameParam c⟩, fun c => ?_, fun c => ?_, ?_, fun d hd => ?_, ?_⟩
  · rw [e, e]
    exact h.apply_eq c
  · rw [(hag _ _ (h.mem_crossings (c, 1))).2.2]
    exact h.oddOver_iff c
  · rw [(hag _ _ (h.mem_crossings (c, 0))).2.1, (hag _ _ (h.mem_crossings (c, 1))).2.1]
    exact h.out_eq_iff c
  · rw [hcross]
    exact h.bijOn.congr fun c _ => (e (c, 0)).symm
  · obtain ⟨δ, hδ, hs, hfree⟩ := h.2.2.2.2.2.1 d hd
    exact ⟨δ, hδ, hs, fun θ hθ hmem => hfree θ hθ ((hcr _ _).1 hmem)⟩
  · rw [h.loops_eq]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun i =>
      forall_congr' fun t => not_congr (hcr i t).symm)

variable {D : PlaneDiagram k} {comp : P.Dart → Fin k} {par : P.Dart → ℝ}

/-- **A marking with one component in a window.**  Let a code be marked on a plane diagram, and let
the crossings on the component `i`, of which there is at least one, be met at parameters of the
window `(ω, ω + π)`, up to multiples of `2π`.  Then the parameters of the darts on this component
can be taken in the window.  Let `a` be the dart along which the component leaves the last crossing
of the window.  Every other arc on the component runs, in the direction of the curve, from a
parameter to a larger one, and meets no crossing in between; the arc that starts at `a` runs to the
first crossing of the window, one turn later. -/
theorem IsMarking.exists_window (h : P.IsMarking o D comp par) {i : Fin k}
    (hi : ∃ t, D i t ∈ D.crossings) {ω : ℝ}
    (hwin : ∀ t ∈ Set.Icc ω (ω + 2 * Real.pi), D i t ∈ D.crossings →
      t ∈ Set.Ioo ω (ω + Real.pi)) :
    ∃ (par' : P.Dart → ℝ) (a : P.Dart), P.IsMarking o D comp par' ∧ comp a = i ∧ o.out a = true ∧
      (∀ d, comp d = i → par' d ∈ Set.Ioo ω (ω + Real.pi)) ∧
      (∀ d, comp d = i → o.out d = true → d ≠ a → par' d < par' (P.edge d) ∧
        ∀ t ∈ Set.Ioo (par' d) (par' (P.edge d)), D i t ∉ D.crossings) ∧
      ∀ t ∈ Set.Ioo (par' a) (par' (P.edge a) + 2 * Real.pi), D i t ∉ D.crossings := by
  classical
  have hpi := Real.pi_pos
  obtain ⟨par', hpar'⟩ : ∃ par' : P.Dart → ℝ,
      ∀ d, par' d = toIocMod Real.two_pi_pos ω (par d) := ⟨_, fun _ => rfl⟩
  have hsame : ∀ d, SameParam (comp d) (comp d) (par' d) (par d) := by
    intro d
    refine ⟨rfl, -(toIocDiv Real.two_pi_pos ω (par d)), ?_⟩
    rw [hpar', toIocMod]
    simp only [zsmul_eq_mul, Int.cast_neg]
    ring
  have hm : P.IsMarking o D comp par' :=
    h.congr_par hsame fun d => by rw [hpar', hpar', h.par_opp]
  have hcr : ∀ d, comp d = i → D i (par' d) ∈ D.crossings := fun d hd => by
    have := hm.mem_crossings d
    rwa [hd] at this
  have hmem : ∀ d, comp d = i → par' d ∈ Set.Ioo ω (ω + Real.pi) := by
    intro d hd
    have h1 : par' d ∈ Set.Ioc ω (ω + 2 * Real.pi) := by
      rw [hpar']
      exact toIocMod_mem_Ioc _ _ _
    exact hwin _ ⟨h1.1.le, h1.2⟩ (hcr d hd)
  -- the dart along which the component leaves the last crossing of the window
  have hne : (Finset.univ.filter fun d : P.Dart => comp d = i ∧ o.out d = true).Nonempty := by
    obtain ⟨t, ht⟩ := hi
    obtain ⟨d, hd⟩ := hm.exists_comp_eq ht
    by_cases h0 : o.out d = true
    · exact ⟨d, by simp [h0, hd]⟩
    · exact ⟨P.opp d, by simpa [o.out_opp, hm.comp_opp, hd] using h0⟩
  obtain ⟨a, ha, hamax⟩ := Finset.exists_max_image _ par' hne
  obtain ⟨hai, hao⟩ : comp a = i ∧ o.out a = true := (Finset.mem_filter.1 ha).2
  have hmax : ∀ d, comp d = i → o.out d = true → par' d ≤ par' a := fun d hd hd' =>
    hamax d (by simp [hd, hd'])
  refine ⟨par', a, hm, hai, hao, hmem, fun d hdi hd hda => ?_, fun t ht => ?_⟩
  · obtain ⟨δ, hδ, hs, hfree⟩ := hm.2.2.2.2.2.1 d hd
    have hdi' : comp (P.edge d) = i := hs.1.trans hdi
    rw [hdi] at hfree
    have hlt : par' d < par' a := by
      refine lt_of_le_of_ne (hmax d hdi hd) fun heq => hda ?_
      exact marking_injective (o := o) hm.1 hm.2.1 hm.bijOn
        ⟨by rw [hdi, hai], 0, by simp [heq]⟩ (hd.trans hao.symm)
    have hle : par' d + δ ≤ par' a := by
      by_contra hcon
      rw [not_le] at hcon
      apply hfree (par' a - par' d) ⟨by linarith, by linarith⟩
      rw [add_sub_cancel]
      exact hcr a hai
    have heq : par' (P.edge d) = par' d + δ := by
      obtain ⟨-, m, hm'⟩ := hs
      have h1 := hmem _ hdi'
      have h2 := hmem d hdi
      have h3 := hmem a hai
      have hm0 : m = 0 := by
        apply int_eq_zero_of_abs_mul_two_pi_lt
        rw [← hm', abs_lt]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
      rw [hm0] at hm'
      simp only [Int.cast_zero, zero_mul] at hm'
      linarith
    refine ⟨by linarith, fun t ht => ?_⟩
    have := hfree (t - par' d) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rwa [add_sub_cancel] at this
  · obtain ⟨δ, hδ, hs, hfree⟩ := hm.2.2.2.2.2.1 a hao
    have hai' : comp (P.edge a) = i := hs.1.trans hai
    rw [hai] at hfree
    have h1 := hmem _ hai'
    have h2 := hmem a hai
    obtain ⟨-, m, hm'⟩ := hs
    -- the end of the arc of `a` is met one turn later
    have hneg : m < 0 := by
      by_contra hcon
      rw [not_lt] at hcon
      have hcast : (0 : ℝ) ≤ m := by exact_mod_cast hcon
      have hge : par' a + δ ≤ par' (P.edge a) := by nlinarith
      have := hmax (P.opp (P.edge a)) (by rw [hm.comp_opp, hai'])
        (by rw [o.out_opp, o.out_edge, hao]; rfl)
      rw [hm.par_opp] at this
      linarith
    have hge : -1 ≤ m := by
      by_contra hcon
      rw [not_le] at hcon
      have hcast : (m : ℝ) ≤ -2 := by exact_mod_cast (by omega : m ≤ -2)
      have hlt : par' (P.edge a) + 4 * Real.pi ≤ par' a + δ := by nlinarith
      apply hfree (par' (P.edge a) + 2 * Real.pi - par' a) ⟨by linarith [h1.1, h2.2], by linarith⟩
      rw [add_sub_cancel, D.periodic]
      exact hcr _ hai'
    obtain rfl : m = -1 := by omega
    have heq : par' (P.edge a) + 2 * Real.pi = par' a + δ := by
      push_cast at hm'
      linarith
    have := hfree (t - par' a) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rwa [add_sub_cancel] at this

end PD

end Diagram
