import Canon.Lemmas.CyclicExpansion.FSum
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Piecewise polynomial maps with compact support are Lipschitz

A continuous map `ℝ → ℝ` with compact support which is given by a polynomial on every open
interval free of points of a finite set is Lipschitz.  The hypotheses are those of the class `C`
of maps of cyclic expansions, written out so that the lemma applies to any definition that
unfolds to them.
-/

namespace CyclicExpansion

open Polynomial Finset

/-- A polynomial map is Lipschitz on every bounded closed interval. -/
theorem exists_lipschitz_eval (q : ℝ[X]) (m M : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Set.Icc m M, ∀ y ∈ Set.Icc m M,
      |q.eval y - q.eval x| ≤ K * |y - x| := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := m) (b := M)).exists_bound_of_continuousOn
    (f := fun x => q.derivative.eval x) q.derivative.continuous.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun x hx y hy => ?_⟩
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun x => q.eval x)
    (s := Set.Icc m M) (C := max K 0) (fun x _ => q.differentiableAt)
    (fun x hx => by rw [Polynomial.deriv]; exact (hK x hx).trans (le_max_left _ _))
    (convex_Icc m M) hx hy
  simpa [Real.norm_eq_abs] using h

/-- A map `ℝ → ℝ` which is `L`-Lipschitz between the end points of every interval free of points
of a finite set `T` is `L`-Lipschitz. -/
theorem abs_sub_le_of_forall_avoiding (T : Finset ℝ) (f : ℝ → ℝ) (L : ℝ)
    (h : ∀ a b : ℝ, a < b → (∀ t ∈ T, t ∉ Set.Ioo a b) → |f b - f a| ≤ L * (b - a)) :
    ∀ a b : ℝ, a ≤ b → |f b - f a| ≤ L * (b - a) := by
  classical
  have key : ∀ n : ℕ, ∀ a b : ℝ, a ≤ b → (T.filter fun t => t ∈ Set.Ioo a b).card = n →
      |f b - f a| ≤ L * (b - a) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a b hab hn
      rcases hab.eq_or_lt with rfl | hlt
      · simp
      by_cases hT : ∀ t ∈ T, t ∉ Set.Ioo a b
      · exact h a b hlt hT
      · push Not at hT
        obtain ⟨t, htT, ht⟩ := hT
        have hmem : t ∈ T.filter fun s => s ∈ Set.Ioo a b := mem_filter.mpr ⟨htT, ht⟩
        have h1 : (T.filter fun s => s ∈ Set.Ioo a t).card < n := by
          rw [← hn]
          refine card_lt_card ⟨fun s hs => ?_, fun hsub => ?_⟩
          · rw [mem_filter] at hs ⊢
            exact ⟨hs.1, hs.2.1, hs.2.2.trans ht.2⟩
          · have := hsub hmem
            rw [mem_filter] at this
            exact lt_irrefl t this.2.2
        have h2 : (T.filter fun s => s ∈ Set.Ioo t b).card < n := by
          rw [← hn]
          refine card_lt_card ⟨fun s hs => ?_, fun hsub => ?_⟩
          · rw [mem_filter] at hs ⊢
            exact ⟨hs.1, ht.1.trans hs.2.1, hs.2.2⟩
          · have := hsub hmem
            rw [mem_filter] at this
            exact lt_irrefl t this.2.1
        have e1 := ih _ h1 a t ht.1.le rfl
        have e2 := ih _ h2 t b ht.2.le rfl
        calc |f b - f a| = |(f b - f t) + (f t - f a)| := by rw [sub_add_sub_cancel]
          _ ≤ |f b - f t| + |f t - f a| := abs_add_le _ _
          _ ≤ L * (b - t) + L * (t - a) := add_le_add e2 e1
          _ = L * (b - a) := by ring
  intro a b hab
  exact key _ a b hab rfl

/-- A continuous map `ℝ → ℝ` with compact support which agrees with a polynomial on every open
interval free of points of a finite set `S` is Lipschitz. -/
theorem exists_lipschitz_of_piecewise_eval {f : ℝ → ℝ} (hc : Continuous f)
    (hs : HasCompactSupport f)
    (hp : ∃ S : Finset ℝ, ∀ a b : ℝ, (∀ s ∈ S, s ∉ Set.Ioo a b) →
      ∃ q : ℝ[X], ∀ t ∈ Set.Ioo a b, f t = q.eval t) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s t : ℝ, |f s - f t| ≤ L * |s - t| := by
  classical
  obtain ⟨B, R, -, -, hfR⟩ := exists_bound_of_hasCompactSupport hc hs
  obtain ⟨S, hS⟩ := hp
  set m : ℝ := -((R : ℝ) + 1) with hm
  set M : ℝ := (R : ℝ) + 1 with hM
  set T : Finset ℝ := insert m (insert M S) with hT
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  -- on an interval free of points of `S` between `m` and `M` the map is Lipschitz
  have hloc : ∀ s s' : ℝ, (∀ t ∈ S, t ∉ Set.Ioo s s') → m ≤ s → s' ≤ M →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Set.Icc s s', ∀ y ∈ Set.Icc s s', |f y - f x| ≤ K * |y - x| := by
    intro s s' hss hms hsM
    obtain ⟨q, hq⟩ := hS s s' hss
    obtain ⟨K, hK0, hK⟩ := exists_lipschitz_eval q m M
    have hcl : s < s' → ∀ x ∈ Set.Icc s s', f x = q.eval x := by
      intro hlt x hx
      have hmem : x ∈ closure (Set.Ioo s s') := by rw [closure_Ioo hlt.ne]; exact hx
      have heq : Set.EqOn f (fun t => q.eval t) (closure (Set.Ioo s s')) :=
        Set.EqOn.closure (fun t ht => hq t ht) hc q.continuous
      exact heq hmem
    refine ⟨K, hK0, fun x hx y hy => ?_⟩
    rcases lt_or_ge s s' with hlt | hge
    · rw [hcl hlt x hx, hcl hlt y hy]
      exact hK x ⟨hms.trans hx.1, hx.2.trans hsM⟩ y ⟨hms.trans hy.1, hy.2.trans hsM⟩
    · have hxy : x = y :=
        le_antisymm ((hx.2.trans hge).trans hy.1) ((hy.2.trans hge).trans hx.1)
      rw [hxy, sub_self, sub_self, abs_zero, mul_zero]
  -- a constant for each pair of nodes, and their sum
  set K : ℝ × ℝ → ℝ := fun pr =>
    if h : ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Set.Icc pr.1 pr.2, ∀ y ∈ Set.Icc pr.1 pr.2,
        |f y - f x| ≤ K * |y - x| then h.choose else 0 with hKdef
  have hK0 : ∀ pr, 0 ≤ K pr := by
    intro pr
    simp only [hKdef]
    split_ifs with h
    · exact h.choose_spec.1
    · exact le_rfl
  set L : ℝ := ∑ pr ∈ T ×ˢ T, K pr with hL
  have hL0 : 0 ≤ L := sum_nonneg fun pr _ => hK0 pr
  have hlocT : ∀ a b : ℝ, a < b → (∀ t ∈ T, t ∉ Set.Ioo a b) → |f b - f a| ≤ L * (b - a) := by
    intro a b hab hav
    have hmT : m ∈ T := mem_insert_self _ _
    have hMT : M ∈ T := mem_insert_of_mem (mem_insert_self _ _)
    have h1 := hav m hmT
    have h2 := hav M hMT
    simp only [Set.mem_Ioo, not_and_or, not_lt] at h1 h2
    have hzero : ∀ x : ℝ, (x ≤ m ∨ M ≤ x) → f x = 0 := by
      intro x hx
      refine hfR x ?_
      rcases hx with hx | hx
      · have : x < 0 := by linarith
        rw [abs_of_neg this]
        linarith
      · have : 0 < x := by linarith
        rw [abs_of_pos this]
        linarith
    by_cases hbm : b ≤ m
    · rw [hzero b (Or.inl hbm), hzero a (Or.inl (hab.le.trans hbm)), sub_self, abs_zero]
      exact mul_nonneg hL0 (sub_nonneg.mpr hab.le)
    by_cases hMa : M ≤ a
    · rw [hzero b (Or.inr (hMa.trans hab.le)), hzero a (Or.inr hMa), sub_self, abs_zero]
      exact mul_nonneg hL0 (sub_nonneg.mpr hab.le)
    have hma : m ≤ a := by
      rcases h1 with h | h
      · exact h
      · exact absurd h hbm
    have hbM : b ≤ M := by
      rcases h2 with h | h
      · exact absurd h hMa
      · exact h
    -- the nodes next to `a` on the left and next to `b` on the right
    have hne1 : (T.filter fun t => t ≤ a).Nonempty := ⟨m, mem_filter.mpr ⟨hmT, hma⟩⟩
    have hne2 : (T.filter fun t => b ≤ t).Nonempty := ⟨M, mem_filter.mpr ⟨hMT, hbM⟩⟩
    set s := (T.filter fun t => t ≤ a).max' hne1 with hs
    set s' := (T.filter fun t => b ≤ t).min' hne2 with hs'
    have hsmem := mem_filter.mp ((T.filter fun t => t ≤ a).max'_mem hne1)
    have hs'mem := mem_filter.mp ((T.filter fun t => b ≤ t).min'_mem hne2)
    have hms : m ≤ s := le_max' (T.filter fun t => t ≤ a) m (mem_filter.mpr ⟨hmT, hma⟩)
    have hs'M : s' ≤ M := min'_le (T.filter fun t => b ≤ t) M (mem_filter.mpr ⟨hMT, hbM⟩)
    have hfree : ∀ t ∈ S, t ∉ Set.Ioo s s' := by
      intro t htS ht
      have htT : t ∈ T := mem_insert_of_mem (mem_insert_of_mem htS)
      by_cases hta : t ≤ a
      · have := le_max' (T.filter fun t => t ≤ a) t (mem_filter.mpr ⟨htT, hta⟩)
        exact absurd ht.1 (not_lt.mpr this)
      by_cases hbt : b ≤ t
      · have := min'_le (T.filter fun t => b ≤ t) t (mem_filter.mpr ⟨htT, hbt⟩)
        exact absurd ht.2 (not_lt.mpr this)
      exact hav t htT ⟨not_le.mp hta, not_le.mp hbt⟩
    have hex := hloc s s' hfree hms hs'M
    have hspec : 0 ≤ K (s, s') ∧ ∀ x ∈ Set.Icc s s', ∀ y ∈ Set.Icc s s',
        |f y - f x| ≤ K (s, s') * |y - x| := by
      simp only [hKdef]
      rw [dif_pos hex]
      exact hex.choose_spec
    have hle : K (s, s') ≤ L :=
      single_le_sum (f := K) (fun pr _ => hK0 pr) (mem_product.mpr ⟨hsmem.1, hs'mem.1⟩)
    have hfin := hspec.2 a ⟨hsmem.2, hab.le.trans hs'mem.2⟩ b ⟨hsmem.2.trans hab.le, hs'mem.2⟩
    rw [abs_of_pos (sub_pos.mpr hab)] at hfin
    exact hfin.trans (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hab.le))
  have hall := abs_sub_le_of_forall_avoiding T f L hlocT
  refine ⟨L, hL0, fun s t => ?_⟩
  rcases le_total t s with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact hall t s h
  · rw [abs_sub_comm, abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hall s t h

end CyclicExpansion
