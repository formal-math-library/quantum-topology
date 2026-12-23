/-
Maps whose derivative is given by a function of their values.
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Maps whose derivative is a function of their values

Let the derivative of a map `ψ` be `G (ψ p) ∘ Q p`. Then bounds for the derivatives of `G` and `Q`
give bounds for the higher derivatives of `ψ`.

## Main result

* `exists_norm_iteratedFDeriv_le_of_fderiv_eq`
-/

open Set Topology
open scoped ContDiff Nat

/-- The higher derivatives of a map `ψ` whose derivative is `G (ψ p) ∘ Q p`. -/
theorem exists_norm_iteratedFDeriv_le_of_fderiv_eq {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H] (C : ℝ) (n : ℕ) : ∃ M : ℝ,
      ∀ {U V : Set E} {ψ : E → E} {G : E → H →L[ℝ] E} {Q : E → E →L[ℝ] H}, IsOpen U → IsOpen V →
        ContDiffOn ℝ ∞ ψ U → ContDiffOn ℝ ∞ G V → ContDiffOn ℝ ∞ Q U → MapsTo ψ U V →
        (∀ p ∈ U, fderiv ℝ ψ p = (G (ψ p)).comp (Q p)) →
        (∀ p ∈ U, ∀ k < n, ‖iteratedFDeriv ℝ k G (ψ p)‖ ≤ C ∧ ‖iteratedFDeriv ℝ k Q p‖ ≤ C) →
        ∀ p ∈ U, ∀ k < n, ‖iteratedFDeriv ℝ (k + 1) ψ p‖ ≤ M := by
  induction n with
  | zero => exact ⟨0, fun _ _ _ _ _ _ _ _ _ _ k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ n ih =>
    obtain ⟨M, hM⟩ := ih
    set D := max M 1
    refine ⟨max M (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (i ! * C * D ^ i) * C),
      fun {U V ψ G Q} hU hV hψ hG hQ hm hd hC p hp k hk => ?_⟩
    have h1 := hM hU hV hψ hG hQ hm hd fun p hp k hk => hC p hp k (hk.trans n.lt_succ_self)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact (h1 p hp k hk).trans (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    have h2 : fderiv ℝ ψ =ᶠ[𝓝 p] fun p => ContinuousLinearMap.compL ℝ E H E (G (ψ p)) (Q p) :=
      Filter.eventually_of_mem (hU.mem_nhds hp) hd
    rw [← norm_iteratedFDeriv_fderiv, (h2.iteratedFDeriv ℝ k).eq_of_nhds,
      ← iteratedFDerivWithin_of_isOpen k hU hp]
    refine (ContinuousLinearMap.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
      (ContinuousLinearMap.compL ℝ E H E) (hG.comp hψ hm) hQ hU.uniqueDiffOn hp (n := k)
      (by exact_mod_cast le_top) (ContinuousLinearMap.norm_compL_le ..)).trans ?_
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC p hp 0 k.succ_pos).1
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ k := Finset.mem_range_succ_iff.1 hi
    have h3 : ‖iteratedFDerivWithin ℝ i (G ∘ ψ) U p‖ ≤ i ! * C * D ^ i := by
      refine norm_iteratedFDerivWithin_comp_le hG hψ (by exact_mod_cast le_top) hV.uniqueDiffOn
        hU.uniqueDiffOn hm hp (fun j hj => ?_) fun j hj1 hj => ?_
      · rw [iteratedFDerivWithin_of_isOpen j hV (hm hp)]
        exact (hC p hp j (by omega)).1
      · rw [iteratedFDerivWithin_of_isOpen j hU hp]
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj1
        exact (h1 p hp j (by omega)).trans ((le_max_left M 1).trans
          (le_self_pow₀ (le_max_right M 1) j.succ_ne_zero))
    have h4 : ‖iteratedFDerivWithin ℝ (k - i) Q U p‖ ≤ C := by
      rw [iteratedFDerivWithin_of_isOpen _ hU hp]
      exact (hC p hp _ (by omega)).2
    have hD : 0 ≤ D := zero_le_one.trans (le_max_right M 1)
    gcongr
