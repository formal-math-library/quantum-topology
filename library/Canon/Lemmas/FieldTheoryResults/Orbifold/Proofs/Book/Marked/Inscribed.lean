/-
Curves near inscribed polygons are joined to the link by straight segments.
-/
import Canon.Lemmas.Knot.Braided

/-!
# Fine inscribed polygons

For a link `L` and a fine polygon through points near equally spaced points of `L`, a curve near
the polygon and `L` advance along the same velocities of `L` over short intervals.  So the straight
segments between them consist of links.  Such polygons may be taken in general position.

## Main results

* `FieldTheoryResults.Orbifold.exists_segment_inscribed`: the segments.
* `FieldTheoryResults.Orbifold.exists_generic_inscribed`: the general position.
-/

open Set Function
open PolyLink Knot
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n : ℕ}

/-- There is a scale `ε` below which every curve family near a polygon with short steps, vertices
`ε / N`-close to those of the link and values `ε`-close to the link, is joined to the link by a
straight segment of links. -/
theorem exists_segment_inscribed (L : Knot.Link 𝓘(ℝ, R3) R3 n) :
    ∃ ε, 0 < ε ∧ ∀ N : ℕ, 0 < N → 2 * Real.pi / N ≤ ε → ∀ v : Fin n → ℤ → R3,
      (∀ i k, ‖v i k - L i (2 * Real.pi * k / N)‖ ≤ ε / N) →
      (∀ i t, ‖polyPath N (v i) t - L i t‖ ≤ ε) →
        ∀ M : Fin n → ℝ → R3, (∀ i, Differentiable ℝ (M i)) →
          (∀ i, Periodic (M i) (2 * Real.pi)) →
          IsNear (fun i => polyPath N (v i)) ε ε M → ∀ u ∈ Icc (0 : ℝ) 1,
            (∀ i t, (1 - u) • deriv (M i) t + u • deriv (L i) t ≠ 0) ∧
            ∀ i j s t, (1 - u) • M i s + u • L i s = (1 - u) • M j t + u • L j t →
              i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨m, hm, δ, hδ, hspeed, hpt, hrate⟩ := L.exists_speed_rate
  obtain ⟨c, hc, hfar⟩ := exists_farSep (K := Unit) (fun _ i t => L i t)
    (fun i => (L.contDiff i).continuous.comp continuous_snd) (fun _ i => L.periodic i)
    (fun _ i j s t he => L.injective he) (half_pos hδ)
  have hπ := Real.pi_pos
  refine ⟨min (δ / 8) (min (c / 5) (Real.pi * m / 4)), by positivity, ?_⟩
  intro N hN hstep v hv hq M hMd hMper hM u hu
  obtain ⟨hεδ, hεc, hεm⟩ : min (δ / 8) (min (c / 5) (Real.pi * m / 4)) ≤ δ / 8 ∧
      min (δ / 8) (min (c / 5) (Real.pi * m / 4)) ≤ c / 5 ∧
      min (δ / 8) (min (c / 5) (Real.pi * m / 4)) ≤ Real.pi * m / 4 :=
    ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  generalize min (δ / 8) (min (c / 5) (Real.pi * m / 4)) = ε at *
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  -- one edge advances along the velocity of the link at a nearby parameter
  have hadv : ∀ i s, ∀ k : ℤ, s - δ ≤ 2 * Real.pi * k / N → 2 * Real.pi * (k + 1) / N ≤ s + δ →
      m ^ 2 / 2 * (2 * Real.pi / N) ≤ ⟪v i (k + 1) - v i k, deriv (L i) s⟫_ℝ := by
    intro i s k h1 h2
    have hsub : 2 * Real.pi * (k + 1) / N - 2 * Real.pi * k / N = 2 * Real.pi / N := by ring
    have hL := hrate i s _ _ h1
      (by linarith [hsub, show 0 ≤ 2 * Real.pi / (N : ℝ) by positivity]) h2
    rw [hsub, inner_sub_left] at hL
    have hv1 := hv i (k + 1)
    push_cast at hv1
    have e₀ := abs_le.1 ((abs_real_inner_le_norm _ (deriv (L i) s)).trans
      (mul_le_mul_of_nonneg_right (hv i k) (norm_nonneg _)))
    have e₁ := abs_le.1 ((abs_real_inner_le_norm _ (deriv (L i) s)).trans
      (mul_le_mul_of_nonneg_right hv1 (norm_nonneg _)))
    rw [inner_sub_left] at e₀ e₁
    have hsum : ε / N + ε / N ≤ m / 4 * (2 * Real.pi / N) := by
      rw [← add_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hN'.le
    have hsum' := mul_le_mul_of_nonneg_right hsum (norm_nonneg (deriv (L i) s))
    have hlow := mul_le_mul_of_nonneg_left (hspeed i s)
      (show 0 ≤ m / 2 * (2 * Real.pi / N) by positivity)
    rw [inner_sub_left]
    linarith
  -- the nearby curves advance along the same velocities
  have hMv : ∀ i s τ, s ≤ τ → τ ≤ s + δ / 2 → 0 < ⟪deriv (M i) τ, deriv (L i) s⟫_ℝ := by
    intro i s τ h1 h2
    refine hM.2 i τ _ (m ^ 2 / 2) (by positivity) ?_
    refine monoRate_of_local ((isPLPath_polyPath hN _).continuous (by positivity)) ?_
    intro x hx1 hx2
    obtain ⟨k, hk1, hk2⟩ := exists_vertex_le_lt hN x
    refine ⟨2 * Real.pi * (k + 1) / N - x, by linarith, fun y hxy hy => ?_⟩
    have hsub : 2 * Real.pi * (k + 1) / N = 2 * Real.pi * k / N + 2 * Real.pi / N := by ring
    have h := hadv i s k (by linarith) (by linarith)
    rw [polyPath_of_mem_Icc hN _ k (hk1.trans hxy) (by linarith),
      polyPath_of_mem_Icc hN _ k hk1 hk2.le, add_sub_add_left_eq_sub, ← sub_smul,
      real_inner_smul_left, ← sub_div, sub_sub_sub_cancel_right]
    calc m ^ 2 / 2 * (y - x) = (y - x) / (2 * Real.pi / N) * (m ^ 2 / 2 * (2 * Real.pi / N)) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h (div_nonneg (by linarith) (by positivity))
  -- hence so does every point of the segment
  have hpos : ∀ i s τ, s ≤ τ → τ ≤ s + δ / 2 →
      0 < ⟪(1 - u) • deriv (M i) τ + u • deriv (L i) τ, deriv (L i) s⟫_ℝ := by
    intro i s τ h1 h2
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    exact convex_Ioi (0 : ℝ) (hMv i s τ h1 h2)
      (lt_of_lt_of_le (mul_pos (by positivity) (hm.trans_le (hspeed i s)))
        (hpt i s τ (abs_le.2 ⟨by linarith, by linarith⟩)))
      (sub_nonneg.2 hu.2) hu.1 (by ring)
  refine ⟨fun i t h0 => ?_, eq_of_farSep_of_close (hfar ())
    (g := fun i t => (1 - u) • M i t + u • L i t) (fun i t => ?_) (fun i t => ?_)
    fun i s t hst ht => ?_⟩
  · simpa [h0] using hpos i t t le_rfl (by linarith)
  · simp only [hMper i t, L.periodic i t]
  · show ‖(1 - u) • M i t + u • L i t - L i t‖ < c / 2
    rw [show (1 - u) • M i t + u • L i t - L i t = (1 - u) • (M i t - L i t) by module, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.2 hu.2)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hu.1])).trans_lt ?_
    linarith [norm_sub_le_norm_sub_add_norm_sub (M i t) (polyPath N (v i) t) (L i t), hM.1 i t,
      hq i t]
  · have hd : ∀ τ, HasDerivAt (fun t => (1 - u) • M i t + u • L i t)
        ((1 - u) • deriv (M i) τ + u • deriv (L i) τ) τ := fun τ =>
      ((hMd i τ).hasDerivAt.const_smul (1 - u)).add
        (((L.contDiff i).differentiable (by simp) τ).hasDerivAt.const_smul u)
    refine ne_of_inner_deriv_pos (w := deriv (L i) s) (fun τ => (hd τ).differentiableAt) hst
      fun τ hτ => ?_
    rw [(hd τ).deriv]
    exact hpos i s τ hτ.1 (hτ.2.trans ht)

/-- Equally spaced points of a link are moved by at most a given distance to the vertices of a
polygonal link in general position. -/
theorem exists_generic_inscribed (L : Knot.Link 𝓘(ℝ, R3) R3 n) {N : ℕ} (hN : 3 ≤ N) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ P : PolyLink n, P.Generic ∧ (∀ i, (P i).length = N) ∧
      ∀ i (k : ℤ), ‖listCycle (P i) k - L i (2 * Real.pi * k / N)‖ ≤ ε := by
  let Q : PolyLink n := fun i => List.ofFn fun k : Fin N => L i (2 * Real.pi * (k : ℕ) / N)
  have hQ : ∀ i, (Q i).length = N := fun i => List.length_ofFn
  obtain ⟨P, hPQ, hgen⟩ := exists_generic_near Q (fun i => (hQ i).symm ▸ hN) hε
  have hP : ∀ i, (P i).length = N := fun i => (hPQ i).length_eq.trans (hQ i)
  refine ⟨P, hgen, hP, fun i k => ?_⟩
  obtain ⟨j, hj, hval, -, l, rfl⟩ := exists_listCycle_eq (P i) (by rw [hP i]; omega) k
  have hp := ((hPQ i).get hj ((hQ i).symm ▸ hP i ▸ hj)).1
  simp only [Q, List.get_eq_getElem, List.getElem_ofFn, dist_eq_norm] at hp
  have harg : 2 * Real.pi * (((j : ℤ) + l * (P i).length : ℤ) : ℝ) / N =
      2 * Real.pi * (j : ℕ) / N + l * (2 * Real.pi) := by
    have : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    rw [hP i]
    push_cast
    field_simp
  rw [hval, harg, (L.periodic i).int_mul l]
  exact hp.le

end FieldTheoryResults.Orbifold

end
