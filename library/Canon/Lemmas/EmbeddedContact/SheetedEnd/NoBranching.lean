/-
Curves near a closed orbit that wind as often as possible do not branch.
-/
import Canon.Lemmas.EmbeddedContact.Ends.LoopFlow
import Canon.Lemmas.EmbeddedContact.Ends.StrandProducts
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Cycles
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Monotone

/-!
# No new branch points

The values of a function with several values turn round each other more often as the height grows,
by the number of points where they come together. The rotation number of the closed orbit bounds how
often the ends turn round each other. If this bound is reached at some height, then the values are
different above.

## Main results

* `EmbeddedContact.Ends.exists_hasWinding_pairProduct_le`: the strands of ends at one orbit.
* `EmbeddedContact.Ends.IsSheeted.injective_of_writheBound_le`
-/

open Complex Filter Function Manifold3 Set Topology

noncomputable section

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {s₀ s₁ θ : ℝ} {n : ℕ} {y : ℝ × ℝ → Fin n → ℂ}
  {y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ}

/-- The return map of a nondegenerate cover has no fixed vectors. -/
theorem eq_zero_of_flow_eq (hK : IsTubeStructure K) {Φ : ℝ → ℂ →L[ℝ] ℂ}
    (h0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ)
    (hΦ : ∀ t, HasDerivAt Φ (I • (normalTerm K t).comp (Φ t)) t) {k : ℕ} (hk : 0 < k)
    (hn : ∀ hS : IsSymmetricLoop (normalTerm (pulledBack k K)), Injective (loopOperator hS)) {v : ℂ}
    (hv : Φ k v = v) : v = 0 := by
  have hS := (isTubeStructure_pulledBack hK (c := k) (by exact_mod_cast hk.ne')).isSymmetricLoop
  have h1 := finrank_ker_loopOperator hS (Φ := fun t => Φ (k * t)) (by simp [h0])
    (hasDerivAt_flow_pulledBack hK hΦ k)
  rw [LinearMap.ker_eq_bot.2 (hn hS), finrank_bot] at h1
  have h2 : v ∈ LinearMap.eqLocus (Φ (k * 1) : ℂ →ₗ[ℝ] ℂ) LinearMap.id := by simpa using hv
  rwa [Submodule.finrank_eq_zero.1 h1.symm] at h2

/-- The product of the differences does not depend on the order of the values. -/
theorem pairProduct_comp {ι κ : Type*} [Fintype ι] [Fintype κ] (σ : κ ≃ ι) (y : ι → ℂ) :
    pairProduct (fun p => y (σ p)) = pairProduct y := by
  classical
  rw [pairProduct, pairProduct, Finset.prod_filter, Finset.prod_filter,
    ← (σ.prodCongr σ).prod_comp]
  simp

/-- The winding number of the product of the differences. -/
theorem hasWinding_pairProduct {κ : Type*} [Fintype κ] [DecidableEq κ] {f : κ → ℝ → ℂ} {N : ℝ}
    {W : κ → κ → ℤ} (h : ∀ p q, p ≠ q → HasWinding (fun t => f p t - f q t) N (W p q)) :
    HasWinding (fun t => pairProduct fun p => f p t) N (∑ p, ∑ q with q ≠ p, W p q) := by
  have h1 : HasWinding (fun t => ∏ p : κ × κ, if p.1 ≠ p.2 then f p.1 t - f p.2 t else 1) N
      (∑ p : κ × κ, if p.1 ≠ p.2 then W p.1 p.2 else 0) := by
    refine HasWinding.prod fun p => ?_
    by_cases hp : p.1 ≠ p.2
    · simpa only [if_pos hp] using h _ _ hp
    · simp only [if_neg hp]
      exact ⟨fun _ => one_ne_zero, fun _ => 0, continuous_const, by simp, by simp⟩
  convert h1 using 2
  · rw [pairProduct, Finset.prod_filter]
    exact Finset.prod_congr rfl fun p _ => by congr
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_filter]
    simp only [ne_comm]

/-- The values far out turn round each other as often as all pairs of strands together. -/
theorem exists_hasWinding_pairProduct {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ι → ℕ}
    {g : ι → ℝ × ℝ → ℂ} (hp : ∀ s t, y (s, t + 1) = y (s, t))
    (hy : ∀ᶠ s in atTop, ∀ t, ∃ σ : ((i : ι) × Fin (a i)) ≃ Fin n, ∀ p,
      y (s, t) (σ p) = strand (g p.1) (a p.1) p.2 (s, t)) {N : ℕ} (hN : 0 < N)
    {W : (i : ι) × Fin (a i) → (i : ι) × Fin (a i) → ℤ}
    (hW : ∀ p q, p ≠ q → ∀ᶠ x in atTop, HasWinding (fun τ => strand (g p.1) (a p.1) p.2 (x, τ) -
      strand (g q.1) (a q.1) q.2 (x, τ)) N (W p q)) :
    ∃ w : ℤ, (∀ᶠ s in atTop, HasWinding (fun t => pairProduct (y (s, t))) 1 w) ∧
      ∑ p, ∑ q with q ≠ p, W p q = N * w := by
  have h1 : ∀ᶠ x in atTop, ∀ p q, p ≠ q → HasWinding (fun τ => strand (g p.1) (a p.1) p.2 (x, τ) -
      strand (g q.1) (a q.1) q.2 (x, τ)) N (W p q) := by
    simp only [eventually_all]
    exact hW
  have h2 : ∀ᶠ s in atTop, ∃ w : ℤ, HasWinding (fun t => pairProduct (y (s, t))) 1 w ∧
      ∑ p, ∑ q with q ≠ p, W p q = N * w := by
    filter_upwards [h1, hy] with s hs hy
    refine HasWinding.exists_eq_mul ?_ fun t => by rw [hp]
    convert hasWinding_pairProduct hs using 2 with t
    obtain ⟨σ, hσ⟩ := hy t
    rw [← pairProduct_comp σ]
    simp only [hσ]
  obtain ⟨-, w, -, hw⟩ := h2.exists
  refine ⟨w, h2.mono fun s ⟨w', h3, h4⟩ => ?_, hw⟩
  rwa [mul_left_cancel₀ (Nat.cast_ne_zero.2 hN.ne') (hw.symm.trans h4)]

/-- **The strands of ends** turn round each other at most as often as the rotation number allows. -/
theorem exists_hasWinding_pairProduct_le {ι : Type*} [Fintype ι] (hK : IsTubeStructure K)
    (hn : ∀ N, IsNondegenerateTube N K) (hθ : HasRotation K θ) {a : ι → ℕ} (ha : ∀ i, 0 < a i)
    {s₀ : ι → ℝ} {u : ι → ℝ × ℝ → ℝ × ℝ × ℂ}
    (hu : ∀ i, IsHalfCylinder (pulledBack (a i) K) (s₀ i) (u i)) {g : ι → ℝ × ℝ → ℂ}
    (hug : ∀ i, IsSheet (u i) (g i))
    (hne : ∀ p q : (i : ι) × Fin (a i), p ≠ q →
      ¬ strand (g p.1) (a p.1) p.2 =ᶠ[comap Prod.fst atTop] strand (g q.1) (a q.1) q.2)
    (hp : ∀ s t, y (s, t + 1) = y (s, t))
    (hy : ∀ᶠ s in atTop, ∀ t, ∃ σ : ((i : ι) × Fin (a i)) ≃ Fin n, ∀ p,
      y (s, t) (σ p) = strand (g p.1) (a p.1) p.2 (s, t)) : ∃ W : ℤ,
      (∀ᶠ s in atTop, HasWinding (fun t => pairProduct (y (s, t))) 1 W) ∧ W ≤ writheBound θ a := by
  classical
  obtain ⟨Φ, h0, hΦ, hθ⟩ := hθ
  have hN : 0 < ∏ i, a i := Finset.prod_pos fun i _ => ha i
  obtain ⟨W, hW, h2⟩ := exists_sum_winding_le_sum_max hK h0 hΦ (fun k hk v =>
    eq_zero_of_flow_eq hK h0 hΦ hk (hn k k hk le_rfl)) hθ hu hug hne hN fun i =>
      Finset.dvd_prod_of_mem a (Finset.mem_univ i)
  obtain ⟨w, hw, h3⟩ := exists_hasWinding_pairProduct hp hy hN hW
  refine ⟨w, hw, Int.le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 hN)⟩
  rw [← h3, writheBound]
  convert h2

/-- **Far out** the values turn round each other at most as often as the rotation number allows. -/
theorem IsSheeted.exists_writheBound (hK : IsFibredTube K) (hn : ∀ N, IsNondegenerateTube N K)
    (hθ : HasRotation K θ) (h : IsSheeted K s₀ y y') : ∃ (l : ℕ) (a : Fin l → ℕ), (∀ i, 0 < a i) ∧
      ∑ i, a i = n ∧ ∃ W : ℤ, (∀ᶠ s in atTop, HasWinding (fun t => pairProduct (y (s, t))) 1 W) ∧
        W ≤ writheBound θ a := by
  obtain ⟨l, a, g, S, ha, han, hg, hy⟩ := h.exists_strands hK (hn n)
  choose u hu hug _ using hg
  refine ⟨l, a, ha, han, exists_hasWinding_pairProduct_le hK.toIsTubeStructure hn hθ ha hu hug
    (fun p q hpq he => ?_) (fun s t => (h.map_add_one s t).1)
    ((eventually_gt_atTop S).mono fun s hs t => (hy (s, t) hs).2)⟩
  obtain ⟨s, hs⟩ := eventually_comap_fst.1 he
  have hx : max S s < (max S s + 1 : ℝ) := lt_add_one _
  obtain ⟨hi, σ, hσ⟩ := hy (max S s + 1, 0) ((le_max_left _ _).trans_lt hx)
  refine hpq (σ.injective (hi ?_))
  rw [hσ, hσ, hs _ ((le_max_right _ _).trans_lt hx)]

/-- **No new branch points**: if at some height the values turn round each other as often as any
ends can, then they never come together above. -/
theorem IsSheeted.injective_of_writheBound_le (hK : IsFibredTube K)
    (hn : ∀ N, IsNondegenerateTube N K) (hθ : HasRotation K θ) (h : IsSheeted K s₀ y y')
    (hs : s₀ < s₁) {W : ℤ} (hW : HasWinding (fun t => pairProduct (y (s₁, t))) 1 W)
    (hb : ∀ (l : ℕ) (b : Fin l → ℕ), (∀ i, 0 < b i) → ∑ i, b i = n → writheBound θ b ≤ W)
    (x : ℝ × ℝ) (hx : s₁ ≤ x.1) : Injective (y x) := by
  obtain ⟨l, a, ha, han, W', h1, hWa⟩ := h.exists_writheBound hK hn hθ
  obtain ⟨s, hW', hs'⟩ := (h1.and (eventually_ge_atTop x.1)).exists
  obtain ⟨h2, h3⟩ := h.winding_le hK hs (hx.trans hs') hW hW'
  exact h3 (h2.antisymm (hWa.trans (hb l a ha han))) x ⟨hx, hs'⟩

end EmbeddedContact.Ends
