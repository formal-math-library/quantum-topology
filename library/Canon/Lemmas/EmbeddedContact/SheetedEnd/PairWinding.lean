/-
How often the values near a closed orbit turn round each other far out.
-/
import Canon.Lemmas.EmbeddedContact.Ends.WindingFamilies
import Canon.Lemmas.EmbeddedContact.SheetedEnd.NoBranching
import Canon.Lemmas.EmbeddedContact.SheetedEnd.RotationBound

/-!
# The values far out turn round each other

Far out the values of a holomorphic curve near a closed orbit are the strands of its ends. If small
shifts in height do not make the strands meet, then the winding numbers of the ends round the orbit
determine how often the values turn round each other.

## Main result

* `EmbeddedContact.Ends.exists_hasWinding_eq_sum_max`
-/

open Complex Filter Function Set Topology

noncomputable section

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}

/-- The strands of an end are continuous and periodic far out. -/
theorem IsHalfCylinder.exists_strand {m b N : ℕ} (hm : 0 < m) (hb : m * b = N)
    (hK : IsTubeStructure K) (hn : Injective (loopOperator hK.isSymmetricLoop)) {s₀ : ℝ}
    {w : ℝ × ℝ → ℝ × ℝ × ℂ} (hw : IsHalfCylinder K s₀ w) {h : ℝ × ℝ → ℂ} (hh : IsSheet w h)
    (i : ℕ) : ∃ S, ContinuousOn (strand h m i) {x | S < x.1} ∧
      ∀ x τ, S < x → strand h m i (x, τ + N) = strand h m i (x, τ) := by
  obtain ⟨h₁, hh₁, δ, -, hd⟩ := hw.exists_isSheet hK hn
  obtain ⟨S₁, hS₁⟩ := (hd.congr (hh.eventuallyEq hh₁)).exists_contDiffOn
  obtain ⟨σ₀, hσ₀⟩ := hh.exists_periodic
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  refine ⟨m * max S₁ σ₀, hS₁.continuousOn.comp (f := fun x : ℝ × ℝ => (x.1 / m, (x.2 + i) / m))
    (by fun_prop) fun x hx => ?_, fun x τ hx => ?_⟩
  · exact (le_max_left _ _).trans_lt ((lt_div_iff₀' hm').2 hx)
  · have h1 : Periodic (fun τ => h (x / m, τ)) 1 := fun τ =>
      hσ₀ _ τ ((le_max_right _ _).trans_lt ((lt_div_iff₀' hm').2 hx))
    have h2 : (τ + N + i) / m = (τ + i) / m + b * 1 := by
      rw [← hb]
      push_cast
      field_simp
      ring
    simp only [strand]
    rw [h2]
    exact h1.nat_mul b _

/-- **Two strands turn round each other** as often as the ends turn round the orbit, if small shifts
do not make them meet. -/
theorem eventually_hasWinding_strand (hK : IsTubeStructure K) {Φ : ℝ → ℂ →L[ℝ] ℂ}
    (h0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ)
    (hΦ : ∀ t, HasDerivAt Φ (I • (normalTerm K t).comp (Φ t)) t)
    (hn : ∀ k : ℕ, 0 < k → ∀ v, Φ k v = v → v = 0) {a a' b b' N : ℕ} (hN : 0 < N)
    (hb : a * b = N) (hb' : a' * b' = N) {s₀ s₀' : ℝ} {w w' : ℝ × ℝ → ℝ × ℝ × ℂ}
    (hw : IsHalfCylinder (pulledBack a K) s₀ w) (hw' : IsHalfCylinder (pulledBack a' K) s₀' w')
    {h h' : ℝ × ℝ → ℂ} (hh : IsSheet w h) (hh' : IsSheet w' h') {n n' : ℤ}
    (hwn : ∀ᶠ x in atTop, HasWinding (fun τ => h (x, τ)) 1 n)
    (hwn' : ∀ᶠ x in atTop, HasWinding (fun τ => h' (x, τ)) 1 n') {i k : ℕ} {S : ℝ}
    (hne : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ x τ, S < x → strand h a i (x, τ) ≠ strand h' a' k (x - c, τ)) :
    ∀ᶠ x in atTop, HasWinding (fun τ => strand h a i (x, τ) - strand h' a' k (x, τ)) N
      (max (b * n) (b' * n')) := by
  have ha : 0 < a := Nat.pos_of_mul_pos_right (hb ▸ hN)
  have ha' : 0 < a' := Nat.pos_of_mul_pos_right (hb' ▸ hN)
  have hKa : IsTubeStructure (pulledBack a K) :=
    isTubeStructure_pulledBack hK (by exact_mod_cast ha.ne')
  have hKa' : IsTubeStructure (pulledBack a' K) :=
    isTubeStructure_pulledBack hK (by exact_mod_cast ha'.ne')
  obtain ⟨S₁, h1, h2⟩ := hw.exists_strand ha hb hKa
    (injective_loopOperator_pulledBack hK h0 hΦ (hn _ ha) _) hh i
  obtain ⟨S₂, h1', h2'⟩ := hw'.exists_strand ha' hb' hKa'
    (injective_loopOperator_pulledBack hK h0 hΦ (hn _ ha') _) hh' k
  filter_upwards [eventually_gt_atTop S, eventually_gt_atTop S₁, eventually_gt_atTop (S₂ + 1)]
    with x hxS hx1 hx2
  obtain ⟨ε, hε, hne⟩ := Metric.eventually_nhds_iff_ball.1
    (hne.and (Metric.ball_mem_nhds 0 one_pos))
  have hε' : ∀ᶠ c in 𝓝[≠] (0 : ℝ), c ∈ Metric.ball 0 ε :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hε)
  obtain ⟨c, hc, hcε⟩ := ((eventually_hasWinding_strand_sub hK h0 hΦ hn hN hb hb' hw hw' hh hh'
    hwn hwn' i k).and hε').exists
  obtain ⟨x', hx', hxx'⟩ := (hc.and (eventually_ge_atTop x)).exists
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h3 {c : ℝ} (hc : c ∈ Metric.ball (0 : ℝ) ε) {y : ℝ} (hy : x ≤ y) : S₂ < y - c := by
    have := (abs_lt.1 (by simpa using (hne c hc).2 : |c| < 1)).2
    linarith
  have h4 := HasWinding.of_isPreconnected (isPreconnected_Ici (a := x))
    (F := fun p => strand h a i p - strand h' a' k (p.1 - c, p.2)) ?_ (fun y hy τ => ?_) hN'
    (fun y hy τ => ?_) hxx' self_mem_Ici hx'
  · have h5 := HasWinding.of_isPreconnected (convex_ball (0 : ℝ) ε).isPreconnected
      (F := fun p => strand h a i (x, p.2) - strand h' a' k (x - p.1, p.2)) ?_ (fun y hy τ => ?_)
      hN' (fun y hy τ => ?_) hcε (Metric.mem_ball_self hε) h4
    · simpa using h5
    · exact (h1.comp (f := fun p : ℝ × ℝ => (x, p.2)) (by fun_prop) fun p _ => hx1).sub
        (h1'.comp (f := fun p : ℝ × ℝ => (x - p.1, p.2)) (by fun_prop) fun p hp => h3 hp.1 le_rfl)
    · exact sub_ne_zero.2 ((hne y hy).1 x τ hxS)
    · simp only [h2 x τ hx1, h2' _ τ (h3 hy le_rfl)]
  · exact (h1.mono fun p hp => hx1.trans_le hp.1).sub
      (h1'.comp (f := fun p : ℝ × ℝ => (p.1 - c, p.2)) (by fun_prop) fun p hp => h3 hcε hp.1)
  · exact sub_ne_zero.2 ((hne c hcε).1 y τ (hxS.trans_le hy))
  · simp only [h2 y τ (hx1.trans_le hy), h2' _ τ (h3 hcε hy)]

/-- **The values turn round each other** as often as the ends turn round the orbit, if small shifts
do not make them meet. -/
theorem exists_hasWinding_eq_sum_max {ι : Type*} [Fintype ι] (hK : IsTubeStructure K)
    (hn : ∀ N, IsNondegenerateTube N K) {θ : ℝ} (hθ : HasRotation K θ) {a : ι → ℕ}
    (ha : ∀ i, 0 < a i) {s₀ : ι → ℝ} {w : ι → ℝ × ℝ → ℝ × ℝ × ℂ}
    (hw : ∀ i, IsHalfCylinder (pulledBack (a i) K) (s₀ i) (w i)) {g : ι → ℝ × ℝ → ℂ}
    (hg : ∀ i, IsSheet (w i) (g i)) {n : ℕ} {y : ℝ × ℝ → Fin n → ℂ}
    (hp : ∀ s t, y (s, t + 1) = y (s, t)) {S : ℝ}
    (hy : ∀ x : ℝ × ℝ, S < x.1 → Injective (y x) ∧ ∃ τ : ((i : ι) × Fin (a i)) ≃ Fin n,
      ∀ q, y x (τ q) = strand (g q.1) (a q.1) q.2 x)
    (hne : ∀ᶠ c in 𝓝[≠] (0 : ℝ), ∀ x : ℝ × ℝ, S < x.1 → ∀ i j, y x i ≠ y (x.1 - c, x.2) j) :
    ∃ ω : ι → ℤ, (∀ i, ∀ᶠ s in atTop, HasWinding (fun t => g i (s, t)) 1 (ω i)) ∧
      ∀ᶠ s in atTop, HasWinding (fun t => pairProduct (y (s, t))) 1
        (∑ i, ∑ j, max (a j * ω i) (a i * ω j) - ∑ i, ω i) := by
  classical
  have hN : 0 < ∏ i, a i := Finset.prod_pos fun i _ => ha i
  choose b hb using fun i => Finset.dvd_prod_of_mem a (Finset.mem_univ i)
  have h1 : ∀ᶠ c in 𝓝[≠] (0 : ℝ), ∀ x : ℝ × ℝ, S + 1 < x.1 → ∀ p q : (i : ι) × Fin (a i),
      strand (g p.1) (a p.1) p.2 x ≠ strand (g q.1) (a q.1) q.2 (x.1 - c, x.2) := by
    filter_upwards [hne, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 one_pos)]
      with c hc hc1 x hx p q
    have hc2 := (abs_lt.1 (by simpa using hc1 : |c| < 1)).2
    obtain ⟨-, τ, hτ⟩ := hy x (by linarith)
    obtain ⟨-, τ', hτ'⟩ := hy (x.1 - c, x.2) (by simp only; linarith)
    rw [← hτ, ← hτ']
    exact hc x (by linarith) _ _
  have h2 (i : ι) : ∃ n : ℤ, ∀ᶠ s in atTop, HasWinding (fun t => g i (s, t)) 1 n := by
    obtain h | ⟨n, -, h⟩ :=
      exists_winding_le_floor hK hθ (ha i) (hn _ _ (ha i) le_rfl) (hw i) (hg i)
    swap
    · exact ⟨n, h⟩
    obtain ⟨s₁, hs₁⟩ := eventually_comap_fst.1 h
    obtain ⟨c, hc⟩ := h1.exists
    have h2 : Tendsto (fun x : ℝ => x / a i) atTop atTop :=
      tendsto_id.atTop_div_const (Nat.cast_pos.2 (ha i))
    obtain ⟨x, hx, hx1, hx2⟩ := ((eventually_gt_atTop (S + 1)).and ((h2.eventually_gt_atTop s₁).and
      ((h2.comp (tendsto_atTop_add_const_right _ (-c) tendsto_id)).eventually_gt_atTop s₁))).exists
    refine (hc (x, 0) hx ⟨i, 0, ha i⟩ ⟨i, 0, ha i⟩
      ((hs₁ _ hx1).trans (Eq.symm (hs₁ (_, _) ?_)))).elim
    simpa [sub_eq_add_neg] using hx2
  choose ω hω using h2
  refine ⟨ω, hω, ?_⟩
  obtain ⟨Φ, h0, hΦ, -⟩ := hθ
  obtain ⟨W, h3, hW⟩ := exists_hasWinding_pairProduct hp
    ((eventually_gt_atTop S).mono fun s hs t => (hy (s, t) hs).2) hN
    (W := fun p q => max (b p.1 * ω p.1) (b q.1 * ω q.1)) fun p q hpq =>
      eventually_hasWinding_strand hK h0 hΦ
        (fun k hk v => eq_zero_of_flow_eq hK h0 hΦ hk (hn k k hk le_rfl)) hN (hb p.1).symm
        (hb q.1).symm (hw p.1) (hw q.1) (hg p.1) (hg q.1) (hω p.1) (hω q.1) (S := S + 1) (by
          filter_upwards [eventually_nhdsWithin_iff.1 h1] with c hc x τ hx
          by_cases hc0 : c = 0
          · obtain ⟨hi, e, he⟩ := hy (x, τ) (by simp only; linarith)
            rw [hc0, sub_zero, ← he, ← he]
            exact fun h => hpq (e.injective (hi h))
          · exact hc hc0 (x, τ) hx p q)
  convert h3
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hN.ne' : ((∏ i, a i : ℕ) : ℤ) ≠ 0) (Eq.trans ?_ hW)
  have hN' (i : ι) : (a i : ℤ) * b i = (∏ i, a i : ℕ) := by exact_mod_cast (hb i).symm
  have h4 (i j : ι) : (a i : ℤ) * (a j * max (b i * ω i) (b j * ω j)) =
      (∏ i, a i : ℕ) * max (a j * ω i) (a i * ω j) := by
    rw [← mul_assoc, mul_max_of_nonneg _ _ (by positivity), mul_max_of_nonneg _ _ (by positivity)]
    congr 1
    · linear_combination a j * ω i * hN' i
    · linear_combination a i * ω j * hN' j
  have h5 (i : ι) : (a i : ℤ) * (b i * ω i) = (∏ i, a i : ℕ) * ω i := by
    rw [← mul_assoc, hN']
  simp only [Finset.filter_ne', Finset.sum_erase_eq_sub (Finset.mem_univ _), Fintype.sum_sigma,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub, Finset.mul_sum,
    Finset.sum_sub_distrib, max_self, h4, h5]

end EmbeddedContact.Ends
