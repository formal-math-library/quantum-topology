/-
The writhe bound for the ends of a holomorphic curve at one closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Covers
import Canon.Lemmas.EmbeddedContact.Ends.LeadingTerm
import Canon.Lemmas.EmbeddedContact.Ends.RotationNumber
import Canon.Lemmas.EmbeddedContact.Ends.WindingNumbers
import Canon.Lemmas.EmbeddedContact.Ends.WritheArithmetic

/-!
# The writhe bound

The positive ends of holomorphic curves at one closed orbit form a braid near the orbit.  The
difference of two of its strands is close to a solution of the linearised equation, whose winding
number is at most that of one of the two strands round the orbit.  The rotation number of the orbit
bounds these, and the sum over all pairs of strands is bounded by Conley–Zehnder indices of covers.

## Main results

* `EmbeddedContact.Ends.exists_winding_le`: two strands.
* `EmbeddedContact.Ends.exists_sum_winding_le`: the writhe bound.
-/

open Asymptotics Complex Filter Manifold3 Set Topology

noncomputable section

namespace EmbeddedContact.Ends

section Asymptotics

variable {μ ν ρ : ℝ} {e : loops} {d : ℝ × ℝ → ℂ}

/-- Exponential functions of the first coordinate are ordered by their rates. -/
theorem isLittleO_exp_mul (h : μ < ν) :
    (fun z : ℝ × ℝ => Real.exp (μ * z.1)) =o[comap Prod.fst atTop]
      fun z => Real.exp (ν * z.1) := by
  refine IsLittleO.comp_tendsto (k := fun z : ℝ × ℝ => z.1) (l := atTop)
    (f := fun s => Real.exp (μ * s)) (g := fun s => Real.exp (ν * s)) ?_ tendsto_comap
  refine Real.isLittleO_exp_comp_exp_comp.2 ?_
  simp only [← sub_mul]
  exact tendsto_id.const_mul_atTop (sub_pos.2 h)

/-- A function that decays faster than an exponential function is small compared with it. -/
theorem HasDecay.isLittleO (h : HasDecay (ρ - μ) d) (hρ : 0 < ρ) :
    d =o[comap Prod.fst atTop] fun z => Real.exp (μ * z.1) :=
  h.isBigO_zero.trans_isLittleO (isLittleO_exp_mul (by linarith))

/-- An exponential function times a loop is not small compared with the exponential function. -/
theorem eq_zero_of_isLittleO
    (h : (fun z : ℝ × ℝ => Real.exp (μ * z.1) • (e : ℝ → ℂ) z.2) =o[comap Prod.fst atTop]
      fun z => Real.exp (μ * z.1)) : e = 0 := by
  refine Subtype.ext (funext fun t => norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨s, hs⟩ := (eventually_comap.1 (h.def hε)).exists
  have h₁ := hs (s, t) rfl
  rw [norm_smul, mul_comm] at h₁
  simpa using le_of_mul_le_mul_right h₁ (norm_pos_iff.2 (Real.exp_ne_zero _))

/-- Far out a function with a leading term winds as often as this. -/
theorem eventually_hasWinding {σ₀ : ℝ} (hd : ∀ σ τ, σ₀ < σ → d (σ, τ + 1) = d (σ, τ)) (hρ : 0 < ρ)
    (h : HasDecay (ρ - μ) fun z => d z - Real.exp (μ * z.1) • (e : ℝ → ℂ) z.2) {k : ℤ}
    (hk : HasWinding (e : ℝ → ℂ) 1 k) : ∀ᶠ s in atTop, HasWinding (fun t => d (s, t)) 1 k := by
  have he := (contDiff_loop e).continuous
  obtain ⟨C, hC⟩ := (Function.Periodic.isBounded_of_continuous (f := fun t => ((e : ℝ → ℂ) t)⁻¹)
    (fun t => congrArg _ (periodic_loop e t)) one_ne_zero (he.inv₀ hk.1)).exists_norm_le
  have hC' (t : ℝ) : 1 ≤ C * ‖(e : ℝ → ℂ) t‖ := by
    have h₁ := hC _ (mem_range_self t)
    rwa [norm_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.2 (hk.1 t))] at h₁
  have hC0 : 0 < C := pos_of_mul_pos_left (one_pos.trans_le (hC' 0)) (norm_nonneg _)
  obtain ⟨s₀, hs₀⟩ := h.exists_contDiffOn
  filter_upwards [eventually_comap.1 ((h.isLittleO hρ).def (c := (2 * C)⁻¹) (by positivity)),
    eventually_gt_atTop s₀, eventually_gt_atTop σ₀] with s hs h₁ h₂
  refine hk.of_norm_sub_lt he (by simpa using periodic_loop e 0) ?_ (by simpa using hd s 0 h₂)
    (r := Real.exp (μ * s)) fun t => ?_
  · have h₃ : Continuous fun t => d (s, t) - Real.exp (μ * s) • (e : ℝ → ℂ) t :=
      continuousOn_univ.1 (hs₀.continuousOn.comp (by fun_prop) fun t _ => h₁)
    exact (h₃.add (he.const_smul (Real.exp (μ * s)))).congr fun t => sub_add_cancel _ _
  · have h₃ := hs (s, t) rfl
    rw [Real.norm_eq_abs, Real.abs_exp] at h₃
    refine h₃.trans_lt ?_
    rw [mul_comm]
    refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
    rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
    linarith [hC' t]

end Asymptotics

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} (hK : IsTubeStructure K) {Φ : ℝ → ℂ →L[ℝ] ℂ}
  (h0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ)
  (hΦ : ∀ t, HasDerivAt Φ (I • (normalTerm K t).comp (Φ t)) t)
include hK h0 hΦ

/-- An end is small compared with a solution of the linearised equation, or this solution winds at
most as often as the rotation number of the orbit allows. -/
theorem isLittleO_or_winding_le {θ : ℝ} {m b N : ℕ} (hm : 0 < m) (hb : 0 < b) (hN : m * b = N)
    (hn : ∀ v, Φ m v = v → v = 0) (hθ : conleyZehnderIndex Φ m = ⌊m * θ⌋ + ⌈m * θ⌉) {s₀ : ℝ}
    {u : ℝ × ℝ → ℝ × ℝ × ℂ} (hu : IsHalfCylinder (pulledBack m K) s₀ u) {h : ℝ × ℝ → ℂ}
    (hh : IsSheet u h) (k : ℕ) (hS : IsSymmetricLoop (normalTerm (pulledBack N K))) {e : loops}
    {μ : ℝ} (he : e ≠ 0) (heμ : loopOperator hS e = μ • e) {W : ℤ}
    (hW : HasWinding (e : ℝ → ℂ) 1 W) :
    ((fun z : ℝ × ℝ => h (b * z.1, b * z.2 + k / m)) =o[comap Prod.fst atTop]
      fun z => Real.exp (μ * z.1)) ∨ W ≤ b * ⌊m * θ⌋ := by
  have hKm : IsTubeStructure (pulledBack m K) :=
    isTubeStructure_pulledBack hK (by exact_mod_cast hm.ne')
  have hi := injective_loopOperator_pulledBack hK h0 hΦ hn hKm.isSymmetricLoop
  obtain h₁ | ⟨μ₁, e₁, ρ, hμ₁, he₁, heμ₁, hρ, hd⟩ :=
    hu.exists_leading_term hKm hi (isHalfCylinder_cylinder hKm) hh isSheet_cylinder
  · exact .inl ((isLittleO_zero _ _).congr' (h₁.comp_tendsto (tendsto_mul_add hb _)).symm .rfl)
  obtain hlt | hle := lt_or_ge (b * μ₁) μ
  · left
    obtain ⟨C, hC⟩ := ((periodic_loop e₁).isBounded_of_continuous one_ne_zero
      (contDiff_loop e₁).continuous).exists_norm_le
    have h₂ : (fun z : ℝ × ℝ => Real.exp (μ₁ * z.1) • (e₁ : ℝ → ℂ) z.2) =O[comap Prod.fst atTop]
        fun z => Real.exp (μ₁ * z.1) := .of_bound C (.of_forall fun z => by
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hC _ (mem_range_self _)) (norm_nonneg _))
    have h₃ : h =O[comap Prod.fst atTop] fun z => Real.exp (μ₁ * z.1) :=
      ((hd.isLittleO hρ).isBigO.add h₂).congr_left fun z => by simp
    refine (h₃.comp_tendsto (tendsto_mul_add hb (k / m))).trans_isLittleO
      ((isLittleO_exp_mul hlt).congr_left fun z => ?_)
    simp only [Function.comp]
    ring_nf
  · right
    obtain ⟨W₁, hW₁⟩ := exists_hasWinding_eigenvector hKm.isSymmetricLoop he₁ heμ₁
    have h₁ := hW₁.two_mul_le (Φ := fun t => Φ (m * t)) hKm.isSymmetricLoop (by simp [h0])
      (hasDerivAt_flow_pulledBack hK hΦ m) he₁ heμ₁ hμ₁
    rw [conleyZehnderIndex_comp_mul (continuous_iff_continuousAt.2 fun t => (hΦ t).continuousAt)
      (injective_flow hK.isSymmetricLoop h0 hΦ) (by positivity), hθ] at h₁
    have h₂ : W₁ ≤ ⌊m * θ⌋ := by
      have := Int.ceil_le_floor_add_one (m * θ)
      lia
    refine le_trans (HasWinding.le_of_le hS he (e' := coveredLoop b (k / m) e₁) ?_ heμ ?_ hle hW
      (hW₁.comp_mul_add (periodic_loop e₁) b _)) (mul_le_mul_of_nonneg_left h₂ (by positivity))
    · exact fun h => eigenvector_ne_zero hKm.isSymmetricLoop he₁ heμ₁ (b * 0 + k / m)
        (congrArg (fun f : loops => (f : ℝ → ℂ) 0) h)
    · refine loopOperator_coveredLoop hKm.isSymmetricLoop hS (fun t => ?_) heμ₁
      have h₃ := hK.isSymmetricLoop.periodic.nat_mul k (m * (b * t))
      rw [normalTerm_pulledBack hK, normalTerm_pulledBack hK, smul_smul, ← hN]
      push_cast
      rw [mul_comm (b : ℝ), mul_assoc, ← h₃]
      congr 2
      field_simp

omit hK h0 hΦ in
/-- A strand in the coordinates of a cover. -/
theorem strand_eq {m b N : ℕ} (hm : 0 < m) (hb : 0 < b) (hN : m * b = N) (h : ℝ × ℝ → ℂ) (k : ℕ)
    (z : ℝ × ℝ) : strand h m k z = h (b * (z.1 / N), b * (z.2 / N) + k / m) := by
  rw [strand, ← hN]
  push_cast
  congr 2 <;> field_simp

variable (hn : ∀ k : ℕ, 0 < k → ∀ v, Φ k v = v → v = 0)
include hn

/-- Two strands of the ends at one orbit wind round each other at most as often as the rotation
number of the orbit allows for one of them. -/
theorem exists_winding_le {θ : ℝ}
    (hθ : ∀ k : ℕ, 0 < k → conleyZehnderIndex Φ k = ⌊k * θ⌋ + ⌈k * θ⌉) {m m' b b' N : ℕ}
    (hN : 0 < N) (hb : m * b = N) (hb' : m' * b' = N) {s₀ s₀' : ℝ} {u u' : ℝ × ℝ → ℝ × ℝ × ℂ}
    (hu : IsHalfCylinder (pulledBack m K) s₀ u) (hu' : IsHalfCylinder (pulledBack m' K) s₀' u')
    {h h' : ℝ × ℝ → ℂ} (hh : IsSheet u h) (hh' : IsSheet u' h') (k k' : ℕ)
    (hne : ¬ strand h m k =ᶠ[comap Prod.fst atTop] strand h' m' k') :
    ∃ W : ℤ, (∀ᶠ x in atTop, HasWinding (fun τ => strand h m k (x, τ) - strand h' m' k' (x, τ))
      N W) ∧ W ≤ max (b * ⌊m * θ⌋) (b' * ⌊m' * θ⌋) := by
  have hm : 0 < m := Nat.pos_of_mul_pos_right (hb ▸ hN)
  have hm' : 0 < m' := Nat.pos_of_mul_pos_right (hb' ▸ hN)
  have hb0 : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ hN)
  have hb0' : 0 < b' := Nat.pos_of_mul_pos_left (hb' ▸ hN)
  have hKN : IsTubeStructure (pulledBack N K) :=
    isTubeStructure_pulledBack hK (by exact_mod_cast hN.ne')
  have hi := injective_loopOperator_pulledBack hK h0 hΦ (hn N hN) hKN.isSymmetricLoop
  have hv := hu.cover hK hm hb0 k
  have hv' := hu'.cover hK hm' hb0' k'
  rw [hb] at hv
  rw [hb'] at hv'
  have hg := hh.cover (m := m) hb0 k
  have hg' := hh'.cover (m := m') hb0' k'
  have hs := strand_eq hm hb0 hb h k
  have hs' := strand_eq hm' hb0' hb' h' k'
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  obtain h₁ | ⟨μ, e, ρ, hμ, he, heμ, hρ, hd⟩ := hv.exists_leading_term hKN hi hv' hg hg'
  · have h₂ : Tendsto (fun z : ℝ × ℝ => (z.1 / N, z.2 / N)) (comap Prod.fst atTop)
        (comap Prod.fst atTop) :=
      tendsto_comap_iff.2 ((tendsto_id.atTop_div_const hN').comp tendsto_comap)
    refine absurd ?_ hne
    filter_upwards [h₂.eventually h₁] with z hz
    rw [hs, hs', hz]
  obtain ⟨W, hW⟩ := exists_hasWinding_eigenvector hKN.isSymmetricLoop he heμ
  refine ⟨W, ?_, ?_⟩
  · obtain ⟨σ₀, hσ⟩ := hg.exists_periodic
    obtain ⟨σ₀', hσ'⟩ := hg'.exists_periodic
    have h₁ := eventually_hasWinding (σ₀ := max σ₀ σ₀') (fun σ τ h₀ => by
      rw [hσ σ τ ((le_max_left _ _).trans_lt h₀), hσ' σ τ ((le_max_right _ _).trans_lt h₀)])
      hρ hd hW
    filter_upwards [(tendsto_id.atTop_div_const hN').eventually h₁] with x hx
    simp only [hs, hs']
    exact hx.comp_div hN'.ne'
  · by_contra! H
    rw [max_lt_iff] at H
    have h₁ := (isLittleO_or_winding_le hK h0 hΦ hm hb0 hb (hn m hm) (hθ m hm) hu hh k
      hKN.isSymmetricLoop he heμ hW).resolve_right H.1.not_ge
    have h₂ := (isLittleO_or_winding_le hK h0 hΦ hm' hb0' hb' (hn m' hm') (hθ m' hm') hu' hh' k'
      hKN.isSymmetricLoop he heμ hW).resolve_right H.2.not_ge
    exact he (eq_zero_of_isLittleO (μ := μ)
      (((h₁.sub h₂).sub (hd.isLittleO hρ)).congr_left fun z => by simp))

/-- The strands of the ends of holomorphic curves at one closed orbit wind round each other, and the
rotation number of the orbit bounds the sum of the winding numbers of all pairs. -/
theorem exists_sum_winding_le_sum_max {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ι → ℕ}
    {θ : ℝ} (hθ : ∀ k : ℕ, 0 < k → conleyZehnderIndex Φ k = ⌊k * θ⌋ + ⌈k * θ⌉) {s₀ : ι → ℝ}
    {u : ι → ℝ × ℝ → ℝ × ℝ × ℂ} (hu : ∀ i, IsHalfCylinder (pulledBack (a i) K) (s₀ i) (u i))
    {h : ι → ℝ × ℝ → ℂ} (hh : ∀ i, IsSheet (u i) (h i))
    (hne : ∀ p q : (i : ι) × Fin (a i), p ≠ q →
      ¬ strand (h p.1) (a p.1) p.2 =ᶠ[comap Prod.fst atTop] strand (h q.1) (a q.1) q.2)
    {N : ℕ} (hN : 0 < N) (haN : ∀ i, a i ∣ N) :
    ∃ W : (i : ι) × Fin (a i) → (i : ι) × Fin (a i) → ℤ,
      (∀ p q, p ≠ q → ∀ᶠ x in atTop, HasWinding (fun τ => strand (h p.1) (a p.1) p.2 (x, τ) -
        strand (h q.1) (a q.1) q.2 (x, τ)) N (W p q)) ∧
      ∑ p, ∑ q with q ≠ p, W p q ≤ N * (∑ i, ((a i : ℤ) - 1) * ⌊a i * θ⌋ +
        ∑ i, ∑ j with j ≠ i, max (a j * ⌊a i * θ⌋) (a i * ⌊a j * θ⌋)) := by
  choose b hb using haN
  let F (i j : ι) : ℤ := max (b i * ⌊a i * θ⌋) (b j * ⌊a j * θ⌋)
  have h₁ (p q : (i : ι) × Fin (a i)) : ∃ W : ℤ, p ≠ q → (∀ᶠ x in atTop, HasWinding (fun τ =>
      strand (h p.1) (a p.1) p.2 (x, τ) - strand (h q.1) (a q.1) q.2 (x, τ)) N W) ∧
        W ≤ F p.1 q.1 := by
    by_cases hpq : p = q
    · exact ⟨0, fun h => absurd hpq h⟩
    · obtain ⟨W, hW⟩ := exists_winding_le hK h0 hΦ hn hθ hN (hb p.1).symm (hb q.1).symm (hu p.1)
        (hu q.1) (hh p.1) (hh q.1) p.2 q.2 (hne p q hpq)
      exact ⟨W, fun _ => hW⟩
  choose W hW using h₁
  refine ⟨W, fun p q hpq => (hW p q hpq).1, ?_⟩
  calc ∑ p, ∑ q with q ≠ p, W p q ≤ ∑ p : (i : ι) × Fin (a i), ∑ q with q ≠ p, F p.1 q.1 :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q hq =>
          (hW p q (Finset.mem_filter.1 hq).2.symm).2
    _ = _ := sum_max_floor_eq (fun i => (hb i).symm) θ

/-- **The writhe bound.**  The strands of the ends of holomorphic curves at one closed orbit wind
round each other, and the sum of the winding numbers of all pairs is bounded by Conley–Zehnder
indices of covers of the orbit. -/
theorem exists_sum_winding_le {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ι → ℕ}
    (ha : ∀ i, 0 < a i) {s₀ : ι → ℝ} {u : ι → ℝ × ℝ → ℝ × ℝ × ℂ}
    (hu : ∀ i, IsHalfCylinder (pulledBack (a i) K) (s₀ i) (u i)) {h : ι → ℝ × ℝ → ℂ}
    (hh : ∀ i, IsSheet (u i) (h i))
    (hne : ∀ p q : (i : ι) × Fin (a i), p ≠ q →
      ¬ strand (h p.1) (a p.1) p.2 =ᶠ[comap Prod.fst atTop] strand (h q.1) (a q.1) q.2)
    {N : ℕ} (hN : 0 < N) (haN : ∀ i, a i ∣ N) :
    ∃ W : (i : ι) × Fin (a i) → (i : ι) × Fin (a i) → ℤ,
      (∀ p q, p ≠ q → ∀ᶠ x in atTop, HasWinding (fun τ => strand (h p.1) (a p.1) p.2 (x, τ) -
        strand (h q.1) (a q.1) q.2 (x, τ)) N (W p q)) ∧
      ∑ p, ∑ q with q ≠ p, W p q ≤ N * (∑ k ∈ Finset.Icc 1 (∑ i, a i), conleyZehnderIndex Φ k -
        ∑ i, conleyZehnderIndex Φ (a i)) := by
  obtain ⟨θ, hθ⟩ := exists_conleyZehnderIndex_eq_floor_add_ceil hK.isSymmetricLoop h0 hΦ hn
  obtain ⟨W, hW, h₁⟩ := exists_sum_winding_le_sum_max hK h0 hΦ hn hθ hu hh hne hN haN
  refine ⟨W, hW, h₁.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  rw [Finset.sum_congr rfl fun k hk => hθ k (Finset.mem_Icc.1 hk).1,
    Finset.sum_congr rfl fun i _ => hθ _ (ha i)]
  exact sum_max_floor_le a ha θ

end EmbeddedContact.Ends
