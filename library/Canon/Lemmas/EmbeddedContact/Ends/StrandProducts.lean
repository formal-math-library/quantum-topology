import Canon.Lemmas.EmbeddedContact.Ends.WindingRules
import Canon.Lemmas.EmbeddedContact.Ends.Writhe
import Canon.Lemmas.EmbeddedContact.Ends.Strands
import Canon.Lemmas.FloerAnalysis.CR.ArgLift
/-
Strands of two ends at one orbit that are shifted against each other.
-/

/-!
# Strands of shifted ends

The strands of two ends at one orbit turn round each other after one of the ends has been shifted a
little in height, also if the ends coincide before.  The number of turns is given by the winding
numbers of the two ends.

## Main results

* `EmbeddedContact.Ends.eventually_hasWinding_sub`: two ends over one cover of the orbit.
* `EmbeddedContact.Ends.eventually_hasWinding_strand_sub`: two strands.
* `EmbeddedContact.Ends.eventually_hasWinding_prod`: all pairs of strands together.
-/

open Complex Filter Topology

noncomputable section

namespace EmbeddedContact.Ends

variable {f : ℝ → ℂ} {T : ℝ} {k l : ℤ}

/-- The winding number over several periods is a multiple of that over one period. -/
theorem HasWinding.exists_eq_mul {N : ℕ} (hf : HasWinding f N k) (hp : Function.Periodic f 1) :
    ∃ l, HasWinding f 1 l ∧ k = N * l := by
  obtain ⟨h0, φ, hφ, h1, -⟩ := id hf
  obtain ⟨l, hl⟩ : ∃ l : ℤ, φ 1 = φ 0 + l := by
    have h2 := (h1 (0 + 1)).symm.trans ((hp 0).trans (h1 0))
    rw [hp 0, zero_add] at h2
    obtain ⟨l, hl⟩ := exp_eq_exp_iff_exists_int.1
      (mul_left_cancel₀ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 0))) h2)
    refine ⟨l, ?_⟩
    have h3 : (2 * Real.pi * I : ℂ) * φ 1 = 2 * Real.pi * I * (φ 0 + l) := by
      linear_combination hl
    exact_mod_cast mul_left_cancel₀ two_pi_I_ne_zero h3
  have h2 : HasWinding f 1 l := ⟨h0, φ, hφ, h1, by rw [hl, add_sub_cancel_left]⟩
  have h3 := h2.comp_add_const hp N 0
  simp only [add_zero, mul_one] at h3
  exact ⟨l, h2, hf.unique h3⟩

/-- The winding number over one period from that over several ones. -/
theorem HasWinding.of_natCast {N : ℕ} (hN : 0 < N) (hf : HasWinding f N (N * k))
    (hp : Function.Periodic f 1) : HasWinding f 1 k := by
  obtain ⟨l, h, hl⟩ := hf.exists_eq_mul hp
  rwa [mul_left_cancel₀ (Nat.cast_ne_zero.2 hN.ne') hl]

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}

theorem hasDecay_exp_smul (μ : ℝ) (e : loops) :
    HasDecay (-μ) fun z => Real.exp (μ * z.1) • (e : ℝ → ℂ) z.2 := by
  simpa using (hasDecay_exp μ).bilin (hasDecay_of_periodic (contDiff_loop e) (periodic_loop e))
    (.lsmul ℝ ℝ)

/-- An end shifted in height. -/
theorem HasDecay.shift {μ ρ : ℝ} {h : ℝ × ℝ → ℂ} {e : loops}
    (hh : HasDecay (ρ - μ) fun z => h z - Real.exp (μ * z.1) • (e : ℝ → ℂ) z.2) (c : ℝ) :
    HasDecay (ρ - μ) fun z => h (z.1 - c, z.2) -
      Real.exp (μ * z.1) • ((Real.exp (-(μ * c)) • e : loops) : ℝ → ℂ) z.2 := by
  have h1 : HasDecay 0 fun z : ℝ × ℝ => (z.1 - c, z.2) - (z + (-c, 0)) :=
    (hasDecay_const 0).congr (.of_forall fun z => by ext <;> simp [sub_eq_add_neg])
  refine (h1.comp_translation hh le_rfl).congr (.of_forall fun z => ?_)
  have h2 : Real.exp (μ * (z.1 - c)) = Real.exp (μ * z.1) * Real.exp (-(μ * c)) := by
    rw [← Real.exp_add]
    ring_nf
  simp [h2, mul_assoc]

/-- The leading term of an end with a winding number. -/
theorem IsHalfCylinder.exists_eigenvector (hK : IsTubeStructure K)
    (hn : Function.Injective (loopOperator hK.isSymmetricLoop)) {s₀ : ℝ} {w : ℝ × ℝ → ℝ × ℝ × ℂ}
    (hw : IsHalfCylinder K s₀ w) {h : ℝ × ℝ → ℂ} (hh : IsSheet w h) {n : ℤ}
    (hwn : ∀ᶠ s in atTop, HasWinding (fun t => h (s, t)) 1 n) :
    ∃ (μ : ℝ) (e : loops) (ρ : ℝ), μ < 0 ∧ e ≠ 0 ∧ loopOperator hK.isSymmetricLoop e = μ • e ∧
      0 < ρ ∧ HasDecay (ρ - μ) (fun z => h z - Real.exp (μ * z.1) • (e : ℝ → ℂ) z.2) ∧
        HasWinding (e : ℝ → ℂ) 1 n := by
  obtain h1 | ⟨μ, e, ρ, hμ, he, heμ, hρ, h1⟩ := hw.exists_leading_term hK hn
    (isHalfCylinder_cylinder hK) hh isSheet_cylinder
  · obtain ⟨s₁, hs₁⟩ := eventually_comap_fst.1 h1
    obtain ⟨s, hs, hs'⟩ := (hwn.and (eventually_gt_atTop s₁)).exists
    exact absurd (hs₁ (s, 0) hs') (hs.1 0)
  · simp only [Pi.zero_apply, sub_zero] at h1
    obtain ⟨k, hk⟩ := exists_hasWinding_eigenvector hK.isSymmetricLoop he heμ
    obtain ⟨σ₀, hσ₀⟩ := hh.exists_periodic
    obtain ⟨s, hs, hs'⟩ := (hwn.and (eventually_hasWinding hσ₀ hρ h1 hk)).exists
    exact ⟨μ, e, ρ, hμ, he, heμ, hρ, h1, hs.unique hs' ▸ hk⟩

/-- **Two ends over one cover of an orbit**, one of them shifted a little. -/
theorem eventually_hasWinding_sub (hK : IsTubeStructure K)
    (hn : Function.Injective (loopOperator hK.isSymmetricLoop)) {s₀ s₀' : ℝ}
    {w w' : ℝ × ℝ → ℝ × ℝ × ℂ} (hw : IsHalfCylinder K s₀ w) (hw' : IsHalfCylinder K s₀' w')
    {h h' : ℝ × ℝ → ℂ} (hh : IsSheet w h) (hh' : IsSheet w' h') {n n' : ℤ}
    (hwn : ∀ᶠ s in atTop, HasWinding (fun t => h (s, t)) 1 n)
    (hwn' : ∀ᶠ s in atTop, HasWinding (fun t => h' (s, t)) 1 n') :
    ∀ᶠ c in 𝓝[≠] (0 : ℝ), ∀ᶠ s in atTop,
      HasWinding (fun t => h (s, t) - h' (s - c, t)) 1 (max n n') := by
  obtain ⟨μ, e, ρ, hμ, he, heμ, hρ, hd, hen⟩ := hw.exists_eigenvector hK hn hh hwn
  obtain ⟨μ', e', ρ', hμ', he', heμ', hρ', hd', hen'⟩ := hw'.exists_eigenvector hK hn hh' hwn'
  have hS := hK.isSymmetricLoop
  obtain ⟨σ₀, hσ₀⟩ := hh.exists_periodic
  obtain ⟨σ₁, hσ₁⟩ := hh'.exists_periodic
  have hp (c s t : ℝ) (hs : max σ₀ (σ₁ + c) < s) :
      h (s, t + 1) - h' (s - c, t + 1) = h (s, t) - h' (s - c, t) := by
    rw [hσ₀ _ _ ((le_max_left _ _).trans_lt hs),
      hσ₁ _ _ (lt_sub_iff_add_lt.2 ((le_max_right _ _).trans_lt hs))]
  have hc (c : ℝ) := hd'.shift c
  obtain hlt | rfl | hlt := lt_trichotomy μ' μ
  · refine .of_forall fun c => ?_
    rw [max_eq_left (HasWinding.le_of_le hS he' he heμ' heμ hlt.le hen' hen)]
    refine eventually_hasWinding (μ := μ) (d := fun z => h z - h' (z.1 - c, z.2)) (hp c)
      (lt_min hρ (sub_pos.2 hlt)) ?_ hen
    have h1 := min_le_left ρ (μ - μ')
    have h2 := min_le_right ρ (μ - μ')
    refine ((hd.mono (by linarith)).sub (((hc c).mono (by linarith)).add
      ((hasDecay_exp_smul μ' (Real.exp (-(μ' * c)) • e')).mono (by linarith)))).congr
        (.of_forall fun z => ?_)
    simp only [sub_add_cancel]
    abel
  · have h1 : ∀ᶠ c in 𝓝[≠] (0 : ℝ), e - Real.exp (-(μ' * c)) • e' ≠ 0 := by
      have h2 : {c : ℝ | e = Real.exp (-(μ' * c)) • e'}.Subsingleton := fun c hc d hd =>
        mul_left_cancel₀ hμ'.ne (neg_injective (Real.exp_injective
          (smul_left_injective ℝ he' (hc.symm.trans hd))))
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((h2.finite.sdiff (t := {0})).isClosed.isOpen_compl.mem_nhds (by simp))] with c h3 h4 h5
      exact h4 ⟨sub_eq_zero.1 h5, h3⟩
    filter_upwards [h1] with c h1
    have h2 : loopOperator hS (e - Real.exp (-(μ' * c)) • e') =
        μ' • (e - Real.exp (-(μ' * c)) • e') := by
      rw [map_sub, map_smul, heμ, heμ', smul_sub, smul_comm]
    obtain ⟨k, hk⟩ := exists_hasWinding_eigenvector hS h1 h2
    have h3 : n = k := le_antisymm (HasWinding.le_of_le hS he h1 heμ h2 le_rfl hen hk)
      (HasWinding.le_of_le hS h1 he h2 heμ le_rfl hk hen)
    have h4 : n' = k := le_antisymm (HasWinding.le_of_le hS he' h1 heμ' h2 le_rfl hen' hk)
      (HasWinding.le_of_le hS h1 he' h2 heμ' le_rfl hk hen')
    rw [h3, h4, max_self]
    refine eventually_hasWinding (μ := μ') (d := fun z => h z - h' (z.1 - c, z.2)) (hp c)
      (lt_min hρ hρ') ?_ hk
    have h5 := min_le_left ρ ρ'
    have h6 := min_le_right ρ ρ'
    refine ((hd.mono (by linarith)).sub ((hc c).mono (by linarith))).congr (.of_forall fun z => ?_)
    simp only [Submodule.coe_sub, Pi.sub_apply, smul_sub]
    abel
  · refine .of_forall fun c => ?_
    rw [max_eq_right (HasWinding.le_of_le hS he he' heμ heμ' hlt.le hen hen')]
    have h0 := hen'.const_mul (c := -(Real.exp (-(μ' * c)) : ℂ)) (by simp)
    refine eventually_hasWinding (μ := μ') (e := -(Real.exp (-(μ' * c)) • e'))
      (d := fun z => h z - h' (z.1 - c, z.2)) (hp c) (lt_min hρ' (sub_pos.2 hlt)) ?_ ?_
    · have h1 := min_le_left ρ' (μ' - μ)
      have h2 := min_le_right ρ' (μ' - μ)
      refine (((hd.mono (by linarith)).add ((hasDecay_exp_smul μ e).mono (by linarith))).sub
        ((hc c).mono (by linarith))).congr (.of_forall fun z => ?_)
      simp only [Submodule.coe_neg, Pi.neg_apply, smul_neg]
      abel
    · convert h0 using 2 with t
      simp

theorem prod_fin_add_one {m : ℕ} {F : ℕ → ℂ} (h : F m = F 0) :
    ∏ i : Fin m, F (i + 1) = ∏ i : Fin m, F i := by
  rw [← Finset.prod_range fun i => F (i + 1), ← Finset.prod_range F]
  cases m with
  | zero => rfl
  | succ m => rw [Finset.prod_range_succ, Finset.prod_range_succ', h]

/-- The angle permutes the strands of an end. -/
theorem IsSheet.eventually_prod_strand {u : ℝ × ℝ → ℝ × ℝ × ℂ} {h : ℝ × ℝ → ℂ} (hh : IsSheet u h)
    {a : ℕ} (ha : 0 < a) : ∀ᶠ x in atTop, ∀ (F : ℂ → ℂ) (τ : ℝ),
      ∏ i : Fin a, F (strand h a i (x, τ + 1)) = ∏ i : Fin a, F (strand h a i (x, τ)) := by
  obtain ⟨σ₀, hσ₀⟩ := hh.exists_periodic
  have ha' : (0 : ℝ) < a := Nat.cast_pos.2 ha
  filter_upwards [(tendsto_id.atTop_div_const ha').eventually_gt_atTop σ₀] with x hx F τ
  refine Eq.trans (Finset.prod_congr rfl fun i _ => ?_)
    (prod_fin_add_one (F := fun i => F (strand h a i (x, τ))) ?_)
  · simp only [strand]
    push_cast
    ring_nf
  · simp only [strand]
    rw [add_div, div_self ha'.ne', hσ₀ (x / a) _ hx, Nat.cast_zero, add_zero]

/-- **Two strands** of the ends at one orbit, one of them shifted a little. -/
theorem eventually_hasWinding_strand_sub (hK : IsTubeStructure K) {Φ : ℝ → ℂ →L[ℝ] ℂ}
    (h0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ)
    (hΦ : ∀ t, HasDerivAt Φ (I • (normalTerm K t).comp (Φ t)) t)
    (hn : ∀ k : ℕ, 0 < k → ∀ v, Φ k v = v → v = 0) {a a' b b' N : ℕ} (hN : 0 < N)
    (hb : a * b = N) (hb' : a' * b' = N) {s₀ s₀' : ℝ} {w w' : ℝ × ℝ → ℝ × ℝ × ℂ}
    (hw : IsHalfCylinder (pulledBack a K) s₀ w) (hw' : IsHalfCylinder (pulledBack a' K) s₀' w')
    {h h' : ℝ × ℝ → ℂ} (hh : IsSheet w h) (hh' : IsSheet w' h') {n n' : ℤ}
    (hwn : ∀ᶠ x in atTop, HasWinding (fun τ => h (x, τ)) 1 n)
    (hwn' : ∀ᶠ x in atTop, HasWinding (fun τ => h' (x, τ)) 1 n') (i k : ℕ) :
    ∀ᶠ c in 𝓝[≠] (0 : ℝ), ∀ᶠ x in atTop, HasWinding (fun τ => strand h a i (x, τ) -
      strand h' a' k (x - c, τ)) N (max (b * n) (b' * n')) := by
  have ha : 0 < a := Nat.pos_of_mul_pos_right (hb ▸ hN)
  have ha' : 0 < a' := Nat.pos_of_mul_pos_right (hb' ▸ hN)
  have hb0 : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ hN)
  have hb0' : 0 < b' := Nat.pos_of_mul_pos_left (hb' ▸ hN)
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hKN : IsTubeStructure (pulledBack N K) :=
    isTubeStructure_pulledBack hK (by exact_mod_cast hN.ne')
  have hi := injective_loopOperator_pulledBack hK h0 hΦ (hn _ hN) hKN.isSymmetricLoop
  have hc {b : ℕ} (hb : 0 < b) {w : ℝ × ℝ → ℝ × ℝ × ℂ} {h : ℝ × ℝ → ℂ} (hh : IsSheet w h) {n : ℤ}
      (hwn : ∀ᶠ x in atTop, HasWinding (fun τ => h (x, τ)) 1 n) (d : ℝ) :
      ∀ᶠ x in atTop, HasWinding (fun τ => h (b * x, b * τ + d)) 1 (b * n) := by
    obtain ⟨σ₀, hσ₀⟩ := hh.exists_periodic
    filter_upwards [(tendsto_id.const_mul_atTop (Nat.cast_pos.2 hb)).eventually
      (hwn.and (eventually_gt_atTop σ₀))] with x hx
    exact hx.1.comp_mul_add (fun τ => hσ₀ _ τ hx.2) b d
  have h1 := hw.cover hK ha hb0 i
  have h2 := hw'.cover hK ha' hb0' k
  rw [hb] at h1
  rw [hb'] at h2
  have h3 := eventually_hasWinding_sub hKN hi h1 h2 (hh.cover (m := a) hb0 i)
    (hh'.cover (m := a') hb0' k) (hc hb0 hh hwn _) (hc hb0' hh' hwn' _)
  have h4 : Tendsto (fun c : ℝ => c / N) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with c hc
      exact div_ne_zero hc hN'.ne'
  filter_upwards [h4.eventually h3] with c hc
  filter_upwards [(tendsto_id.atTop_div_const hN').eventually hc] with x hx
  convert hx.comp_div hN'.ne' using 2 with τ
  rw [strand_eq ha hb0 hb, strand_eq ha' hb0' hb']
  simp only [id_eq, sub_div]

/-- **All pairs of strands** of two ends at one orbit, one of them shifted a little. -/
theorem eventually_hasWinding_prod (hK : IsTubeStructure K) {Φ : ℝ → ℂ →L[ℝ] ℂ}
    (h0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ)
    (hΦ : ∀ t, HasDerivAt Φ (I • (normalTerm K t).comp (Φ t)) t)
    (hn : ∀ k : ℕ, 0 < k → ∀ v, Φ k v = v → v = 0) {a a' : ℕ} (ha : 0 < a) (ha' : 0 < a')
    {s₀ s₀' : ℝ} {w w' : ℝ × ℝ → ℝ × ℝ × ℂ} (hw : IsHalfCylinder (pulledBack a K) s₀ w)
    (hw' : IsHalfCylinder (pulledBack a' K) s₀' w') {h h' : ℝ × ℝ → ℂ} (hh : IsSheet w h)
    (hh' : IsSheet w' h') {n n' : ℤ} (hwn : ∀ᶠ x in atTop, HasWinding (fun τ => h (x, τ)) 1 n)
    (hwn' : ∀ᶠ x in atTop, HasWinding (fun τ => h' (x, τ)) 1 n') :
    ∀ᶠ c in 𝓝[≠] (0 : ℝ), ∀ᶠ x in atTop, HasWinding (fun τ => ∏ i : Fin a, ∏ k : Fin a',
      (strand h a i (x, τ) - strand h' a' k (x - c, τ))) 1 (max (a' * n) (a * n')) := by
  have hN : 0 < a * a' := Nat.mul_pos ha ha'
  filter_upwards [eventually_all.2 fun i : Fin a => eventually_all.2 fun k : Fin a' =>
    eventually_hasWinding_strand_sub hK h0 hΦ hn hN rfl (mul_comm a' a) hw hw' hh hh' hwn hwn' i k]
    with c hc
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun k => hc i k,
    hh.eventually_prod_strand ha,
    (tendsto_atTop_add_const_right _ (-c) tendsto_id).eventually (hh'.eventually_prod_strand ha')]
    with x h2 h3 h4
  refine HasWinding.of_natCast hN ?_ fun τ => ?_
  · convert HasWinding.prod fun i => HasWinding.prod fun k => h2 i k using 1
    simp
    ring
  · simp only [id_eq, ← sub_eq_add_neg] at h4
    rw [h3 fun z => ∏ k : Fin a', (z - strand h' a' k (x - c, τ + 1))]
    exact Finset.prod_congr rfl fun i _ => h4 (fun z => strand h a i (x, τ) - z) τ

end EmbeddedContact.Ends
