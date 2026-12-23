/-
The gap of the operator of a closed orbit for functions with several values.
-/
import Canon.Lemmas.EmbeddedContact.Ends.LoopOperator
import Canon.Lemmas.EmbeddedContact.Ends.TubeCover
import Canon.Lemmas.EmbeddedContact.SheetedEnd.GlobalSheets

/-!
# The gap of the operator of a closed orbit

On the slices of a function with several values near a closed orbit, the operator of the orbit is
bounded from below if the covers of the orbit are nondegenerate: the values along a slice are loops
in the covers.

## Main results

* `EmbeddedContact.Ends.IsSheeted.exists_slices`: the slices consist of smooth functions.
* `EmbeddedContact.Ends.exists_gap`: the gap.
-/

open Complex Filter Topology Function Set MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}

/-- **The gap** of an injective operator. -/
theorem exists_gap_loopOperator {S : ℝ → ℂ →L[ℝ] ℂ} (hS : IsSymmetricLoop S)
    (hn : Injective (loopOperator hS)) :
    ∃ g > 0, ∀ f : loops, g * (‖f‖ ^ 2 + ‖loopDeriv f‖ ^ 2) ≤ ‖loopOperator hS f‖ ^ 2 := by
  obtain ⟨m, hm, h⟩ := (regularOperator_loopOperator hS).exists_pos_le_norm_sub
    (x := 0) ((Submodule.eq_bot_iff _).2 fun v hv => hn (by
      rw [SpectralFlow.mem_eigenspace_toPMap_iff.1 hv, zero_smul, map_zero]))
  obtain ⟨C, hC0, hC⟩ := exists_norm_loopProd_le hS.contDiff hS.periodic
  refine ⟨(1 / m ^ 2 + (1 + C / m) ^ 2)⁻¹, by positivity, fun f => ?_⟩
  have h1 : ‖f‖ ≤ 1 / m * ‖loopOperator hS f‖ := by
    have := h f
    rw [zero_smul, sub_zero] at this
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hm]
    linarith
  have h2 : ‖loopDeriv f‖ ≤ (1 + C / m) * ‖loopOperator hS f‖ := by
    refine (norm_loopDeriv_le hS hC f).trans ?_
    have := mul_le_mul_of_nonneg_left h1 hC0
    calc _ ≤ ‖loopOperator hS f‖ + C * (1 / m * ‖loopOperator hS f‖) := by gcongr
      _ = _ := by ring
  rw [inv_mul_le_iff₀ (by positivity)]
  calc _ ≤ (1 / m * ‖loopOperator hS f‖) ^ 2 + ((1 + C / m) * ‖loopOperator hS f‖) ^ 2 := by gcongr
    _ = _ := by ring

/-- **The gap** of the operator of the orbit on the loops of an integral period. -/
theorem exists_gap_of_periodic (hK : IsTubeStructure K) {n : ℕ} (hn : IsNondegenerateTube n K) :
    ∃ g > 0, ∀ m : ℕ, 0 < m → m ≤ n → ∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ → Periodic φ m →
      g * ∫ t in (0 : ℝ)..m, (‖φ t‖ ^ 2 + ‖deriv φ t‖ ^ 2) ≤
        ∫ t in (0 : ℝ)..m, ‖-I * deriv φ t - normalTerm K t (φ t)‖ ^ 2 := by
  suffices h : ∀ m : ℕ, 0 < m → m ≤ n → ∃ g > 0, ∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ → Periodic φ m →
      g * ∫ t in (0 : ℝ)..m, (‖φ t‖ ^ 2 + ‖deriv φ t‖ ^ 2) ≤
        ∫ t in (0 : ℝ)..m, ‖-I * deriv φ t - normalTerm K t (φ t)‖ ^ 2 by
    choose! G hG h using h
    have h1 : ∀ᶠ g in 𝓝[>] (0 : ℝ), g > 0 ∧ ∀ m ∈ Finset.Ioc 0 n, g ≤ G m :=
      eventually_mem_nhdsWithin.and <| (Finset.eventually_all _).2 fun m hm => by
        rw [Finset.mem_Ioc] at hm
        exact mem_of_superset (Ioc_mem_nhdsGT (hG m hm.1 hm.2)) fun _ h => h.2
    obtain ⟨g, hg, h1⟩ := h1.exists
    refine ⟨g, hg, fun m h0 hm φ hφ hp => le_trans ?_ (h m h0 hm φ hφ hp)⟩
    gcongr
    · exact intervalIntegral.integral_nonneg (by positivity) fun t _ => by positivity
    · exact h1 m (Finset.mem_Ioc.2 ⟨h0, hm⟩)
  intro m h0 hm
  have hS := (isTubeStructure_pulledBack hK (c := m) (by positivity)).isSymmetricLoop
  obtain ⟨g, hg, h⟩ := exists_gap_loopOperator hS (hn m h0 hm hS)
  refine ⟨g / m ^ 2, by positivity, fun φ hφ hp => ?_⟩
  let f : loops := ⟨fun t => φ (m * t), hφ.comp (contDiff_const.mul contDiff_id), fun t => by
    dsimp only
    rw [mul_add, mul_one, hp]⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast h0
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hd (t : ℝ) : (loopDeriv f : ℝ → ℂ) t = m * deriv φ (m * t) := by
    exact (deriv_comp_mul_left (m : ℝ) φ t).trans (by simp)
  have hT (t : ℝ) : (loopOperator hS f : ℝ → ℂ) t =
      m * (-I * deriv φ (m * t) - normalTerm K (m * t) (φ (m * t))) := by
    have : deriv (f : ℝ → ℂ) t = m * deriv φ (m * t) := hd t
    rw [loopOperator_apply, this, normalTerm_pulledBack hK]
    simp [f]
    ring
  have hI (F : ℝ → ℝ) : ∫ t in (0 : ℝ)..1, F (m * t) = (m : ℝ)⁻¹ * ∫ t in (0 : ℝ)..m, F t := by
    simpa using intervalIntegral.integral_comp_mul_left F hm0 (a := 0) (b := 1)
  have h1 := h f
  rw [norm_sq_eq_integral, norm_sq_eq_integral, norm_sq_eq_integral] at h1
  simp only [hd, hT, norm_mul, mul_pow, norm_natCast, intervalIntegral.integral_const_mul] at h1
  have h2 := hI fun t => ‖φ t‖ ^ 2
  have h3 := hI fun t => ‖deriv φ t‖ ^ 2
  have h4 := hI fun t => ‖-I * deriv φ t - normalTerm K t (φ t)‖ ^ 2
  have hφ' : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  rw [show (∫ t in (0 : ℝ)..1, ‖(f : ℝ → ℂ) t‖ ^ 2) = _ from h2, h3, h4] at h1
  have hc (ψ : ℝ → ℂ) (hψ : Continuous ψ) :
      IntervalIntegrable (fun t => ‖ψ t‖ ^ 2) volume 0 m := (hψ.norm.pow 2).intervalIntegrable ..
  rw [intervalIntegral.integral_add (hc φ hφ.continuous) (hc _ hφ')]
  have h5 : 0 ≤ ∫ t in (0 : ℝ)..m, ‖deriv φ t‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by positivity) fun t _ => by positivity
  set X := ∫ t in (0 : ℝ)..m, ‖φ t‖ ^ 2
  set Y := ∫ t in (0 : ℝ)..m, ‖deriv φ t‖ ^ 2
  set Z := ∫ t in (0 : ℝ)..m, ‖-I * deriv φ t - normalTerm K t (φ t)‖ ^ 2
  have h6 : g * (X / m ^ 2 + Y) ≤ Z := by
    refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ (h1.trans_eq ?_)) (zero_lt_one.trans_le hm1)
    · field_simp
    · field_simp
  have h7 : Y / m ^ 2 ≤ Y := div_le_self h5 (one_le_pow₀ hm1)
  calc g / m ^ 2 * (X + Y) = g * (X / m ^ 2 + Y / m ^ 2) := by ring
    _ ≤ g * (X / m ^ 2 + Y) := by gcongr
    _ ≤ Z := h6

/-- Different functions that are permuted by the translation by one have periods at most their
number. -/
theorem exists_periodic {n : ℕ} {φ : Fin n → ℝ → ℂ} (hc : ∀ i, Continuous (φ i))
    (hi : ∀ t, Injective fun i => φ i t) (hp : ∀ i t, ∃ j, φ i (t + 1) = φ j t) (i : Fin n) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ Periodic (φ i) m := by
  choose σ hσ using hp
  have h1 (i : Fin n) (t : ℝ) : φ i (t + 1) = φ (σ i 0) t := by
    have : Continuous (σ i) := by
      refine continuous_iff_isClosed.2 fun s _ => ?_
      have : σ i ⁻¹' s = ⋃ j ∈ s, {t | φ i (t + 1) = φ j t} := by
        ext t
        simp [hσ, (hi t).eq_iff]
      rw [this]
      exact s.toFinite.isClosed_biUnion fun j _ => isClosed_eq (by fun_prop) (hc j)
    rw [hσ, PreconnectedSpace.constant inferInstance this]
  have h2 (k : ℕ) (t : ℝ) : φ i (t + k) = φ ((fun i => σ i 0)^[k] i) t := by
    induction k generalizing t with
    | zero => simp
    | succ k ih => rw [iterate_succ_apply', ← h1, ← ih, Nat.cast_add_one, add_assoc, add_comm 1]
  obtain ⟨k, l, hkl, h3⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (n + 1) => (fun i => σ i 0)^[k] i) (by simp)
  wlog h : k < l generalizing k l
  · exact this l k hkl.symm h3.symm (hkl.lt_or_gt.resolve_left h)
  refine ⟨l - k, by omega, by omega, fun t => ?_⟩
  have h4 := (h2 l (t - k)).trans ((congr_fun (congr_arg φ h3.symm) _).trans (h2 k (t - k)).symm)
  rw [sub_add_cancel] at h4
  rw [← h4, Nat.cast_sub (by omega)]
  ring_nf

/-- The slices of a function with several values at a height without singular points. -/
theorem IsSheeted.exists_slices {s₀ : ℝ} {n : ℕ} {y : ℝ × ℝ → Fin n → ℂ}
    {y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ} (h : IsSheeted K s₀ y y') {s : ℝ} (hs : s₀ < s)
    (hi : ∀ t, Injective (y (s, t))) : ∃ φ : Fin n → ℝ → ℂ, (∀ i, ContDiff ℝ ∞ (φ i)) ∧
      ∀ t, ∃ σ : Equiv.Perm (Fin n), ∀ i,
        y (s, t) (σ i) = φ i t ∧ y' (s, t) (σ i) (0, 1) = deriv (φ i) t := by
  have h1 : ∀ᶠ s' in 𝓝 s, ∀ t ∈ Icc (0 : ℝ) 1, Injective (y (s', t)) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
      (eventually_nhdsWithin_iff.1 (h.eventually_injective (s, t) hs)).mono fun x hx => by
        obtain rfl | h := eq_or_ne x (s, t)
        exacts [hi t, hx h]
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (lt_mem_nhds hs))
  have hU : IsOpen (Metric.ball s ε ×ˢ (univ : Set ℝ)) := Metric.isOpen_ball.prod isOpen_univ
  obtain ⟨f, hf, hσ⟩ := h.exists_sheets_of_convex hU ((convex_ball s ε).prod convex_univ)
    fun x hx => ⟨(h2 _ hx.1).2, by
      obtain ⟨t, ht, hxt⟩ := Periodic.exists_mem_Ico₀ (f := fun t => y (x.1, t))
        (fun t => (h.map_add_one x.1 t).1) one_pos x.2
      exact hxt ▸ (h2 _ hx.1).1 t (Ico_subset_Icc_self ht)⟩
  have hs' (t : ℝ) : (s, t) ∈ Metric.ball s ε ×ˢ (univ : Set ℝ) :=
    ⟨Metric.mem_ball_self hε, mem_univ t⟩
  have hfd (i : Fin n) (t : ℝ) : ContDiffAt ℝ ∞ (f i) (s, t) :=
    (hf i).contDiffAt (hU.mem_nhds (hs' t))
  refine ⟨fun i t => f i (s, t), fun i => contDiff_iff_contDiffAt.2 fun t =>
    (hfd i t).comp t (by fun_prop), fun t => (hσ _ (hs' t)).imp fun σ hσ i => ⟨(hσ i).1, ?_⟩⟩
  rw [(hσ i).2]
  exact (((hfd i t).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))).deriv.symm

/-- **The gap** of the operator of the orbit on the slices of a function with several values. -/
theorem exists_gap (hK : IsTubeStructure K) (n : ℕ) (hn : IsNondegenerateTube n K) : ∃ g > 0,
    ∀ (s₀ : ℝ) (y : ℝ × ℝ → Fin n → ℂ) (y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ), IsSheeted K s₀ y y' →
      ∀ s, s₀ < s → (∀ t, Injective (y (s, t))) →
        g * ∫ t in (0 : ℝ)..1, ∑ i, (‖y (s, t) i‖ ^ 2 + ‖y' (s, t) i (0, 1)‖ ^ 2) ≤
          ∫ t in (0 : ℝ)..1, ∑ i, ‖-I * y' (s, t) i (0, 1) - normalTerm K t (y (s, t) i)‖ ^ 2 := by
  obtain ⟨g, hg, h⟩ := exists_gap_of_periodic hK hn
  refine ⟨g, hg, fun s₀ y y' hy s hs hi => ?_⟩
  obtain ⟨φ, hφ, hσ⟩ := hy.exists_slices hs hi
  have hsum (F : ℝ → ℂ → ℂ → ℝ) (t : ℝ) :
      ∑ i, F t (y (s, t) i) (y' (s, t) i (0, 1)) = ∑ i, F t (φ i t) (deriv (φ i) t) := by
    obtain ⟨σ, hσ⟩ := hσ t
    rw [← Equiv.sum_comp σ]
    simp only [hσ]
  have hper (i : Fin n) : ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ Periodic (φ i) m := by
    refine exists_periodic (fun i => (hφ i).continuous) (fun t i j hij => ?_) (fun i t => ?_) i
    · obtain ⟨σ, hσ⟩ := hσ t
      refine σ.injective (hi t ?_)
      rw [(hσ i).1, (hσ j).1]
      exact hij
    · obtain ⟨σ, hσ₁⟩ := hσ (t + 1)
      obtain ⟨τ, hτ⟩ := hσ t
      exact ⟨τ.symm (σ i), by
        rw [← (hσ₁ i).1, (hy.map_add_one s t).1, ← (hτ _).1, τ.apply_symm_apply]⟩
  choose m hm0 hmn hmp using hper
  have hN {F : ℝ → ℝ} (hF : Continuous F) {k : ℕ} (hk0 : 0 < k) (hk : k ∣ n.factorial)
      (hp : Periodic F k) :
      ∫ t in (0 : ℝ)..n.factorial, F t = n.factorial / k * ∫ t in (0 : ℝ)..k, F t := by
    obtain ⟨q, hq⟩ := hk
    have := hp.intervalIntegral_add_zsmul_eq q 0 fun a b => hF.intervalIntegrable a b
    have hk' : (k : ℝ) ≠ 0 := by positivity
    simp only [zero_add, natCast_zsmul, nsmul_eq_mul] at this
    rw [hq, Nat.cast_mul, mul_div_cancel_left₀ _ hk', ← this, mul_comm]
  have key (F : ℝ → ℂ → ℂ → ℝ) (hF : Continuous fun p : ℝ × ℂ × ℂ => F p.1 p.2.1 p.2.2)
      (hFp : Periodic F 1) :
      n.factorial * ∫ t in (0 : ℝ)..1, ∑ i, F t (y (s, t) i) (y' (s, t) i (0, 1)) =
        ∑ i, n.factorial / m i * ∫ t in (0 : ℝ)..m i, F t (φ i t) (deriv (φ i) t) := by
    have hc (i : Fin n) : Continuous fun t => F t (φ i t) (deriv (φ i) t) :=
      hF.comp (continuous_id.prodMk ((hφ i).continuous.prodMk ((hφ i).continuous_deriv (by simp))))
    have h1 : Periodic (fun t => ∑ i, F t (y (s, t) i) (y' (s, t) i (0, 1))) (1 : ℕ) := fun t => by
      simp only [Nat.cast_one, hFp t, hy.map_add_one s t]
    rw [funext (hsum F)] at h1 ⊢
    have h2 := hN (continuous_finsetSum _ fun i _ => hc i) one_pos (one_dvd _) h1
    rw [Nat.cast_one, div_one] at h2
    rw [← h2, intervalIntegral.integral_finsetSum fun i _ => (hc i).intervalIntegrable ..]
    refine Finset.sum_congr rfl fun i _ => hN (hc i) (hm0 i) (Nat.dvd_factorial (hm0 i) (hmn i))
      fun t => ?_
    have h3 : F (t + m i) = F t := by simpa using hFp.nat_mul (m i) t
    have h4 : deriv (φ i) (t + m i) = deriv (φ i) t := by
      rw [← deriv_comp_add_const, funext (hmp i)]
    simp only [h3, h4, hmp i t]
  have h1 := key (fun _ v w => ‖v‖ ^ 2 + ‖w‖ ^ 2) (by fun_prop) fun _ => rfl
  have h2 := key (fun t v w => ‖-I * w - normalTerm K t v‖ ^ 2)
    (((continuous_const.mul continuous_snd.snd).sub ((hK.isSymmetricLoop.contDiff.continuous.comp
      continuous_fst).clm_apply continuous_snd.fst)).norm.pow 2) fun t => by
        simp only [hK.isSymmetricLoop.periodic t]
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < n.factorial by positivity)
  rw [h2, mul_left_comm, h1, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  gcongr
  exact h (m i) (hm0 i) (hmn i) (φ i) (hφ i) (hmp i)

end EmbeddedContact.Ends
