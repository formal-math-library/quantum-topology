/-
Symmetric first-order systems on the circle are solvable.
-/
import Canon.Lemmas.EmbeddedContact.Ends.LoopOperator
import Canon.Lemmas.SpectralFlow.RegularScale.Solve

/-!
# Systems of ordinary differential equations on the circle

A limit of loops that solves a linear system of first order weakly is a smooth loop. So symmetric
operators with the components `c i d/dt`, coupled by smooth loops of endomorphisms, are solvable.

## Main results

* `EmbeddedContact.Ends.exists_tendsto_of_weak_system`: weak solutions are smooth.
* `EmbeddedContact.Ends.solvableOperator_system`: **systems are solvable**.
-/

open Complex Filter Module SpectralFlow Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Ends

/-- Weak solutions of `u' = h` are near loops that converge uniformly. -/
theorem exists_uniform_limit {u h : ℕ → loops} (hu : CauchySeq u) (hh : CauchySeq h)
    (hw : ∀ v, Tendsto (fun n => ⟪u n, loopDeriv v⟫ + ⟪h n, v⟫) atTop (𝓝 0)) :
    ∃ (y : ℕ → loops) (Y : ℝ → ℂ) (b : ℕ → ℝ), Function.Periodic Y 1 ∧
      (∀ n, loopDeriv (y n) = y n - (u n - h n)) ∧ Tendsto (fun n => u n - y n) atTop (𝓝 0) ∧
      Tendsto b atTop (𝓝 0) ∧ ∀ n t, ‖(y n : ℝ → ℂ) t - Y t‖ ≤ b n := by
  choose G hG using fun h : loops => exists_loopDeriv_eq one_ne_zero (-h)
  simp only [one_smul, ← sub_eq_add_neg] at hG
  have hGs (f g : loops) : loopDeriv (G f - G g) = G f - G g - (f - g) := by
    rw [map_sub, hG, hG, sub_sub_sub_comm]
  have hp : CauchySeq fun n => u n - h n := uniformContinuous_sub.comp_cauchySeq (hu.prodMk hh)
  obtain ⟨b, -, hb, hb0⟩ := cauchySeq_iff_le_tendsto_0.1 hp
  simp only [dist_eq_norm] at hb
  have h1 (n m : ℕ) : ‖G (u n - h n) - G (u m - h m)‖ ≤ ‖(u n - h n) - (u m - h m)‖ :=
    norm_le_of_loopDeriv_eq (hGs _ _)
  have hyb (n m N : ℕ) (t : ℝ) (hn : N ≤ n) (hm : N ≤ m) :
      ‖(G (u n - h n) : ℝ → ℂ) t - (G (u m - h m) : ℝ → ℂ) t‖ ≤ 6 * b N :=
    (norm_apply_le_of_loopDeriv_eq (hGs _ _) t).trans
      (mul_le_mul_of_nonneg_left (hb n m N hn hm) (by norm_num))
  have hb6 : Tendsto (fun n => 6 * b n) atTop (𝓝 0) := by simpa using hb0.const_mul 6
  have hlim (t : ℝ) : ∃ Y, Tendsto (fun n => (G (u n - h n) : ℝ → ℂ) t) atTop (𝓝 Y) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0 _
      (fun n m N hn hm => (dist_eq_norm _ _).trans_le (hyb n m N t hn hm)) hb6)
  choose Y hY using hlim
  refine ⟨fun n => G (u n - h n), Y, _, fun t => ?_, fun n => hG _, ?_, hb6, fun n t => ?_⟩
  · exact tendsto_nhds_unique (hY (t + 1)) ((hY t).congr fun n => (periodic_loop _ t).symm)
  · refine tendsto_zero_of_inner (uniformContinuous_sub.comp_cauchySeq (hu.prodMk ?_)) fun g => ?_
    · refine cauchySeq_of_le_tendsto_0 b (fun n m N hn hm => ?_) hb0
      rw [dist_eq_norm]
      exact (h1 n m).trans (hb n m N hn hm)
    · obtain ⟨v, hv⟩ := exists_loopDeriv_eq (neg_ne_zero.2 one_ne_zero) g
      refine (hw v).congr fun n => ?_
      have h2 := inner_loopDeriv (G (u n - h n)) v
      have h3 : g = loopDeriv v + v := by
        rw [hv, neg_one_smul]
        abel
      rw [hG, inner_sub_left, inner_sub_left] at h2
      rw [h3, inner_sub_left, inner_add_right, inner_add_right]
      linarith
  · exact le_of_tendsto (tendsto_const_nhds.sub (hY t)).norm
      ((eventually_ge_atTop n).mono fun m hm => hyb n m n t le_rfl hm)

/-- If `h` converges uniformly, the limit of weak solutions of `u' = h` is differentiable. -/
theorem hasDerivAt_of_uniform_limit {u h y k : ℕ → loops} {Y K : ℝ → ℂ} {b c : ℕ → ℝ}
    (hy : ∀ n, loopDeriv (y n) = y n - (u n - h n)) (huy : Tendsto (fun n => u n - y n) atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 0)) (hyY : ∀ n t, ‖(y n : ℝ → ℂ) t - Y t‖ ≤ b n)
    (hhk : Tendsto (fun n => h n - k n) atTop (𝓝 0)) (hc : Tendsto c atTop (𝓝 0))
    (hkK : ∀ n t, ‖(k n : ℝ → ℂ) t - K t‖ ≤ c n) (t : ℝ) : HasDerivAt Y (K t) t := by
  choose x hx using fun n => exists_loopDeriv_eq one_ne_zero (k n - y n)
  have hxy (n : ℕ) (t : ℝ) : ‖(x n : ℝ → ℂ) t - (y n : ℝ → ℂ) t‖ ≤
      6 * ‖h n - k n - (u n - y n)‖ := by
    refine norm_apply_le_of_loopDeriv_eq (y := x n - y n) ?_ t
    rw [map_sub, hx, hy, one_smul]
    abel
  have hd : Tendsto (fun n => 6 * ‖h n - k n - (u n - y n)‖) atTop (𝓝 0) := by
    simpa using (hhk.sub huy).norm.const_mul 6
  have hxd (n : ℕ) (t : ℝ) : HasDerivAt (x n : ℝ → ℂ)
      ((x n : ℝ → ℂ) t - (y n : ℝ → ℂ) t + (k n : ℝ → ℂ) t) t := by
    have h1 := hasDerivAt_loop (x n) t
    rw [hx, one_smul] at h1
    convert h1 using 1
    change _ = (x n : ℝ → ℂ) t + ((k n : ℝ → ℂ) t - (y n : ℝ → ℂ) t)
    ring
  refine hasDerivAt_of_tendstoUniformly (l := atTop) (f := fun n => (x n : ℝ → ℂ))
    (Metric.tendstoUniformly_iff.2 fun ε hε => ?_) (Eventually.of_forall hxd) (fun t => ?_) t
  · have h0 := hd.add hc
    rw [add_zero] at h0
    filter_upwards [h0.eventually_lt_const hε] with n hn t
    rw [dist_comm, dist_eq_norm, add_sub_assoc]
    exact ((norm_add_le _ _).trans (add_le_add (hxy n t) (hkK n t))).trans_lt hn
  · have h1 := (squeeze_zero_norm (fun n => hxy n t) hd).add
      (squeeze_zero_norm (fun n => hyY n t) hb)
    simpa using h1.add_const (Y t)

variable {σ : Type*} [Fintype σ]

/-- **Weak solutions of linear systems** that are limits of loops are loops. -/
theorem exists_tendsto_of_weak_system {A : σ → σ → ℝ → ℂ →L[ℝ] ℂ}
    (hA : ∀ s s', ContDiff ℝ ∞ (A s s')) (hp : ∀ s s', Function.Periodic (A s s') 1)
    {g : σ → loops} {u : σ → ℕ → loops} (hu : ∀ s, CauchySeq (u s))
    (hw : ∀ s v, Tendsto (fun n => ⟪u s n, loopDeriv v⟫ +
      ⟪∑ s', loopProd (hA s s') (hp s s') (u s' n) + g s, v⟫) atTop (𝓝 0)) (s : σ) :
    ∃ a, Tendsto (u s) atTop (𝓝 a) := by
  choose B hB using fun s s' => exists_norm_le_of_periodic (hA s s').continuous (hp s s')
  let Φ (s : σ) : (σ → loops) →L[ℝ] loops := ∑ s', ((loopProd (hA s s') (hp s s')).mkContinuous
    (B s s') (norm_loopProd_le _ _ (hB s s'))).comp (.proj s')
  have hΦ (s : σ) (x : σ → loops) : Φ s x = ∑ s', loopProd (hA s s') (hp s s') (x s') := by
    simp [Φ]
  have hu' : CauchySeq fun n s => u s n := (cauchy_pi_iff' _).2 hu
  have hh (s : σ) : CauchySeq fun n => ∑ s', loopProd (hA s s') (hp s s') (u s' n) + g s := by
    simp only [← hΦ s]
    exact ((Φ s).uniformContinuous.add uniformContinuous_const).comp_cauchySeq hu'
  choose y Y b hYp hy huy hb hyY using fun s => exists_uniform_limit (hu s) (hh s) (hw s)
  have hY (s : σ) (t : ℝ) : HasDerivAt (Y s) (∑ s', A s s' t (Y s' t) + (g s : ℝ → ℂ) t) t := by
    refine hasDerivAt_of_uniform_limit (c := fun n => ∑ s', B s s' * b s' n)
      (k := fun n => ∑ s', loopProd (hA s s') (hp s s') (y s' n) + g s)
      (K := fun t => ∑ s', A s s' t (Y s' t) + (g s : ℝ → ℂ) t) (hy s) (huy s) (hb s) (hyY s) ?_ ?_
      (fun n t => ?_) t
    · have h1 := ((Φ s).continuous.tendsto 0).comp (tendsto_pi_nhds.2 huy)
      rw [map_zero] at h1
      refine h1.congr fun n => ?_
      rw [add_sub_add_right_eq_sub, Function.comp_apply, hΦ, ← Finset.sum_sub_distrib]
      simp only [map_sub]
    · have h1 := tendsto_finsetSum Finset.univ fun s' _ => (hb s').const_mul (B s s')
      simpa using h1
    · have h1 : ((∑ s', loopProd (hA s s') (hp s s') (y s' n) + g s : loops) : ℝ → ℂ) t -
          (∑ s', A s s' t (Y s' t) + (g s : ℝ → ℂ) t) =
            ∑ s', A s s' t ((y s' n : ℝ → ℂ) t - Y s' t) := by
        simp only [map_sub, Finset.sum_sub_distrib, Submodule.coe_add, Submodule.coe_sum,
          Pi.add_apply, Finset.sum_apply, add_sub_add_right_eq_sub]
        rfl
      rw [h1]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s' _ => ?_)
      exact ((A s s' t).le_opNorm _).trans (mul_le_mul (hB s s' t) (hyY s' n t) (norm_nonneg _)
        ((norm_nonneg _).trans (hB s s' t)))
  have hYs (n : ℕ) : ∀ s, ContDiff ℝ n (Y s) := by
    induction n with
    | zero =>
      exact fun s => contDiff_zero.2
        (continuous_iff_continuousAt.2 fun t => (hY s t).continuousAt)
    | succ n ih =>
      refine fun s => (contDiff_succ_iff_deriv (n := n)).2 ⟨fun t => (hY s t).differentiableAt,
        fun h => by simp at h, ?_⟩
      rw [funext fun t => (hY s t).deriv]
      exact (ContDiff.sum fun s' _ => (contDiff_infty.1 (hA s s') n).clm_apply (ih s')).add
        (contDiff_infty.1 (contDiff_loop (g s)) n)
  refine ⟨⟨Y s, contDiff_infty.2 fun n => hYs n s, hYp s⟩, tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (by simpa using (huy s).norm.add (hb s)))⟩
  rw [← sub_add_sub_cancel _ (y s n)]
  exact (norm_add_le _ _).trans (add_le_add_right (norm_le_of_forall_le (hyY s n)) _)

/-- **Symmetric systems on the circle are solvable.** -/
theorem solvableOperator_system {c : σ → ℝ}
    (hc : ∀ s, c s ≠ 0) {A : σ → σ → ℝ → ℂ →L[ℝ] ℂ} (hA : ∀ s s', ContDiff ℝ ∞ (A s s'))
    (hp : ∀ s s', Function.Periodic (A s s') 1)
    (hs : ∀ s s' t v w, ⟪A s s' t v, w⟫ = ⟪v, A s' s t w⟫) {E : End ℝ (PiLp 2 fun _ : σ => loops)}
    (hE : ∀ b s t, (E b s : ℝ → ℂ) t =
      c s * I * deriv (b s : ℝ → ℂ) t + ∑ s', A s s' t ((b s' : ℝ → ℂ) t)) :
    SolvableOperator E := by
  classical
  have hE' (b : PiLp 2 fun _ : σ => loops) (s : σ) : E b s =
      c s • loopI (loopDeriv (b s)) + ∑ s', loopProd (hA s s') (hp s s') (b s') := by
    refine Subtype.ext (funext fun t => (hE b s t).trans ?_)
    simp only [Submodule.coe_add, Submodule.coe_sum, Pi.add_apply, Finset.sum_apply]
    rw [mul_assoc]
    rfl
  have hsymm : E.IsSymmetric := fun b b' => by
    simp only [PiLp.inner_apply, hE', inner_add_left, inner_add_right, sum_inner, inner_sum,
      Finset.sum_add_distrib, real_inner_smul_left, real_inner_smul_right]
    rw [Finset.sum_comm]
    refine congrArg₂ _ (Finset.sum_congr rfl fun s _ => ?_) (Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun s' _ => inner_loopProd _ _ (hA s s') (hp s s') (hs s' s) _ _)
    rw [inner_loopI, inner_loopDeriv, neg_neg, loopDeriv_loopI]
  have hinner (x : PiLp 2 fun _ : σ => loops) (s : σ) (v : loops) :
      ⟪x, PiLp.single 2 s v⟫ = ⟪x s, v⟫ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single s (fun s' _ h => by
      rw [PiLp.single_eq_of_ne 2 h, inner_zero_right]) (by simp), PiLp.single_eq_same]
  have hsource (μ : ℝ) (f : PiLp 2 fun _ : σ => loops) (u : ℕ → PiLp 2 fun _ : σ => loops)
      (hu : CauchySeq u) (hw : ∀ v, Tendsto (fun n => ⟪u n, E v - μ • v⟫) atTop (𝓝 ⟪f, v⟫)) :
      ∃ a, Tendsto u atTop (𝓝 a) := by
    let A' (s s' : σ) (t : ℝ) : ℂ →L[ℝ] ℂ := (c s)⁻¹ •
      (A s s' t - if s = s' then μ • .id ℝ ℂ else 0).comp (I • .id ℝ ℂ)
    have hA' (s s' : σ) : ContDiff ℝ ∞ (A' s s') :=
      (((hA s s').sub contDiff_const).clm_comp contDiff_const).const_smul _
    have hp' (s s' : σ) : Function.Periodic (A' s s') 1 := fun t => by
      simp only [A', hp s s' t]
    have hAI (n : ℕ) (s s' : σ) : loopProd (hA' s s') (hp' s s') (loopI (u n s')) =
        (c s)⁻¹ • ((if s = s' then μ • u n s' else 0) - loopProd (hA s s') (hp s s') (u n s')) := by
      refine Subtype.ext (funext fun t => ?_)
      have h1 : I * (I * (u n s' : ℝ → ℂ) t) = -(u n s' : ℝ → ℂ) t := by
        rw [← mul_assoc, I_mul_I, neg_one_mul]
      change (c s)⁻¹ • (A s s' t (I * (I * (u n s' : ℝ → ℂ) t)) -
        (if s = s' then μ • .id ℝ ℂ else 0 : ℂ →L[ℝ] ℂ) (I * (I * (u n s' : ℝ → ℂ) t))) = (c s)⁻¹ •
          (((if s = s' then μ • u n s' else 0 : loops) : ℝ → ℂ) t - A s s' t ((u n s' : ℝ → ℂ) t))
      rw [h1, map_neg, map_neg, neg_sub_neg]
      split_ifs <;> rfl
    have hweak (s : σ) (v : loops) : Tendsto (fun n => ⟪loopI (u n s), loopDeriv v⟫ +
        ⟪∑ s', loopProd (hA' s s') (hp' s s') (loopI (u n s')) + (c s)⁻¹ • f s, v⟫)
          atTop (𝓝 0) := by
      have h1 := ((hw (PiLp.single 2 s v)).sub_const ⟪f, PiLp.single 2 s v⟫).const_mul (-(c s)⁻¹)
      rw [sub_self, mul_zero] at h1
      refine h1.congr fun n => ?_
      rw [inner_sub_right, ← hsymm, real_inner_smul_right, hinner, hinner, hinner, hE']
      simp only [hAI]
      rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ s),
        inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, inner_sub_left, real_inner_smul_left, ← loopDeriv_loopI,
        inner_loopDeriv]
      have := hc s
      field_simp
      ring
    have hI : Isometry loopI := (⟨loopI, norm_loopI⟩ : loops →ₗᵢ[ℝ] loops).isometry
    have hcauchy (s : σ) : CauchySeq fun n => loopI (u n s) := hI.uniformContinuous.comp_cauchySeq
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : σ => loops) s).uniformContinuous.comp_cauchySeq hu)
    choose a ha using exists_tendsto_of_weak_system hA' hp' hcauchy hweak
    refine ⟨WithLp.toLp 2 fun s => -loopI (a s), ((PiLp.continuous_toLp 2 _).tendsto _).comp
      (tendsto_pi_nhds.2 fun s => ((hI.continuous.tendsto _).comp (ha s)).neg) |>.congr fun n => ?_⟩
    simp only [Function.comp_apply, loopI_loopI, neg_neg]
  refine ⟨⟨hsymm, fun C u hu hu' => ?_, fun μ u hu hw => hsource μ 0 u hu ?_⟩, hsource⟩
  · have hd (s : σ) : ∃ D, ∀ n, ‖loopDeriv (u n s)‖ ≤ D := by
      choose B hB0 hB using fun s' => exists_norm_loopProd_le (hA s s') (hp s s')
      refine ⟨|(c s)⁻¹| * (C + ∑ s', B s' * C), fun n => ?_⟩
      have h1 : loopI (loopDeriv (u n s)) =
          (c s)⁻¹ • (E (u n) s - ∑ s', loopProd (hA s s') (hp s s') (u n s')) := by
        rw [hE', add_sub_cancel_right, inv_smul_smul₀ (hc s)]
      rw [← norm_loopI, h1, norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
        ((PiLp.norm_apply_le _ s).trans (hu' n)) ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun s' _ => (hB s' _).trans ?_)))) (abs_nonneg _)
      exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le _ s').trans (hu n)) (hB0 s')
    choose D hD using hd
    have key (F : Finset σ) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ s ∈ F, CauchySeq fun n => u (φ n) s := by
      induction F using Finset.induction_on with
      | empty => exact ⟨id, strictMono_id, by simp⟩
      | insert s F _ ih =>
        obtain ⟨φ, hφ, h1⟩ := ih
        obtain ⟨ψ, hψ, h2⟩ := exists_cauchySeq_subseq (u := fun n => u (φ n) s) (C := max C (D s))
          (fun n => ((PiLp.norm_apply_le _ s).trans (hu _)).trans (le_max_left _ _))
          (fun n => (hD s _).trans (le_max_right _ _))
        refine ⟨φ ∘ ψ, hφ.comp hψ, fun s' hs' => ?_⟩
        rcases Finset.mem_insert.1 hs' with rfl | hs'
        · exact h2
        · exact (h1 s' hs').comp_tendsto hψ.tendsto_atTop
    obtain ⟨φ, hφ, h1⟩ := key Finset.univ
    refine ⟨φ, hφ, (PiLp.uniformContinuous_toLp 2 _).comp_cauchySeq (u := fun n s => u (φ n) s)
      ((cauchy_pi_iff' _).2 fun s => h1 s (Finset.mem_univ s))⟩
  · simpa using hw

end EmbeddedContact.Ends
