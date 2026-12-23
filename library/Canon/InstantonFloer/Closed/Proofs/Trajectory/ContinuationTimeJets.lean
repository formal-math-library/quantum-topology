/-
The derivatives in time of a solution of the equation of moving frames and gradients from its
derivatives along the frame.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.CoefficientPath
import Canon.InstantonFloer.Closed.Proofs.Generic.Linearise
import Canon.InstantonFloer.Closed.Proofs.Trajectory.GradientPath
import Canon.InstantonFloer.Closed.Proofs.Trajectory.TimeJets
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.CoefficientSmooth
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PathComponents
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.RotatedJets
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.ContinuationFlowField
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeJets
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyNoBreaking
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The jets in time of a solution of moving frames and gradients

The field of a path of frames and gradients in the first frame is that of a flow line under
matrices that move with time.  These are constant outside a compact interval, so they enter by the
rule of Leibniz.  The gradients see the time through two smooth paths of perturbations, each near
its polynomial of Taylor in the norm, and the path through its polynomial of Taylor, on which each
of them is a smooth family: so a derivative of order `j + 1` in time is bounded by those up to the
order `j`, uniformly in the time and in the paths of perturbations with the same bounds.

## Main results

* `FarTopology.InstantonClosed.exists_gradient_element_model`: a gradient with moving
  perturbation along a path, to a given order at a time.
* `FarTopology.InstantonClosed.exists_norm_componentsIterate_le`: the derivatives of all orders
  at a time from the norms of all orders of the slice.
* `FarTopology.InstantonClosed.exists_isMovingGradient_baseGradient`: interpolating data.
-/

open Set Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion Nat Matrix

noncomputable section

namespace FarTopology.InstantonClosed

section Functions

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivatives of a function that is constant before `0` and after `1` are taken on a compact
interval. -/
theorem iteratedDeriv_eq_clamp {g : ℝ → V} (h₀ : ∀ t ≤ 0, g t = g 0) (h₁ : ∀ t, 1 ≤ t → g t = g 1)
    (k : ℕ) (t : ℝ) :
    _root_.iteratedDeriv k g t = _root_.iteratedDeriv k g (max (-1) (min t 2)) := by
  have key : ∀ s s' c, g =ᶠ[𝓝 s] (fun _ => c) → g =ᶠ[𝓝 s'] (fun _ => c) →
      _root_.iteratedDeriv k g s = _root_.iteratedDeriv k g s' := fun s s' c hs hs' => by
    rw [hs.iteratedDeriv_eq, hs'.iteratedDeriv_eq]
    simp [iteratedDeriv_const]
  have hl : ∀ s < 0, g =ᶠ[𝓝 s] fun _ => g 0 := fun s hs =>
    mem_of_superset (Iio_mem_nhds hs) fun r hr => h₀ r (mem_Iio.1 hr).le
  have hr : ∀ s, 1 < s → g =ᶠ[𝓝 s] fun _ => g 1 := fun s hs =>
    mem_of_superset (Ioi_mem_nhds hs) fun r hr => h₁ r (mem_Ioi.1 hr).le
  rcases lt_or_ge t (-1) with h | h
  · rw [min_eq_left (by linarith), max_eq_left h.le]
    exact key _ _ _ (hl t (by linarith)) (hl _ (by norm_num))
  rcases le_or_gt t 2 with h' | h'
  · rw [min_eq_left h', max_eq_right h]
  · rw [min_eq_right h'.le, max_eq_right (by norm_num)]
    exact key _ _ _ (hr t (by linarith)) (hr 2 (by norm_num))

/-- A smooth function of a power `j + 1` near a point on one side has no derivative of order at
most `j` there. -/
theorem iteratedDeriv_eq_zero_of_le_pow {δ : ℝ → V} (hδ : ContDiff ℝ ∞ δ) {t₀ E : ℝ} {j : ℕ}
    (h : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ‖δ (t₀ + τ)‖ ≤ E * τ ^ (j + 1)) :
    ∀ k ≤ j, _root_.iteratedDeriv k δ t₀ = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    obtain ⟨H, hH⟩ := (isCompact_Icc (a := t₀) (b := t₀ + 1)).exists_bound_of_continuousOn
      (hδ.continuous_iteratedDeriv (k + 1) (by exact_mod_cast le_top)).continuousOn
    have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
        (k ! : ℝ)⁻¹ * ‖_root_.iteratedDeriv k δ t₀‖ ≤ (|E| + |H|) * τ := by
      filter_upwards [h, self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one (α := ℝ)))] with τ hτ hpos hlt
      replace hpos : 0 < τ := hpos
      replace hlt : τ < 1 := hlt
      have hT := norm_sub_taylor_le hδ (fun s hs => (hH s hs).trans (le_abs_self H))
        (τ := τ) ⟨hpos.le, hlt.le⟩
      rw [Finset.sum_eq_single_of_mem k (Finset.self_mem_range_succ k)
        fun l hl hne => by
          rw [ih l (by have := Finset.mem_range.1 hl; omega)
            (by have := Finset.mem_range.1 hl; omega), smul_zero]] at hT
      have hn : ‖((k ! : ℝ)⁻¹ * τ ^ k) • _root_.iteratedDeriv k δ t₀‖ ≤
          (|E| + |H|) * τ ^ (k + 1) := by
        refine (norm_le_norm_add_norm_sub (δ (t₀ + τ)) _).trans ?_
        rw [add_mul]
        exact add_le_add (hτ.trans (mul_le_mul (le_abs_self E)
          (pow_le_pow_of_le_one hpos.le hlt.le (by omega)) (by positivity) (abs_nonneg E))) hT
      rw [norm_smul, Real.norm_of_nonneg (by positivity), pow_succ', ← mul_assoc,
        mul_right_comm] at hn
      exact le_of_mul_le_mul_right hn (pow_pos hpos k)
    have h0 : (k ! : ℝ)⁻¹ * ‖_root_.iteratedDeriv k δ t₀‖ ≤ 0 := by
      have := ((continuous_const_mul (|E| + |H|)).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rw [mul_zero] at this
      exact ge_of_tendsto this hev
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h0 (by positivity))

end Functions

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}

section Matrices

variable (e : OrientedFrame o) {S : ℝ → ℝ → M → Matrix (Fin 3) (Fin 3) ℝ}
  (hS : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun p : (ℝ × ℝ) × M => S p.1.1 p.1.2 p.2 a b)
  {J : Set ℝ} (hJ : IsCompact J) {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
  (hSR : ∀ σ ∈ J, ∀ t, S σ t = S σ (max (-R₀) (min R₀ t)))
include hS hJ hR₀ hSR

/-- The derivatives in time and along the frame of the velocities of a path under matrices that
are constant outside a compact interval. -/
theorem exists_hasCBound_velocity_matForm (n j : ℕ) (R : ℝ) : ∃ C : ℝ,
    ∀ σ ∈ J, ∀ Z : ℝ → Form M, IsSmoothPath Z → ∀ t : ℝ,
      (∀ i ≤ j, HasCBound e n R (formVelocity^[i] Z t)) →
      ∀ i ≤ j, HasCBound e n C (formVelocity^[i] (fun s => matForm (S σ s) (Z s)) t) := by
  choose C hC0 hC using fun i =>
    exists_norm_iteratedDeriv_velocity_matForm_le e hJ
      (isCompact_Icc (a := -(R₀ + 1)) (b := R₀ + 1)) n i S hS
  refine ⟨∑ i ∈ Finset.range (j + 1), C i * |R|, fun σ hσ Z hZ t hR i hi u hu a x => ?_⟩
  set c := max (-(R₀ + 1)) (min t (R₀ + 1))
  set Z' := fun s => Z (s + (t - c))
  have hZ' : IsSmoothPath Z' := fun b => (hZ b).comp
    (((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hv : ∀ k b y, formVelocity^[k] Z' c b y = formVelocity^[k] Z t b y := fun k b y => by
    simp only [iterate_formVelocity_apply, iterate_familyTimeDeriv_apply, Z']
    rw [congrFun (iteratedDeriv_comp_add_const k (fun s => Z s b y) (t - c)) c,
      add_sub_cancel]
  have hlo : ∀ r ≤ -R₀, S σ r = S σ (-R₀) := fun r hr => by
    rw [hSR σ hσ r, max_eq_left ((min_le_right _ _).trans hr)]
  have hhi : ∀ r, R₀ ≤ r → S σ r = S σ R₀ := fun r hr => by
    rw [hSR σ hσ r, min_eq_left hr, max_eq_right (by linarith)]
  have hev : ∀ᶠ r in 𝓝 c, S σ (r + (t - c)) = S σ r := by
    rcases lt_or_ge t (-(R₀ + 1)) with h | h
    · have hc : c = -(R₀ + 1) := by
        simp only [c]; rw [min_eq_left (by linarith), max_eq_left h.le]
      filter_upwards [Iio_mem_nhds (show c < -R₀ by linarith)] with r hr
      rw [mem_Iio] at hr
      rw [hlo r hr.le, hlo (r + (t - c)) (by linarith)]
    rcases le_or_gt t (R₀ + 1) with h' | h'
    · have hc : c = t := by simp only [c]; rw [min_eq_left h', max_eq_right h]
      exact .of_forall fun r => by rw [hc, sub_self, add_zero]
    · have hc : c = R₀ + 1 := by
        simp only [c]; rw [min_eq_right h'.le, max_eq_right (by linarith)]
      filter_upwards [Ioi_mem_nhds (show R₀ < c by linarith)] with r hr
      rw [mem_Ioi] at hr
      rw [hhi r hr.le, hhi (r + (t - c)) (by linarith)]
  have heq : formVelocity^[i] (fun s => matForm (S σ s) (Z' s)) c a =
      formVelocity^[i] (fun s => matForm (S σ s) (Z s)) t a := funext fun y => by
    simp only [iterate_formVelocity_apply, iterate_familyTimeDeriv_apply]
    rw [Filter.EventuallyEq.iteratedDeriv_eq i
      (g := fun r => matForm (S σ (r + (t - c))) (Z (r + (t - c))) a y)
      (hev.mono fun r hr => by simp only [Z', hr]),
      congrFun (iteratedDeriv_comp_add_const i (fun s => matForm (S σ s) (Z s) a y) (t - c)) c,
      add_sub_cancel]
  rw [← heq]
  refine (hC i σ hσ Z' hZ' c ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩ |R|
    (fun k hk v hv' b y => ?_) u hu a x).trans (Finset.single_le_sum (f := fun i => C i * |R|)
      (fun i _ => mul_nonneg (hC0 i) (abs_nonneg R)) (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
  rw [show formVelocity^[k] Z' c b = formVelocity^[k] Z t b from funext (hv k b)]
  exact (hR k (hk.trans hi) v hv' b y).trans (le_abs_self R)

end Matrices

variable [MeasurableSpace M] [BorelSpace M] {e e₁ : OrientedFrame o} (P : PerturbationFamily e₁)

/-- Along words of another frame the gradient under a field of matrices is the series of the
gradients under it. -/
theorem iteratedDeriv_matForm_gradient_eq_tsum {T : M → Matrix (Fin 3) (Fin 3) ℝ}
    (hT : ∀ a b, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => T x a b) (ρ : P.Element) {A : Form M}
    (hA : IsConnection A) (w : List (Fin 3)) (a : Fin 3) (x : M) :
    Summable (fun i => ρ.1 i • e.iteratedDeriv w (matForm T (P.grad i A) a) x) ∧
      e.iteratedDeriv w (matForm T (P.gradient ρ A) a) x =
        ∑' i, ρ.1 i • e.iteratedDeriv w (matForm T (P.grad i A) a) x := by
  have hsm : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (matForm T (P.grad i A) a) := fun i =>
    contMDiff_finsetSum fun b _ => (hT a b).smul ((P.isGradient i A hA).1 b).1
  have heq : ∀ i (u : List (Fin 3)) y, e.iteratedDeriv u (ρ.1 i • matForm T (P.grad i A) a) y =
      ρ.1 i • e.iteratedDeriv u (matForm T (P.grad i A) a) y := fun i u y =>
    congrFun (e.iteratedDeriv_const_smul u _ (hsm i)) y
  have hsup : ∀ k : ℕ, ∃ v : ℕ → ℝ, Summable v ∧ ∀ i (u : List (Fin 3)), u.length ≤ k →
      ∀ y, ‖e.iteratedDeriv u (ρ.1 i • matForm T (P.grad i A) a) y‖ ≤ v i := fun k => by
    obtain ⟨R, hR0, hR⟩ := hA.exists_hasCBound e₁ k
    obtain ⟨K, hK⟩ := P.bound_grad_smooth 0 k
    obtain ⟨K', -, hK'⟩ := exists_hasCBound_matForm e₁ e hT k
    refine ⟨fun i => K' * K * (1 + R) ^ k * (P.weight i * |ρ.1 i|), ρ.2.mul_left _,
      fun i u hu y => ?_⟩
    have h := hK i A 0 R hA isConnection_trivial hR0 hR (PerturbationFamily.hasCBound_zero k)
    rw [derivAlong_grad_zero] at h
    rw [heq, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hK' _ (fun b => ((P.isGradient i A hA).1 b).1) _ h u hu a y)
      (abs_nonneg _)).trans_eq (by ring)
  obtain ⟨v, hv, hvb⟩ := hsup w.length
  refine ⟨.of_norm_bounded hv fun i => heq i w x ▸ hvb i w le_rfl x, ?_⟩
  have hmat : matForm T (P.gradient ρ A) a = fun y => ∑' i, (ρ.1 i • matForm T (P.grad i A) a) y
      := funext fun y => by
    simp only [matForm, PerturbationFamily.gradient, Pi.smul_apply, ← tsum_const_smul'',
      Finset.smul_sum]
    rw [← Summable.tsum_finsetSum fun b _ => (P.summable_gradient ρ hA b y).const_smul (T y a b)]
    exact tsum_congr fun i => Finset.sum_congr rfl fun b _ => smul_comm _ _ _
  rw [hmat]
  simp only [← heq]
  exact congrFun (iteratedDeriv_tsum (fun i => contMDiff_real_smul (hsm i) _) hsup w) x

omit [CompactSpace M] in
/-- The velocities of one gradient along a path are bounded by its weight and the velocities of
the path. -/
theorem exists_hasCBound_velocity_grad (n l : ℕ) (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (i : ℕ) (q : ℝ → Form M), IsSmoothPath q → (∀ t, IsConnection (q t)) →
      IsSmoothPath (fun s => P.grad i (q s)) → ∀ t : ℝ,
      (∀ k ≤ l, HasCBound e₁ n R (formVelocity^[k] q t)) →
        HasCBound e₁ n (C * P.weight i) (formVelocity^[l] (fun s => P.grad i (q s)) t) := by
  choose C hC0 hC using fun v : List (Fin 3) =>
    exists_norm_iteratedDeriv_gradient_time_le P v l R
  set W := (List.finite_length_le (Fin 3) n).toFinset
  refine ⟨∑ v ∈ W, C v, Finset.sum_nonneg fun v _ => hC0 v,
    fun i q hq hq' hG t hR v hv a x => ?_⟩
  have hs : Summable fun k => P.weight k * |(Pi.single i 1 : ℕ → ℝ) k| :=
    summable_of_ne_finset_zero (s := {i}) fun k hk => by
      simp [Finset.notMem_singleton.1 hk]
  set π : P.Element := ⟨Pi.single i 1, hs⟩
  have hgrad : ∀ s, e₁.iteratedDeriv v (P.gradient π (q s) a) x =
      e₁.iteratedDeriv v (P.grad i (q s) a) x := fun s => by
    congr 1
    funext y
    exact (tsum_eq_single i fun k hk => by simp [π, hk]).trans (by simp [π])
  have h := hC v π q hq hq' t (fun k hk u hu => hR k hk u (hu.trans hv)) a x _
    (contDiff_time (contMDiff_iteratedDeriv_family e₁ (hG a) v) x)
    (Eventually.of_forall fun s => (hgrad s).symm)
  rw [iteratedDeriv_iteratedDeriv_velocity e₁ hG v a x l] at h
  rw [show P.norm π = P.weight i from
    (tsum_eq_single i fun k hk => by simp [π, hk]).trans (by simp [π])] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun v _ => hC0 v)
    (show v ∈ W by simpa [W] using hv)) (P.weight_pos i).le)

section Coefficients

variable {T : M → Matrix (Fin 3) (Fin 3) ℝ}
  (hT : ∀ a b, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => T x a b)
include hT

/-- **The series of gradients along a path with bounded velocities.**  Along a word it is smooth in
time, and its derivative at a time has a bound that sees the coefficients only through the
weighted sums `N` of their bounds and the path only through its velocities at this time. -/
theorem exists_norm_iteratedDeriv_series_le (N : ℕ → ℝ) (n j : ℕ) (R : ℝ) : ∃ C : ℝ,
    ∀ ρ : ℝ → P.Element, (∀ i, ContDiff ℝ ∞ fun t => (ρ t).1 i) →
      (∀ k, ∃ B : ℕ → ℝ, Summable (fun i => P.weight i * B i) ∧ ∑' i, P.weight i * B i ≤ N k ∧
        ∀ i t, |_root_.iteratedDeriv k (fun t => (ρ t).1 i) t| ≤ B i) →
      ∀ q : ℝ → Form M, IsSmoothPath q → (∀ t, IsConnection (q t)) →
      (∀ i, IsSmoothPath fun s => P.grad i (q s)) →
      (∀ l : ℕ, ∃ R' : ℝ, ∀ k ≤ l, ∀ t, HasCBound e₁ n R' (formVelocity^[k] q t)) →
      ∀ t₀ : ℝ, (∀ k ≤ j, HasCBound e₁ n R (formVelocity^[k] q t₀)) →
      ∀ u : List (Fin 3), u.length ≤ n → ∀ (a : Fin 3) (x : M),
        ContDiff ℝ ∞ (fun t => e.iteratedDeriv u (matForm T (P.gradient (ρ t) (q t)) a) x) ∧
          ‖_root_.iteratedDeriv j
            (fun t => e.iteratedDeriv u (matForm T (P.gradient (ρ t) (q t)) a) x) t₀‖ ≤ C := by
  obtain ⟨K, hK0, hK⟩ := exists_hasCBound_matForm e₁ e hT n
  choose C₁ hC₁0 hC₁ using fun l : ℕ => exists_hasCBound_velocity_grad P n l R
  refine ⟨∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * (K * C₁ (j - k) * N k),
    fun ρ hρ hρb q hq hq' hG hglob t₀ hR u hu a x => ?_⟩
  choose Bρ hBρs hBρN hBρ using hρb
  choose R' hR' using hglob
  choose C₂ hC₂0 hC₂ using fun l : ℕ => exists_hasCBound_velocity_grad P n l (R' l)
  set g := fun (i : ℕ) (t : ℝ) => e.iteratedDeriv u (matForm T (P.grad i (q t)) a) x
  have hTG : ∀ i, IsSmoothPath fun t => matForm T (P.grad i (q t)) := fun i =>
    isSmoothPath_matForm (T := fun _ => T) (fun c d => (hT c d).comp contMDiff_snd) (hG i)
  have hg : ∀ i, ContDiff ℝ ∞ (g i) := fun i =>
    contDiff_time (contMDiff_iteratedDeriv_family e (hTG i a) u) x
  have hgd : ∀ i l t (C' : ℝ),
      HasCBound e₁ n (C' * P.weight i) (formVelocity^[l] (fun s => P.grad i (q s)) t) →
        ‖_root_.iteratedDeriv l (g i) t‖ ≤ K * C' * P.weight i := fun i l t C' h => by
    rw [congrFun (iteratedDeriv_iteratedDeriv_velocity e (hTG i) u a x l) t,
      formVelocity_iterate_matForm T (hG i), mul_assoc]
    exact hK _ (fun c => contMDiff_slice (isSmoothPath_formVelocity_iterate (hG i) l c) t) _ h
      u hu a x
  set f := fun (i : ℕ) (t : ℝ) => (ρ t).1 i • g i t
  have hf : ∀ i, ContDiff ℝ ∞ (f i) := fun i => (hρ i).smul (hg i)
  have hfl : ∀ i l t (G : ℕ → ℝ), (∀ k ≤ l, ‖_root_.iteratedDeriv k (g i) t‖ ≤ G k * P.weight i) →
      ‖iteratedFDeriv ℝ l (f i) t‖ ≤
        ∑ k ∈ Finset.range (l + 1), (l.choose k : ℝ) * (G (l - k) * (P.weight i * Bρ k i)) :=
    fun i l t G hGk => by
    refine (norm_iteratedFDeriv_smul_le (hρ i) (hg i) t (by exact_mod_cast le_top)).trans
      (Finset.sum_le_sum fun k _ => ?_)
    simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hBρ k i t) (Nat.cast_nonneg _))
      (hGk (l - k) (Nat.sub_le l k)) (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans (hBρ k i t)))).trans_eq (by ring)
  set v := fun l i => ∑ k ∈ Finset.range (l + 1),
    (l.choose k : ℝ) * (K * C₂ (l - k) * (P.weight i * Bρ k i))
  have hvs : ∀ l, Summable (v l) := fun l =>
    summable_sum fun k _ => ((hBρs k).mul_left _).mul_left _
  have hfv : ∀ (l i : ℕ) (t : ℝ), ‖iteratedFDeriv ℝ l (f i) t‖ ≤ v l i := fun l i t =>
    hfl i l t (fun k => K * C₂ k) fun k _ =>
      hgd i k t (C₂ k) (hC₂ k i q hq hq' (hG i) t fun m hm => hR' k m hm t)
  rw [show (fun t => e.iteratedDeriv u (matForm T (P.gradient (ρ t) (q t)) a) x) =
    fun t => ∑' i, f i t from funext fun t =>
      (iteratedDeriv_matForm_gradient_eq_tsum P hT (ρ t) (hq' t) u a x).2]
  refine ⟨contDiff_tsum hf (fun l _ => hvs l) (fun l i t _ => hfv l i t), ?_⟩
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedFDeriv_tsum_apply hf (fun l _ => hvs l) (fun l i t _ => hfv l i t) le_top]
  refine (tsum_of_norm_bounded (hasSum_sum fun k _ =>
    (((hBρs k).hasSum.mul_left _).mul_left _)) fun i =>
      hfl i j t₀ (fun k => K * C₁ k) fun k hk =>
        hgd i k t₀ (C₁ k) (hC₁ k i q hq hq' (hG i) t₀ fun m hm => hR m (hm.trans hk))).trans
    (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hBρN k)
      (mul_nonneg hK0 (hC₁0 _))) (Nat.cast_nonneg _))

variable {ρ : ℝ → P.Element}
  (hρb : ∀ k, ∃ B : ℕ → ℝ, Summable (fun i => P.weight i * B i) ∧
    ∀ i t, |_root_.iteratedDeriv k (fun t => (ρ t).1 i) t| ≤ B i)
include hρb

/-- The series of gradients is Lipschitz at nearby connections, along words. -/
theorem exists_norm_series_sub_le (n : ℕ) (R E : ℝ) : ∃ K : ℝ, ∀ (t : ℝ) (A A' : Form M),
    IsConnection A → IsConnection A' → HasCBound e₁ n R A → ∀ S ∈ Ioc 0 E,
      HasCBound e₁ n S (A' - A) → ∀ u : List (Fin 3), u.length ≤ n → ∀ a x,
        ‖e.iteratedDeriv u (matForm T (P.gradient (ρ t) A') a) x -
          e.iteratedDeriv u (matForm T (P.gradient (ρ t) A) a) x‖ ≤ K * S := by
  obtain ⟨B, hBs, hB⟩ := hρb 0
  simp only [iteratedDeriv_zero] at hB
  obtain ⟨K, hK0, hK⟩ := exists_hasCBound_matForm e₁ e hT n
  choose L hL0 hL using fun w : List (Fin 3) => exists_norm_grad_taylor_le P w 0
  set W := (List.finite_length_le (Fin 3) n).toFinset
  set c := ∑ w ∈ W, L w * (1 + (|R| + |E|)) ^ w.length
  refine ⟨K * c * ∑' i, P.weight i * B i, fun t A A' hA hA' hAR S hS hd u hu a x => ?_⟩
  obtain ⟨hs₁, he₁⟩ := iteratedDeriv_matForm_gradient_eq_tsum (e := e) P hT (ρ t) hA' u a x
  obtain ⟨hs₂, he₂⟩ := iteratedDeriv_matForm_gradient_eq_tsum (e := e) P hT (ρ t) hA u a x
  have hsm : ∀ i {A : Form M}, IsConnection A → ∀ d,
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (P.grad i A d) :=
    fun i A hA d => ((P.isGradient i A hA).1 d).1
  rw [he₁, he₂, ← hs₁.tsum_sub hs₂]
  refine (tsum_of_norm_bounded ((hBs.mul_left (K * c * S)).hasSum) fun i => ?_).trans_eq
    (by rw [tsum_mul_left]; ring)
  have hdiff : HasCBound e₁ n (c * P.weight i * S) (P.grad i A' - P.grad i A) := fun w hw d y => by
    have hd' : IsConnection (A' - A) := by
      rw [show A' - A = A' + (-1 : ℝ) • A by module]
      exact hA'.add (hA.smul _)
    have h := hL w i A (A' - A) |R| S hA hd' (abs_nonneg R) hS.1
      (fun v hv d y => (hAR v (hv.trans hw) d y).trans (le_abs_self R))
      (fun v hv => hd v (hv.trans hw)) d y
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero,
      Nat.cast_one, inv_one, one_smul, pow_one, derivAlong_grad_zero, add_sub_cancel] at h
    rw [Pi.sub_apply, iteratedDeriv_sub_apply e₁ w (hsm i hA' d) (hsm i hA d)]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hS.1.le)
    rw [mul_right_comm]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (Finset.single_le_sum
      (f := fun w => L w * (1 + (|R| + |E|)) ^ w.length)
      (fun w _ => mul_nonneg (hL0 w) (by positivity)) (by simpa [W] using hw))) (P.weight_pos i).le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [abs_nonneg R, hS.1])
      (by linarith [le_abs_self E, hS.2]) _) (hL0 w)
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  have hw := hK _ (fun d => (hsm i hA' d).sub (hsm i hA d)) _ hdiff u hu a x
  have hsT : ∀ {A : Form M}, IsConnection A →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (matForm T (P.grad i A) a) := fun hA =>
    contMDiff_finsetSum fun d _ => (hT a d).smul (hsm i hA d)
  rw [show (fun d y => P.grad i A' d y - P.grad i A d y) = P.grad i A' - P.grad i A from rfl,
    matForm_sub, Pi.sub_apply, iteratedDeriv_sub_apply e u (hsT hA') (hsT hA)] at hw
  exact (mul_le_mul (hB i t) hw (norm_nonneg _) ((abs_nonneg _).trans (hB i t))).trans_eq (by ring)

end Coefficients

/-- **The cut off polynomial of Taylor of a path.**  It is a path in an affine family, so each
gradient is smooth along it; its velocities are bounded in all times, at the time by those of the
path, and it is near the path just after the time. -/
theorem exists_taylor_path (n j : ℕ) : ∃ S : ℝ, ∀ (B : ℝ → Form M), IsSmoothPath B →
    (∀ t, IsConnection (B t)) → ∀ (t₀ R : ℝ), (∀ k ≤ j, HasCBound e₁ n R (formVelocity^[k] B t₀)) →
      ∃ q : ℝ → Form M, IsSmoothPath q ∧ (∀ t, IsConnection (q t)) ∧
        (∀ i, IsSmoothPath fun s => P.grad i (q s)) ∧
        (∀ l : ℕ, ∃ R' : ℝ, ∀ k ≤ l, ∀ t, HasCBound e₁ n R' (formVelocity^[k] q t)) ∧
        (∀ k ≤ j, HasCBound e₁ n (S * |R|) (formVelocity^[k] q t₀)) ∧
        ∃ E, 0 < E ∧ ∀ τ ∈ Ioc (0 : ℝ) 1,
          HasCBound e₁ n (E * τ ^ (j + 1)) (B (t₀ + τ) - q (t₀ + τ)) := by
  set χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  set ψ : Option (Fin j) → ℝ → ℝ := fun o s => o.elim 1 fun k => s ^ ((k : ℕ) + 1) * χ s
  have hψ : ∀ o, ContDiff ℝ ∞ (ψ o) := by
    rintro (_ | k)
    exacts [contDiff_const, (contDiff_id.pow _).mul χ.contDiff]
  have hψb : ∀ (l : ℕ) o, ∃ D, ∀ s, ‖_root_.iteratedDeriv l (ψ o) s‖ ≤ D := by
    rintro l (_ | k)
    · refine ⟨1, fun s => ?_⟩
      simp only [ψ, Option.elim_none, iteratedDeriv_const]
      split <;> simp
    · obtain ⟨D, hD⟩ := Continuous.bounded_above_of_compact_support
        ((hψ (some k)).continuous_iteratedFDeriv (m := l) (WithTop.coe_le_coe.2 le_top))
        (χ.hasCompactSupport.mul_left.iteratedFDeriv l)
      exact ⟨D, fun s => norm_iteratedFDeriv_eq_norm_iteratedDeriv.symm.trans_le (hD s)⟩
  choose D hD using hψb
  refine ⟨∑ l ∈ Finset.range (j + 1), ∑ o, |D l o|, fun B hB hB' t₀ R hR => ?_⟩
  have hBk : ∀ k t, IsConnection (formVelocity^[k] B t) := fun k => by
    induction k with
    | zero => exact hB'
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact isConnection_formVelocity (isSmoothPath_formVelocity_iterate hB k) ih
  set b : Fin j → Form M := fun k => (((k : ℕ) + 1) ! : ℝ)⁻¹ • formVelocity^[(k : ℕ) + 1] B t₀
  have hb : ∀ k, IsConnection (b k) := fun k => (hBk _ t₀).smul _
  set β : Option (Fin j) → Form M := fun o => o.elim (B t₀) b
  have hβ : ∀ o, IsConnection (β o) := by
    rintro (_ | k)
    exacts [hB' t₀, hb k]
  have hβR : ∀ o, HasCBound e₁ n |R| (β o) := by
    rintro (_ | k) v hv c y
    · exact (hR 0 (Nat.zero_le j) v hv c y).trans (le_abs_self R)
    · simp only [β, Option.elim_some, b, Pi.smul_apply]
      rw [e₁.iteratedDeriv_const_smul v _ (hBk _ t₀ c).1, Pi.smul_apply, norm_smul, norm_inv,
        RCLike.norm_natCast]
      refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ?_)).trans
        ((hR _ k.isLt v hv c y).trans (le_abs_self R))
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  set q : ℝ → Form M := fun t => B t₀ + ∑ k, ψ (some k) (t - t₀) • b k
  have hqs : ∀ t c y, q t c y = ∑ o, ψ o (t - t₀) • β o c y := fun t c y => by
    simp [q, ψ, β, Fintype.sum_option]
  have hq' : ∀ t, IsConnection (q t) := fun t =>
    (hB' t₀).add (isConnection_sum _ fun k _ => (hb k).smul _)
  have hsh : ∀ o, ContDiff ℝ ∞ fun t => ψ o (t - t₀) := fun o =>
    (hψ o).comp (contDiff_id.sub contDiff_const)
  have hG : ∀ i, IsSmoothPath fun s => P.grad i (q s) := fun i c =>
    ((P.smooth i j (B t₀) b (hB' t₀) hb).2 c).comp
      (((contDiff_pi.2 fun k => hsh (some k)).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hq : IsSmoothPath q := fun c => by
    refine (ContMDiff.sum (t := Finset.univ) fun o _ =>
      (((hsh o).contMDiff.comp (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) (N := M))).smul
        ((hβ o c).1.comp contMDiff_snd))).congr fun p => ?_
    simp [hqs]
  have hqv : ∀ (l : ℕ) t, HasCBound e₁ n ((∑ o, |D l o|) * |R|) (formVelocity^[l] q t) :=
    fun l t v hv c y => by
    have h : formVelocity^[l] q t c =
        fun z => ∑ o, _root_.iteratedDeriv l (ψ o) (t - t₀) • β o c z := funext fun z => by
      rw [iterate_formVelocity_apply, iterate_familyTimeDeriv_apply]
      simp only [hqs]
      have hd : ∀ o ∈ (Finset.univ : Finset (Option (Fin j))),
          ContDiffAt ℝ l (fun s => ψ o (s - t₀) • β o c z) t := fun o _ =>
        ((hsh o).smul contDiff_const).contDiffAt.of_le (by exact_mod_cast le_top)
      rw [iteratedDeriv_fun_sum hd]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [iteratedDeriv_smul_const ((hsh o).contDiffAt.of_le (by exact_mod_cast le_top)),
        congrFun (iteratedDeriv_comp_sub_const l (ψ o) t₀) t]
    rw [h, iteratedDeriv_sum e₁ (f := fun o z => _root_.iteratedDeriv l (ψ o) (t - t₀) • β o c z)
      fun o => contMDiff_real_smul (hβ o c).1 _, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun o _ => ?_
    rw [show (fun z => _root_.iteratedDeriv l (ψ o) (t - t₀) • β o c z) =
      _root_.iteratedDeriv l (ψ o) (t - t₀) • β o c from rfl,
      e₁.iteratedDeriv_const_smul v _ (hβ o c).1, Pi.smul_apply, norm_smul]
    exact mul_le_mul ((hD l o _).trans (le_abs_self _)) (hβR o v hv c y) (norm_nonneg _)
      (abs_nonneg _)
  have hle : ∀ {k l : ℕ}, k ≤ l → (∑ o, |D k o|) * |R| ≤
      (∑ m ∈ Finset.range (l + 1), ∑ o, |D m o|) * |R| := fun hkl =>
    mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun m => ∑ o, |D m o|)
      (fun m _ => Finset.sum_nonneg fun o _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hkl))) (abs_nonneg R)
  obtain ⟨E, hE0, hE⟩ := exists_hasCBound_path_sub_taylor (e := e₁) hB hB' n j t₀
  refine ⟨q, hq, hq', hG, fun l => ⟨_, fun k hk t v hv c y => (hqv k t v hv c y).trans (hle hk)⟩,
    fun k hk v hv c y => (hqv k t₀ v hv c y).trans (hle hk), E + 1, by linarith,
    fun τ hτ w hw c y => ?_⟩
  have hχ : χ τ = 1 := χ.one_of_mem_closedBall (by simp [χ, abs_of_pos hτ.1, hτ.2])
  have h := hE τ ⟨hτ.1.le, hτ.2⟩ w hw c y
  simp only [q, ψ, Option.elim_some, add_sub_cancel_left, hχ, mul_one, b]
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (pow_nonneg hτ.1.le _))

/-- **A gradient with moving coefficients along a path, to a given order at a time.**  Along a
word it agrees to the order `j` with a smooth function of time, whose derivative of this order
has a bound that sees the path only through its derivatives at the time up to these orders. -/
theorem exists_gradient_time_model {T : M → Matrix (Fin 3) (Fin 3) ℝ}
    (hT : ∀ a b, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => T x a b) (N : ℕ → ℝ) (n j : ℕ) (R : ℝ) :
    ∃ C : ℝ, ∀ ρ : ℝ → P.Element, (∀ i, ContDiff ℝ ∞ fun t => (ρ t).1 i) →
      (∀ k, ∃ B : ℕ → ℝ, Summable (fun i => P.weight i * B i) ∧ ∑' i, P.weight i * B i ≤ N k ∧
        ∀ i t, |_root_.iteratedDeriv k (fun t => (ρ t).1 i) t| ≤ B i) →
      ∀ B : ℝ → Form M, IsSmoothPath B → (∀ t, IsConnection (B t)) → ∀ t₀ : ℝ,
      (∀ k ≤ j, HasCBound e₁ n R (formVelocity^[k] B t₀)) →
      ∀ u : List (Fin 3), u.length ≤ n → ∀ (a : Fin 3) (x : M), ∃ m : ℝ → ℍ[ℝ],
        ContDiff ℝ ∞ m ∧ ‖_root_.iteratedDeriv j m t₀‖ ≤ C ∧
        ∃ E : ℝ, ∀ τ ∈ Ioc (0 : ℝ) 1, ‖e.iteratedDeriv u (matForm T
          (P.gradient (ρ (t₀ + τ)) (B (t₀ + τ))) a) x - m (t₀ + τ)‖ ≤ E * τ ^ (j + 1) := by
  obtain ⟨S, hS⟩ := exists_taylor_path P n j
  obtain ⟨C, hC⟩ := exists_norm_iteratedDeriv_series_le (e := e) P hT N n j (S * |R|)
  refine ⟨C, fun ρ hρ hρb B hB hB' t₀ hR u hu a x => ?_⟩
  obtain ⟨q, hq, hq', hG, hbd, hqR, E, hE0, hE⟩ := hS B hB hB' t₀ R hR
  obtain ⟨hm, hmb⟩ := hC ρ hρ hρb q hq hq' hG hbd t₀ hqR u hu a x
  obtain ⟨R', hR'⟩ := hbd 0
  obtain ⟨K, hK⟩ := exists_norm_series_sub_le (e := e) P hT (ρ := ρ)
    (fun k => let ⟨B, hs, _, hb⟩ := hρb k; ⟨B, hs, hb⟩) n R' E
  refine ⟨_, hm, hmb, K * E, fun τ hτ => (hK (t₀ + τ) _ _ (hq' _) (hB' _) (hR' 0 le_rfl _)
    _ ⟨by have := hτ.1; positivity, mul_le_of_le_one_right hE0.le (pow_le_one₀ hτ.1.le hτ.2)⟩
    (hE τ hτ) u hu a x).trans_eq (mul_assoc _ _ _).symm⟩

/-- A gradient under a field of matrices is bounded along words by the norm of the
perturbation. -/
theorem exists_norm_gradient_word_le {T : M → Matrix (Fin 3) (Fin 3) ℝ}
    (hT : ∀ a b, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => T x a b) (n : ℕ) (R : ℝ) : ∃ K : ℝ,
    ∀ (ρ : P.Element) (A : Form M), IsConnection A → HasCBound e₁ n R A →
      ∀ u : List (Fin 3), u.length ≤ n → ∀ a x,
        ‖e.iteratedDeriv u (matForm T (P.gradient ρ A) a) x‖ ≤ K * ‖ρ‖ := by
  obtain ⟨K, -, hK⟩ := exists_hasCBound_matForm e₁ e hT n
  obtain ⟨K', hK'⟩ := P.bound_grad_smooth 0 n
  refine ⟨K * (K' * (1 + |R|) ^ n), fun ρ A hA hAR u hu a x => ?_⟩
  rw [(iteratedDeriv_matForm_gradient_eq_tsum (e := e) P hT ρ hA u a x).2]
  refine (tsum_of_norm_bounded ((ρ.2.mul_left (K * (K' * (1 + |R|) ^ n))).hasSum)
    fun i => ?_).trans_eq tsum_mul_left
  have h := hK' i A 0 |R| hA isConnection_trivial (abs_nonneg R)
    (fun v hv c y => (hAR v hv c y).trans (le_abs_self R)) (PerturbationFamily.hasCBound_zero n)
  rw [derivAlong_grad_zero] at h
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hK _ (fun b => ((P.isGradient i A hA).1 b).1) _ h u hu a x)
    (abs_nonneg _)).trans_eq (by ring)

/-- **A gradient along a smooth path of perturbations**, to a given order at a time: the bound
sees the path of perturbations only through bounds `N` of its derivatives in the norm. -/
theorem exists_gradient_element_model {T : M → Matrix (Fin 3) (Fin 3) ℝ}
    (hT : ∀ a b, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => T x a b) (N : ℕ → ℝ) (n j : ℕ) (R : ℝ) :
    ∃ C : ℝ, ∀ η : ℝ → P.Element, ContDiff ℝ ∞ η →
      (∀ k t, ‖_root_.iteratedDeriv k η t‖ ≤ N k) →
      ∀ B : ℝ → Form M, IsSmoothPath B → (∀ t, IsConnection (B t)) → ∀ t₀ : ℝ,
      (∀ k ≤ j, HasCBound e₁ n R (formVelocity^[k] B t₀)) →
      ∀ u : List (Fin 3), u.length ≤ n → ∀ (a : Fin 3) (x : M), ∃ m : ℝ → ℍ[ℝ],
        ContDiff ℝ ∞ m ∧ ‖_root_.iteratedDeriv j m t₀‖ ≤ C ∧
        ∃ E : ℝ, ∀ τ ∈ Ioc (0 : ℝ) 1, ‖e.iteratedDeriv u (matForm T
          (P.gradient (η (t₀ + τ)) (B (t₀ + τ))) a) x - m (t₀ + τ)‖ ≤ E * τ ^ (j + 1) := by
  set χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  set ψ : Fin (j + 1) → ℝ → ℝ := fun k s => ((k : ℕ) ! : ℝ)⁻¹ * s ^ (k : ℕ) * χ s
  have hψ : ∀ k, ContDiff ℝ ∞ (ψ k) := fun k =>
    (contDiff_const.mul (contDiff_id.pow _)).mul χ.contDiff
  choose D hD using fun (l : ℕ) k => Continuous.bounded_above_of_compact_support
    ((hψ k).continuous_iteratedFDeriv (m := l) (WithTop.coe_le_coe.2 le_top))
    ((χ.hasCompactSupport.mul_left : HasCompactSupport (ψ k)).iteratedFDeriv l)
  obtain ⟨C, hC⟩ := exists_gradient_time_model (e := e) P hT
    (fun l => ∑ k : Fin (j + 1), |D l k| * N k) n j R
  refine ⟨C, fun η hη hN B hB hB' t₀ hR u hu a x => ?_⟩
  set d := fun k : Fin (j + 1) => _root_.iteratedDeriv k η t₀
  set ρ : ℝ → P.Element := fun t => ∑ k, ψ k (t - t₀) • d k
  have hρv : ∀ i, (fun t => (ρ t).1 i) = fun t => ∑ k, ψ k (t - t₀) * (d k).1 i := fun i =>
    funext fun t =>
      map_sum (AddMonoidHom.mk' (fun π : P.Element => π.1 i) fun _ _ => rfl) _ _
  have hsh : ∀ k, ContDiff ℝ ∞ fun t => ψ k (t - t₀) := fun k =>
    (hψ k).comp (contDiff_id.sub contDiff_const)
  have hρ : ∀ i, ContDiff ℝ ∞ fun t => (ρ t).1 i := fun i => by
    rw [hρv]
    exact ContDiff.sum fun k _ => (hsh k).mul contDiff_const
  have hρb : ∀ l, ∃ B : ℕ → ℝ, Summable (fun i => P.weight i * B i) ∧
      ∑' i, P.weight i * B i ≤ ∑ k : Fin (j + 1), |D l k| * N k ∧
      ∀ i t, |_root_.iteratedDeriv l (fun t => (ρ t).1 i) t| ≤ B i := fun l => by
    refine ⟨fun i => ∑ k, |D l k| * |(d k).1 i|, ?_, ?_, fun i t => ?_⟩
    · simp only [Finset.mul_sum, mul_left_comm _ |D l _|]
      exact summable_sum fun k _ => (d k).2.mul_left _
    · simp only [Finset.mul_sum, mul_left_comm _ |D l _|]
      rw [Summable.tsum_finsetSum fun k _ => (d k).2.mul_left _]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hN k t₀) (abs_nonneg _)
    · rw [hρv, iteratedDeriv_fun_sum fun k _ =>
        ((hsh k).mul contDiff_const).contDiffAt.of_le (by exact_mod_cast le_top)]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [iteratedDeriv_mul_const_field, congrFun (iteratedDeriv_comp_sub_const l (ψ k) t₀) t,
        abs_mul]
      exact mul_le_mul_of_nonneg_right ((norm_iteratedFDeriv_eq_norm_iteratedDeriv.symm.trans_le
        (hD l k _)).trans (le_abs_self _)) (abs_nonneg _)
  obtain ⟨m, hm, hmb, E, hE⟩ := hC ρ hρ hρb B hB hB' t₀ hR u hu a x
  choose Q hQ using fun (v : List (Fin 3)) (c : Fin 3) =>
    ((isCompact_Icc (a := t₀) (b := t₀ + 1)).prod
      (isCompact_univ (X := M))).exists_bound_of_continuousOn
        (contMDiff_iteratedDeriv_family e₁ (hB c) v).continuous.continuousOn
  set W := (List.finite_length_le (Fin 3) n).toFinset
  set R' := ∑ v ∈ W, ∑ c, |Q v c|
  obtain ⟨K, hK⟩ := exists_norm_gradient_word_le (e := e) P hT n R'
  refine ⟨m, hm, hmb, E + |K| * |N (j + 1)|, fun τ hτ => ?_⟩
  set s := t₀ + τ
  have hs : s ∈ Icc t₀ (t₀ + 1) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hR' : HasCBound e₁ n R' (B s) := fun v hv c y =>
    ((hQ v c (s, y) ⟨hs, trivial⟩).trans (le_abs_self _)).trans
      ((Finset.single_le_sum (f := fun c => |Q v c|) (fun c _ => abs_nonneg _)
        (Finset.mem_univ c)).trans (Finset.single_le_sum (f := fun v => ∑ c, |Q v c|)
          (fun v _ => Finset.sum_nonneg fun c _ => abs_nonneg _) (by simpa [W] using hv)))
  set δ := η s - ρ s
  have hδ : ‖δ‖ ≤ |N (j + 1)| * τ ^ (j + 1) := by
    have hχ : χ τ = 1 := χ.one_of_mem_closedBall (by simp [χ, abs_of_pos hτ.1, hτ.2])
    have h := norm_sub_taylor_le hη (fun r _ => (hN (j + 1) r).trans (le_abs_self _))
      (t := t₀) (τ := τ) ⟨hτ.1.le, hτ.2⟩
    rw [Finset.sum_range] at h
    simpa [δ, ρ, s, ψ, d, hχ] using h
  have hsm : ∀ π : P.Element, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
      (matForm T (P.gradient π (B s)) a) := fun π =>
    contMDiff_finsetSum fun b _ => (hT a b).smul ((P.isConnection_gradient π (hB' s)) b).1
  rw [show η s = δ + ρ s from (sub_add_cancel (η s) (ρ s)).symm,
    gradient_add_element P δ (ρ s) (hB' s), matForm_add, Pi.add_apply,
    iteratedDeriv_word_add u (hsm δ) (hsm (ρ s)), add_sub_assoc, add_mul, add_comm (E * _),
    mul_assoc]
  exact (norm_add_le _ _).trans (add_le_add ((hK δ _ (hB' s) hR' u hu a x).trans
    (mul_le_mul (le_abs_self K) hδ (norm_nonneg _) (abs_nonneg K))) (hE τ hτ))

variable {e' : OrientedFrame o} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- The derivatives of all orders of the coefficient of the change of data are bounded. -/
theorem exists_bound_iteratedDeriv_smoothTransition (k : ℕ) :
    ∃ C : ℝ, ∀ t, |_root_.iteratedDeriv k Real.smoothTransition t| ≤ C ∧
      |_root_.iteratedDeriv k (fun t => 1 - Real.smoothTransition t) t| ≤ C := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (h.continuous_iteratedDeriv k (by exact_mod_cast le_top)).continuousOn
  have hb : ∀ t, |_root_.iteratedDeriv k Real.smoothTransition t| ≤ |C| := fun t => by
    rw [iteratedDeriv_eq_clamp (fun s hs => by
        rw [Real.smoothTransition.zero_of_nonpos hs, Real.smoothTransition.zero])
      (fun s hs => by rw [Real.smoothTransition.one_of_one_le hs, Real.smoothTransition.one])]
    exact (hC _ ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩).trans (le_abs_self C)
  refine ⟨1 + |C|, fun t => ⟨(hb t).trans (by linarith), ?_⟩⟩
  rcases k with _ | k
  · simp only [iteratedDeriv_zero] at hb ⊢
    exact (abs_sub _ _).trans (by simpa using hb t)
  · rw [iteratedDeriv_const_sub (Nat.succ_pos k) (1 : ℝ), iteratedDeriv_neg, abs_neg]
    linarith [hb t]

omit [CompactSpace M] in
/-- **The gradients of interpolating data are moving gradients**, with bounds depending on the
weighted sums of the derivatives of the extra coefficients alone. -/
theorem exists_isMovingGradient_baseGradient {P₀ : PerturbationFamily e} {π₀ : P₀.Element}
    (N : ℕ → ℝ) : ∃ L : ℕ → ℝ, ∀ H : Homotopy P₀ π₀ P' π',
      (∀ k t, ∑' i, P₀.weight i * |_root_.iteratedDeriv k (H.coeff · i) t| ≤ N k) →
        IsMovingGradient P₀ P' L H.baseGradient := by
  choose Cσ hCσ using exists_bound_iteratedDeriv_smoothTransition
  set σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  refine ⟨fun k => Cσ k * (‖π₀‖ + ‖π'‖) + |N k|, fun H hN => ?_⟩
  have hc : ContDiff ℝ ∞ (coeffElement H) :=
    Cylinder.contDiff_of_forall_isBddSmooth (Cylinder.isBddSmooth_coeffElement H)
  refine ⟨fun t => (1 - σ t) • π₀ + coeffElement H t, fun t => σ t • π',
    ((contDiff_const.sub hσ).smul contDiff_const).add hc, hσ.smul contDiff_const,
    fun k t => ?_, fun t A hA => ?_⟩
  · have hC : 0 ≤ Cσ k := (abs_nonneg _).trans (hCσ k t).1
    have h1 : ContDiff ℝ ∞ fun t => 1 - σ t := contDiff_const.sub hσ
    have h2 : ContDiff ℝ ∞ fun t => (1 - σ t) • π₀ := h1.smul contDiff_const
    constructor
    · rw [iteratedDeriv_fun_add (h2.contDiffAt.of_le (by exact_mod_cast le_top))
          (hc.contDiffAt.of_le (by exact_mod_cast le_top)),
        iteratedDeriv_smul_const (h1.contDiffAt.of_le (by exact_mod_cast le_top))]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hCσ k t).2 (le_add_of_nonneg_right (norm_nonneg π')) (norm_nonneg _) hC
      · have hd : ∀ i, (_root_.iteratedDeriv k (coeffElement H) t).1 i =
            _root_.iteratedDeriv k (H.coeff · i) t := fun i => by
          obtain ⟨l, hl⟩ := exists_coefficient P₀ i
          rw [← hl, show (H.coeff · i) = l ∘ coeffElement H from
            funext fun s => (hl (coeffElement H s)).symm]
          simp only [_root_.iteratedDeriv, l.iteratedFDeriv_comp_left hc.contDiffAt (i := k)
            (by exact_mod_cast le_top)]
          rfl
        refine le_trans (le_of_eq ?_) ((hN k t).trans (le_abs_self _))
        exact tsum_congr fun i => by rw [hd i]
    · rw [iteratedDeriv_smul_const (hσ.contDiffAt.of_le (by exact_mod_cast le_top)), norm_smul,
        Real.norm_eq_abs]
      exact (mul_le_mul (hCσ k t).1 (le_add_of_nonneg_left (norm_nonneg π₀)) (norm_nonneg _)
        hC).trans (le_add_of_nonneg_right (abs_nonneg _))
  · rw [baseGradient_eq_cofactor, gradient_add_element P₀ _ _ hA, gradient_smul_element P₀ _ _ hA,
      gradient_smul_element P' _ _ (isConnection_matForm e e' hA), matForm_smul]
    abel

variable [T2Space M] [ConnectedSpace M]

/-- **The derivatives of all orders in time and along the frame** of a solution of the field of a
path of frames and moving gradients in the first frame are bounded at a time by the norms of all
orders of the slice at this time, uniformly in the gradients with the same bounds `N`. -/
theorem exists_norm_componentsIterate_le {F : ℝ → ℝ → OrientedFrame o}
    (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
    {J₀ : Set ℝ} (hJ₀ : IsCompact J₀) {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hFR : ∀ σ ∈ J₀, ∀ t, F σ t = F σ (max (-R₀) (min R₀ t)))
    (P₀ : PerturbationFamily e) (P' : PerturbationFamily e') (N J : ℕ → ℝ) (j : ℕ)
    (w : List (Fin 3)) :
    ∃ C : ℝ, ∀ σ ∈ J₀, ∀ G, IsMovingGradient P₀ P' N G →
      ∀ B : ℝ → Form M, IsSmoothPath B → (∀ t, IsConnection (B t)) → ∀ t₀ : ℝ,
      (∀ᶠ t in 𝓝 t₀, formVelocity B t = componentsField e (F σ) G t (B t)) →
      (∀ m, formJet e m (B t₀) ≤ J m) →
        ∀ a x, ‖e.iteratedDeriv w (formVelocity^[j] B t₀ a) x‖ ≤ C := by
  suffices key : ∀ j n : ℕ, ∃ C : ℝ, ∀ σ ∈ J₀, ∀ G, IsMovingGradient P₀ P' N G →
      ∀ B : ℝ → Form M, IsSmoothPath B → (∀ t, IsConnection (B t)) → ∀ t₀ : ℝ,
      (∀ᶠ t in 𝓝 t₀, formVelocity B t = componentsField e (F σ) G t (B t)) →
      (∀ m, formJet e m (B t₀) ≤ J m) → ∀ i ≤ j, HasCBound e n C (formVelocity^[i] B t₀) by
    obtain ⟨C, hC⟩ := key j w.length
    exact ⟨C, fun σ hσ G hG B hB hB' t₀ hflow hJ =>
      hC σ hσ G hG B hB hB' t₀ hflow hJ j le_rfl w le_rfl⟩
  have hone : ∀ a b : Fin 3, ContMDiff (𝓡 3) 𝓘(ℝ) ∞
      fun x : M => (1 : Matrix (Fin 3) (Fin 3) ℝ) a b := fun a b => contMDiff_const
  have hc : ∀ a b, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => cofactorField e' e x a b := fun a b => by
    simp only [cofactorField_apply]
    exact ((contMDiff_transition e' e _ _).mul (contMDiff_transition e' e _ _)).sub
      ((contMDiff_transition e' e _ _).mul (contMDiff_transition e' e _ _))
  intro j
  induction j with
  | zero =>
    intro n
    obtain ⟨C, hC0, hC⟩ := Cylinder.exists_norm_foldr_le_jetNorm (V := ℍ[ℝ]) e.isFrame
      finrank_euclideanSpace_fin
    refine ⟨C * J (n + 2), fun _ _ _ _ B _ hB' t₀ _ hJ i hi u hu a x => ?_⟩
    obtain rfl := Nat.le_zero.1 hi
    exact (hC u (B t₀ a) (hB' t₀ a).1 x).trans (mul_le_mul_of_nonneg_left
      (((jetNorm_mono (by omega : u.length + 2 ≤ n + 2) _).trans
        (jetNorm_le_formJet _ _ a)).trans (hJ _)) hC0)
  | succ j ih =>
    intro n
    obtain ⟨R, hR⟩ := ih (n + 1)
    obtain ⟨K', -, hK'⟩ := exists_hasCBound_matForm e e' (contMDiff_transition e e') (n + 1)
    choose C₁ hC₁ using fun i => exists_norm_timeWord_starCurvature_le e n i R
    choose C₂ hC₂ using fun i => exists_gradient_element_model (e := e) P₀ hone N (n + 1) i R
    choose C₃ hC₃ using fun i =>
      exists_gradient_element_model (e := e) P' hc N (n + 1) i (K' * R)
    set R₁ := ∑ i ∈ Finset.range (j + 1), (|C₁ i| + (|C₂ i| + |C₃ i|))
    obtain ⟨R₂, hR₂⟩ := exists_hasCBound_velocity_matForm e
      (S := fun σ t => cofactorField e (F σ t))
      (contMDiff_cofactorField_family e (F := fun q : ℝ × ℝ => F q.1 q.2) hF) hJ₀ hR₀
      (fun σ hσ t => by rw [← hFR σ hσ t]) n j R₁
    obtain ⟨R₃, hR₃⟩ := exists_hasCBound_velocity_matForm e
      (S := fun σ t => symmMatrix e (F σ) t)
      (contMDiff_transition_symm (F := fun q : ℝ × ℝ => F q.1 q.2) hF) hJ₀ hR₀
      (fun σ hσ t => by simp only [symmMatrix, ← hFR σ hσ t]) n j R₂
    refine ⟨|R| + |R₃|, fun σ hσ G hG B hB hB' t₀ hflow hJ i hi u hu a x => ?_⟩
    have hall := hR σ hσ G hG B hB hB' t₀ hflow hJ
    have hFσ := isSmoothFramePath_member hF σ
    rcases Nat.lt_or_ge i (j + 1) with hlt | hge
    · exact ((hall i (Nat.le_of_lt_succ hlt) u (by omega) a x).trans (le_abs_self R)).trans
        (le_add_of_nonneg_right (abs_nonneg _))
    obtain rfl : i = j + 1 := le_antisymm hi hge
    set Z : ℝ → Form M := fun t => matForm (cofactorField (F σ t) e)
      (matForm (pathMatrix e (F σ) t) (formVelocity B t))
    have hZ : IsSmoothPath Z := isSmoothPath_matForm hFσ.smooth_cofactor_symm
      (isSmoothPath_matForm hFσ.smooth (isSmoothPath_formVelocity hB))
    have hV : formVelocity B = fun t => matForm (symmMatrix e (F σ) t)
        (matForm (cofactorField e (F σ t)) (Z t)) := funext fun t => by
      simp only [Z, matForm_cofactorField_symm]
      exact (matForm_transition_symm e (F σ t) _).symm
    have hZb : ∀ i ≤ j, HasCBound e n R₁ (formVelocity^[i] Z t₀) := fun i hi v hv c y => by
      set S := fun s => starCurvature e (B s)
      have hFs : IsSmoothPath S := isSmoothPath_starCurvature e hB
      obtain ⟨η, η', hη, hη', hN, hG⟩ := hG
      set p := fun s => e.iteratedDeriv v (Z s c) y
      set q := fun s => e.iteratedDeriv v (S s c) y
      have hp : ContDiff ℝ ∞ p := contDiff_time (contMDiff_iteratedDeriv_family e (hZ c) v) y
      have hq : ContDiff ℝ ∞ q := contDiff_time (contMDiff_iteratedDeriv_family e (hFs c) v) y
      set T₀ := fun s => matForm (e.transition e') (B s)
      have hT₀ : IsSmoothPath T₀ := isSmoothPath_matForm (T := fun _ => e.transition e')
        (fun a b => (contMDiff_transition e e' a b).comp contMDiff_snd) hB
      have hT₀R : ∀ k ≤ i, HasCBound e' (n + 1) (K' * R) (formVelocity^[k] T₀ t₀) :=
        fun k hk => by
        rw [formVelocity_iterate_matForm (e.transition e') hB]
        exact hK' _ (fun d => contMDiff_slice (isSmoothPath_formVelocity_iterate hB k d) t₀) _
          (hall k (hk.trans hi))
      obtain ⟨m, hm, hmb, E, hE⟩ := hC₂ i η hη (fun k t => (hN k t).1) B hB hB' t₀
        (fun k hk => hall k (hk.trans hi)) v (by omega) c y
      obtain ⟨m', hm', hmb', E', hE'⟩ := hC₃ i η' hη' (fun k t => (hN k t).2) T₀ hT₀
        (fun s => isConnection_matForm e e' (hB' s)) t₀ hT₀R v (by omega) c y
      have hδ : ContDiff ℝ ∞ fun s => p s - q s - (m s + m' s) := (hp.sub hq).sub (hm.add hm')
      have hsmall : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
          ‖(fun s => p s - q s - (m s + m' s)) (t₀ + τ)‖ ≤ (E + E') * τ ^ (i + 1) := by
        have ht : Tendsto (fun τ : ℝ => t₀ + τ) (𝓝[>] 0) (𝓝 t₀) := by
          simpa using ((continuous_const_add t₀).tendsto (0 : ℝ)).mono_left
            (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        filter_upwards [ht.eventually hflow, self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one (α := ℝ)))] with τ hτ hpos hlt
        set s := t₀ + τ
        have hz : Z s = S s + (matForm (fun _ => 1) (P₀.gradient (η s) (B s)) +
            matForm (cofactorField e' e) (P'.gradient (η' s) (T₀ s))) := by
          simp only [Z, hτ, componentsField]
          rw [matForm_transition_symm (F σ s) e, matForm_cofactorField_symm, hG s (B s) (hB' s),
            matForm_one]
        have hs₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
            (matForm (fun _ => 1) (P₀.gradient (η s) (B s)) c) := contMDiff_finsetSum fun b _ =>
          (hone c b).smul ((P₀.isConnection_gradient _ (hB' s)) b).1
        have hs₂ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
            (matForm (cofactorField e' e) (P'.gradient (η' s) (T₀ s)) c) :=
          contMDiff_finsetSum fun b _ => (hc c b).smul
            ((P'.isConnection_gradient _ (isConnection_matForm e e' (hB' s))) b).1
        simp only [p, q, hz, Pi.add_apply]
        rw [iteratedDeriv_word_add v (contMDiff_slice (hFs c) s) (hs₁.add hs₂),
          iteratedDeriv_word_add v hs₁ hs₂, add_sub_cancel_left, add_sub_add_comm, add_mul]
        exact (norm_add_le _ _).trans
          (add_le_add (hE τ ⟨hpos, hlt.le⟩) (hE' τ ⟨hpos, hlt.le⟩))
      have h0 := iteratedDeriv_eq_zero_of_le_pow hδ hsmall i le_rfl
      have hat : ∀ {f : ℝ → ℍ[ℝ]}, ContDiff ℝ ∞ f → ContDiffAt ℝ i f t₀ := fun hf =>
        hf.contDiffAt.of_le (by exact_mod_cast le_top)
      rw [iteratedDeriv_fun_sub ((hat hp).sub (hat hq)) ((hat hm).add (hat hm')),
        iteratedDeriv_fun_sub (hat hp) (hat hq), iteratedDeriv_fun_add (hat hm) (hat hm'),
        sub_eq_zero, sub_eq_iff_eq_add,
        congrFun (iteratedDeriv_iteratedDeriv_velocity e hZ v c y i) t₀,
        congrFun (iteratedDeriv_iteratedDeriv_velocity e hFs v c y i) t₀] at h0
      rw [h0]
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun i => |C₁ i| + (|C₂ i| + |C₃ i|)) (fun i _ => by positivity)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
      rw [add_comm (|C₁ i|)]
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (hmb.trans (le_abs_self _)) (hmb'.trans (le_abs_self _))))
        ((hC₁ i B hB t₀ (fun k hk => hall k (hk.trans hi)) c v hv y).trans (le_abs_self _)))
    have h := hR₃ σ hσ _ (isSmoothPath_matForm hFσ.smooth_cofactor hZ) t₀
      (hR₂ σ hσ Z hZ t₀ hZb) j le_rfl u hu a x
    rw [← hV, ← Function.iterate_succ_apply] at h
    exact (h.trans (le_abs_self _)).trans (le_add_of_nonneg_left (abs_nonneg _))

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The frames of interpolating data are those of the times in `[-1, 1]`. -/
theorem frame_eq_clamp {P₀ : PerturbationFamily e} {π₀ : P₀.Element}
    (H : Homotopy P₀ π₀ P' π') (t : ℝ) : H.frame t = H.frame (max (-1) (min 1 t)) := by
  rcases le_total t (-1) with h | h
  · rw [min_eq_right (by linarith), max_eq_left h, H.frame_left t (by linarith),
      H.frame_left (-1) (by norm_num)]
  rcases le_total t 1 with h' | h'
  · rw [min_eq_right h', max_eq_right h]
  · rw [min_eq_left h', max_eq_right (by norm_num), H.frame_right t h', H.frame_right 1 le_rfl]

/-- The case of one interpolating data. -/
theorem exists_norm_continuationIterate_le {P₀ : PerturbationFamily e} {π₀ : P₀.Element}
    (H : Homotopy P₀ π₀ P' π') (J : ℕ → ℝ) (j : ℕ) (w : List (Fin 3)) :
    ∃ C : ℝ, ∀ B : ℝ → Form M, IsSmoothPath B → (∀ t, IsConnection (B t)) → ∀ t₀ : ℝ,
      (∀ᶠ t in 𝓝 t₀, formVelocity B t = continuationField H t (B t)) →
      (∀ m, formJet e m (B t₀) ≤ J m) →
        ∀ a x, ‖e.iteratedDeriv w (formVelocity^[j] B t₀ a) x‖ ≤ C := by
  choose N hN using H.coeff_bound
  obtain ⟨L, hL⟩ := exists_isMovingGradient_baseGradient (P₀ := P₀) (π₀ := π₀) (π' := π') N
  obtain ⟨C, hC⟩ := exists_norm_componentsIterate_le (F := fun _ => H.frame)
    (isSmoothFramePath_homotopy H).const_family (isCompact_singleton (x := (0 : ℝ))) zero_le_one
    (fun _ _ => frame_eq_clamp H) P₀ P' L J j w
  exact ⟨C, hC 0 rfl _ (hL H fun k t => (hN k t).2)⟩

end FarTopology.InstantonClosed
