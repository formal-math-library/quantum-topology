/-
The derivatives in time of every order of the gradient along a path of connections.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.GradientTerms
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.FrameSeries
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.UniformDecay
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FlowGauge
import Canon.Lemmas.InstantonFloer.PerturbationSeries

/-!
# The derivatives in time of the gradient along a path

A divided difference of order `j` with step `ε` of the gradient along a path sees the path through
its Taylor polynomial, up to `ε ^ (j + 1)`, and the gradient on that polynomial through its
derivatives along lines, which are multilinear: the terms of degree below `j` cancel.  So the
derivative of order `j` in time is bounded, in every order along the frame, by the derivatives of
the path up to the orders in question and the norm of the perturbation.

## Main results

* `FarTopology.InstantonClosed.exists_norm_grad_taylor_le`: the formula of Taylor for one
  gradient along a line, word by word.
* `FarTopology.InstantonClosed.exists_norm_iteratedDeriv_gradient_time_le`: the bound.
-/

open Set Filter Topology MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace Nat

noncomputable section

namespace FarTopology.InstantonClosed

/-- The formula of Taylor on a unit interval, with a bound of the next derivative. -/
theorem norm_sub_taylor_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : ℝ → V}
    (hg : ContDiff ℝ ∞ g) {n : ℕ} {t C τ : ℝ}
    (hC : ∀ s ∈ Icc t (t + 1), ‖_root_.iteratedDeriv (n + 1) g s‖ ≤ C) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖g (t + τ) - ∑ k ∈ Finset.range (n + 1), ((k ! : ℝ)⁻¹ * τ ^ k) • _root_.iteratedDeriv k g t‖ ≤
      C * τ ^ (n + 1) := by
  have hd : ∀ k : ℕ, ContDiff ℝ k g := fun k => contDiff_infty.1 hg k
  have hwit : ∀ k, ∀ s ∈ Icc t (t + 1),
      iteratedDerivWithin k g (Icc t (t + 1)) s = _root_.iteratedDeriv k g s := fun k s hs =>
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (lt_add_one t)) (hd k).contDiffAt hs
  have ht : t ∈ Icc t (t + 1) := left_mem_Icc.2 (le_add_of_nonneg_right zero_le_one)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC t ht)
  have h := taylor_mean_remainder_bound (f := g) (n := n) (C := C) ht.2
    (hd (n + 1)).contDiffOn (x := t + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    fun s hs => by rw [hwit (n + 1) s hs]; exact hC s hs
  rw [taylor_within_apply] at h
  simp only [add_sub_cancel_left, hwit _ t ht] at h
  exact h.trans (div_le_self (by have := hτ.1; positivity)
    (by exact_mod_cast Nat.one_le_iff_ne_zero.2 n.factorial_ne_zero))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)

omit [MeasurableSpace M] [BorelSpace M] in
/-- The derivatives along a word add, at a point. -/
theorem iteratedDeriv_word_add (u : List (Fin 3)) {f g : M → ℍ[ℝ]}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) (y : M) :
    e.iteratedDeriv u (f + g) y = e.iteratedDeriv u f y + e.iteratedDeriv u g y :=
  congrFun (iteratedDeriv_add e u hf hg) y

omit [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] in
/-- A multiple of a smooth function is smooth. -/
theorem contMDiff_real_smul {f : M → ℍ[ℝ]} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) (r : ℝ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (r • f) :=
  (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := r)).smul hf

/-- The derivatives in the parameter of the gradient on a line, along a word. -/
theorem iteratedDeriv_word_grad_line (i l : ℕ) {A b : Form M} (hA : IsConnection A)
    (hb : IsConnection b) (w : List (Fin 3)) (a : Fin 3) (x : M) (r : ℝ) :
    _root_.iteratedDeriv l (fun s : ℝ => e.iteratedDeriv w (P.grad i (A + s • b) a) x) r =
      e.iteratedDeriv w (derivAlong (P.grad i) l (A + r • b) b a) x := by
  have := P.compactSpace
  set G : ℝ → Form M := fun s => P.grad i (A + s • b)
  have hG : IsSmoothPath G := fun a => isSmoothFamily_grad_line P i hA hb a
  rw [congrFun (iteratedDeriv_iteratedDeriv_velocity e hG w a x l) r]
  congr 1
  funext y
  refine ((congrFun (iteratedDeriv_iteratedDeriv_velocity e hG [] a y l) r).symm.trans ?_)
  show _root_.iteratedDeriv l (fun s => G s a y) r =
    _root_.iteratedDeriv l (fun s : ℝ => P.grad i (A + r • b + s • b) a y) 0
  rw [show (fun s : ℝ => P.grad i (A + r • b + s • b) a y) = fun s => G (r + s) a y from
    funext fun s => by simp only [G, add_smul, add_assoc]]
  have h := congrFun (iteratedDeriv_comp_const_add l (fun z => G z a y) r) 0
  simpa using h.symm

/-- A derivative along a line of one gradient is bounded along a word by the weight and the
matching power of the direction. -/
theorem exists_norm_derivAlong_word_le (w : List (Fin 3)) (l : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (i : ℕ) (A b : Form M) (R S : ℝ), IsConnection A → IsConnection b → 0 ≤ R → 0 < S →
      HasCBound e w.length R A → HasCBound e w.length S b → ∀ a x,
        ‖e.iteratedDeriv w (derivAlong (P.grad i) l A b a) x‖ ≤
          K * P.weight i * (1 + R) ^ w.length * S ^ l := by
  obtain ⟨K, hK⟩ := P.bound_grad_smooth l w.length
  refine ⟨|K|, abs_nonneg K, fun i A b R S hA hb hR hS hAR hbS a x => ?_⟩
  have hb1 : HasCBound e w.length 1 (S⁻¹ • b) := fun u hu j y => by
    rw [Pi.smul_apply, e.iteratedDeriv_const_smul u _ (hb j).1, Pi.smul_apply, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.2 hS), inv_mul_le_iff₀ hS, mul_one]
    exact hbS u hu j y
  have h := hK i A _ R hA (hb.smul _) hR hAR hb1 w le_rfl a x
  rw [derivAlong_grad_pow_smul P i l hA hb, Pi.smul_apply,
    e.iteratedDeriv_const_smul w _ (isConnection_derivAlong_grad_pow P i l hA hb a).1,
    Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos (inv_pos.2 hS), inv_pow,
    inv_mul_le_iff₀ (by positivity), mul_comm] at h
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
    (by positivity))
  exact mul_le_mul_of_nonneg_right (le_abs_self K) (P.weight_pos i).le

/-- **The formula of Taylor for one gradient**, along a word, with the weight in the remainder. -/
theorem exists_norm_grad_taylor_le (w : List (Fin 3)) (j : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (i : ℕ) (A b : Form M) (R S : ℝ), IsConnection A → IsConnection b → 0 ≤ R → 0 < S →
      HasCBound e w.length R A → HasCBound e w.length S b → ∀ a x,
        ‖e.iteratedDeriv w (P.grad i (A + b) a) x - ∑ l ∈ Finset.range (j + 1),
            (l ! : ℝ)⁻¹ • e.iteratedDeriv w (derivAlong (P.grad i) l A b a) x‖ ≤
          K * P.weight i * (1 + (R + S)) ^ w.length * S ^ (j + 1) := by
  have := P.compactSpace
  obtain ⟨K, hK0, hK⟩ := exists_norm_derivAlong_word_le P w (j + 1)
  refine ⟨K, hK0, fun i A b R S hA hb hR hS hAR hbS a x => ?_⟩
  set g := fun s : ℝ => e.iteratedDeriv w (P.grad i (A + s • b) a) x
  have hg : ContDiff ℝ ∞ g := contDiff_time
    (contMDiff_iteratedDeriv_family e (isSmoothFamily_grad_line P i hA hb a) w) x
  have hC : ∀ r ∈ Icc (0 : ℝ) (0 + 1), ‖_root_.iteratedDeriv (j + 1) g r‖ ≤
      K * P.weight i * (1 + (R + S)) ^ w.length * S ^ (j + 1) := fun r hr => by
    rw [iteratedDeriv_word_grad_line P i (j + 1) hA hb]
    refine hK i _ b (R + S) S (hA.add (hb.smul r)) hb (by linarith) hS (fun u hu c y => ?_)
      hbS a x
    rw [Pi.add_apply, Pi.smul_apply,
      iteratedDeriv_word_add u (hA c).1 (contMDiff_real_smul (hb c).1 r),
      e.iteratedDeriv_const_smul u r (hb c).1, Pi.smul_apply]
    refine (norm_add_le _ _).trans (add_le_add (hAR u hu c y) ?_)
    rw [norm_smul, Real.norm_of_nonneg hr.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hr.2])).trans (hbS u hu c y)
  have h := norm_sub_taylor_le hg hC (τ := 1) ⟨zero_le_one, le_rfl⟩
  simp only [g, zero_add, one_smul, one_pow, mul_one,
    iteratedDeriv_word_grad_line P i _ hA hb, zero_smul, add_zero] at h
  exact h

omit [MeasurableSpace M] [BorelSpace M] in
/-- The derivatives along a word of a combination, at a point. -/
theorem iteratedDeriv_word_sum {κ : Type*} [Fintype κ] (u : List (Fin 3)) (c : κ → ℝ)
    {f : κ → M → ℍ[ℝ]} (hf : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (f k)) (y : M) :
    e.iteratedDeriv u (∑ k, c k • f k) y = ∑ k, c k • e.iteratedDeriv u (f k) y := by
  rw [show (∑ k, c k • f k) = fun z => ∑ k, (c k • f k) z from
      funext fun z => Finset.sum_apply z _ _,
    iteratedDeriv_sum e (fun k => contMDiff_real_smul (hf k) (c k)) u y]
  exact Finset.sum_congr rfl fun k _ => congrFun (e.iteratedDeriv_const_smul u _ (hf k)) y

omit [MeasurableSpace M] [BorelSpace M] in
/-- A polynomial with bounded coefficients and without constant term is small with its argument. -/
theorem hasCBound_polynomial {n j : ℕ} {b : Fin j → Form M} (hb : ∀ k, IsConnection (b k))
    {R τ : ℝ} (hR : ∀ k, HasCBound e n R (b k)) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    HasCBound e n (τ * (j * R)) (∑ k : Fin j, τ ^ ((k : ℕ) + 1) • b k) := fun u hu c y => by
  rw [show (∑ k : Fin j, τ ^ ((k : ℕ) + 1) • b k) c = ∑ k : Fin j, τ ^ ((k : ℕ) + 1) • b k c from
      by simp [Finset.sum_apply], iteratedDeriv_word_sum u _ (fun k => (hb k c).1)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (τ * R)
    fun k _ => ?_).trans_eq (by simp; ring))
  rw [norm_smul, norm_pow, Real.norm_of_nonneg hτ.1, pow_succ']
  exact mul_le_mul (mul_le_of_le_one_right hτ.1 (pow_le_one₀ hτ.1 hτ.2)) (hR k u hu c y)
    (norm_nonneg _) hτ.1

/-- The derivatives along lines of one gradient are polynomials in the directions, with
coefficients bounded by the weight. -/
theorem exists_derivAlong_polynomial (w : List (Fin 3)) (l : ℕ) (R : ℝ) : ∃ Q : ℝ, 0 ≤ Q ∧
    ∀ (i : ℕ) (A : Form M), IsConnection A → HasCBound e w.length R A →
      ∀ {j : ℕ} (b : Fin j → Form M), (∀ k, IsConnection (b k)) →
        (∀ k, HasCBound e w.length R (b k)) → ∀ a x, ∃ q : (Fin l → Fin j) → ℍ[ℝ],
          (∀ p, ‖q p‖ ≤ Q * P.weight i) ∧ ∀ s : Fin j → ℝ,
            e.iteratedDeriv w (derivAlong (P.grad i) l A (∑ k, s k • b k) a) x =
              ∑ p, (∏ k, s (p k)) • q p := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_derivAlong_word_le P w l
  refine ⟨2 ^ l * (K * (1 + |R|) ^ w.length * (l * |R| + 1) ^ l), by positivity,
    fun i A hA hAR {j} b hb hbR a x => ?_⟩
  obtain ⟨D, -, -, hDs, hDdiag, hDc⟩ := exists_derivatives_grad P hA i
  set f : Fin j → PairFields e := fun k => formField e (b k) (hb k)
  have hf : ∀ {κ : Type} [Fintype κ] (g : κ → Fin j) (s : κ → ℝ),
      (toPair (∑ k, s k • f (g k))).2 = ∑ k, s k • b (g k) := fun {κ} _ g s => by
    rw [map_sum, Prod.snd_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, Prod.smul_snd, show toPair (f (g k)) = (0, b (g k)) from toPair_ofPair _ _]
  have hA0 : A + (toPair (0 : PairFields e)).2 = A := by simp
  refine ⟨fun p => e.iteratedDeriv w (D l 0 (f ∘ p) a) x, fun p => ?_, fun s => ?_⟩
  · set T := fun t : Finset (Fin l) => (toPair (∑ k ∈ t, (f ∘ p) k)).2
    have hT : ∀ t, IsConnection (T t) := fun t => (isSmoothPair_toPair _).2.2
    have hTb : ∀ t : Finset (Fin l), HasCBound e w.length (l * |R| + 1) (T t) :=
      fun t u hu c y => by
      have he : T t c = ∑ k : t, (1 : ℝ) • b (p k) c := by
        simp only [T, Function.comp_apply]
        rw [← Finset.sum_coe_sort t]
        have h := congrFun (hf (fun k : t => p k) fun _ => 1) c
        simpa [Finset.sum_apply] using h
      rw [he, iteratedDeriv_word_sum u _ (fun k : t => (hb (p k) c).1)]
      refine ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ |R| fun k _ => ?_)).trans ?_
      · rw [one_smul]
        exact (hbR (p k) u hu c y).trans (le_abs_self R)
      rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      have : (t.card : ℝ) ≤ l := by exact_mod_cast card_finset_fin_le t
      nlinarith [abs_nonneg R]
    have hsm := fun t => (isConnection_derivAlong_grad_pow P i l hA (hT t) a).1
    have h1 := congrArg (fun F : Form M => e.iteratedDeriv w (F a) x)
      (factorial_smul_eq_sum_diagonal (D l 0) (hDs l 0) (f ∘ p))
    simp only [hDdiag, hA0, Pi.smul_apply, Finset.sum_apply] at h1
    rw [iteratedDeriv_word_sum w _ hsm, e.iteratedDeriv_const_smul w _ (hDc l 0 _ a).1,
      Pi.smul_apply] at h1
    have h2 := congrArg (‖·‖) h1
    simp only [norm_smul, RCLike.norm_natCast] at h2
    refine ((le_mul_of_one_le_left (norm_nonneg _) ?_).trans_eq h2).trans
      ((norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
        (K * P.weight i * (1 + |R|) ^ w.length * (l * |R| + 1) ^ l) fun t _ => ?_).trans_eq ?_))
    · exact_mod_cast Nat.one_le_iff_ne_zero.2 l.factorial_ne_zero
    · rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact hK i A _ _ _ hA (hT t) (abs_nonneg R) (by positivity)
        (fun u hu c y => (hAR u hu c y).trans (le_abs_self R)) (hTb t) a x
    · simp only [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      ring
  · have h1 := congrArg (fun F : Form M => F a) (hDdiag l 0 (∑ k, s k • f k))
    have h2 := hf id s
    simp only [id_eq] at h2
    rw [hA0, h2] at h1
    rw [← h1, MultilinearMap.map_sum]
    simp only [MultilinearMap.map_smul_univ, Finset.sum_apply, Pi.smul_apply]
    have h3 := iteratedDeriv_word_sum (e := e) w (fun p : Fin l → Fin j => ∏ k, s (p k))
      (f := fun p => D l 0 (fun k => f (p k)) a) (fun p => (hDc l 0 _ a).1) x
    refine h3.trans (Finset.sum_congr rfl fun p _ => ?_)
    rfl

/-- The divided difference of the derivatives along lines on a polynomial is of the order of the
difference: the terms of lower degree cancel. -/
theorem exists_norm_sum_derivAlong_polynomial_le (w : List (Fin 3)) {j : ℕ} {c : ℕ → ℝ}
    (hc : ∀ k < j, ∑ m ∈ Finset.range (j + 1), c m * (m : ℝ) ^ k = 0) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ℕ) (A : Form M), IsConnection A → HasCBound e w.length R A →
      ∀ b : Fin j → Form M, (∀ k, IsConnection (b k)) → (∀ k, HasCBound e w.length R (b k)) →
      ∀ ε ∈ Icc (0 : ℝ) 1, ∀ a x,
        ‖∑ m ∈ Finset.range (j + 1), c m • ∑ l ∈ Finset.range (j + 1), (l ! : ℝ)⁻¹ •
          e.iteratedDeriv w (derivAlong (P.grad i) l A
            (∑ k : Fin j, ((m : ℝ) * ε) ^ ((k : ℕ) + 1) • b k) a) x‖ ≤
          P.weight i * (C * ε ^ j) := by
  choose Q hQ0 hQ using fun l => exists_derivAlong_polynomial P w l R
  set deg := fun (l : ℕ) (p : Fin l → Fin j) => ∑ k, ((p k : ℕ) + 1) with hdeg
  refine ⟨∑ l ∈ Finset.range (j + 1), ∑ p : Fin l → Fin j,
      |∑ m ∈ Finset.range (j + 1), c m * (m : ℝ) ^ deg l p| * Q l,
    Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun p _ => mul_nonneg (abs_nonneg _) (hQ0 l),
    fun i A hA hAR b hb hbR ε hε a x => ?_⟩
  choose q hqb hq using fun l => hQ l i A hA hAR b hb hbR a x
  have hε0 := hε.1
  simp only [hq, Finset.smul_sum, smul_smul, Finset.prod_pow_eq_pow_sum]
  rw [Finset.sum_comm]
  refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum (g := fun l =>
    ∑ p : Fin l → Fin j, P.weight i * ε ^ j *
      (|∑ m ∈ Finset.range (j + 1), c m * (m : ℝ) ^ deg l p| * Q l)) fun l _ => ?_) (le_of_eq ?_))
  · rw [Finset.sum_comm]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [← Finset.sum_smul, norm_smul, Real.norm_eq_abs,
      show ∑ m ∈ Finset.range (j + 1), c m * ((l ! : ℝ)⁻¹ * (m * ε) ^ deg l p) =
        (l ! : ℝ)⁻¹ * ε ^ deg l p *
          ∑ m ∈ Finset.range (j + 1), c m * (m : ℝ) ^ deg l p by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring, abs_mul,
      abs_of_nonneg (show (0 : ℝ) ≤ (l ! : ℝ)⁻¹ * ε ^ deg l p by positivity)]
    rcases lt_or_ge (deg l p) j with hlt | hge
    · rw [hc _ hlt]
      simp
    · have h1 : (l ! : ℝ)⁻¹ * ε ^ deg l p ≤ ε ^ j :=
        (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀
          (by exact_mod_cast Nat.one_le_iff_ne_zero.2 l.factorial_ne_zero))).trans
          (pow_le_pow_of_le_one hε0 hε.2 hge)
      exact (mul_le_mul (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) (hqb l p)
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun p _ => by ring

/-- The divided difference of one gradient on forms near a polynomial.  The first constant does
not see the distance to the polynomial. -/
theorem exists_norm_dividedDifference_grad_le (w : List (Fin 3)) {j : ℕ} {c : ℕ → ℝ}
    (hc : ∀ k < j, ∑ m ∈ Finset.range (j + 1), c m * (m : ℝ) ^ k = 0) (R : ℝ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ E : ℝ, 0 ≤ E → ∃ C₁ : ℝ, ∀ (i : ℕ) (A : Form M), IsConnection A →
      HasCBound e w.length R A → ∀ b : Fin j → Form M, (∀ k, IsConnection (b k)) →
      (∀ k, HasCBound e w.length R (b k)) → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (j : ℝ) * ε ≤ 1 →
      ∀ r : ℕ → Form M, (∀ m, IsConnection (r m)) →
      (∀ m ≤ j, HasCBound e w.length (ε ^ (j + 1) * E) (r m)) → ∀ a x,
        ‖∑ m ∈ Finset.range (j + 1), c m • e.iteratedDeriv w (P.grad i
            (A + (∑ k : Fin j, ((m : ℝ) * ε) ^ ((k : ℕ) + 1) • b k) + r m) a) x‖ ≤
          P.weight i * (C₀ * ε ^ j + C₁ * ε ^ (j + 1)) := by
  obtain ⟨C₀, hC₀, hC⟩ := exists_norm_sum_derivAlong_polynomial_le P w hc R
  obtain ⟨T, hT0, hT⟩ := exists_norm_grad_taylor_le P w j
  obtain ⟨L, hL0, hL⟩ := exists_norm_grad_taylor_le P w 0
  refine ⟨C₀, hC₀, fun E hE => ?_⟩
  set S := (j : ℝ) * (j * |R|) + 1
  set E₀ := E + 1
  set W := T * (1 + (|R| + S)) ^ w.length * S ^ (j + 1) +
    L * (1 + (|R| + S + E₀)) ^ w.length * E₀
  refine ⟨(∑ m ∈ Finset.range (j + 1), |c m|) * W,
    fun i A hA hAR b hb hbR ε hε hε1 hjε r hr hrE a x => ?_⟩
  have hS : 0 < S := by positivity
  have hE₀ : 0 < E₀ := by positivity
  have hw := (P.weight_pos i).le
  set pol := fun m : ℕ => ∑ k : Fin j, ((m : ℝ) * ε) ^ ((k : ℕ) + 1) • b k
  set X := fun m : ℕ => ∑ l ∈ Finset.range (j + 1), (l ! : ℝ)⁻¹ •
    e.iteratedDeriv w (derivAlong (P.grad i) l A (pol m) a) x
  have hX : ∀ m ∈ Finset.range (j + 1),
      ‖e.iteratedDeriv w (P.grad i (A + pol m + r m) a) x - X m‖ ≤
        P.weight i * ε ^ (j + 1) * W := fun m hm => by
    have hmj : (m : ℝ) ≤ j := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.1 hm)
    have hτ : (m : ℝ) * ε ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (mul_le_mul_of_nonneg_right hmj hε.le).trans hjε⟩
    have hAR' : HasCBound e w.length |R| A := fun u hu d y =>
      (hAR u hu d y).trans (le_abs_self R)
    have hp : IsConnection (pol m) := isConnection_sum _ fun k _ => (hb k).smul _
    have hps : HasCBound e w.length (ε * S) (pol m) := fun u hu d y => by
      refine (hasCBound_polynomial hb (R := |R|)
        (fun k u hu d y => (hbR k u hu d y).trans (le_abs_self R)) hτ u hu d y).trans ?_
      simp only [S]
      nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmj hε.le)
        (show (0 : ℝ) ≤ j * |R| by positivity)]
    have hAp : HasCBound e w.length (|R| + S) (A + pol m) := fun u hu d y => by
      rw [Pi.add_apply, iteratedDeriv_word_add u (hA d).1 (hp d).1]
      exact (norm_add_le _ _).trans (add_le_add (hAR' u hu d y)
        ((hps u hu d y).trans (mul_le_of_le_one_left hS.le hε1)))
    have hrE' : HasCBound e w.length (ε ^ (j + 1) * E₀) (r m) := fun u hu d y =>
      (hrE m (Nat.le_of_lt_succ (Finset.mem_range.1 hm)) u hu d y).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity))
    have h1 := hT i A (pol m) |R| (ε * S) hA hp (abs_nonneg R) (by positivity) hAR' hps a x
    have h2 := hL i (A + pol m) (r m) (|R| + S) (ε ^ (j + 1) * E₀) (hA.add hp) (hr m)
      (by positivity) (by positivity) hAp hrE' a x
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero,
      Nat.cast_one, inv_one, one_smul, pow_one,
      show derivAlong (P.grad i) 0 (A + pol m) (r m) = P.grad i (A + pol m) from
        funext fun a => funext fun x => by simp [derivAlong]] at h2
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (e.iteratedDeriv w (P.grad i (A + pol m) a) x) _).trans ((add_le_add h2 h1).trans ?_)
    calc L * P.weight i * (1 + (|R| + S + ε ^ (j + 1) * E₀)) ^ w.length * (ε ^ (j + 1) * E₀) +
          T * P.weight i * (1 + (|R| + ε * S)) ^ w.length * (ε * S) ^ (j + 1)
        ≤ L * P.weight i * (1 + (|R| + S + E₀)) ^ w.length * (ε ^ (j + 1) * E₀) +
          T * P.weight i * (1 + (|R| + S)) ^ w.length * (ε * S) ^ (j + 1) := by
          gcongr
          · exact mul_le_of_le_one_left hE₀.le (pow_le_one₀ hε.le hε1)
          · exact mul_le_of_le_one_left hS.le hε1
      _ = _ := by simp only [W]; rw [mul_pow]; ring
  calc ‖∑ m ∈ Finset.range (j + 1), c m • e.iteratedDeriv w (P.grad i (A + pol m + r m) a) x‖
      ≤ ‖∑ m ∈ Finset.range (j + 1), c m • X m‖ + ∑ m ∈ Finset.range (j + 1), |c m| *
          ‖e.iteratedDeriv w (P.grad i (A + pol m + r m) a) x - X m‖ := by
        refine (norm_le_norm_add_norm_sub' _
          (∑ m ∈ Finset.range (j + 1), c m • X m)).trans (add_le_add le_rfl ?_)
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
        rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    _ ≤ P.weight i * (C₀ * ε ^ j) +
          ∑ m ∈ Finset.range (j + 1), |c m| * (P.weight i * ε ^ (j + 1) * W) :=
        add_le_add (hC i A hA hAR b hb hbR ε ⟨hε.le, hε1⟩ a x)
          (Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hX m hm) (abs_nonneg _))
    _ = _ := by rw [← Finset.sum_mul]; ring

omit [MeasurableSpace M] [BorelSpace M] in
/-- A smooth path is near its polynomial of Taylor, with the derivatives along words. -/
theorem exists_hasCBound_path_sub_taylor [CompactSpace M] {B : ℝ → Form M} (hB : IsSmoothPath B)
    (hB' : ∀ t, IsConnection (B t)) (n j : ℕ) (t₀ : ℝ) : ∃ E : ℝ, 0 ≤ E ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, HasCBound e n (E * τ ^ (j + 1)) (B (t₀ + τ) - (B t₀ +
        ∑ k : Fin j, τ ^ ((k : ℕ) + 1) •
          (((k : ℕ) + 1) ! : ℝ)⁻¹ • formVelocity^[(k : ℕ) + 1] B t₀)) := by
  have hBsm := isSmoothPath_formVelocity_iterate hB
  have hsm : ∀ k i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (formVelocity^[k] B t₀ i) := fun k i =>
    contMDiff_slice (hBsm k i) t₀
  choose D hD using fun (u : List (Fin 3)) (i : Fin 3) =>
    ((isCompact_Icc (a := t₀) (b := t₀ + 1)).prod
      (isCompact_univ (X := M))).exists_bound_of_continuousOn
        (contMDiff_iteratedDeriv_family e (hBsm (j + 1) i) u).continuous.continuousOn
  set W := (List.finite_length_le (Fin 3) n).toFinset
  refine ⟨∑ u ∈ W, ∑ i, |D u i|, Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun i _ =>
    abs_nonneg _, fun τ hτ u hu i y => ?_⟩
  set g := fun s => e.iteratedDeriv u (B s i) y with hgdef
  have hg : ContDiff ℝ ∞ g := contDiff_time (contMDiff_iteratedDeriv_family e (hB i) u) y
  have hgk := iteratedDeriv_iteratedDeriv_velocity e hB u i y
  have hbd : ∀ s ∈ Icc t₀ (t₀ + 1), ‖_root_.iteratedDeriv (j + 1) g s‖ ≤ |D u i| := fun s hs => by
    rw [hgk]
    exact (hD u i (s, y) ⟨hs, trivial⟩).trans (le_abs_self _)
  have hu' : u ∈ W := by simpa [W] using hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((Finset.single_le_sum
    (f := fun i => |D u i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f := fun u => ∑ i, |D u i|)
      (fun u _ => Finset.sum_nonneg fun i _ => abs_nonneg _) hu')) (pow_nonneg hτ.1 _))
  refine le_of_eq_of_le (congrArg _ ?_) (norm_sub_taylor_le hg hbd hτ)
  set coef := fun k : Fin j => τ ^ ((k : ℕ) + 1) * (((k : ℕ) + 1) ! : ℝ)⁻¹
  have hp : (∑ k : Fin j, τ ^ ((k : ℕ) + 1) •
      (((k : ℕ) + 1) ! : ℝ)⁻¹ • formVelocity^[(k : ℕ) + 1] B t₀) i =
      ∑ k : Fin j, coef k • formVelocity^[(k : ℕ) + 1] B t₀ i := by
    simp [coef, Finset.sum_apply, smul_smul]
  have hps : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
      (∑ k : Fin j, coef k • formVelocity^[(k : ℕ) + 1] B t₀ i) :=
    Finset.sum_induction _ (fun f => ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) (fun f g hf hg => hf.add hg)
      contMDiff_const fun k _ => contMDiff_real_smul (hsm _ i) _
  have hsub := iteratedDeriv_word_add (e := e) u
    (f := B (t₀ + τ) i - (B t₀ i + ∑ k : Fin j, coef k • formVelocity^[(k : ℕ) + 1] B t₀ i))
    (g := B t₀ i + ∑ k : Fin j, coef k • formVelocity^[(k : ℕ) + 1] B t₀ i)
    ((hB' _ i).1.sub ((hB' t₀ i).1.add hps)) ((hB' t₀ i).1.add hps) y
  rw [sub_add_cancel] at hsub
  rw [Pi.sub_apply, Pi.add_apply, hp, eq_sub_of_add_eq hsub.symm,
    iteratedDeriv_word_add u (hB' t₀ i).1 hps, iteratedDeriv_word_sum u _ (fun k => hsm _ i),
    Finset.sum_range_succ', Finset.sum_range
      (f := fun k => ((((k + 1) ! : ℕ) : ℝ)⁻¹ * τ ^ (k + 1)) • _root_.iteratedDeriv (k + 1) g t₀),
    add_comm (∑ _, _)]
  simp only [hgk, coef, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul, one_smul,
    Function.iterate_zero_apply, mul_comm (τ ^ _), hgdef]

/-- Along words the gradient of a perturbation is the series of the gradients. -/
theorem iteratedDeriv_gradient_eq_tsum (π : P.Element) {A : Form M} (hA : IsConnection A)
    (w : List (Fin 3)) (a : Fin 3) (x : M) :
    Summable (fun i => π.1 i • e.iteratedDeriv w (P.grad i A a) x) ∧
      e.iteratedDeriv w (P.gradient π A a) x =
        ∑' i, π.1 i • e.iteratedDeriv w (P.grad i A a) x := by
  have := P.compactSpace
  have hsm := fun i => ((P.isGradient i A hA).1 a).1
  have hsup : ∀ k : ℕ, ∃ v : ℕ → ℝ, Summable v ∧ ∀ i (u : List (Fin 3)), u.length ≤ k →
      ∀ y, ‖e.iteratedDeriv u (π.1 i • P.grad i A a) y‖ ≤ v i := by
    intro k
    obtain ⟨R, hR0, hR⟩ := hA.exists_hasCBound e k
    obtain ⟨K, hK⟩ := P.bound_grad_smooth 0 k
    refine ⟨fun i => K * (1 + R) ^ k * (P.weight i * |π.1 i|), π.2.mul_left _,
      fun i u hu y => ?_⟩
    have h := hK i A 0 R hA isConnection_trivial hR0 hR
      (PerturbationFamily.hasCBound_zero k) u hu a y
    rw [show derivAlong (P.grad i) 0 A 0 = P.grad i A from
      funext fun a => funext fun x => by simp [derivAlong]] at h
    rw [e.iteratedDeriv_const_smul u _ (hsm i), Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by ring)
  have heq : ∀ i, e.iteratedDeriv w (π.1 i • P.grad i A a) x =
      π.1 i • e.iteratedDeriv w (P.grad i A a) x := fun i =>
    congrFun (e.iteratedDeriv_const_smul w _ (hsm i)) x
  obtain ⟨v, hv, hvb⟩ := hsup w.length
  refine ⟨.of_norm_bounded hv fun i => heq i ▸ hvb i w le_rfl x, ?_⟩
  simp only [← heq]
  exact congrFun (iteratedDeriv_tsum (fun i => contMDiff_real_smul (hsm i) (π.1 i)) hsup w) x

/-- **The derivatives in time of the gradient along a path.**  A smooth function of time that
agrees near `t₀` with a derivative along a word of the gradient along the path has derivative of
order `j` at `t₀` bounded by the norm of the perturbation, with a constant that sees the path only
through its derivatives at `t₀` up to these orders. -/
theorem exists_norm_iteratedDeriv_gradient_time_le (w : List (Fin 3)) (j : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (π : P.Element) (B : ℝ → Form M), IsSmoothPath B →
      (∀ t, IsConnection (B t)) → ∀ t₀ : ℝ,
      (∀ k ≤ j, HasCBound e w.length R (formVelocity^[k] B t₀)) →
      ∀ (a : Fin 3) (x : M) (h : ℝ → ℍ[ℝ]), ContDiff ℝ ∞ h →
        (∀ᶠ t in 𝓝 t₀, h t = e.iteratedDeriv w (P.gradient π (B t) a) x) →
          ‖_root_.iteratedDeriv j h t₀‖ ≤ C * P.norm π := by
  have := P.compactSpace
  obtain ⟨c, hc⟩ := exists_node_weights (Nat.lt_succ_self j)
  set N := Finset.range (j + 1)
  have hlow : ∀ k < j, ∑ m ∈ N, c m * (m : ℝ) ^ k = 0 := fun k hk => by
    rw [hc k (hk.trans (Nat.lt_succ_self j)), if_neg hk.ne]
  obtain ⟨C₀, hC₀, hone⟩ := exists_norm_dividedDifference_grad_le P w hlow R
  refine ⟨C₀, hC₀, fun π B hB hB' t₀ hBR a x h hh heq => ?_⟩
  have hBk : ∀ k t, IsConnection (formVelocity^[k] B t) := fun k => by
    induction k with
    | zero => exact hB'
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact isConnection_formVelocity (isSmoothPath_formVelocity_iterate hB k) ih
  set b : Fin j → Form M := fun k => (((k : ℕ) + 1) ! : ℝ)⁻¹ • formVelocity^[(k : ℕ) + 1] B t₀
  have hbR : ∀ k, HasCBound e w.length R (b k) := fun k u hu i y => by
    simp only [b, Pi.smul_apply]
    rw [e.iteratedDeriv_const_smul u _ (hBk _ t₀ i).1, Pi.smul_apply, norm_smul,
      norm_inv, RCLike.norm_natCast]
    refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ?_)).trans
      (hBR _ k.isLt u hu i y)
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  obtain ⟨E, hE0, hE⟩ := exists_hasCBound_path_sub_taylor (e := e) hB hB' w.length j t₀
  obtain ⟨C₁, hC₁⟩ := hone (E * (j : ℝ) ^ (j + 1)) (by positivity)
  obtain ⟨H, hH⟩ := (isCompact_Icc (a := t₀) (b := t₀ + 1)).exists_bound_of_continuousOn
    (hh.continuous_iteratedDeriv (j + 1) (by exact_mod_cast le_top)).continuousOn
  set H₁ := ∑ m ∈ N, |c m| * (|H| * (m : ℝ) ^ (j + 1))
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ m ∈ N,
      h (t₀ + m * ε) = e.iteratedDeriv w (P.gradient π (B (t₀ + m * ε)) a) x := by
    refine (Finset.eventually_all N).2 fun m _ => ?_
    have ht : Tendsto (fun ε : ℝ => t₀ + m * ε) (𝓝[>] 0) (𝓝 t₀) := by
      have := ((continuous_const_mul (m : ℝ)).const_add t₀).tendsto (0 : ℝ)
      simpa using this.mono_left nhdsWithin_le_nhds
    exact ht.eventually heq
  refine ge_of_tendsto (f := fun ε : ℝ => C₀ * P.norm π + (C₁ * P.norm π + H₁) * ε)
    (x := 𝓝[>] (0 : ℝ)) ?_ ?_
  · have := ((continuous_const_mul (C₁ * P.norm π + H₁)).const_add (C₀ * P.norm π)).tendsto
      (0 : ℝ)
    simpa using this.mono_left nhdsWithin_le_nhds
  filter_upwards [hev, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / (j + 1) by positivity))] with ε hval hε hεs
  replace hε : (0 : ℝ) < ε := hε
  have hεj : ε * ((j : ℝ) + 1) < 1 := (lt_div_iff₀ (by positivity)).1 hεs
  have hε1 : ε ≤ 1 := by nlinarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j]
  have hjε : (j : ℝ) * ε ≤ 1 := by nlinarith
  have hτ : ∀ m ∈ N, (m : ℝ) * ε ∈ Icc (0 : ℝ) 1 ∧ (m : ℝ) ≤ j := fun m hm => by
    have hmj : (m : ℝ) ≤ j := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.1 hm)
    exact ⟨⟨by positivity, (mul_le_mul_of_nonneg_right hmj hε.le).trans hjε⟩, hmj⟩
  -- the divided difference of the series
  have hser : ‖∑ m ∈ N, c m • h (t₀ + m * ε)‖ ≤
      P.norm π * (C₀ * ε ^ j + C₁ * ε ^ (j + 1)) := by
    set pol := fun m : ℕ => ∑ k : Fin j, ((m : ℝ) * ε) ^ ((k : ℕ) + 1) • b k
    set r := fun m : ℕ => B (t₀ + m * ε) - (B t₀ + pol m)
    have hp : ∀ m, IsConnection (pol m) := fun m =>
      isConnection_sum _ fun k _ => ((hBk _ t₀).smul _).smul _
    have hr : ∀ m, IsConnection (r m) := fun m => by
      rw [show r m = B (t₀ + m * ε) + (-1 : ℝ) • (B t₀ + pol m) by simp only [r]; module]
      exact (hB' (t₀ + m * ε)).add (((hB' t₀).add (hp m)).smul (-1))
    have hrE : ∀ m ≤ j, HasCBound e w.length (ε ^ (j + 1) * (E * (j : ℝ) ^ (j + 1))) (r m) :=
      fun m hm u hu d y => by
      obtain ⟨hm', hmj⟩ := hτ m (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
      refine (hE _ hm' u hu d y).trans ?_
      rw [mul_comm (ε ^ _), mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg m) hmj _) hE0) (by positivity)
    set q := fun (i m : ℕ) => e.iteratedDeriv w (P.grad i (B (t₀ + m * ε)) a) x
    have hq := fun m : ℕ => iteratedDeriv_gradient_eq_tsum P π (hB' (t₀ + m * ε)) w a x
    have hi : ∀ i, ‖∑ m ∈ N, c m • q i m‖ ≤
        P.weight i * (C₀ * ε ^ j + C₁ * ε ^ (j + 1)) := fun i => by
      refine le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun m _ => ?_))
        (hC₁ i (B t₀) (hB' t₀) (hBR 0 (Nat.zero_le j)) b (fun k => (hBk _ t₀).smul _) hbR ε hε
          hε1 hjε r hr hrE a x)
      simp [q, r, pol]
    have hsw : ∑ m ∈ N, c m • ∑' i, π.1 i • q i m =
        ∑' i, π.1 i • ∑ m ∈ N, c m • q i m := by
      simp only [← tsum_const_smul'', ← Summable.tsum_finsetSum
        fun m _ => (hq m).1.const_smul (c m), Finset.smul_sum, q]
      exact tsum_congr fun i => Finset.sum_congr rfl fun m _ => smul_comm _ _ _
    rw [Finset.sum_congr rfl fun m hm => by rw [hval m hm, (hq m).2], hsw]
    refine (tsum_of_norm_bounded (π.2.mul_left (C₀ * ε ^ j + C₁ * ε ^ (j + 1))).hasSum
      fun i => ?_).trans_eq (by rw [tsum_mul_left]; exact mul_comm _ _)
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hi i) (abs_nonneg _)).trans_eq (by ring)
  -- the divided difference of the function
  set T := fun m : ℕ => ∑ k ∈ N, ((k ! : ℝ)⁻¹ * ((m : ℝ) * ε) ^ k) • _root_.iteratedDeriv k h t₀
  have hTsum : ∑ m ∈ N, c m • T m = ε ^ j • _root_.iteratedDeriv j h t₀ := by
    simp only [T, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, Finset.sum_eq_single j]
    · rw [← Finset.sum_smul]
      congr 1
      calc ∑ m ∈ N, c m * ((j ! : ℝ)⁻¹ * ((m : ℝ) * ε) ^ j)
          = (j ! : ℝ)⁻¹ * ε ^ j * ∑ m ∈ N, c m * (m : ℝ) ^ j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ => by ring
        _ = ε ^ j := by
            rw [hc j (Nat.lt_succ_self j), if_pos rfl]
            field_simp [Nat.cast_ne_zero.2 j.factorial_ne_zero]
    · intro k hk hne
      rw [← Finset.sum_smul]
      refine smul_eq_zero_of_left ?_ _
      calc ∑ m ∈ N, c m * ((k ! : ℝ)⁻¹ * ((m : ℝ) * ε) ^ k)
          = (k ! : ℝ)⁻¹ * ε ^ k * ∑ m ∈ N, c m * (m : ℝ) ^ k := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ => by ring
        _ = 0 := by rw [hc k (Finset.mem_range.1 hk), if_neg hne, mul_zero]
    · exact fun hn => absurd (Finset.self_mem_range_succ j) hn
  have hrem : ∀ m ∈ N, ‖h (t₀ + m * ε) - T m‖ ≤ |H| * ((m : ℝ) * ε) ^ (j + 1) := fun m hm =>
    norm_sub_taylor_le hh (fun s hs => (hH s hs).trans (le_abs_self H)) (hτ m hm).1
  have hmain : ε ^ j * ‖_root_.iteratedDeriv j h t₀‖ ≤
      ε ^ j * (C₀ * P.norm π + (C₁ * P.norm π + H₁) * ε) := by
    calc ε ^ j * ‖_root_.iteratedDeriv j h t₀‖ = ‖∑ m ∈ N, c m • T m‖ := by
          rw [hTsum, norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ ‖∑ m ∈ N, c m • h (t₀ + m * ε)‖ +
            ∑ m ∈ N, |c m| * (|H| * ((m : ℝ) * ε) ^ (j + 1)) := by
          refine (norm_le_norm_add_norm_sub' _ (∑ m ∈ N, c m • h (t₀ + m * ε))).trans
            (add_le_add le_rfl ?_)
          rw [← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, norm_sub_rev]
          exact mul_le_mul_of_nonneg_left (hrem m hm) (abs_nonneg _)
      _ ≤ P.norm π * (C₀ * ε ^ j + C₁ * ε ^ (j + 1)) + H₁ * ε ^ (j + 1) := by
          refine add_le_add hser (le_of_eq ?_)
          simp only [H₁, Finset.sum_mul, mul_pow]
          exact Finset.sum_congr rfl fun m _ => by ring
      _ = _ := by ring
  exact le_of_mul_le_mul_left hmain (by positivity)

end FarTopology.InstantonClosed
