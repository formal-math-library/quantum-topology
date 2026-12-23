/-
The bracket of the smeared currents of the free boson.
-/
import Canon.Lemmas.ComplementaryLemmas.TorusState.ChiralStates

/-!
# The bracket of the smeared currents of the free boson

The modes of the current satisfy `[a_m, a_n] = m δ_{m+n}`, so that the commutator of two smeared
currents is a number. On the square torus, for modes of the cycles `D` and `C`, this number is
`-#(D, C) / (2πi)`.

## Main results

* `ComplementaryLemmas.TorusState.oscillatorMode_comm`: the commutator of the modes.
* `ComplementaryLemmas.TorusState.exists_smear_comm`: the commutator of the smeared currents is a number.
* `ComplementaryLemmas.TorusState.smear_comm`: this number on the square torus.
* `ComplementaryLemmas.TorusState.eq_of_smear_B`: the normalisation of the chiral states that the bracket
  forces.
-/

open Complex MvPolynomial VertexOperator FreeBoson Manifold
open Manifold.SquareTorus (proj)
open scoped Real

noncomputable section

namespace ComplementaryLemmas.TorusState

/-- The modes on a sector. -/
theorem oscillatorMode_apply (osc : ℕ → ℕ ⊕ ℕ) (charge : ℤ × ℤ → ℝ) (n : ℤ) (v : StateSpace)
    (nm : ℤ × ℤ) : oscillatorMode osc charge n v nm =
      if n < 0 then X (osc ((-n).toNat - 1)) * v nm else
        if n = 0 then (charge nm : ℂ) • v nm else (n : ℂ) • pderiv (osc (n.toNat - 1)) (v nm) := by
  rw [oscillatorMode]
  split_ifs with h1 h2
  · rfl
  · induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => rw [map_add, Finsupp.add_apply, hv, hw, Finsupp.add_apply, smul_add]
    | single k f =>
      rw [Finsupp.lsum_single, LinearMap.smul_apply, Finsupp.lsingle_apply, Finsupp.smul_apply]
      by_cases h : k = nm
      · rw [h]
      · rw [Finsupp.single_eq_of_ne' h, smul_zero, smul_zero]
  · rfl

/-- **The commutator of the modes.** -/
theorem oscillatorMode_comm {osc : ℕ → ℕ ⊕ ℕ} (hosc : Function.Injective osc)
    (charge : ℤ × ℤ → ℝ) (m n : ℤ) (v : StateSpace) :
    oscillatorMode osc charge m (oscillatorMode osc charge n v) -
      oscillatorMode osc charge n (oscillatorMode osc charge m v) =
        (if m + n = 0 then (m : ℂ) else 0) • v := by
  have hp : ∀ i : ℕ ⊕ ℕ, pderiv (R := ℂ) i = Gaussian.constDer (Pi.single i (1 : ℂ)) := fun i =>
    MvPolynomial.derivation_ext fun k => by
      rw [pderiv_X, Gaussian.constDer_X, Pi.single_apply, Pi.single_apply, apply_ite C, C_1, C_0]
  have hcomm : ∀ i j (f : Fock), pderiv i (pderiv j f) = pderiv j (pderiv i f) := fun i j f => by
    rw [hp, hp, Gaussian.constDer_comm]
  refine Finsupp.ext fun nm => ?_
  rw [Finsupp.sub_apply, Finsupp.smul_apply]
  simp only [oscillatorMode_apply]
  have hd : ∀ (i j : ℤ) (f : Fock), i < 0 → 0 < j →
      pderiv (osc (j.toNat - 1)) (X (osc ((-i).toNat - 1)) * f) =
        X (osc ((-i).toNat - 1)) * pderiv (osc (j.toNat - 1)) f + if i + j = 0 then f else 0 := by
    intro i j f hi hj
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    congr 1
    split_ifs with h
    · rw [show (-i).toNat = j.toNat by omega, pderiv_X_self, mul_one]
    · rw [pderiv_X_of_ne fun h1 => h (by have := hosc h1; omega), mul_zero]
  rcases lt_trichotomy m 0 with hm | hm | hm
  all_goals rcases lt_trichotomy n 0 with hn | hn | hn
  · rw [if_pos hm, if_pos hn, if_pos hn, if_pos hm, if_neg (by omega), zero_smul]
    ring
  · subst hn
    simp [hm, hm.ne]
  · have h1 := hd m n (v nm) hm hn
    simp only [hm, hn.not_gt, hn.ne', if_true, if_false, h1, smul_add, mul_smul_comm]
    split_ifs with h
    · rw [show (n : ℂ) = -m by
        rw [eq_neg_iff_add_eq_zero, add_comm]
        exact_mod_cast h]
      module
    · simp
  · subst hm
    simp [hn, hn.ne]
  · subst hm hn
    simp
  · subst hm
    simp only [hn.not_gt, hn.ne', lt_irrefl, if_true, if_false, Derivation.map_smul, Int.cast_zero,
      ite_self, zero_smul]
    rw [smul_comm, sub_self]
  · have h1 := hd n m (v nm) hn hm
    simp only [hn, hm.not_gt, hm.ne', if_true, if_false, h1, smul_add, mul_smul_comm, add_comm n]
    split_ifs with h
    · module
    · simp
  · subst hn
    simp only [hm.not_gt, hm.ne', lt_irrefl, if_true, if_false, Derivation.map_smul, add_zero,
      zero_smul]
    rw [smul_comm, sub_self]
  · simp [hm.not_gt, hm.ne', hn.not_gt, hn.ne', hcomm (osc (m.toNat - 1)), smul_comm (m : ℂ),
      (add_pos hm hn).ne']

/-- **The commutator of two smeared currents is a number.** -/
theorem exists_smear_comm {V : Type*} [AddCommGroup V] [Module ℂ V] {J : VertexOperator ℂ V}
    (hJ : ∀ m n v, ncoeff J m (ncoeff J n v) - ncoeff J n (ncoeff J m v) =
      (if m + n = 0 then (m : ℂ) else 0) • v) (F G : LaurentSeries ℂ) :
    ∃ κ : ℂ, ∀ v, smear J F (smear J G v) - smear J G (smear J F v) = κ • v := by
  obtain ⟨N₁, h1⟩ := Laurent.exists_coeff_eq_zero F
  obtain ⟨N₂, h2⟩ := Laurent.exists_coeff_eq_zero G
  set N : ℤ := -(N₁ + N₂ : ℕ) with hN
  have hF : ∀ i < N, F.coeff i = 0 := fun i hi => h1 i (by omega)
  have hG : ∀ i < N, G.coeff i = 0 := fun i hi => h2 i (by omega)
  refine ⟨∑ i ∈ Finset.Ico N (-N + 1), F.coeff i * G.coeff (-i) * i, fun v => ?_⟩
  have hB : ∀ w : V, ∃ M : ℤ, ∀ i, M ≤ i → ncoeff J i w = 0 := fun w =>
    ⟨-((HahnModule.of ℂ).symm (J w)).order, fun i hi => ncoeff_eq_zero_of_lt_order J i w (by omega)⟩
  choose B hB using hB
  -- a common bound for the modes that act
  obtain ⟨M, hM0, hM1, hM2⟩ : ∃ M : ℤ, -N + 1 ≤ M ∧ (∀ i, M ≤ i → ncoeff J i v = 0) ∧
      ∀ j, N ≤ j → ∀ i, M ≤ i → ncoeff J i (ncoeff J j v) = 0 := by
    obtain ⟨M, hM⟩ := ((Finset.Ico N (B v)).image fun j => B (ncoeff J j v)).bddAbove
    refine ⟨max (-N + 1) (max (B v) M), le_max_left _ _, fun i hi => hB v i (by omega),
      fun j hj i hi => ?_⟩
    by_cases hjv : B v ≤ j
    · rw [hB v j hjv, map_zero]
    · have h3 := hM (Finset.mem_coe.2 (Finset.mem_image_of_mem (fun j => B (ncoeff J j v))
        (Finset.mem_Ico.2 ⟨hj, not_le.1 hjv⟩)))
      exact hB _ i (by omega)
  have h3 : ∀ {F G : LaurentSeries ℂ}, (∀ i < N, F.coeff i = 0) → (∀ i < N, G.coeff i = 0) →
      smear J F (smear J G v) = ∑ i ∈ Finset.Ico N M, ∑ j ∈ Finset.Ico N M,
        (F.coeff i * G.coeff j) • ncoeff J i (ncoeff J j v) := fun {F G} hF hG => by
    rw [smear_apply J G v hG hM1, map_neg, map_sum, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [map_smul, smear_apply J F _ hF (hM2 j (Finset.mem_Ico.1 hj).1), smul_neg, neg_neg,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, mul_comm]
  have h4 : ∀ i ∈ Finset.Ico N M, ∑ j ∈ Finset.Ico N M, (F.coeff i * G.coeff j) •
      (ncoeff J i (ncoeff J j v) - ncoeff J j (ncoeff J i v)) =
        (F.coeff i * G.coeff (-i) * i) • v := fun i hi => by
    rw [Finset.mem_Ico] at hi
    by_cases h5 : -i ∈ Finset.Ico N M
    · rw [Finset.sum_eq_single_of_mem (-i) h5 fun j _ hj => by
        rw [hJ, if_neg (by omega), zero_smul, smul_zero], hJ, if_pos (by omega), smul_smul]
    · rw [Finset.mem_Ico] at h5
      rw [hG (-i) (by omega), mul_zero, zero_mul, zero_smul]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      rw [hJ, if_neg (by omega), zero_smul, smul_zero]
  have h5 : ∑ i ∈ Finset.Ico N (-N + 1), F.coeff i * G.coeff (-i) * i =
      ∑ i ∈ Finset.Ico N M, F.coeff i * G.coeff (-i) * i := by
    refine Finset.sum_subset (Finset.Ico_subset_Ico_right hM0) fun i _ hi => ?_
    rw [Finset.mem_Ico] at hi
    by_cases h6 : i < N
    · rw [hF i h6, zero_mul, zero_mul]
    · rw [hG (-i) (by omega), mul_zero, zero_mul]
  rw [h3 hF hG, h3 hG hF, Finset.sum_comm (f := fun i j => (G.coeff i * F.coeff j) •
    ncoeff J i (ncoeff J j v)), ← Finset.sum_sub_distrib, h5, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← h4 i hi, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (G.coeff j), smul_sub]

/-- The modes of the current. -/
theorem ncoeff_current_comm (R : ℝ) (m n : ℤ) (v : StateSpace) :
    ncoeff (current R) m (ncoeff (current R) n v) - ncoeff (current R) n (ncoeff (current R) m v) =
      (if m + n = 0 then (m : ℂ) else 0) • v := by
  have h : ∀ n, ncoeff (current R) n = mode R n := fun n => by
    rw [current, ncoeff_of_coeff]
    congr 1
    ring
  rw [h, h]
  exact oscillatorMode_comm Sum.inl_injective _ m n v

/-- The modes of the antiholomorphic current. -/
theorem ncoeff_currentBar_comm (R : ℝ) (m n : ℤ) (v : StateSpace) :
    ncoeff (currentBar R) m (ncoeff (currentBar R) n v) -
      ncoeff (currentBar R) n (ncoeff (currentBar R) m v) =
        (if m + n = 0 then (m : ℂ) else 0) • v := by
  have h : ∀ n, ncoeff (currentBar R) n = modeBar R n := fun n => by
    rw [currentBar, ncoeff_of_coeff]
    congr 1
    ring
  rw [h, h]
  exact oscillatorMode_comm Sum.inr_injective _ m n v

/-- Operators that act on a family of functionals by combinations of `p` and `∂/∂p` and whose
commutator is a number. -/
theorem eq_of_action {V : Type*} [AddCommGroup V] [Module ℂ V] {S : ℂ → Module.Dual ℂ V} {v₀ : V}
    (h0 : S 0 v₀ ≠ 0) (hS : ∀ v, Differentiable ℂ fun p => S p v) {A B : Module.End ℂ V}
    {a a' b b' κ : ℂ} (hA : ∀ p v, S p (A v) = a * p * S p v + a' * deriv (fun p => S p v) p)
    (hB : ∀ p v, S p (B v) = b * p * S p v + b' * deriv (fun p => S p v) p)
    (hκ : ∀ v, A (B v) - B (A v) = κ • v) : κ = a' * b - a * b' := by
  have h1 : ∀ {A : Module.End ℂ V} {a a' : ℂ},
      (∀ p v, S p (A v) = a * p * S p v + a' * deriv (fun p => S p v) p) →
        deriv (fun p => S p (A v₀)) 0 = a * S 0 v₀ + a' * deriv (deriv fun p => S p v₀) 0 :=
    fun {A a a'} hA => by
      have h2 : HasDerivAt (fun p : ℂ => a * p) a 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul a
      have h3 := ((hS v₀).analyticAt 0).deriv.differentiableAt.hasDerivAt.const_mul a'
      have h4 := (h2.fun_mul (hS v₀ 0).hasDerivAt).fun_add h3
      rw [funext fun p => hA p v₀, h4.deriv]
      ring
  have h2 := congrArg (S 0) (hκ v₀)
  rw [map_sub, map_smul, smul_eq_mul, hA 0 (B v₀), hB 0 (A v₀), h1 hA, h1 hB] at h2
  refine mul_right_cancel₀ h0 ?_
  linear_combination -h2

variable {c : BoundaryCoordinates SquareTorus 1} {s : ℂ}

/-- **The commutator of the modes of two cycles** of the torus, as operators on the bras. -/
theorem smear_comm (R : ℝ) (hs : s ≠ 0) (h0 : c.point 0 = 0)
    (hc : ∀ w, (c.coord 0).symm w = proj (s * w)) {C D : ℤ × ℤ} {F G : LaurentSeries ℂ}
    (hF : F ∈ RiemannSurface.integralCycleModes c intersection torusLoop D)
    (hG : G ∈ RiemannSurface.integralCycleModes c intersection torusLoop C) (v : StateSpace) :
    smear (current R) F (smear (current R) G v) - smear (current R) G (smear (current R) F v) =
      (-(2 * π * I)⁻¹ * intersection D C) • v := by
  obtain ⟨S, hS0, hSd, -, hS⟩ := exists_chiralStates R hs h0 hc
  obtain ⟨κ, hκ⟩ := exists_smear_comm (ncoeff_current_comm R) F G
  have h1 := eq_of_action (S := S) (v₀ := vertexState 0) (hS0 0 ▸ Complex.exp_ne_zero _) hSd
    (a := D.1) (a' := D.2 * (2 * π * I)⁻¹) (b := C.1) (b' := C.2 * (2 * π * I)⁻¹)
    (fun p v => by rw [hS D F hF, mul_assoc (D.2 : ℂ)])
    (fun p v => by rw [hS C G hG, mul_assoc (C.2 : ℂ)]) hκ
  rw [hκ, h1, intersection_apply]
  congr 1
  push_cast
  ring

/-- The same for the antiholomorphic current and the conjugate modes. -/
theorem smear_conj_comm (R : ℝ) (hs : s ≠ 0) (h0 : c.point 0 = 0)
    (hc : ∀ w, (c.coord 0).symm w = proj (s * w)) {C D : ℤ × ℤ} {F G : LaurentSeries ℂ}
    (hF : F ∈ RiemannSurface.integralCycleModes c intersection torusLoop D)
    (hG : G ∈ RiemannSurface.integralCycleModes c intersection torusLoop C) (v : StateSpace) :
    smear (currentBar R) (F.map (starRingEnd ℂ)) (smear (currentBar R) (G.map (starRingEnd ℂ)) v) -
      smear (currentBar R) (G.map (starRingEnd ℂ))
        (smear (currentBar R) (F.map (starRingEnd ℂ)) v) =
      ((2 * π * I)⁻¹ * intersection D C) • v := by
  obtain ⟨S, hS0, hSd, -, hS⟩ := exists_antichiralStates R hs h0 hc
  obtain ⟨κ, hκ⟩ := exists_smear_comm (ncoeff_currentBar_comm R) (F.map (starRingEnd ℂ))
    (G.map (starRingEnd ℂ))
  have h1 := eq_of_action (S := S) (v₀ := vertexState 0) (hS0 0 ▸ Complex.exp_ne_zero _) hSd
    (a := D.1) (a' := -(D.2 * (2 * π * I)⁻¹)) (b := C.1) (b' := -(C.2 * (2 * π * I)⁻¹))
    (fun p v => by rw [hS D F hF]; ring) (fun p v => by rw [hS C G hG]; ring) hκ
  rw [hκ, h1, intersection_apply]
  congr 1
  push_cast
  ring

/-- The commutator of two operators, of which one acts on a family of functionals by `p` and the
other by a multiple of `∂/∂p`, is this multiple. Differentiability in `p` is not assumed. -/
theorem eq_of_comm {V : Type*} [AddCommGroup V] [Module ℂ V] {S : ℂ → Module.Dual ℂ V}
    (h1 : S 1 ≠ 0) {A B : Module.End ℂ V} {β κ : ℂ} (hβ : β ≠ 0)
    (hAB : ∀ v, A (B v) - B (A v) = β • v)
    (hA : ∀ p v, S p (A v) = κ * deriv (fun p => S p v) p) (hB : ∀ p v, S p (B v) = p * S p v) :
    κ = β := by
  obtain ⟨v, hv⟩ : ∃ v, S 1 v ≠ 0 := by
    by_contra! h
    exact h1 (LinearMap.ext h)
  have h2 := congrArg (S 1) (hAB v)
  rw [map_sub, map_smul, smul_eq_mul, hA 1 (B v), hB 1 (A v), hA 1 v, one_mul,
    funext fun p => hB p v] at h2
  by_cases hd : DifferentiableAt ℂ (fun p => S p v) 1
  · rw [((hasDerivAt_id' (1 : ℂ)).fun_mul hd.hasDerivAt).deriv] at h2
    refine mul_right_cancel₀ hv ?_
    linear_combination h2
  · have hd' : ¬DifferentiableAt ℂ (fun p => p * S p v) 1 := fun h => hd (by
      refine ((differentiableAt_inv one_ne_zero).fun_mul h).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds (one_ne_zero (α := ℂ))] with p hp
      rw [inv_mul_cancel_left₀ hp])
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd', mul_zero,
      sub_zero] at h2
    exact absurd h2.symm (mul_ne_zero hβ hv)

/-- **The normalisation of the chiral states**: if the modes of the cycle `A` act by `p` and those
of `B` by a multiple of `∂/∂p`, then by `(2πi)⁻¹ ∂/∂p`. -/
theorem eq_of_smear_B (R : ℝ) (hs : s ≠ 0) (h0 : c.point 0 = 0)
    (hc : ∀ w, (c.coord 0).symm w = proj (s * w)) {S : ℂ → Module.Dual ℂ StateSpace} (h1 : S 1 ≠ 0)
    {κ : ℂ} (hA : ∀ p, ∀ G ∈ RiemannSurface.integralCycleModes c intersection torusLoop (1, 0), ∀ v,
      S p (smear (current R) G v) = p * S p v)
    (hB : ∀ p, ∀ F ∈ RiemannSurface.integralCycleModes c intersection torusLoop (0, 1), ∀ v,
      S p (smear (current R) F v) = κ * deriv (fun p => S p v) p) : κ = (2 * π * I)⁻¹ := by
  obtain ⟨F, hF⟩ := nonempty_integralCycleModes hs h0 hc (0, 1)
  obtain ⟨G, hG⟩ := nonempty_integralCycleModes hs h0 hc (1, 0)
  refine eq_of_comm h1 (inv_ne_zero Complex.two_pi_I_ne_zero) (fun v => ?_) (fun p v => hB p F hF v)
    fun p v => hA p G hG v
  rw [smear_comm R hs h0 hc hF hG, intersection_apply]
  simp

/-- **The normalisation of the antiholomorphic chiral states**: the conjugate modes of `B` act by
`-(2πi)⁻¹ ∂/∂p`. -/
theorem eq_of_smear_conj_B (R : ℝ) (hs : s ≠ 0) (h0 : c.point 0 = 0)
    (hc : ∀ w, (c.coord 0).symm w = proj (s * w)) {S : ℂ → Module.Dual ℂ StateSpace} (h1 : S 1 ≠ 0)
    {κ : ℂ} (hA : ∀ p, ∀ G ∈ RiemannSurface.integralCycleModes c intersection torusLoop (1, 0), ∀ v,
      S p (smear (currentBar R) (G.map (starRingEnd ℂ)) v) = p * S p v)
    (hB : ∀ p, ∀ F ∈ RiemannSurface.integralCycleModes c intersection torusLoop (0, 1), ∀ v,
      S p (smear (currentBar R) (F.map (starRingEnd ℂ)) v) = κ * deriv (fun p => S p v) p) :
    κ = -(2 * π * I)⁻¹ := by
  obtain ⟨F, hF⟩ := nonempty_integralCycleModes hs h0 hc (0, 1)
  obtain ⟨G, hG⟩ := nonempty_integralCycleModes hs h0 hc (1, 0)
  refine eq_of_comm h1 (neg_ne_zero.2 (inv_ne_zero Complex.two_pi_I_ne_zero)) (fun v => ?_)
    (fun p v => hB p F hF v) fun p v => hA p G hG v
  rw [smear_conj_comm R hs h0 hc hF hG, intersection_apply]
  simp

end ComplementaryLemmas.TorusState

end
