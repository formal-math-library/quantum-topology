/-
Lemmas only: forms in the span of a regular sequence of homogeneous polynomials.
-/
import Canon.Lemmas.Dowlin.RegularPairs

/-!
# Forms in the span of a regular sequence

The coefficients of a relation of a regular sequence without constant terms have no constant
terms (`FarFloer.KhovanovRank.constantCoeff_eq_zero_of_sum_mul`).  So for linear forms `ell` and
quadratic forms `Q` that form a regular sequence, the `ell` take independent values
(`FarFloer.KhovanovRank.exists_point`), and a form of degree two in their span is a combination
of the `Q` with constant coefficients plus linear multiples of the `ell`
(`FarFloer.KhovanovRank.exists_eq_add_of_mem_span`).
-/

open Finset MvPolynomial

namespace FarFloer.KhovanovRank

variable {K σ : Type*} [Field K]

/-- A component of the product with a homogeneous polynomial. -/
theorem homogeneousComponent_mul {a : MvPolynomial σ K} {i : ℕ} (ha : a.IsHomogeneous i) (n : ℕ)
    (r : MvPolynomial σ K) : homogeneousComponent n (r * a) =
      if i ≤ n then homogeneousComponent (n - i) r * a else 0 := by
  classical
  induction r using MvPolynomial.induction_on' with
  | monomial m c =>
    have hm : (monomial m c * a).IsHomogeneous (m.degree + i) :=
      (isHomogeneous_monomial c rfl).mul ha
    rw [homogeneousComponent_of_mem hm]
    split_ifs with h1 h2
    · rw [homogeneousComponent_of_mem (isHomogeneous_monomial c (d := m) rfl), if_pos (by omega)]
    · omega
    · rw [homogeneousComponent_of_mem (isHomogeneous_monomial c (d := m) rfl), if_neg (by omega),
        zero_mul]
    · rfl
  | add p q hp hq =>
    rw [add_mul, map_add, hp, hq]
    split_ifs <;> simp [add_mul]

/-- The part of degree zero is the constant term. -/
theorem homogeneousComponent_zero' (r : MvPolynomial σ K) :
    homogeneousComponent 0 r = MvPolynomial.C (constantCoeff r) := by
  rw [homogeneousComponent_zero, constantCoeff_eq]

/-- **A relation of a regular sequence without constant terms has no constant terms.** -/
theorem constantCoeff_eq_zero_of_sum_mul : ∀ {N : ℕ} (a : Fin N → MvPolynomial σ K),
    (∀ e, constantCoeff (a e) = 0) →
    (∀ e f, a e * f ∈ Ideal.span (a '' {j | j < e}) → f ∈ Ideal.span (a '' {j | j < e})) →
    ∀ r : Fin N → MvPolynomial σ K, ∑ e, r e * a e = 0 → ∀ e, constantCoeff (r e) = 0
  | 0, _, _, _, _, _ => finZeroElim
  | N + 1, a, ha, hreg, r, hr => by
    have hset : a '' {j | j < Fin.last N} = Set.range (a ∘ Fin.castSucc) := by
      rw [Set.range_comp]
      congr 1
      ext j
      exact ⟨fun hj => ⟨j.castPred (Fin.lt_last_iff_ne_last.1 hj), by simp⟩,
        fun ⟨i, hi⟩ => hi ▸ Fin.castSucc_lt_last i⟩
    rw [Fin.sum_univ_castSucc] at hr
    have hmem : a (Fin.last N) * r (Fin.last N) ∈ Ideal.span (a '' {j | j < Fin.last N}) := by
      rw [mul_comm, eq_neg_of_add_eq_zero_right hr]
      refine neg_mem (Ideal.sum_mem _ fun e _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ?_))
      exact ⟨e.castSucc, Fin.castSucc_lt_last e, rfl⟩
    have hlast := hreg _ _ hmem
    rw [hset, Ideal.mem_span_range_iff_exists_fun] at hlast
    obtain ⟨s, hs⟩ := hlast
    have hcc : constantCoeff (r (Fin.last N)) = 0 := by
      simp [← hs, ha]
    have hreg' : ∀ e f, (a ∘ Fin.castSucc) e * f ∈
        Ideal.span ((a ∘ Fin.castSucc) '' {j | j < e}) →
        f ∈ Ideal.span ((a ∘ Fin.castSucc) '' {j | j < e}) := by
      intro e f hf
      have he : (a ∘ Fin.castSucc) '' {j | j < e} = a '' {j | j < e.castSucc} := by
        rw [Set.image_comp]
        congr 1
        ext j
        refine ⟨fun ⟨i, hi, hij⟩ => hij ▸ Fin.castSucc_lt_castSucc_iff.2 hi, fun hj => ?_⟩
        have hj' : j < Fin.last N := lt_trans hj (Fin.castSucc_lt_last e)
        exact ⟨j.castPred hj'.ne, Fin.castSucc_lt_castSucc_iff.1 (by simpa using hj), by simp⟩
      rw [he] at hf ⊢
      exact hreg _ f hf
    have h := constantCoeff_eq_zero_of_sum_mul (a ∘ Fin.castSucc) (fun e => ha _) hreg'
      (fun e => r e.castSucc + s e * a (Fin.last N)) (by
        rw [← hr, ← hs, Finset.sum_mul, ← sum_add_distrib]
        exact sum_congr rfl fun e _ => by simp only [Function.comp_apply]; ring)
    exact Fin.lastCases hcc fun e => by simpa [ha] using h e

variable {k l : ℕ} {ell : Fin k → MvPolynomial σ K} {Q : Fin l → MvPolynomial σ K}
  (hell : ∀ e, (ell e).IsHomogeneous 1) (hQ : ∀ m, (Q m).IsHomogeneous 2)

include hell hQ in
/-- A form of degree one in the span is a combination of the linear forms. -/
theorem exists_eq_sum_of_mem_span {f : MvPolynomial σ K} (hf : f.IsHomogeneous 1)
    (hmem : f ∈ Ideal.span (Set.range (Fin.append ell Q))) :
    ∃ c : Fin k → K, f = ∑ e, MvPolynomial.C (c e) * ell e := by
  obtain ⟨r, hr⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  refine ⟨fun e => constantCoeff (r (e.castAdd l)), ?_⟩
  have h := congrArg (homogeneousComponent 1) hr
  rw [homogeneousComponent_of_mem hf, if_pos rfl, Fin.sum_univ_add, map_add, map_sum, map_sum] at h
  simp only [Fin.append_left, Fin.append_right, homogeneousComponent_mul (hell _),
    homogeneousComponent_mul (hQ _), le_refl, if_true, Nat.sub_self, homogeneousComponent_zero',
    show ¬ (2 ≤ 1) by omega, if_false, sum_const_zero, add_zero] at h
  exact h.symm

include hell hQ in
/-- **A form of degree two in the span** is a constant combination of the quadratic forms plus
linear multiples of the linear ones. -/
theorem exists_eq_add_of_mem_span {f : MvPolynomial σ K} (hf : f.IsHomogeneous 2)
    (hmem : f ∈ Ideal.span (Set.range (Fin.append ell Q))) :
    ∃ (c : Fin l → K) (u : Fin k → MvPolynomial σ K), (∀ e, constantCoeff (u e) = 0) ∧
      f = ∑ m, MvPolynomial.C (c m) * Q m + ∑ e, u e * ell e := by
  obtain ⟨r, hr⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  refine ⟨fun m => constantCoeff (r (m.natAdd k)),
    fun e => homogeneousComponent 1 (r (e.castAdd l)), fun e => ?_, ?_⟩
  · rw [constantCoeff_eq]
    exact (homogeneousComponent_isHomogeneous 1 _).coeff_eq_zero (by simp)
  have h := congrArg (homogeneousComponent 2) hr
  rw [homogeneousComponent_of_mem hf, if_pos rfl, Fin.sum_univ_add, map_add, map_sum, map_sum] at h
  simp only [Fin.append_left, Fin.append_right, homogeneousComponent_mul (hell _),
    homogeneousComponent_mul (hQ _), one_le_two, le_refl, if_true, Nat.sub_self,
    homogeneousComponent_zero', show 2 - 1 = 1 from rfl] at h
  rw [← h, add_comm]

include hell hQ in
/-- **The linear forms take independent values.** -/
theorem exists_point [Fintype σ]
    (hreg : ∀ e f, Fin.append ell Q e * f ∈ Ideal.span (Fin.append ell Q '' {j | j < e}) →
      f ∈ Ideal.span (Fin.append ell Q '' {j | j < e})) (lam : Fin k → K) :
    ∃ x : σ → K, ∀ e, eval x (ell e) = lam e := by
  classical
  let ev : (σ → K) →ₗ[K] Fin k → K :=
    { toFun := fun v e => eval v (ell e)
      map_add' := fun u v => funext fun e => Dowlin.eval_add_of_isHomogeneous_one (hell e) u v
      map_smul' := fun a v => funext fun e => by
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        conv_lhs => rw [Dowlin.eq_sum_of_isHomogeneous_one (hell e)]
        conv_rhs => rw [Dowlin.eq_sum_of_isHomogeneous_one (hell e)]
        simp [smul_eq_C_mul, Finset.mul_sum, mul_left_comm] }
  have htop : LinearMap.range ev = ⊤ := by
    by_contra hne
    obtain ⟨lam, hlam, hker⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne) inferInstance
    refine hlam (LinearMap.pi_ext' fun e => LinearMap.ext_ring ?_)
    have hzero : ∑ e, MvPolynomial.C (lam (Pi.single e 1)) * ell e = 0 := by
      refine MvPolynomial.ext _ _ fun m => ?_
      have hh : (∑ e, MvPolynomial.C (lam (Pi.single e 1)) * ell e).IsHomogeneous 1 :=
        IsHomogeneous.sum _ _ _ fun e _ => (hell e).C_mul _
      rw [Dowlin.eq_sum_of_isHomogeneous_one hh]
      have h0 : ∀ v, eval v (∑ e, MvPolynomial.C (lam (Pi.single e 1)) * ell e) = 0 := by
        intro v
        have hv : lam (ev v) = 0 :=
          (Submodule.mem_bot K).1 (hker ▸ Submodule.mem_map_of_mem (LinearMap.mem_range_self ev v))
        rw [pi_eq_sum_univ (ev v), map_sum] at hv
        rw [map_sum, ← hv]
        refine sum_congr rfl fun e _ => ?_
        rw [map_smul, map_mul, eval_C, smul_eq_mul, mul_comm]
        congr 2
        funext j
        simp [Pi.single_apply, eq_comm]
      simp only [coeff_zero]
      rw [Finset.sum_eq_zero fun s _ => ?_, coeff_zero]
      have hs := h0 (Pi.single s 1)
      rw [Dowlin.eq_sum_of_isHomogeneous_one hh] at hs
      simp only [map_sum, smul_eq_C_mul, map_mul, eval_C, eval_X, Pi.single_apply, mul_ite, mul_one,
        mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true] at hs
      rw [hs, zero_smul]
    have h := constantCoeff_eq_zero_of_sum_mul _ (fun e => ?_) hreg
      (Fin.append (fun e => MvPolynomial.C (lam (Pi.single e 1))) 0) (by
        rw [Fin.sum_univ_add]; simpa using hzero) (e.castAdd l)
    · simpa using h
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) e <;> rw [constantCoeff_eq]
      · simpa using (hell i).coeff_eq_zero (d := 0) (by simp)
      · simpa using (hQ i).coeff_eq_zero (d := 0) (by simp)
  obtain ⟨x, hx⟩ := LinearMap.range_eq_top.1 htop lam
  exact ⟨x, fun e => congrFun hx e⟩

end FarFloer.KhovanovRank
