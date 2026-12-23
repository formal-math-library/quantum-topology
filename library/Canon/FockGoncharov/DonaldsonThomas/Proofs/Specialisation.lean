import Canon.FockGoncharov.DonaldsonThomas.Proofs.RunExponent

/-!
# Exponents of a run from a limit over a dense set

A run of mutations is a monomial times a function continuous and positive on the closed orthant.
So its exponents are seen from a limit at a point with some coordinates zero that is taken only
over the positive points outside the zeros of a polynomial, where a birational identity holds.

## Main definitions

* `GarsideBaxter.DonaldsonThomas.specialisationFilter`: approach to a coordinate subspace.

## Main statements

* `GarsideBaxter.DonaldsonThomas.neBot_specialisationFilter`: it is proper.
* `GarsideBaxter.DonaldsonThomas.HasExponent.eq_of_tendsto_nhds`: the exponents seen from such a
  limit.
-/

open Cluster MvPolynomial Filter Topology

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

variable {I : Type*}

/-- The positive points outside the zeros of `q` near the point `x` with the coordinates outside
`J` set to zero. -/
def specialisationFilter [DecidableEq I] (q : MvPolynomial I ℚ) (J : Finset I) (x : I → ℝ) :
    Filter (I → ℝ) :=
  𝓝[{y | (∀ i, 0 < y i) ∧ aeval y q ≠ 0}] scaleOutside J x 0

variable [Fintype I]

/-- A non-zero polynomial is non-zero at positive points near every non-negative point. -/
theorem mem_closure_aeval_ne_zero {q : MvPolynomial I ℚ} (hq : q ≠ 0) {x : I → ℝ}
    (hx : ∀ i, 0 ≤ x i) : x ∈ closure {y | (∀ i, 0 < y i) ∧ aeval y q ≠ 0} := by
  refine Metric.mem_closure_iff.2 fun δ hδ => ?_
  by_contra! hall
  refine hq (MvPolynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective ?_)
  rw [map_zero]
  refine MvPolynomial.funext_set (fun i => Set.Ioo (x i) (x i + δ))
    (fun i => Set.Ioo_infinite (lt_add_of_pos_right _ hδ)) fun y hy => ?_
  have hy' : ∀ i, y i ∈ Set.Ioo (x i) (x i + δ) := fun i => hy i (Set.mem_univ i)
  rw [map_zero, eval_map, ← aeval_def]
  by_contra hne
  refine (hall y ⟨fun i => (hx i).trans_lt (hy' i).1, hne⟩).not_gt
    ((dist_pi_lt_iff hδ).2 fun i => ?_)
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith [(hy' i).1, (hy' i).2]

variable [DecidableEq I]

/-- The approach to a coordinate subspace is possible. -/
theorem neBot_specialisationFilter {q : MvPolynomial I ℚ} (hq : q ≠ 0) (J : Finset I) {x : I → ℝ}
    (hx : ∀ i, 0 < x i) : (specialisationFilter q J x).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1 <| mem_closure_aeval_ne_zero hq fun i => by
    unfold scaleOutside
    split <;> simp [(hx i).le]

/-- With exponents of one sign, a positive limit on a coordinate subspace shows that no
coordinate outside it occurs, and gives the limit of the unit factor. -/
theorem HasExponent.eq_of_tendsto_nhds {c : I → ℤ}
    {f : ∀ (K : Type) [Field K] [CharZero K], (I → K) → K} (hf : HasExponent c f)
    (hsign : (∀ i, 0 ≤ c i) ∨ ∀ i, c i ≤ 0) (J : Finset I) :
    ∃ u : (I → ℝ) → ℝ, Tendsto u (positiveOrigin I) (𝓝 1) ∧ ∀ x : I → ℝ, (∀ i, 0 < x i) →
      0 < u x ∧ ∀ (l : Filter (I → ℝ)) [l.NeBot] (L : ℝ), (∀ᶠ y in l, ∀ i, 0 < y i) →
        Tendsto id l (𝓝 (scaleOutside J x 0)) → 0 < L → Tendsto (fun y => f ℝ y) l (𝓝 L) →
        (∀ i ∉ J, c i = 0) ∧ L = monomial c x * u x := by
  obtain ⟨q, P, Q, hq, hP, hQ, hval⟩ := hf
  refine ⟨fun x => aeval (scaleOutside J x 0) P / aeval (scaleOutside J x 0) Q, ?_,
    fun x hx => ?_⟩
  · have hlim : Tendsto (fun x : I → ℝ => scaleOutside J x 0) (positiveOrigin I) (𝓝 0) :=
      tendsto_pi_nhds.2 fun i => by
        by_cases hi : i ∈ J
        · simpa [scaleOutside, hi] using
            tendsto_pi_nhds.1 (eventually_positiveOrigin (I := I)).2 i
        · simpa [scaleOutside, hi] using tendsto_const_nhds
    exact (div_one (1 : ℝ)) ▸ (hP.tendsto_aeval hlim).div (hQ.tendsto_aeval hlim) one_ne_zero
  set x₀ := scaleOutside J x 0 with hx₀
  have h0 : ∀ i, 0 ≤ x₀ i := fun i => by
    simp only [hx₀, scaleOutside]; split <;> simp [(hx i).le]
  have hP0 := zero_lt_one.trans_le (hP.one_le_aeval h0)
  have hQ0 := zero_lt_one.trans_le (hQ.one_le_aeval h0)
  refine ⟨div_pos hP0 hQ0, fun l _ L hpos hto hL hlim => ?_⟩
  have hcont : ∀ p : MvPolynomial I ℚ, Tendsto (fun y => aeval y p) l (𝓝 (aeval x₀ p)) := fun p =>
    ((show Continuous fun y : I → ℝ => aeval y p by
      simp only [aeval_def, eval₂_eq]
      fun_prop).tendsto x₀).comp hto
  -- the monomial has a positive limit
  have hmon : Tendsto (monomial c) l (𝓝 (L / (aeval x₀ P / aeval x₀ Q))) := by
    refine (hlim.div ((hcont P).div (hcont Q) hQ0.ne') (div_pos hP0 hQ0).ne').congr' ?_
    filter_upwards [hpos] with y hy
    obtain ⟨h1, h2, h3⟩ := hval ℝ y (fun i => (hy i).ne')
      (zero_lt_one.trans_le (hq.one_le_aeval fun i => (hy i).le)).ne'
    rw [Pi.div_apply, Pi.div_apply, h3, mul_div_assoc, div_self (div_ne_zero h1 h2), mul_one]
    rfl
  set cJ : I → ℤ := fun i => if i ∈ J then c i else 0
  have hcJ : Tendsto (monomial cJ) l (𝓝 (monomial cJ x)) := by
    refine tendsto_finsetProd _ fun i _ => ?_
    by_cases hi : i ∈ J
    · simp only [cJ, hi, if_true]
      have := (tendsto_pi_nhds.1 hto i)
      simp only [hx₀, scaleOutside, hi, if_true] at this
      exact this.zpow₀ _ (.inl (hx i).ne')
    · simp [cJ, hi]
  have hout : Tendsto (monomial fun i => if i ∈ J then 0 else c i) l
      (𝓝 (L / (aeval x₀ P / aeval x₀ Q) / monomial cJ x)) := by
    refine (hmon.div hcJ (monomial_pos cJ hx).ne').congr' ?_
    filter_upwards [hpos] with y hy
    rw [Pi.div_apply, eq_comm, eq_div_iff (monomial_pos cJ hy).ne']
    simp only [monomial, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ J <;> simp [cJ, hi]
  have hc0 : ∀ i ∉ J, c i = 0 := by
    intro i hi
    by_contra hci
    have hzero : ∀ (e : I → ℤ), (∀ j, 0 ≤ e j) → (∀ j ∈ J, e j = 0) → e i ≠ 0 →
        Tendsto (monomial e) l (𝓝 0) := by
      intro e he heJ hei
      have h : Continuous fun y : I → ℝ => ∏ j, y j ^ (e j).toNat := by fun_prop
      have hz : ∏ j, x₀ j ^ (e j).toNat = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by
          simp only [hx₀, scaleOutside, hi, if_false, zero_mul]
          exact zero_pow (by have := he i; omega))
      refine (hz ▸ (h.tendsto x₀).comp hto).congr fun y => Finset.prod_congr rfl fun j _ => ?_
      rw [id_eq, ← zpow_natCast, Int.toNat_of_nonneg (he j)]
    set d : I → ℤ := fun j => if j ∈ J then 0 else c j
    have hLpos : 0 < L / (aeval x₀ P / aeval x₀ Q) / monomial cJ x :=
      div_pos (div_pos hL (div_pos hP0 hQ0)) (monomial_pos cJ hx)
    rcases hsign with hs | hs
    · exact hLpos.ne' (tendsto_nhds_unique hout (hzero d (fun j => by
        simp only [d]; split <;> simp [hs j]) (fun j hj => by simp [d, hj]) (by simp [d, hi, hci])))
    · have hneg := hzero (-d) (fun j => by simp only [d, Pi.neg_apply]; split <;> simp [hs j])
        (fun j hj => by simp [d, hj]) (by simp [d, hi, hci])
      have h1 : Tendsto (fun _ : I → ℝ => (1 : ℝ)) l (𝓝 0) := by
        refine (mul_zero (L / (aeval x₀ P / aeval x₀ Q) / monomial cJ x) ▸
          hout.mul hneg).congr' ?_
        filter_upwards [hpos] with y hy
        rw [monomial_neg, mul_inv_cancel₀ (monomial_pos d hy).ne']
      exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)
  refine ⟨hc0, ?_⟩
  have heq : cJ = c := funext fun i => by by_cases hi : i ∈ J <;> simp [cJ, hi, hc0]
  rw [heq] at hcJ
  exact (div_eq_iff (div_pos hP0 hQ0).ne').1 (tendsto_nhds_unique hmon hcJ)

end GarsideBaxter.DonaldsonThomas
