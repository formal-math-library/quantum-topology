import Canon.AlgebraicGeometry.Adic.TateDisc.Lemmas
import Mathlib.Topology.Algebra.UniformConvergence

noncomputable section

open Filter Topology UniformConvergence

namespace TateDisc

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

variable (K) in
/-- The coefficients of `f ∈ K⟨T⟩`, as a function with the topology of uniform convergence: the
map that induces the tree's topology `tateAlgebra.topologicalSpace`. -/
def coeffHom : Disc K →+ ((Fin 1 →₀ ℕ) →ᵤ K) where
  toFun f := UniformFun.ofFun fun t => MvPowerSeries.coeff t (f : MvPowerSeries (Fin 1) K)
  map_zero' := funext fun t => map_zero (MvPowerSeries.coeff (R := K) t)
  map_add' _ _ := funext fun t => map_add (MvPowerSeries.coeff (R := K) t) _ _

/-- `K⟨T⟩` with the Gauss-norm topology is a topological additive group. -/
theorem isTopologicalAddGroup_disc : IsTopologicalAddGroup (Disc K) :=
  topologicalAddGroup_induced (coeffHom K)

attribute [scoped instance] isTopologicalAddGroup_disc

/-- A bound on all coefficients of `f ∈ K⟨T⟩ ⊆ K⟦T₀⟧` is a bound on those of `toPowerSeries f`. -/
theorem forall_norm_coeff_le_iff (f : Disc K) (ε : ℝ) :
    (∀ t, ‖MvPowerSeries.coeff t (f : MvPowerSeries (Fin 1) K)‖ ≤ ε) ↔
      ∀ n, ‖PowerSeries.coeff n (toPowerSeries K f)‖ ≤ ε := by
  refine ⟨fun h n => ?_, fun h t => ?_⟩
  · rw [coeff_toPowerSeries]
    exact h _
  · rw [coeff_eq_coeff_toPowerSeries]
    exact h _

/-- The topology of `K⟨T⟩` is the Gauss-norm topology: the neighbourhoods of `0` have the basis
of Gauss balls `{f | ∀ n, ‖aₙ‖ ≤ ε}`, `ε > 0`. -/
theorem nhds_zero_basis : (𝓝 (0 : Disc K)).HasBasis (fun ε : ℝ => 0 < ε)
    fun ε => {f | ∀ n, ‖PowerSeries.coeff n (toPowerSeries K f)‖ ≤ ε} := by
  rw [nhds_induced]
  refine ((UniformFun.hasBasis_nhds_of_basis _ _ _ Metric.uniformity_basis_dist_le).comap
    _).congr (fun _ => Iff.rfl) fun ε _ => ?_
  ext f
  change (∀ t, dist (MvPowerSeries.coeff t ((0 : Disc K) : MvPowerSeries (Fin 1) K))
    (MvPowerSeries.coeff t (f : MvPowerSeries (Fin 1) K)) ≤ ε) ↔ _
  rw [Set.mem_ofPred_eq, ← forall_norm_coeff_le_iff]
  refine forall_congr' fun t => ?_
  rw [ZeroMemClass.coe_zero, map_zero, dist_zero_left]

/-- The ultrametric bound for a product of power series: `‖(F G)ₙ‖ ≤ A B` when all `‖Fₙ‖ ≤ A` and
all `‖Gₙ‖ ≤ B`. -/
theorem norm_coeff_mul_le {F G : PowerSeries K} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : ∀ n, ‖PowerSeries.coeff n F‖ ≤ A) (hG : ∀ n, ‖PowerSeries.coeff n G‖ ≤ B) (n : ℕ) :
    ‖PowerSeries.coeff n (F * G)‖ ≤ A * B := by
  rw [PowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hA hB) fun p _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hF _) (hG _) (norm_nonneg _) hA

/-- Every `f ∈ K⟨T⟩` has a real bound `B ≥ 0` on its coefficients. -/
theorem exists_bound_real (f : Disc K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ‖PowerSeries.coeff n (toPowerSeries K f)‖ ≤ B := by
  obtain ⟨B, hB⟩ := exists_bound f
  exact ⟨B, B.2, fun n => NNReal.coe_le_coe.2 (hB n)⟩

/-- Left multiplication by a fixed `x₀ ∈ K⟨T⟩` is continuous at `0`. -/
theorem tendsto_mul_left_zero (x₀ : Disc K) :
    Tendsto (fun x => x₀ * x) (𝓝 0) (𝓝 0) := by
  obtain ⟨B, hB, hx⟩ := exists_bound_real x₀
  refine (nhds_zero_basis (K := K)).tendsto_iff (nhds_zero_basis (K := K)) |>.2 fun ε hε =>
    ⟨ε / (B + 1), by positivity, fun x hx' n => ?_⟩
  rw [map_mul]
  refine (norm_coeff_mul_le hB (by positivity) hx hx' n).trans ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-- `K⟨T⟩` with the Gauss-norm topology is a topological ring. -/
theorem isTopologicalRing_disc : IsTopologicalRing (Disc K) := by
  refine IsTopologicalRing.of_addGroup_of_nhds_zero ?_ tendsto_mul_left_zero fun x₀ => ?_
  · refine ((nhds_zero_basis (K := K)).prod (nhds_zero_basis (K := K))).tendsto_iff
      (nhds_zero_basis (K := K)) |>.2 fun ε hε => ⟨(1, ε), ⟨one_pos, hε⟩, fun x hx n => ?_⟩
    have h := norm_coeff_mul_le zero_le_one hε.le hx.1 hx.2 n
    rwa [one_mul, ← map_mul] at h
  · refine (tendsto_mul_left_zero x₀).congr fun x => ?_
    exact mul_comm x₀ x

attribute [scoped instance] isTopologicalRing_disc

/-- `toPowerSeries` sends the constant `c` to the constant power series `c`. -/
theorem toPowerSeries_C (c : K) : toPowerSeries K (C c) = PowerSeries.C c := by
  ext n
  rw [coeff_toPowerSeries_C, PowerSeries.coeff_C]

/-- The coefficients of `c f` are `c aₙ`. -/
theorem coeff_C_mul (c : K) (f : Disc K) (n : ℕ) :
    PowerSeries.coeff n (toPowerSeries K (C c * f)) = c * PowerSeries.coeff n (toPowerSeries K f) :=
  by rw [map_mul, toPowerSeries_C, PowerSeries.coeff_C_mul]

/-- `𝒪_K⟨T⟩` is open in `K⟨T⟩`: it is the Gauss ball of radius `1`. -/
theorem isOpen_unitBall : IsOpen (unitBall K : Set (Disc K)) :=
  (unitBall K).toAddSubgroup.isOpen_of_mem_nhds ((nhds_zero_basis (K := K)).mem_of_mem one_pos)

/-- The constant `ϖ ∈ 𝒪_K⟨T⟩`, for `‖ϖ‖ ≤ 1`. -/
def constBall (ϖ : K) (hϖ : ‖ϖ‖ ≤ 1) : unitBall K :=
  ⟨C ϖ, fun n => by
    rw [coeff_toPowerSeries_C]
    split_ifs
    · exact hϖ
    · rw [norm_zero]
      exact zero_le_one⟩

/-- The powers of `constBall ϖ` are the constants `ϖⁿ`. -/
theorem coe_constBall_pow (ϖ : K) (hϖ : ‖ϖ‖ ≤ 1) (n : ℕ) :
    ((constBall ϖ hϖ ^ n : unitBall K) : Disc K) = C (ϖ ^ n) := by
  rw [SubmonoidClass.coe_pow, ← C_pow]
  rfl

/-- `ϖⁿ 𝒪_K⟨T⟩` is the Gauss ball of radius `‖ϖ‖ⁿ` in `𝒪_K⟨T⟩`. -/
theorem mem_span_pow_iff {ϖ : K} (hϖ : ϖ ≠ 0) (hϖ1 : ‖ϖ‖ ≤ 1) (x : unitBall K) (n : ℕ) :
    x ∈ Ideal.span {constBall ϖ hϖ1} ^ n ↔
      ∀ m, ‖PowerSeries.coeff m (toPowerSeries K (x : Disc K))‖ ≤ ‖ϖ‖ ^ n := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨c, rfl⟩ m
    rw [Subring.coe_mul, coe_constBall_pow, mul_comm, coeff_C_mul, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (c.2 m)
  · intro hx
    have hpos : 0 < ‖ϖ‖ ^ n := by positivity
    refine ⟨⟨C (ϖ⁻¹ ^ n) * x, fun m => ?_⟩, Subtype.ext ?_⟩
    · rw [coeff_C_mul, norm_mul, norm_pow, norm_inv, inv_pow]
      exact inv_mul_le_one_of_le₀ (hx m) hpos.le
    · rw [Subring.coe_mul, coe_constBall_pow, mul_comm, ← mul_assoc, C, C, ← map_mul, ← mul_pow,
        mul_inv_cancel₀ hϖ, one_pow, map_one, one_mul]

/-- `𝒪_K⟨T⟩` is a ring of definition of `K⟨T⟩`, with ideal of definition `(ϖ)`, `0 < ‖ϖ‖ < 1`. -/
theorem isRingOfDefinition_unitBall : (unitBall K).IsRingOfDefinition := by
  obtain ⟨ϖ, hϖ0, hϖ1⟩ := NormedField.exists_norm_lt_one K
  have hϖ : ϖ ≠ 0 := norm_pos_iff.1 hϖ0
  refine ⟨isOpen_unitBall, Ideal.span {constBall ϖ hϖ1.le}, Submodule.fg_span_singleton _, ?_⟩
  rw [isAdic_iff]
  refine ⟨fun n => ?_, fun s hs => ?_⟩
  · refine (Ideal.span {constBall ϖ hϖ1.le} ^ n).toAddSubgroup.isOpen_of_mem_nhds (g := 0) ?_
    have hU := (nhds_zero_basis (K := K)).mem_of_mem (pow_pos hϖ0 n)
    refine Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hU)
      fun x hx => ?_
    exact (mem_span_pow_iff hϖ hϖ1.le x n).2 hx
  · rw [nhds_subtype, Filter.mem_comap] at hs
    obtain ⟨U, hU, hUs⟩ := hs
    obtain ⟨ε, hε, hεU⟩ := (nhds_zero_basis (K := K)).mem_iff.1 hU
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hϖ1
    refine ⟨n, fun x hx => hUs (hεU fun m => ?_)⟩
    exact ((mem_span_pow_iff hϖ hϖ1.le x n).1 hx m).trans hn.le

/-- `K⟨T⟩` is a Huber ring, with ring of definition `𝒪_K⟨T⟩`. -/
theorem isHuberRing_disc : IsHuberRing (Disc K) :=
  { exists_isRingOfDefinition := ⟨_, isRingOfDefinition_unitBall⟩ }

attribute [scoped instance] isHuberRing_disc

variable (K) in
/-- A1: `𝒪_K⟨T⟩` is integrally closed in `K⟨T⟩` (the middle condition of
`Subring.IsRingOfIntegralElements`). -/
def IntClosedProp : Prop :=
  IsIntegrallyClosedIn (unitBall K) (Disc K)

/-- `F` is dominated by `(M, m)`: every `‖Fₙ‖ ≤ M`, `‖Fₙ‖ < M` for `n < m`, and `‖F_m‖ = M`
(`m` is the least index where the coefficient norm is maximal). -/
def IsDominated (F : PowerSeries K) (M : ℝ) (m : ℕ) : Prop :=
  (∀ n, ‖PowerSeries.coeff n F‖ ≤ M) ∧ (∀ n < m, ‖PowerSeries.coeff n F‖ < M) ∧
    ‖PowerSeries.coeff m F‖ = M

/-- An ultrametric finite sum of terms of norm `< C` has norm `< C` (for `C > 0`). -/
theorem norm_sum_lt {ι : Type*} (s : Finset ι) (u : ι → K) {C : ℝ} (hC : 0 < C)
    (h : ∀ i ∈ s, ‖u i‖ < C) : ‖∑ i ∈ s, u i‖ < C := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [Finset.sum_empty, norm_zero]
    exact hC
  · obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs u
    exact hle.trans_lt (h i hi)

omit [IsUltrametricDist K] in
/-- Off the dominant pair `(m, l)`, a term of the product has norm `< M N`. -/
theorem norm_term_lt {F G : PowerSeries K} {M N : ℝ} {m l : ℕ} (hF : IsDominated F M m)
    (hG : IsDominated G N l) (hM : 0 < M) (hN : 0 < N) {p : ℕ × ℕ} (hp : p.1 < m ∨ p.2 < l) :
    ‖PowerSeries.coeff p.1 F * PowerSeries.coeff p.2 G‖ < M * N := by
  rw [norm_mul]
  rcases hp with hp | hp
  · exact (mul_le_mul_of_nonneg_left (hG.1 p.2) (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right (hF.2.1 p.1 hp) hN)
  · exact (mul_le_mul_of_nonneg_right (hF.1 p.1) (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left (hG.2.1 p.2 hp) hM)

/-- Gauss's lemma for the coefficient norm (radius `1`): dominant pairs multiply. -/
theorem IsDominated.mul {F G : PowerSeries K} {M N : ℝ} {m l : ℕ} (hF : IsDominated F M m)
    (hG : IsDominated G N l) (hM : 0 < M) (hN : 0 < N) : IsDominated (F * G) (M * N) (m + l) := by
  refine ⟨norm_coeff_mul_le hM.le hN.le hF.1 hG.1, fun s hs => ?_, ?_⟩
  · rw [PowerSeries.coeff_mul]
    refine norm_sum_lt _ _ (mul_pos hM hN) fun p hp => norm_term_lt hF hG hM hN ?_
    rw [Finset.mem_antidiagonal] at hp
    omega
  · have hml : (m, l) ∈ Finset.antidiagonal (m + l) := Finset.mem_antidiagonal.2 rfl
    rw [PowerSeries.coeff_mul, ← Finset.add_sum_erase _ _ hml]
    have hrest : ‖∑ p ∈ (Finset.antidiagonal (m + l)).erase (m, l),
        PowerSeries.coeff p.1 F * PowerSeries.coeff p.2 G‖ < M * N := by
      refine norm_sum_lt _ _ (mul_pos hM hN) fun p hp => norm_term_lt hF hG hM hN ?_
      rw [Finset.mem_erase, Finset.mem_antidiagonal] at hp
      have hne : p ≠ (m, l) := hp.1
      by_contra hc
      exact hne (Prod.ext (by omega) (by omega))
    have hlead : ‖PowerSeries.coeff m F * PowerSeries.coeff l G‖ = M * N := by
      rw [norm_mul, hF.2.2, hG.2.2]
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (hlead.symm ▸ hrest.ne'), hlead]
    exact max_eq_left hrest.le

/-- Powers of a dominated series: `F^k` is dominated by `(M^k, k m)`. -/
theorem IsDominated.pow {F : PowerSeries K} {M : ℝ} {m : ℕ} (hF : IsDominated F M m)
    (hM : 0 < M) (k : ℕ) : IsDominated (F ^ k) (M ^ k) (k * m) := by
  induction k with
  | zero =>
    refine ⟨fun n => ?_, fun n hn => absurd hn (by omega), ?_⟩
    · rw [pow_zero, pow_zero, PowerSeries.coeff_one]
      split_ifs
      · rw [norm_one]
      · rw [norm_zero]
        exact zero_le_one
    · rw [pow_zero, pow_zero, zero_mul, PowerSeries.coeff_one, if_pos rfl, norm_one]
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact ih.mul hF (pow_pos hM k) hM

/-- Every nonzero-somewhere `f ∈ K⟨T⟩` has a dominant pair `(M, m)` with `M ≥ ‖a_{n₀}‖`. -/
theorem exists_isDominated (f : Disc K) {n₀ : ℕ}
    (hn₀ : 0 < ‖PowerSeries.coeff n₀ (toPowerSeries K f)‖) :
    ∃ M m, IsDominated (toPowerSeries K f) M m ∧
      ‖PowerSeries.coeff n₀ (toPowerSeries K f)‖ ≤ M := by
  classical
  set F := toPowerSeries K f with hFdef
  have hfin : {n | ‖PowerSeries.coeff n₀ F‖ ≤ ‖PowerSeries.coeff n F‖}.Finite := by
    have h := ((tendsto_zero_iff_norm_tendsto_zero).1 (tendsto_coeff f)).eventually
      (gt_mem_nhds hn₀)
    rw [Filter.eventually_cofinite] at h
    refine h.subset fun n hn => ?_
    exact not_lt.2 hn
  obtain ⟨a, ha, hmax⟩ := hfin.toFinset.exists_max_image (fun n => ‖PowerSeries.coeff n F‖)
    ⟨n₀, hfin.mem_toFinset.2 (le_refl ‖PowerSeries.coeff n₀ F‖)⟩
  rw [Set.Finite.mem_toFinset] at ha
  have hle : ∀ n, ‖PowerSeries.coeff n F‖ ≤ ‖PowerSeries.coeff a F‖ := fun n => by
    by_cases hn : ‖PowerSeries.coeff n₀ F‖ ≤ ‖PowerSeries.coeff n F‖
    · exact hmax n (hfin.mem_toFinset.2 hn)
    · exact (not_le.1 hn).le.trans ha
  have hex : ∃ n, ‖PowerSeries.coeff n F‖ = ‖PowerSeries.coeff a F‖ := ⟨a, rfl⟩
  refine ⟨_, Nat.find hex, ⟨hle, fun n hn => ?_, Nat.find_spec hex⟩, ha⟩
  exact lt_of_le_of_ne (hle n) (Nat.find_min hex hn)

/-- An element of `K⟨T⟩` integral over `𝒪_K⟨T⟩` lies in `𝒪_K⟨T⟩`: at the dominant index `n m` the
leading term `fⁿ` has norm `Mⁿ`, every other term `< Mⁿ` (when `M > 1`). -/
theorem mem_unitBall_of_isIntegral {f : Disc K} (hf : IsIntegral (unitBall K) f) :
    f ∈ unitBall K := by
  obtain ⟨p, hp, hpf⟩ := hf
  rw [mem_unitBall_iff]
  by_contra hnot
  simp only [not_forall, not_le] at hnot
  obtain ⟨n₀, hn₀⟩ := hnot
  obtain ⟨M, m, hdom, hM⟩ := exists_isDominated f (zero_lt_one.trans hn₀)
  have hM1 : 1 < M := hn₀.trans_le hM
  have hM0 : 0 < M := zero_lt_one.trans hM1
  set n := p.natDegree
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one,
    one_mul] at hpf
  have h := congrArg (fun g => PowerSeries.coeff (n * m) (toPowerSeries K g)) hpf
  simp only [map_add, map_sum, map_mul, map_pow, map_zero] at h
  have hlead := (hdom.pow hM0 n).2.2
  have hsum : ‖∑ i ∈ Finset.range n, PowerSeries.coeff (n * m)
      (toPowerSeries K (algebraMap (unitBall K) (Disc K) (p.coeff i)) *
        toPowerSeries K f ^ i)‖ < M ^ n := by
    refine norm_sum_lt _ _ (pow_pos hM0 n) fun i hi => ?_
    rw [Finset.mem_range] at hi
    refine (norm_coeff_mul_le zero_le_one (pow_pos hM0 i).le (fun k => (p.coeff i).2 k)
      (hdom.pow hM0 i).1 _).trans_lt ?_
    rw [one_mul]
    exact pow_lt_pow_right₀ hM1 hi
  have heq : PowerSeries.coeff (n * m) (toPowerSeries K f ^ n) =
      -∑ i ∈ Finset.range n, PowerSeries.coeff (n * m)
        (toPowerSeries K (algebraMap (unitBall K) (Disc K) (p.coeff i)) *
          toPowerSeries K f ^ i) := by
    linear_combination h
  rw [← norm_neg, ← heq, hlead] at hsum
  exact lt_irrefl _ hsum

/-- A1: `𝒪_K⟨T⟩` is integrally closed in `K⟨T⟩`, over every ultrametric nontrivially normed `K`. -/
theorem intClosed : IntClosedProp K := by
  rw [IntClosedProp, isIntegrallyClosedIn_iff]
  exact ⟨Subtype.val_injective, fun {f} hf => ⟨⟨f, mem_unitBall_of_isIntegral hf⟩, rfl⟩⟩

/-- `f² ∈ 𝒪_K⟨T⟩ → f ∈ 𝒪_K⟨T⟩` (`f` is a root of `X² − f²`). -/
theorem mem_unitBall_of_sq_mem {f : Disc K} (hf : f ^ 2 ∈ unitBall K) : f ∈ unitBall K := by
  refine mem_unitBall_of_isIntegral ⟨Polynomial.X ^ 2 - Polynomial.C ⟨f ^ 2, hf⟩,
    Polynomial.monic_X_pow_sub_C _ two_ne_zero, ?_⟩
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero]
  rfl

end TateDisc
