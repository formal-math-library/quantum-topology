/-
The flow on the points defined by exponentially entire elements.
-/
import Canon.AlgebraicGeometry.Analytic.HolomorphicExtension
import Canon.Lemmas.AlgebraicGeometry.ExponentialFlow.Entire
import Canon.Lemmas.Analysis.ExponentialSum
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# The flow of an exponentially entire derivation on the points

For exponentially entire `x` the series `∑ n, z ^ n χ (D ^ n x)ⱼ / n!` is entire in `z` and
holomorphic in the point `χ` (`ExponentialFlow.flowCoord`).  If all of `A` is exponentially entire
for a derivation `δ`, then `f ↦ ∑ n, z ^ n χ (δ ^ n f) / n!` is again a point, and these maps are
a one-parameter group (`ExponentialFlow.flowPoint`) whose generator is a derivation of the
holomorphic functions extending `δ` (`ExponentialFlow.vectorField`).
-/

noncomputable section

open Filter Finset Nat Topology

namespace ExponentialFlow

variable {A : Type*} [CommRing A] [Algebra ℂ A] {ι : Type*} [Fintype ι] {a : ι → A}

/-! ### Holomorphic functions in the coordinates given by the generators -/

omit [Fintype ι] in
/-- Evaluation of a polynomial in the generators at a point. -/
theorem apply_aeval (χ : A →ₐ[ℂ] ℂ) (P : MvPolynomial ι ℂ) :
    χ (MvPolynomial.aeval a P) = MvPolynomial.eval (fun i => χ (a i)) P :=
  MvPolynomial.comp_aeval_apply _ χ P

/-- Evaluation of a polynomial is analytic. -/
theorem analyticAt_eval (P : MvPolynomial ι ℂ) (v : ι → ℂ) :
    AnalyticAt ℂ (fun w : ι → ℂ => MvPolynomial.eval w P) v :=
  AnalyticAt.aeval_mvPolynomial
    (fun i => (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt v) P

/-- A function that near each point is analytic in the values of the generators is holomorphic. -/
theorem mem_holomorphicFunctions_of_analytic {f : (A →ₐ[ℂ] ℂ) → ℂ}
    (h : ∀ χ₀ : A →ₐ[ℂ] ℂ, ∃ (W : Set (ι → ℂ)) (g : (ι → ℂ) → ℂ), IsOpen W ∧
      (fun i => χ₀ (a i)) ∈ W ∧ AnalyticOnNhd ℂ g W ∧
      ∀ χ : A →ₐ[ℂ] ℂ, (fun i => χ (a i)) ∈ W → f χ = g fun i => χ (a i)) :
    f ∈ Algebra.holomorphicFunctions A := by
  intro χ₀
  obtain ⟨W, g, hW, hmem, hg, hfg⟩ := h χ₀
  let e := Fintype.equivFin ι
  let L : (Fin (Fintype.card ι) → ℂ) →L[ℂ] (ι → ℂ) :=
    .pi fun i => (ContinuousLinearMap.proj (e i) : (Fin (Fintype.card ι) → ℂ) →L[ℂ] ℂ)
  have hL : ∀ χ : A →ₐ[ℂ] ℂ, L (fun k => χ (a (e.symm k))) = fun i => χ (a i) := fun χ => by
    funext i
    simp [L]
  refine ⟨_, fun k => a (e.symm k), L ⁻¹' W, fun w => g (L w), hW.preimage L.continuous,
    by simpa [hL] using hmem, fun w hw => (hg _ hw).comp (L.analyticAt w), fun χ hχ => ?_⟩
  rw [Set.mem_preimage, hL] at hχ
  simp only [hL]
  exact hfg χ hχ

/-- Near each point a holomorphic function is analytic in the values of the generators. -/
theorem exists_analytic_of_mem (ha : Algebra.adjoin ℂ (Set.range a) = ⊤)
    {f : (A →ₐ[ℂ] ℂ) → ℂ} (hf : f ∈ Algebra.holomorphicFunctions A) (χ₀ : A →ₐ[ℂ] ℂ) :
    ∃ (W : Set (ι → ℂ)) (g : (ι → ℂ) → ℂ), IsOpen W ∧
      (fun i => χ₀ (a i)) ∈ W ∧ AnalyticOnNhd ℂ g W ∧
      ∀ χ : A →ₐ[ℂ] ℂ, (fun i => χ (a i)) ∈ W → f χ = g fun i => χ (a i) := by
  obtain ⟨m, a', W, g, hW, hmem, hg, hfg⟩ := hf χ₀
  have hsurj : ∀ k, ∃ P : MvPolynomial ι ℂ, MvPolynomial.aeval a P = a' k := fun k => by
    have h : a' k ∈ Algebra.adjoin ℂ (Set.range a) := ha ▸ Algebra.mem_top
    rwa [Algebra.adjoin_range_eq_range_aeval] at h
  choose P hP using hsurj
  let L : (ι → ℂ) → Fin m → ℂ := fun v k => MvPolynomial.eval v (P k)
  have hLan : AnalyticOnNhd ℂ L Set.univ :=
    fun v _ => AnalyticAt.pi fun k => analyticAt_eval (P k) v
  have hL : ∀ χ : A →ₐ[ℂ] ℂ, L (fun i => χ (a i)) = fun k => χ (a' k) := fun χ => by
    funext k
    rw [← hP k, apply_aeval]
  refine ⟨L ⁻¹' W, fun v => g (L v), hW.preimage ?_, by simpa [hL] using hmem,
    fun v hv => (hg _ hv).comp (hLan v trivial), fun χ hχ => ?_⟩
  · exact continuousOn_univ.1 hLan.continuousOn
  · rw [Set.mem_preimage, hL] at hχ
    simp only [hL]
    exact hfg χ hχ

/-! ### The coordinates of the flow -/

variable {U : Type*} [Ring U] [Algebra A U] [Algebra ℂ U] {J : Type*}
  {b : Module.Basis J A U} {D : U →ₗ[ℂ] U}

/-- The coordinate `j` at the point `χ` of `∑ n, z ^ n D ^ n x / n!`. -/
def flowCoord (b : Module.Basis J A U) (D : U →ₗ[ℂ] U) (z : ℂ) (x : U) (j : J)
    (χ : A →ₐ[ℂ] ℂ) : ℂ :=
  ExpSeries.expSum (fun n => χ (b.repr ((D^[n]) x) j)) z

variable {x y : U}

omit [Fintype ι] in
/-- Uniform bounds for the terms of the flow on polydiscs. -/
theorem IsExpEntire.exists_bound (hx : IsExpEntire a b D x) {ρ R : ℝ} (hρ : 0 ≤ ρ)
    (hR : 0 ≤ R) :
    ∃ (u : ℕ → ℝ) (P : ℕ → J → MvPolynomial ι ℂ), Summable u ∧ ∀ n j,
      (∀ χ : A →ₐ[ℂ] ℂ, χ (b.repr ((D^[n]) x) j) = MvPolynomial.eval (fun i => χ (a i)) (P n j)) ∧
        R ^ n / n ! * MvPolynomial.majorant ρ (P n j) ≤ u n := by
  obtain ⟨M, P, hP⟩ := hx ρ (2 * R) hρ (by positivity)
  refine ⟨fun n => M * (1 / 2) ^ n, P, summable_geometric_two.mul_left M,
    fun n j => ⟨fun χ => by rw [← (hP n j).1, apply_aeval], ?_⟩⟩
  have h := (hP n j).2
  rw [mul_pow, mul_assoc] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  simp only [div_pow, one_pow, mul_one_div]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- The coefficient sequences are exponentially bounded. -/
theorem IsExpEntire.isExpBounded (hx : IsExpEntire a b D x) (j : J) (χ : A →ₐ[ℂ] ℂ) :
    ExpSeries.IsExpBounded fun n => χ (b.repr ((D^[n]) x) j) := by
  intro R hR
  obtain ⟨M, P, hP⟩ := hx ‖fun i => χ (a i)‖ R (norm_nonneg _) hR
  refine ⟨M, fun n => le_trans ?_ (hP n j).2⟩
  simp only [← (hP n j).1, apply_aeval]
  exact mul_le_mul_of_nonneg_left (MvPolynomial.norm_eval_le_majorant _ le_rfl) (by positivity)

/-- The series defining the coordinates of the flow converges. -/
theorem IsExpEntire.hasSum_flowCoord (hx : IsExpEntire a b D x) (z : ℂ) (j : J)
    (χ : A →ₐ[ℂ] ℂ) :
    HasSum (fun n => z ^ n / (n ! : ℂ) * χ (b.repr ((D^[n]) x) j)) (flowCoord b D z x j χ) :=
  (hx.isExpBounded j χ).hasSum z

/-- For fixed time the coordinates of the flow are analytic in the values of the generators. -/
theorem IsExpEntire.exists_analytic (hx : IsExpEntire a b D x) (z : ℂ) (j : J) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ G : (ι → ℂ) → ℂ, AnalyticOnNhd ℂ G (Metric.ball 0 ρ) ∧
      ∀ χ : A →ₐ[ℂ] ℂ, flowCoord b D z x j χ = G fun i => χ (a i) := by
  obtain ⟨u, P, hu, hP⟩ := hx.exists_bound hρ.le (norm_nonneg z)
  refine ⟨fun v => ∑' n, MvPolynomial.eval v ((z ^ n / (n ! : ℂ)) • P n j),
    MvPolynomial.analyticOnNhd_tsum_eval hρ (Summable.of_nonneg_of_le
      (fun n => MvPolynomial.majorant_nonneg hρ.le _) (fun n => ?_) hu), fun χ => ?_⟩
  · rw [MvPolynomial.majorant_smul, norm_div, norm_pow, Complex.norm_natCast]
    exact (hP n j).2
  · exact tsum_congr fun n => by simp only [MvPolynomial.smul_eval, (hP n j).1 χ]

/-- The coordinates of the flow are continuous in time and point together. -/
theorem IsExpEntire.exists_continuousOn (hx : IsExpEntire a b D x) (j : J) {ρ R : ℝ}
    (hρ : 0 ≤ ρ) (hR : 0 ≤ R) :
    ∃ G : ℂ × (ι → ℂ) → ℂ,
      ContinuousOn G (Metric.closedBall 0 R ×ˢ Metric.closedBall 0 ρ) ∧
        ∀ (z : ℂ) (χ : A →ₐ[ℂ] ℂ), flowCoord b D z x j χ = G (z, fun i => χ (a i)) := by
  obtain ⟨u, P, hu, hP⟩ := hx.exists_bound hρ hR
  refine ⟨fun p => ∑' n, p.1 ^ n / (n ! : ℂ) * MvPolynomial.eval p.2 (P n j),
    continuousOn_tsum (fun n => ?_) hu (fun n p hp => ?_), fun z χ => ?_⟩
  · exact (((continuous_fst.pow n).div_const _).mul
      ((MvPolynomial.continuous_eval _).comp continuous_snd)).continuousOn
  · rw [Set.mem_prod, mem_closedBall_zero_iff, mem_closedBall_zero_iff] at hp
    refine le_trans ?_ (hP n j).2
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    exact mul_le_mul (by gcongr; exact hp.1) (MvPolynomial.norm_eval_le_majorant _ hp.2)
      (norm_nonneg _) (by positivity)
  · exact tsum_congr fun n => by simp only [(hP n j).1 χ]

/-- **The coordinates of the flow are holomorphic.** -/
theorem IsExpEntire.flowCoord_mem (hx : IsExpEntire a b D x) (z : ℂ) (j : J) :
    flowCoord b D z x j ∈ Algebra.holomorphicFunctions A := by
  refine mem_holomorphicFunctions_of_analytic (a := a) fun χ₀ => ?_
  obtain ⟨G, hG, hGeq⟩ := hx.exists_analytic z j
    (ρ := ‖fun i => χ₀ (a i)‖ + 1) (by positivity)
  exact ⟨_, G, Metric.isOpen_ball, by simp, hG, fun χ _ => hGeq χ⟩

/-- At time zero the coordinates are those of the element. -/
theorem flowCoord_zero (x : U) (j : J) (χ : A →ₐ[ℂ] ℂ) :
    flowCoord b D 0 x j χ = χ (b.repr x j) := by
  rw [flowCoord, ExpSeries.expSum_zero, Function.iterate_zero, id]

/-- The coordinates of the flow are additive. -/
theorem flowCoord_map_add (hx : IsExpEntire a b D x) (hy : IsExpEntire a b D y) (z : ℂ) (j : J)
    (χ : A →ₐ[ℂ] ℂ) :
    flowCoord b D z (x + y) j χ = flowCoord b D z x j χ + flowCoord b D z y j χ :=
  (hx.add hy).hasSum_flowCoord z j χ |>.unique <|
    ((hx.hasSum_flowCoord z j χ).add (hy.hasSum_flowCoord z j χ)).congr_fun fun n => by
      simp [iterate_map_add, mul_add]

/-- The derivative in time is the flow of the image under `D`. -/
theorem IsExpEntire.hasDerivAt_flowCoord (hx : IsExpEntire a b D x) (z : ℂ) (j : J)
    (χ : A →ₐ[ℂ] ℂ) :
    HasDerivAt (fun w => flowCoord b D w x j χ) (flowCoord b D z (D x) j χ) z := by
  simpa [flowCoord, Function.iterate_succ_apply] using (hx.isExpBounded j χ).hasDerivAt z

/-- The flow of a constant of `D` is constant. -/
theorem flowCoord_of_map_eq_zero (hx : D x = 0) (z : ℂ) (j : J) (χ : A →ₐ[ℂ] ℂ) :
    flowCoord b D z x j χ = χ (b.repr x j) := by
  rw [flowCoord, ExpSeries.expSum, tsum_eq_single 0 fun n hn => ?_]
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [Function.iterate_succ_apply, hx, iterate_map_zero]

variable [Fintype J]

/-- **The coordinates of the flow of a product.** -/
theorem flowCoord_mul (hD : ∀ x y, D (x * y) = D x * y + x * D y) (hx : IsExpEntire a b D x)
    (hy : IsExpEntire a b D y) (z : ℂ) (j : J) (χ : A →ₐ[ℂ] ℂ) :
    flowCoord b D z (x * y) j χ =
      ∑ p, ∑ q, flowCoord b D z x p χ * flowCoord b D z y q χ * χ (b.repr (b p * b q) j) := by
  refine (HasSum.tsum_eq ?_)
  refine (hasSum_sum fun p _ => hasSum_sum fun q _ =>
    (((hx.isExpBounded p χ).hasSum_mul (hy.isExpBounded q χ) z).mul_right
      (χ (b.repr (b p * b q) j)))).congr_fun fun n => ?_
  have hterm : χ (b.repr ((D^[n]) (x * y)) j) = ∑ k ∈ range (n + 1), (n.choose k : ℂ) *
      ∑ p, ∑ q, χ (b.repr ((D^[k]) x) p) * χ (b.repr ((D^[n - k]) y) q) *
        χ (b.repr (b p * b q) j) := by
    rw [iterate_leibniz hD]
    simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [← nsmul_eq_mul, map_nsmul, Finsupp.coe_smul, Pi.smul_apply, map_nsmul, nsmul_eq_mul,
      repr_mul]
    simp only [map_sum, map_mul]
  simp only [hterm, ExpSeries.binomialMul, mul_sum, Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => sum_congr rfl fun k _ => ?_
  ring

/-! ### The flow on the points -/

variable {δ : A →ₗ[ℂ] A}

omit [Fintype J] in
/-- The flow is semilinear over the flow of the coefficients. -/
theorem flowCoord_smul (hD : ∀ x y, D (x * y) = D x * y + x * D y)
    (hδ : ∀ f, D (algebraMap A U f) = algebraMap A U (δ f)) {g : A}
    (hg : IsExpEntire a (Module.Basis.singleton Unit A) δ g) (hx : IsExpEntire a b D x)
    (hgx : IsExpEntire a b D (g • x)) (z : ℂ) (j : J) (χ : A →ₐ[ℂ] ℂ) :
    flowCoord b D z (g • x) j χ =
      flowCoord (Module.Basis.singleton Unit A) δ z g () χ * flowCoord b D z x j χ := by
  refine (hgx.hasSum_flowCoord z j χ).unique
    (((hg.isExpBounded () χ).hasSum_mul (hx.isExpBounded j χ) z).congr_fun fun n => ?_)
  have hiter : ∀ k, (D^[k]) (algebraMap A U g) = algebraMap A U ((δ^[k]) g) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hδ, Function.iterate_succ_apply']
  rw [Algebra.smul_def, iterate_leibniz hD, ExpSeries.binomialMul]
  simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, ← nsmul_eq_mul, map_nsmul,
    Finsupp.coe_smul, Pi.smul_apply, hiter, ← Algebra.smul_def, map_smul,
    smul_eq_mul, map_mul, Module.Basis.singleton_repr]

/-- **The flow law.** -/
theorem flowCoord_add (hD : ∀ x y, D (x * y) = D x * y + x * D y)
    (hδ : ∀ f, D (algebraMap A U f) = algebraMap A U (δ f))
    (hA : ∀ g, IsExpEntire a (Module.Basis.singleton Unit A) δ g)
    (hU : ∀ x, IsExpEntire a b D x) (z w : ℂ) (x : U) (i : J) (χ χ' : A →ₐ[ℂ] ℂ)
    (hχ' : ∀ g, χ' g = flowCoord (Module.Basis.singleton Unit A) δ w g () χ) :
    flowCoord b D (w + z) x i χ =
      ∑ j, flowCoord b D z x j χ' * flowCoord b D w (b j) i χ := by
  have hlin : ∀ y, flowCoord b D w y i χ = ∑ j, χ' (b.repr y j) * flowCoord b D w (b j) i χ := by
    intro y
    have hadd : ∀ u v, flowCoord b D w (u + v) i χ =
        flowCoord b D w u i χ + flowCoord b D w v i χ :=
      fun u v => flowCoord_map_add (hU u) (hU v) w i χ
    conv_lhs => rw [← b.sum_repr y]
    show AddMonoidHom.mk' (fun u => flowCoord b D w u i χ) hadd (∑ j, b.repr y j • b j) = _
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [AddMonoidHom.mk'_apply, flowCoord_smul hD hδ (hA _) (hU _) (hU _), hχ']
  rw [flowCoord, ((hU x).isExpBounded i χ).expSum_add]
  refine (HasSum.tsum_eq ?_)
  refine (hasSum_sum fun j _ =>
    (((hU x).hasSum_flowCoord z j χ').mul_right (flowCoord b D w (b j) i χ))).congr_fun fun m => ?_
  rw [show ExpSeries.expSum (fun n => χ (b.repr ((D^[n + m]) x) i)) w =
      flowCoord b D w ((D^[m]) x) i χ from by simp only [flowCoord, ← Function.iterate_add_apply],
    hlin, mul_sum]
  exact sum_congr rfl fun j _ => by rw [mul_assoc]

variable (ha : Algebra.adjoin ℂ (Set.range a) = ⊤) (hδ : ∀ f g, δ (f * g) = δ f * g + f * δ g)
  (hA : ∀ g, IsExpEntire a (Module.Basis.singleton Unit A) δ g)

/-- **The flow on the points**: the point `f ↦ ∑ n, z ^ n χ (δ ^ n f) / n!`. -/
def flowPoint (z : ℂ) (χ : A →ₐ[ℂ] ℂ) : A →ₐ[ℂ] ℂ where
  toFun g := flowCoord (Module.Basis.singleton Unit A) δ z g () χ
  map_one' := by
    rw [flowCoord_of_map_eq_zero (by simpa using hδ 1 1), Module.Basis.singleton_repr, map_one]
  map_mul' f g := by
    rw [flowCoord_mul hδ (hA f) (hA g)]
    simp
  map_zero' := by
    rw [flowCoord_of_map_eq_zero (map_zero δ), Module.Basis.singleton_repr, map_zero]
  map_add' f g := flowCoord_map_add (hA f) (hA g) z () χ
  commutes' c := by
    rw [flowCoord_of_map_eq_zero, Module.Basis.singleton_repr, AlgHom.commutes]
    rw [Algebra.algebraMap_eq_smul_one, map_smul, show δ 1 = 0 by simpa using hδ 1 1, smul_zero]

/-- The flow at time zero is the identity. -/
theorem flowPoint_zero (χ : A →ₐ[ℂ] ℂ) : flowPoint hδ hA 0 χ = χ :=
  AlgHom.ext fun g => (flowCoord_zero g () χ).trans (by rw [Module.Basis.singleton_repr])

/-- **The flow on the points is a one-parameter group.** -/
theorem flowPoint_add (z w : ℂ) (χ : A →ₐ[ℂ] ℂ) :
    flowPoint hδ hA (z + w) χ = flowPoint hδ hA z (flowPoint hδ hA w χ) := by
  refine AlgHom.ext fun g => ?_
  show flowCoord _ δ (z + w) g () χ = flowCoord _ δ z g () (flowPoint hδ hA w χ)
  rw [add_comm z w, flowCoord_add hδ (fun _ => rfl) hA hA z w g () χ (flowPoint hδ hA w χ)
    fun _ => rfl]
  simp [flowCoord_of_map_eq_zero (show δ 1 = 0 by simpa using hδ 1 1)]

/-- Each time map is bijective. -/
theorem flowPoint_bijective (z : ℂ) : Function.Bijective (flowPoint hδ hA z) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨flowPoint hδ hA (-z), fun χ => ?_, fun χ => ?_⟩
  · rw [← flowPoint_add, neg_add_cancel, flowPoint_zero]
  · rw [← flowPoint_add, add_neg_cancel, flowPoint_zero]

/-- **The orbit of a point solves the differential equation of `δ`.** -/
theorem hasDerivAt_flowPoint (g : A) (z : ℂ) (χ : A →ₐ[ℂ] ℂ) :
    HasDerivAt (fun w => flowPoint hδ hA w χ g) (flowPoint hδ hA z χ (δ g)) z :=
  (hA g).hasDerivAt_flowCoord z () χ

/-- The real orbit of a point solves the differential equation of `δ`. -/
theorem hasDerivAt_flowPoint_ofReal (g : A) (r : ℝ) (χ : A →ₐ[ℂ] ℂ) :
    HasDerivAt (fun s : ℝ => flowPoint hδ hA (s : ℂ) χ g) (flowPoint hδ hA r χ (δ g)) r :=
  (hasDerivAt_flowPoint hδ hA g r χ).comp_ofReal

include ha in
/-- **Holomorphic functions composed with the flow are holomorphic.** -/
theorem comp_flowPoint_mem {f : (A →ₐ[ℂ] ℂ) → ℂ} (hf : f ∈ Algebra.holomorphicFunctions A)
    (z : ℂ) : (fun χ => f (flowPoint hδ hA z χ)) ∈ Algebra.holomorphicFunctions A := by
  refine mem_holomorphicFunctions_of_analytic (a := a) fun χ₀ => ?_
  obtain ⟨W, g, hW, hmem, hg, hfg⟩ := exists_analytic_of_mem ha hf (flowPoint hδ hA z χ₀)
  set ρ := ‖fun i => χ₀ (a i)‖ + 1
  choose G hG hGeq using fun i => (hA (a i)).exists_analytic z () (ρ := ρ) (by positivity)
  have hval : ∀ χ : A →ₐ[ℂ] ℂ,
      (fun i => G i fun k => χ (a k)) = fun i => flowPoint hδ hA z χ (a i) :=
    fun χ => funext fun i => (hGeq i χ).symm
  have hGan : AnalyticOnNhd ℂ (fun v i => G i v) (Metric.ball 0 ρ) := AnalyticOnNhd.pi hG
  refine ⟨Metric.ball 0 ρ ∩ (fun v i => G i v) ⁻¹' W, fun v => g fun i => G i v,
    hGan.continuousOn.isOpen_inter_preimage Metric.isOpen_ball hW, ⟨by simp [ρ], ?_⟩,
    fun v hv => (hg _ hv.2).comp (f := fun v i => G i v) (hGan v hv.1), fun χ hχ => ?_⟩
  · simpa [hval] using hmem
  · have h2 := hχ.2
    simp only [Set.mem_preimage, hval] at h2
    simp only [hval, hfg _ h2]

/-- The generator of the flow on a function of the points. -/
def flowDeriv (f : (A →ₐ[ℂ] ℂ) → ℂ) (χ : A →ₐ[ℂ] ℂ) : ℂ :=
  deriv (fun z => f (flowPoint hδ hA z χ)) 0

/-- The generator in local coordinates. -/
theorem hasDerivAt_comp_flowPoint_zero {f : (A →ₐ[ℂ] ℂ) → ℂ} {W : Set (ι → ℂ)}
    {g : (ι → ℂ) → ℂ} (hW : IsOpen W) (hg : AnalyticOnNhd ℂ g W)
    (hfg : ∀ χ : A →ₐ[ℂ] ℂ, (fun i => χ (a i)) ∈ W → f χ = g fun i => χ (a i))
    {χ : A →ₐ[ℂ] ℂ} (hχ : (fun i => χ (a i)) ∈ W) :
    HasDerivAt (fun z => f (flowPoint hδ hA z χ))
      (fderiv ℂ g (fun i => χ (a i)) fun i => χ (δ (a i))) 0 := by
  have hG : HasDerivAt (fun z i => flowPoint hδ hA z χ (a i)) (fun i => χ (δ (a i))) 0 :=
    hasDerivAt_pi.2 fun i => by
      simpa [flowPoint_zero] using hasDerivAt_flowPoint hδ hA (a i) 0 χ
  have h0 : (fun i => flowPoint hδ hA 0 χ (a i)) = fun i => χ (a i) := by
    simp [flowPoint_zero]
  have hcomp : HasDerivAt (g ∘ fun z i => flowPoint hδ hA z χ (a i))
      (fderiv ℂ g (fun i => χ (a i)) fun i => χ (δ (a i))) 0 :=
    (hg _ hχ).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hG h0.symm
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hG.continuousAt.preimage_mem_nhds (hW.mem_nhds (h0 ▸ hχ))] with z hz
  exact hfg _ hz

include ha in
/-- The composition with the flow is differentiable in time, with the generator as derivative. -/
theorem hasDerivAt_comp_flowPoint {f : (A →ₐ[ℂ] ℂ) → ℂ}
    (hf : f ∈ Algebra.holomorphicFunctions A) (z : ℂ) (χ : A →ₐ[ℂ] ℂ) :
    HasDerivAt (fun w => f (flowPoint hδ hA w χ))
      (flowDeriv hδ hA f (flowPoint hδ hA z χ)) z := by
  obtain ⟨W, g, hW, hmem, hg, hfg⟩ := exists_analytic_of_mem ha hf (flowPoint hδ hA z χ)
  have h1 := (hasDerivAt_comp_flowPoint_zero hδ hA hW hg hfg hmem).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun w => f (flowPoint hδ hA (w - z) (flowPoint hδ hA z χ)))
      (flowDeriv hδ hA f (flowPoint hδ hA z χ)) z := by
    have h3 := h1.comp_of_eq z ((hasDerivAt_id z).sub_const z) (sub_self z).symm
    simpa [flowDeriv, Function.comp_def] using h3
  simpa [← flowPoint_add] using h2

include ha in
/-- **The generator preserves the holomorphic functions.** -/
theorem flowDeriv_mem {f : (A →ₐ[ℂ] ℂ) → ℂ} (hf : f ∈ Algebra.holomorphicFunctions A) :
    flowDeriv hδ hA f ∈ Algebra.holomorphicFunctions A := by
  refine mem_holomorphicFunctions_of_analytic (a := a) fun χ₀ => ?_
  obtain ⟨W, g, hW, hmem, hg, hfg⟩ := exists_analytic_of_mem ha hf χ₀
  have hsurj : ∀ i, ∃ P : MvPolynomial ι ℂ, MvPolynomial.aeval a P = δ (a i) := fun i => by
    have h : δ (a i) ∈ Algebra.adjoin ℂ (Set.range a) := ha ▸ Algebra.mem_top
    rwa [Algebra.adjoin_range_eq_range_aeval] at h
  choose P hP using hsurj
  refine ⟨W, fun v => fderiv ℂ g v fun i => MvPolynomial.eval v (P i), hW, hmem,
    fun v hv => ?_, fun χ hχ => ?_⟩
  · have hP' : AnalyticAt ℂ (fun w i => MvPolynomial.eval w (P i)) v :=
      AnalyticAt.pi fun i => analyticAt_eval (P i) v
    exact AnalyticAt.comp (g := fun p : ((ι → ℂ) →L[ℂ] ℂ) × (ι → ℂ) => p.1 p.2)
      (f := fun w => (fderiv ℂ g w, fun i => MvPolynomial.eval w (P i)))
      ((ContinuousLinearMap.id ℂ ((ι → ℂ) →L[ℂ] ℂ)).analyticAt_bilinear _)
      ((hg v hv).fderiv.prod hP')
  · rw [flowDeriv, (hasDerivAt_comp_flowPoint_zero hδ hA hW hg hfg hχ).deriv]
    refine congrArg _ (funext fun i => ?_)
    rw [← hP i, apply_aeval]

/-- **The generator of the flow as a linear map of the holomorphic functions.** -/
def vectorField :
    Algebra.holomorphicFunctions A →ₗ[ℂ] Algebra.holomorphicFunctions A where
  toFun f := ⟨flowDeriv hδ hA f.1, flowDeriv_mem ha hδ hA f.2⟩
  map_add' f g := Subtype.ext <| funext fun χ => by
    have h := (hasDerivAt_comp_flowPoint ha hδ hA f.2 0 χ).add
      (hasDerivAt_comp_flowPoint ha hδ hA g.2 0 χ)
    simp only [flowPoint_zero] at h
    exact h.deriv
  map_smul' c f := Subtype.ext <| funext fun χ => by
    have h := (hasDerivAt_comp_flowPoint ha hδ hA f.2 0 χ).const_smul c
    simp only [flowPoint_zero] at h
    exact h.deriv

/-- The generator is a derivation. -/
theorem vectorField_mul (f g : Algebra.holomorphicFunctions A) :
    vectorField ha hδ hA (f * g) =
      vectorField ha hδ hA f * g + f * vectorField ha hδ hA g := by
  refine Subtype.ext <| funext fun χ => ?_
  have h := (hasDerivAt_comp_flowPoint ha hδ hA f.2 0 χ).mul
    (hasDerivAt_comp_flowPoint ha hδ hA g.2 0 χ)
  simp only [flowPoint_zero] at h
  exact h.deriv

/-- The generator extends `δ`. -/
theorem vectorField_algebraMap (g : A) :
    vectorField ha hδ hA (algebraMap A _ g) = algebraMap A _ (δ g) := by
  refine Subtype.ext <| funext fun χ => ?_
  have h := hasDerivAt_flowPoint hδ hA g 0 χ
  simp only [flowPoint_zero] at h
  exact h.deriv

include ha in
/-- A holomorphic function is bounded along the flow of a compact disc of times, uniformly near
each point. -/
theorem exists_bound_comp_flowPoint {f : (A →ₐ[ℂ] ℂ) → ℂ}
    (hf : f ∈ Algebra.holomorphicFunctions A) (χ₀ : A →ₐ[ℂ] ℂ) (r : ℝ) :
    ∃ C : ℝ, ∀ᶠ v in 𝓝 fun i => χ₀ (a i), ∀ χ : A →ₐ[ℂ] ℂ, (fun i => χ (a i)) = v →
      ∀ z ∈ Metric.closedBall (0 : ℂ) r, ‖f (flowPoint hδ hA z χ)‖ ≤ C := by
  have hcont : Continuous fun z => f (flowPoint hδ hA z χ₀) :=
    continuous_iff_continuousAt.2 fun z => (hasDerivAt_comp_flowPoint ha hδ hA hf z χ₀).continuousAt
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨C + 1, ?_⟩
  have key : ∀ z ∈ Metric.closedBall (0 : ℂ) r,
      ∀ᶠ p : (ι → ℂ) × ℂ in 𝓝 (fun i => χ₀ (a i), z), ∀ χ : A →ₐ[ℂ] ℂ,
        (fun i => χ (a i)) = p.1 → ‖f (flowPoint hδ hA p.2 χ)‖ ≤ C + 1 := by
    intro z hz
    obtain ⟨W, g, hW, hmem, hg, hfg⟩ := exists_analytic_of_mem ha hf (flowPoint hδ hA z χ₀)
    set ρ := ‖fun i => χ₀ (a i)‖ + 1
    choose G hG hGeq using fun i => (hA (a i)).exists_continuousOn () (ρ := ρ) (R := ‖z‖ + 1)
      (by positivity) (by positivity)
    let H : (ι → ℂ) × ℂ → ι → ℂ := fun p i => G i (p.2, p.1)
    have hH : ∀ (w : ℂ) (χ : A →ₐ[ℂ] ℂ),
        H (fun i => χ (a i), w) = fun i => flowPoint hδ hA w χ (a i) :=
      fun w χ => funext fun i => (hGeq i w χ).symm
    have hnhds : Metric.closedBall (0 : ℂ) (‖z‖ + 1) ×ˢ Metric.closedBall (0 : ι → ℂ) ρ ∈
        𝓝 (z, fun i => χ₀ (a i)) :=
      prod_mem_nhds (Metric.closedBall_mem_nhds_of_mem (by simp))
        (Metric.closedBall_mem_nhds_of_mem (by simp [ρ]))
    have hHc : ContinuousAt H (fun i => χ₀ (a i), z) :=
      continuousAt_pi.2 fun i =>
        ((hG i).continuousAt hnhds).comp_of_eq continuous_swap.continuousAt rfl
    have hgH : ContinuousAt (fun p => ‖g (H p)‖) (fun i => χ₀ (a i), z) :=
      (ContinuousAt.comp (g := g) (by rw [hH]; exact (hg _ hmem).continuousAt) hHc).norm
    have hlt : ‖g (H (fun i => χ₀ (a i), z))‖ < C + 1 := by
      rw [hH, ← hfg _ hmem]
      exact (hC z hz).trans_lt (lt_add_one C)
    filter_upwards [hHc.preimage_mem_nhds (hW.mem_nhds (by rw [hH]; exact hmem)),
      hgH.preimage_mem_nhds (Iio_mem_nhds hlt)] with p hp hp' χ hχ
    have hp1 : H p = fun i => flowPoint hδ hA p.2 χ (a i) := by
      rw [← hH, hχ]
    rw [Set.mem_preimage, hp1] at hp
    rw [hfg _ hp, ← hp1]
    exact le_of_lt hp'
  exact ((isCompact_closedBall (0 : ℂ) r).eventually_forall_of_forall_eventually (P := fun v z =>
    ∀ χ : A →ₐ[ℂ] ℂ, (fun i => χ (a i)) = v → ‖f (flowPoint hδ hA z χ)‖ ≤ C + 1) key).mono
    fun v h χ hχ z hz => h z hz χ hχ

end ExponentialFlow

end
