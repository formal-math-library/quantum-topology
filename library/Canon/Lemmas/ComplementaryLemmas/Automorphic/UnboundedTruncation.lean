import Canon.NumberTheory.Automorphic.TraceFormula.Truncation
import Canon.Lemmas.Analysis.InnerProductSpace.EssentiallySelfAdjoint

/-!
# A rank one model in which the truncated inner product is unbounded

On the group `ℤ²`, with the root datum of `GL(2)` and trivial `P(ℚ)` and `N_P(𝔸)`, the function
`E(·,φ)` of a sequence `φ` of finite support takes the value `φ_k` at the points `(k, n)` with `k, n
≥ 0`. It is not square integrable. With `H₀(k, n) = (n - k, 0)`, Arthur's truncation at `T = 0` cuts
off the points with `n > k`, and `k + 1` points with value `φ_k` are left. So the truncated inner
product of `φ''` and `φ` is `∑ (k + 1) φ''_k conj φ_k`, which no bounded operator represents. -/

noncomputable section

open Set MeasureTheory AutomorphicForm Matrix.GeneralLinearGroup

namespace ComplementaryLemmas.UnboundedTruncation

/-- The group `ℤ²`, written multiplicatively, with the discrete σ-algebra. -/
def Plane : Type := Multiplicative (ℤ × ℤ)

namespace Plane

instance : CommGroup Plane := inferInstanceAs (CommGroup (Multiplicative (ℤ × ℤ)))

instance : Countable Plane := inferInstanceAs (Countable (ℤ × ℤ))

instance : MeasurableSpace Plane := ⊤

instance : MeasurableSingletonClass Plane := ⟨fun _ => trivial⟩

/-- The coordinates `(k, n)` of a point of `ℤ²`. -/
def coord : Plane ≃ ℤ × ℤ := Multiplicative.toAdd

/-- The point `(k, n)` with `k, n ≥ 0`. -/
def point (p : ℕ × ℕ) : Plane := coord.symm (p.1, p.2)

theorem point_injective : Function.Injective point := fun p q h => by
  have := coord.symm.injective h
  simpa [Prod.ext_iff] using this

end Plane

/-- The trivial subgroups, as `P(ℚ)` and as `N_P(𝔸)`. -/
abbrev triv : Set (standardBase 2).support → Subgroup Plane := fun _ => ⊥

/-- The point mass on the trivial group. -/
def dn : ∀ Θ, Measure (triv Θ) := fun _ => Measure.dirac 1

/-- `H₀(k, n) = (n - k, 0)`. -/
def height (x : Plane) : Fin 2 → ℝ := ![((x.coord.2 - x.coord.1 : ℤ) : ℝ), 0]

/-- `E((k, n), φ) = φ_k` for `k, n ≥ 0`, and `0` elsewhere. -/
def eis (φ : lp.finitelySupported) (x : Plane) : ℂ :=
  if 0 ≤ x.coord.1 ∧ 0 ≤ x.coord.2 then φ.1 x.coord.1.toNat else 0

theorem integral_triv (φ : Plane → ℂ) (Θ : Set (standardBase 2).support) (y : Plane) :
    ∫ n, φ (n * y) ∂dn Θ = φ y := by
  have : Subsingleton (triv Θ) := inferInstanceAs (Subsingleton (⊥ : Subgroup Plane))
  rw [dn, integral_dirac' _ _ StronglyMeasurable.of_subsingleton_dom]
  simp

theorem eis_invariant (φ : lp.finitelySupported) : ∀ Θ, ∀ p ∈ triv Θ, ∀ y,
    ∫ n, eis φ (n * (p * y)) ∂dn Θ = ∫ n, eis φ (n * y) ∂dn Θ := by
  rintro Θ p hp y
  rw [Subgroup.mem_bot.1 hp, one_mul]

theorem height_invariant : ∀ Θ, ∀ p ∈ triv Θ, ∀ y,
    (standardBase 2).parabolicProjection Θ (height (p * y)) =
      (standardBase 2).parabolicProjection Θ (height y) := by
  rintro Θ p hp y
  rw [Subgroup.mem_bot.1 hp, one_mul]

/-- The simple root of `GL(2)`. -/
def simpleRoot : (standardBase 2).support := ⟨⟨(0, 1), by decide⟩, by simp [standardBase]⟩

/-- `GL(2)` has one simple root. -/
theorem subsingleton_support : Subsingleton (standardBase 2).support := by
  refine ⟨fun ⟨⟨⟨a, c⟩, _⟩, hi⟩ ⟨⟨⟨a', c'⟩, _⟩, hi'⟩ => ?_⟩
  simp only [standardBase, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
  ext <;> simp only <;> omega

/-- The inverse of a matrix with one row. -/
theorem inv_apply_self {κ : Type*} [Subsingleton κ] {_ : Fintype κ} {_ : DecidableEq κ}
    (B : Matrix κ κ ℝ) (i : κ) (h : B i i ≠ 0) : B⁻¹ i i = (B i i)⁻¹ := by
  rw [Matrix.inv_eq_left_inv (B := Matrix.of fun _ _ => (B i i)⁻¹) (Matrix.ext fun k l => ?_),
    Matrix.of_apply]
  obtain rfl := Subsingleton.elim k l
  obtain rfl := Subsingleton.elim k i
  rw [Matrix.mul_apply, Fintype.sum_subsingleton _ k, Matrix.of_apply, inv_mul_cancel₀ h,
    Matrix.one_apply_eq]

/-- The characteristic function `τ̂_B` of `GL(2)`. -/
theorem corootConeIndicator_empty (H : Fin 2 → ℝ) :
    (standardBase 2).corootConeIndicator ∅ H = if 0 < H 0 - H 1 then 1 else 0 := by
  have := subsingleton_support
  have h (i : (standardBase 2).support) :
      (rootPairing 2).toLinearMap ((standardBase 2).rootSpanFundamentalWeight i) H =
        (H 0 - H 1) / 2 := by
    simp only [RootPairing.Base.rootSpanFundamentalWeight, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
    rw [Fintype.sum_subsingleton _ i, inv_apply_self _ i (by simp),
      RootPairing.Base.cartanMatrixIn_apply_same]
    obtain rfl := Subsingleton.elim i simpleRoot
    change (2 : ℝ)⁻¹ * (H 0 - H 1) = _
    ring
  unfold RootPairing.Base.corootConeIndicator
  simp only [h]
  exact if_congr ⟨fun hi => by linarith [hi ⟨simpleRoot, notMem_empty _⟩], fun hi _ => by linarith⟩
    rfl rfl

/-- The truncation at `T = 0` cuts off the points `(k, n)` with `n > k`. -/
theorem arthurTruncation_apply (φ : Plane → ℂ) (hφ) (x : Plane) :
    arthurTruncation (standardBase 2) height triv triv dn 0 φ hφ height_invariant x =
      if x.coord.1 < x.coord.2 then 0 else φ x := by
  have := subsingleton_support
  have hq (Θ : Set (standardBase 2).support) (f : Quotient (QuotientGroup.rightRel
      ((triv Θ).subgroupOf (triv univ))) → ℂ) : ∑' q, f q = f (Quotient.mk _ 1) :=
    tsum_eq_single _ fun q hq => absurd (Quotient.inductionOn q fun y => congrArg _
      (Subtype.ext ((Subgroup.mem_bot.1 y.2).trans rfl))) hq
  have hu : (standardBase 2).corootConeIndicator univ = 1 := by
    ext H
    unfold RootPairing.Base.corootConeIndicator
    exact if_pos fun i => absurd (mem_univ _) i.2
  have hp : (standardBase 2).parabolicProjection ∅ = 1 := by
    simp [RootPairing.Base.parabolicProjection]
  have hs (Θ : Set (standardBase 2).support) : Θ = ∅ ∨ Θ = univ := by
    rcases Θ.eq_empty_or_nonempty with h | ⟨i, hi⟩
    · exact .inl h
    · exact .inr (eq_univ_of_forall fun j => Subsingleton.elim i j ▸ hi)
  have : Nonempty (standardBase 2).support := ⟨simpleRoot⟩
  have hc : (univ : Set (standardBase 2).support).ncard = 1 := by
    rw [ncard_eq_one]
    exact ⟨simpleRoot, eq_singleton_iff_unique_mem.2 ⟨mem_univ _, fun i _ => Subsingleton.elim _ _⟩⟩
  unfold arthurTruncation
  rw [Fintype.sum_eq_add ∅ univ empty_ne_univ fun Θ h => ((hs Θ).elim h.1 h.2).elim, hq, hq]
  simp only [Quotient.lift_mk, OneMemClass.coe_one, one_mul, integral_triv, hu, hp, hc, compl_empty,
    compl_univ, ncard_empty, Module.End.one_apply, sub_zero, corootConeIndicator_empty, height]
  by_cases h : x.coord.1 < x.coord.2 <;> simp [h]

/-- The integrand `E(x,φ'') conj(Λ^T E(x,φ))` of the truncated inner product. -/
def integrand (φ'' φ : lp.finitelySupported) (x : Plane) : ℂ :=
  eis φ'' x * starRingEnd ℂ (arthurTruncation (standardBase 2) height triv triv dn 0 (eis φ)
    (eis_invariant φ) height_invariant x)

theorem integrand_point (φ'' φ : lp.finitelySupported) (p : ℕ × ℕ) :
    integrand φ'' φ (Plane.point p) =
      if p.2 ≤ p.1 then φ''.1 p.1 * starRingEnd ℂ (φ.1 p.1) else 0 := by
  have h : (Plane.point p).coord = ((p.1 : ℤ), (p.2 : ℤ)) := Equiv.apply_symm_apply _ _
  rw [integrand, arthurTruncation_apply, eis, eis, h]
  by_cases hp : p.2 ≤ p.1
  · simp [hp, not_lt.2 hp]
  · simp [hp, not_le.1 hp]

theorem support_integrand_subset (φ'' φ : lp.finitelySupported) :
    Function.support (integrand φ'' φ) ⊆ range Plane.point := fun x hx => by
  by_contra h
  refine hx ?_
  have : ¬ (0 ≤ x.coord.1 ∧ 0 ≤ x.coord.2) := fun h0 => h ⟨(x.coord.1.toNat, x.coord.2.toNat),
    Plane.coord.injective ((Equiv.apply_symm_apply _ _).trans
      (Prod.ext (Int.toNat_of_nonneg h0.1) (Int.toNat_of_nonneg h0.2)))⟩
  rw [integrand, eis, if_neg this, zero_mul]

theorem finite_support_integrand (φ'' φ : lp.finitelySupported) :
    (Function.support (integrand φ'' φ)).Finite := by
  refine ((φ''.2.biUnion fun k _ => (finite_Iic k).image fun n => (k, n)).image Plane.point).subset
    fun x hx => ?_
  obtain ⟨p, rfl⟩ := support_integrand_subset _ _ hx
  rw [Function.mem_support, integrand_point] at hx
  refine ⟨p, mem_biUnion (x := p.1) (fun h => hx (by simp [h])) ⟨p.2, ?_, rfl⟩, rfl⟩
  by_contra h
  exact hx (if_neg h)

/-- The truncated inner product converges. -/
theorem integrable_integrand (φ'' φ : lp.finitelySupported) :
    Integrable (integrand φ'' φ) Measure.count :=
  integrable_count_iff.2 (summable_of_hasFiniteSupport
    ((finite_support_integrand φ'' φ).subset fun _ h h' => h (by simp [h'])))

/-- The truncated inner product is `∑ (k + 1) φ''_k conj φ_k`. -/
theorem integral_integrand (φ'' φ : lp.finitelySupported) :
    ∫ x, integrand φ'' φ x ∂Measure.count =
      ∑' k : ℕ, ((k : ℂ) + 1) * (φ''.1 k * starRingEnd ℂ (φ.1 k)) := by
  have hs : Summable (integrand φ'' φ ∘ Plane.point) :=
    (summable_of_hasFiniteSupport (finite_support_integrand φ'' φ)).comp_injective
      Plane.point_injective
  rw [integral_countable (integrable_integrand φ'' φ)]
  simp only [count_real_singleton, one_smul]
  refine (Plane.point_injective.tsum_eq (support_integrand_subset φ'' φ)).symm.trans
    (hs.tsum_prod.trans (tsum_congr fun k => ?_))
  simp only [Function.comp_apply, integrand_point]
  rw [tsum_eq_sum (s := Finset.range (k + 1)) fun n hn => if_neg (by simpa using hn),
    Finset.sum_congr rfl fun n hn => if_pos (by simpa [Nat.lt_succ_iff] using hn)]
  simp

/-- Multiplication of the `k`-th term by `k + 1`, on the sequences of finite support. -/
def multiplier : lp.finitelySupported →ₗ[ℂ] lp.finitelySupported :=
  (lp.diagonal fun k => k + 1).toFun.codRestrict lp.finitelySupported fun φ =>
    φ.2.subset fun k hk h => hk (by
      change (((k : ℝ) + 1 : ℝ) : ℂ) * φ.1 k = 0
      rw [h, mul_zero])

/-- The operator of the truncated inner product is `multiplier`. -/
theorem inner_multiplier (φ'' φ : lp.finitelySupported) :
    inner ℂ φ (multiplier φ'') = ∫ x, integrand φ'' φ x ∂Measure.count := by
  rw [integral_integrand, Submodule.coe_inner, lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  change (((k : ℝ) + 1 : ℝ) : ℂ) * φ''.1 k * starRingEnd ℂ (φ.1 k) = _
  push_cast
  ring

/-- The `k`-th basis vector. -/
def basisVector (k : ℕ) : lp.finitelySupported :=
  ⟨lp.single 2 k 1, lp.single_mem_finitelySupported k 1⟩

theorem norm_basisVector (k : ℕ) : ‖basisVector k‖ = 1 := by
  rw [Submodule.coe_norm, basisVector, lp.norm_single (by norm_num), norm_one]

theorem integral_integrand_basisVector (k : ℕ) :
    ∫ x, integrand (basisVector k) (basisVector k) x ∂Measure.count = (k : ℂ) + 1 := by
  have h (n : ℕ) : (basisVector k).1 n = if n = k then 1 else 0 := by
    rw [basisVector, lp.single_apply, Pi.single_apply]
  rw [integral_integrand, tsum_eq_single k fun n hn => by simp [h, hn]]
  simp [h]

/-- No bounded operator represents the truncated inner product. -/
theorem not_exists_bounded (A : lp.finitelySupported →L[ℂ] lp.finitelySupported)
    (hA : ∀ φ'' φ, inner ℂ φ (A φ'') = ∫ x, integrand φ'' φ x ∂Measure.count) : False := by
  obtain ⟨k, hk⟩ := exists_nat_gt ‖A‖
  have hle := (norm_inner_le_norm (𝕜 := ℂ) (basisVector k) (A (basisVector k))).trans
    (mul_le_mul_of_nonneg_left (A.le_opNorm (basisVector k)) (norm_nonneg (basisVector k)))
  rw [hA, integral_integrand_basisVector, norm_basisVector, one_mul, mul_one] at hle
  have : ‖(k : ℂ) + 1‖ = k + 1 := by exact_mod_cast Complex.norm_natCast (k + 1)
  linarith

end ComplementaryLemmas.UnboundedTruncation
