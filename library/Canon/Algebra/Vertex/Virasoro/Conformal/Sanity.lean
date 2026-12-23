import Canon.Algebra.Vertex.Virasoro.Conformal
import Mathlib.Algebra.DualNumber

open VertexOperator
open scoped LaurentSeries PowerSeries

noncomputable section

namespace LaurentSeries

variable {K : Type*} [Field K]

/-- `Der K` is a `K((t))`-module: `f • D` is continuous for `D` continuous (`Der K = K((t)) ∂_t`,
not `K[[t]] ∂_t`). -/
theorem smul_mem_continuousDerivation (f : K⸨X⸩)
    {D : @Derivation K (K⸨X⸩) (K⸨X⸩) _ _ _ _ _ Algebra.toModule}
    (hD : D ∈ continuousDerivation K) : f • D ∈ continuousDerivation K := by
  have hc : Continuous D := hD
  exact continuous_const.mul hc

open scoped RatFunc in
/-- A continuous derivation of `K((t))` killing `t` is zero (`Der K` is free of rank one on
`∂_t`): it kills `K[t]`, hence `K(t)`, which is dense in `K((t))` (`coe_range_dense`). -/
theorem continuousDerivation_eq_zero (D : continuousDerivation K)
    (hD : (D : @Derivation K (K⸨X⸩) (K⸨X⸩) _ _ _ _ _ Algebra.toModule)
      (HahnSeries.single 1 1) = 0) : D = 0 := by
  set D' : @Derivation K (K⸨X⸩) (K⸨X⸩) _ _ _ _ _ Algebra.toModule := D.1
  have hc : Continuous fun f => D' f := D.2
  have hl : ∀ a b : K⸨X⸩, D' (a * b) = a * D' b + b * D' a := fun a b =>
    @Derivation.leibniz K K⸨X⸩ K⸨X⸩ _ _ _ _ _ Algebra.toModule D' a b
  have hpoly : ∀ p : Polynomial K,
      D' (algebraMap (RatFunc K) K⸨X⸩ (algebraMap (Polynomial K) (RatFunc K) p)) = 0 := by
    intro p
    induction p using Polynomial.induction_on with
    | C a =>
      rw [← RatFunc.coePolynomial_eq_algebraMap, ← RatFunc.coe_coe, Polynomial.coe_C]
      exact @Derivation.map_algebraMap K K⸨X⸩ K⸨X⸩ _ _ _ _ _ Algebra.toModule D' a
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, add_zero]
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul, hl, h, RatFunc.algebraMap_X, RatFunc.coe_X,
        hD, mul_zero, mul_zero, add_zero]
  have hrat : ∀ r : RatFunc K, D' (algebraMap (RatFunc K) K⸨X⸩ r) = 0 := by
    intro r
    have hd := RatFunc.algebraMap_ne_zero r.denom_ne_zero
    have hr := (eq_div_iff hd).1 (RatFunc.num_div_denom r).symm
    have h := congrArg (fun x => D' (algebraMap (RatFunc K) K⸨X⸩ x)) hr
    simp only [map_mul] at h
    rw [hl, hpoly, hpoly, mul_zero, zero_add] at h
    exact (mul_eq_zero.1 h).resolve_left ((map_ne_zero _).2 hd)
  have heq : (fun f : K⸨X⸩ => D' f) = fun _ => 0 :=
    coe_range_dense.equalizer hc continuous_const (funext hrat)
  exact Subtype.ext (@Derivation.ext K K⸨X⸩ K⸨X⸩ _ _ _ _ _ Algebra.toModule _ _
    fun f => congrFun heq f)

/-- The Euler operator `t ∂_t` on `K((t))`: the `n`-th coefficient is multiplied by `n`. -/
def eulerOp (f : K⸨X⸩) : K⸨X⸩ where
  coeff n := (n : K) * f.coeff n
  isPWO_support' := f.isPWO_support.mono fun _ hn => right_ne_zero_of_mul hn

theorem coeff_eulerOp (f : K⸨X⸩) (n : ℤ) : (eulerOp f).coeff n = n * f.coeff n := rfl

theorem support_eulerOp_subset (f : K⸨X⸩) : (eulerOp f).support ⊆ f.support :=
  fun _ hn => right_ne_zero_of_mul hn

/-- Leibniz rule for `t ∂_t`: `n = i + j` on the antidiagonal. -/
theorem eulerOp_mul (f g : K⸨X⸩) : eulerOp (f * g) = f * eulerOp g + eulerOp f * g := by
  ext n
  rw [HahnSeries.coeff_add, coeff_eulerOp, HahnSeries.coeff_mul,
    HahnSeries.coeff_mul_right' g.isPWO_support (support_eulerOp_subset g),
    HahnSeries.coeff_mul_left' f.isPWO_support (support_eulerOp_subset f), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have h : ij.1 + ij.2 = n := (Finset.mem_antidiagonal.1 hij).2.2
  rw [coeff_eulerOp, coeff_eulerOp, ← h]
  push_cast
  ring

theorem eulerOp_algebraMap (c : K) : eulerOp (algebraMap K K⸨X⸩ c) = 0 := by
  ext n
  rw [coeff_eulerOp, HahnSeries.coeff_zero]
  change (n : K) * (HahnSeries.ofPowerSeries ℤ K (PowerSeries.C c)).coeff n = 0
  rw [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs with h <;> simp [h]

/-- `t ∂_t` as a `K`-derivation of `K((t))` for the module structure `Algebra.toModule`. -/
def sanityEulerDerivation : @Derivation K (K⸨X⸩) (K⸨X⸩) _ _ _ _ _ Algebra.toModule :=
  letI : Module K K⸨X⸩ := Algebra.toModule
  Derivation.mk'
    { toFun := eulerOp
      map_add' := fun f g => by ext n; simp [coeff_eulerOp, mul_add]
      map_smul' := fun c f => by
        change eulerOp (algebraMap K K⸨X⸩ c * f) = algebraMap K K⸨X⸩ c * eulerOp f
        rw [eulerOp_mul, eulerOp_algebraMap, zero_mul, add_zero] }
    fun f g => by
      change eulerOp (f * g) = f * eulerOp g + g * eulerOp f
      rw [eulerOp_mul, mul_comm (eulerOp f)]

/-- `t ∂_t` does not lower the order: `v(t ∂_t f) ≤ v(f)`. -/
theorem valuation_eulerOp_le (f : K⸨X⸩) : Valued.v (eulerOp f) ≤ Valued.v f := by
  rcases eq_or_ne f 0 with rfl | hf
  · have : eulerOp (0 : K⸨X⸩) = 0 := by ext n; simp [coeff_eulerOp]
    rw [this]
  obtain ⟨D, hD⟩ : ∃ D : ℤ, Valued.v f = WithZero.exp (-D) :=
    ⟨-WithZero.log (Valued.v f), by
      rw [neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hf)]⟩
  rw [hD, valuation_le_iff_coeff_lt_eq_zero]
  intro n hn
  rw [coeff_eulerOp, (valuation_le_iff_coeff_lt_eq_zero K).1 hD.le n hn, mul_zero]

theorem continuous_eulerOp : Continuous (eulerOp : K⸨X⸩ → K⸨X⸩) := by
  let E : K⸨X⸩ →+ K⸨X⸩ :=
    { toFun := eulerOp
      map_zero' := by ext n; simp [coeff_eulerOp]
      map_add' := fun f g => by ext n; simp [coeff_eulerOp, mul_add] }
  refine continuous_of_continuousAt_zero E ?_
  unfold ContinuousAt
  rw [map_zero]
  refine ((Valued.hasBasis_nhds_zero _ _).tendsto_iff (Valued.hasBasis_nhds_zero _ _)).2
    fun γ _ => ⟨γ, trivial, fun f hf => ?_⟩
  exact lt_of_le_of_lt ((Valuation.restrict_le_iff _).2 (valuation_eulerOp_le f)) hf

variable (K) in
/-- `∂_t = t⁻¹ (t ∂_t)` as a `K`-derivation of `K((t))` (module structure `Algebra.toModule`). -/
def derivativeDerivation : @Derivation K (K⸨X⸩) (K⸨X⸩) _ _ _ _ _ Algebra.toModule :=
  (HahnSeries.single (-1) 1 : K⸨X⸩) • sanityEulerDerivation

/-- `∂_t ∈ Der K`: `∂_t` is continuous. -/
theorem derivativeDerivation_mem_continuousDerivation :
    derivativeDerivation K ∈ continuousDerivation K :=
  smul_mem_continuousDerivation _ (show Continuous eulerOp from continuous_eulerOp)

/-- `∂_t t = 1`. -/
theorem derivativeDerivation_single_one :
    derivativeDerivation K (HahnSeries.single 1 1) = 1 := by
  have h : eulerOp (HahnSeries.single 1 1 : K⸨X⸩) = HahnSeries.single 1 1 := by
    ext n
    rw [coeff_eulerOp, HahnSeries.coeff_single]
    split_ifs with hn <;> simp [hn]
  change HahnSeries.single (-1) 1 * eulerOp (HahnSeries.single 1 1 : K⸨X⸩) = 1
  rw [h, HahnSeries.single_mul_single, neg_add_cancel, one_mul]
  rfl

/-- `Der K ≠ 0`: it contains `∂_t`, which sends `t` to `1`. -/
theorem continuousDerivation_ne_bot : continuousDerivation K ≠ ⊥ := by
  intro h
  have hmem := derivativeDerivation_mem_continuousDerivation (K := K)
  rw [h, LieSubalgebra.mem_bot] at hmem
  have h1 := derivativeDerivation_single_one (K := K)
  rw [hmem] at h1
  exact zero_ne_one h1

end LaurentSeries

namespace PowerSeries

/-- In one variable, `𝔪 = (t)`. -/
theorem ker_constantCoeff_eq_span :
    RingHom.ker (MvPowerSeries.constantCoeff (σ := Unit) (R := ℂ)) = Ideal.span {(X : ℂ⟦X⟧)} := by
  ext f; rw [RingHom.mem_ker, Ideal.mem_span_singleton, X_dvd_iff]; rfl

/-- `t ∈ 𝔪`. -/
theorem X_mem_ker :
    (X : ℂ⟦X⟧) ∈ RingHom.ker (MvPowerSeries.constantCoeff (σ := Unit) (R := ℂ)) := by
  rw [ker_constantCoeff_eq_span]; exact Ideal.mem_span_singleton_self _

/-- `L_0 = -t ∂_t ∈ Der⁰ O`. -/
theorem wittDerivation_zero_mem :
    wittDerivation ℂ 0 ∈ MvPowerSeries.derivationFiltration ℂ Unit 1 := by
  intro f _
  rw [pow_one, ker_constantCoeff_eq_span, Ideal.mem_span_singleton]
  simp only [wittDerivation, zero_add, Int.toNat_one, pow_one, Derivation.neg_apply,
    Derivation.smul_apply, smul_eq_mul]
  exact (dvd_mul_right _ _).neg_right

/-- `L_0 = -t ∂_t ∉ Der₊ O = t² ℂ[[t]] ∂_t`. -/
theorem wittDerivation_zero_not_mem_two :
    wittDerivation ℂ 0 ∉ MvPowerSeries.derivationFiltration ℂ Unit 2 := by
  intro h
  have h2 := h X X_mem_ker
  rw [ker_constantCoeff_eq_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h2
  simp only [wittDerivation, zero_add, Int.toNat_one, pow_one, Derivation.neg_apply,
    Derivation.smul_apply, derivative_X, smul_eq_mul, mul_one, dvd_neg] at h2
  have := X_pow_dvd_iff.1 h2 1 (by norm_num)
  rw [coeff_one_X] at this
  exact one_ne_zero this

/-- `L_{-1} = -∂_t ∉ Der⁰ O`: it does not vanish at the origin. -/
theorem wittDerivation_neg_one_not_mem :
    wittDerivation ℂ (-1) ∉ MvPowerSeries.derivationFiltration ℂ Unit 1 := by
  intro h
  have h1 := h X X_mem_ker
  rw [pow_one, RingHom.mem_ker] at h1
  simp [wittDerivation] at h1

/-- The Witt relation `[L_0, L_{-1}] = L_{-1}` for `L_n = -t^{n+1} ∂_t`. -/
theorem lie_wittDerivation_zero_neg_one :
    ⁅wittDerivation ℂ 0, wittDerivation ℂ (-1)⁆ = wittDerivation ℂ (-1) := by
  refine Derivation.ext fun f => ?_
  simp only [Derivation.commutator_apply, wittDerivation, zero_add, neg_add_cancel, Int.toNat_one,
    Int.toNat_zero, pow_one, pow_zero, Derivation.neg_apply, Derivation.smul_apply, one_smul,
    smul_eq_mul, map_neg, Derivation.leibniz, derivative_X]
  ring

/-- `t ↦ -t` as an algebra endomorphism of `ℂ⟦X⟧`. -/
def negAlgHom : ℂ⟦X⟧ →ₐ[ℂ] ℂ⟦X⟧ :=
  { rescale (-1 : ℂ) with
    commutes' := fun r => by
      ext n
      change coeff n (rescale (-1 : ℂ) _) = _
      rw [coeff_rescale]
      simp only [Algebra.algebraMap_eq_smul_one, coeff_smul, coeff_one, smul_eq_mul]
      split_ifs with hn <;> simp [hn] }

/-- `t ↦ -t` as an automorphism of `ℂ⟦X⟧`. -/
def negAut : ℂ⟦X⟧ ≃ₐ[ℂ] ℂ⟦X⟧ :=
  have h : negAlgHom.comp negAlgHom = AlgHom.id ℂ ℂ⟦X⟧ := AlgHom.ext fun f => by
    ext n
    change coeff n (rescale (-1 : ℂ) (rescale (-1 : ℂ) f)) = coeff n f
    rw [coeff_rescale, coeff_rescale, ← mul_assoc, ← mul_pow]
    norm_num
  AlgEquiv.ofAlgHom negAlgHom negAlgHom h h

end PowerSeries

namespace MvPowerSeries

/-- A ring endomorphism with `f(I) ⊆ I` is `I`-adically continuous. -/
theorem continuous_of_map_le {A : Type*} [CommRing A] (I : Ideal A) (f : A →+* A)
    (hf : I.map f ≤ I) : @Continuous A A I.adicTopology I.adicTopology f := by
  let _ := I.adicTopology
  refine continuous_iff_continuousAt.2 fun x => ?_
  refine ((I.hasBasis_nhds_adic x).tendsto_iff (I.hasBasis_nhds_adic (f x))).2
    fun n _ => ⟨n, trivial, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hle : (I ^ n).map f ≤ I ^ n := by rw [Ideal.map_pow]; exact Ideal.pow_right_mono hf n
  exact ⟨f y, hle (Ideal.mem_map_of_mem f hy), (map_add f x y).symm⟩

/-- `t ↦ -t` lies in `Aut⁰ O(ℂ)`: a non-identity automorphism, continuous, fixing `𝔪`. -/
theorem negAut_mem_formalAutZero : PowerSeries.negAut ∈ formalAutZero ℂ Unit := by
  have hmap : (RingHom.ker (constantCoeff (σ := Unit) (R := ℂ))).map (PowerSeries.rescale (-1 : ℂ))
      ≤ RingHom.ker (constantCoeff (σ := Unit) (R := ℂ)) := by
    rw [PowerSeries.ker_constantCoeff_eq_span, Ideal.map_span, Set.image_singleton,
      PowerSeries.rescale_X, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      Ideal.mem_span_singleton]
    exact dvd_mul_left _ _
  have hc := continuous_of_map_le _ _ hmap
  have h0 : ∀ g : ℂ⟦X⟧, constantCoeff (PowerSeries.negAut g) = constantCoeff g := fun g => by
    change PowerSeries.constantCoeff (PowerSeries.rescale (-1 : ℂ) g) = PowerSeries.constantCoeff g
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact And.intro (And.intro hc hc) fun g => by rw [h0]

/-- Over a field every automorphism preserves the maximal ideal `𝔪`: `Aut⁰ O = Aut O`. -/
theorem formalAutZero_eq_formalAut_of_field (K σ : Type*) [Field K] [Finite σ] :
    formalAutZero K σ = formalAut K σ := by
  ext φ
  refine ⟨fun h => (show φ ∈ formalAut K σ ∧ _ from h).1, fun h => ?_⟩
  have key : ∀ g : MvPowerSeries σ K, constantCoeff g = 0 ↔ ¬ IsUnit g := fun g => by
    rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]
  exact (And.intro h fun f => by rw [key, key, isUnit_map_iff] :
    φ ∈ formalAut K σ ∧ ∀ f, constantCoeff (φ f) = 0 ↔ constantCoeff f = 0)

end MvPowerSeries

/-- A derivation maps `I ^ (n + 1)` into `I ^ n`. -/
theorem Derivation.map_pow_succ_le {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (I : Ideal A) (n : ℕ) {f : A} (hf : f ∈ I ^ (n + 1)) : D f ∈ I ^ n := by
  induction n generalizing f with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ n ih =>
    rw [pow_succ'] at hf
    refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) fun x y hx hy => ?_
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine add_mem ?_ (Ideal.mul_mem_right _ _ hb)
      rw [pow_succ']
      exact Ideal.mul_mem_mul ha (ih hb)
    · rw [map_add]; exact add_mem hx hy

namespace PowerSeries

variable {R : Type*} [CommRing R]

/-- `t ↦ t + s` for `s² = 0`: by Taylor, `f(t + s) = f + s f'`. -/
def translateAlgHom (s : R) (hs : s * s = 0) : R⟦X⟧ →ₐ[R] R⟦X⟧ :=
  AlgHom.ofLinearMap
    { toFun := fun f => f + s • derivative R f
      map_add' := fun f g => by rw [map_add, smul_add]; abel
      map_smul' := fun r f => by rw [Derivation.map_smul, smul_add, smul_comm]; rfl }
    (by simp)
    (fun f g => by
      change f * g + s • derivative R (f * g) = (f + s • derivative R f) * (g + s • derivative R g)
      simp only [Derivation.leibniz, smul_eq_mul, Algebra.smul_def]
      have h : algebraMap R R⟦X⟧ s * algebraMap R R⟦X⟧ s = 0 := by rw [← map_mul, hs, map_zero]
      linear_combination (-(derivative R f * derivative R g)) * h)

theorem translateAlgHom_apply (s : R) (hs : s * s = 0) (f : R⟦X⟧) :
    translateAlgHom s hs f = f + s • derivative R f := rfl

theorem translateAlgHom_comp_neg (s : R) (hs : s * s = 0) (hs' : -s * -s = 0) :
    (translateAlgHom s hs).comp (translateAlgHom (-s) hs') = AlgHom.id R R⟦X⟧ := by
  refine AlgHom.ext fun f => ?_
  rw [AlgHom.comp_apply, AlgHom.id_apply, translateAlgHom_apply, translateAlgHom_apply, map_add,
    Derivation.map_smul, smul_add, smul_smul, mul_neg, hs, neg_zero, zero_smul, add_zero, neg_smul,
    neg_add_cancel_right]

/-- `t ↦ t + s` (`s² = 0`) as an automorphism of `R⟦X⟧`, with inverse `t ↦ t - s`. -/
def translateAut (s : R) (hs : s * s = 0) : R⟦X⟧ ≃ₐ[R] R⟦X⟧ :=
  have hs' : -s * -s = 0 := by rw [neg_mul_neg, hs]
  AlgEquiv.ofAlgHom (translateAlgHom s hs) (translateAlgHom (-s) hs')
    (translateAlgHom_comp_neg s hs hs')
    (by simpa only [neg_neg] using translateAlgHom_comp_neg (-s) hs' (by rwa [neg_neg]))

theorem translateAut_X (s : R) (hs : s * s = 0) : translateAut s hs X = X + C s := by
  change X + s • derivative R X = _
  rw [derivative_X, smul_eq_C_mul, mul_one]

end PowerSeries

namespace MvPowerSeries

/-- An additive map with `f(I ^ (n + 1)) ⊆ I ^ n` for all `n` is `I`-adically continuous. -/
theorem continuous_of_map_pow_succ {A : Type*} [CommRing A] (I : Ideal A) (f : A →+ A)
    (hf : ∀ n : ℕ, ∀ x ∈ I ^ (n + 1), f x ∈ I ^ n) :
    @Continuous A A I.adicTopology I.adicTopology f := by
  let _ := I.adicTopology
  refine continuous_iff_continuousAt.2 fun x => ?_
  refine ((I.hasBasis_nhds_adic x).tendsto_iff (I.hasBasis_nhds_adic (f x))).2
    fun n _ => ⟨n + 1, trivial, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨f y, hf n y hy, (map_add f x y).symm⟩

/-- `t ↦ t + s` is `𝔪`-adically continuous: it maps `𝔪 ^ (n + 1)` into `𝔪 ^ n`. -/
theorem continuous_translateAlgHom {R : Type*} [CommRing R] (s : R) (hs : s * s = 0) :
    @Continuous _ _ (RingHom.ker (constantCoeff (σ := Unit) (R := R))).adicTopology
      (RingHom.ker (constantCoeff (σ := Unit) (R := R))).adicTopology
      (PowerSeries.translateAlgHom s hs) := by
  refine continuous_of_map_pow_succ _ (PowerSeries.translateAlgHom s hs).toRingHom.toAddMonoidHom
    fun n f hf => ?_
  change f + s • PowerSeries.derivative R f ∈ _
  rw [Algebra.smul_def]
  exact add_mem (Ideal.pow_le_pow_right n.le_succ hf)
    (Ideal.mul_mem_left _ _ (Derivation.map_pow_succ_le _ _ n hf))

/-- Over a ring with `s ≠ 0`, `s² = 0`, `t ↦ t + s` lies in `(Aut O)(R)` but not in
`(Aut⁰ O)(R)`: it moves `t` to a series with constant coefficient `s`. -/
theorem formalAutZero_ne_formalAut {R : Type*} [CommRing R] (s : R) (hs : s * s = 0)
    (hs0 : s ≠ 0) : formalAutZero R Unit ≠ formalAut R Unit := by
  intro h
  have hs' : -s * -s = 0 := by rw [neg_mul_neg, hs]
  have hmem : PowerSeries.translateAut s hs ∈ formalAut R Unit :=
    ⟨continuous_translateAlgHom s hs, continuous_translateAlgHom (-s) hs'⟩
  rw [← h] at hmem
  have h0 := (hmem.2 PowerSeries.X).2 (PowerSeries.constantCoeff_X (R := R))
  rw [PowerSeries.translateAut_X] at h0
  have h1 : PowerSeries.constantCoeff (PowerSeries.X + PowerSeries.C s : R⟦X⟧) = 0 := h0
  exact hs0 (by simpa using h1)

/-- Over `ℂ[ε]`, `Aut⁰ O ≠ Aut O` (the source's `Aut⁰ O = (Aut O)_red`): `t ↦ t + ε` is
continuous but does not preserve `𝔪`. -/
theorem formalAutZero_dualNumber_ne_formalAut :
    formalAutZero (DualNumber ℂ) Unit ≠ formalAut (DualNumber ℂ) Unit :=
  formalAutZero_ne_formalAut DualNumber.eps DualNumber.eps_mul_eps fun h => by
    simpa using congrArg TrivSqZeroExt.snd h

end MvPowerSeries

namespace VirasoroAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

open UniversalEnvelopingAlgebra

/-- `L_{-1}|0⟩ = 0` in `Vir_c` (the vacuum module, not the Verma module). -/
theorem ι_L_neg_one_smul_vacuum (c : ℂ) : ι ℂ (L (-1)) • VacuumModule.vacuum c = 0 := by
  rw [VacuumModule.vacuum, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
    Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inl ⟨-1, le_rfl, rfl⟩)

/-- `C|0⟩ = c|0⟩` in `Vir_c`. -/
theorem ι_C_smul_vacuum (c : ℂ) : ι ℂ C • VacuumModule.vacuum c = c • VacuumModule.vacuum c := by
  rw [← sub_eq_zero, VacuumModule.vacuum, ← Submodule.Quotient.mk_smul,
    ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero,
    smul_eq_mul, mul_one, Algebra.smul_def, mul_one]
  exact Submodule.subset_span (Or.inr rfl)

/-- `Vir_0 ≠ 0`: its vacuum maps to `1` under the trivial representation. -/
theorem vacuum_zero_ne_zero : VacuumModule.vacuum 0 ≠ 0 := by
  set ε := lift ℂ (0 : VirasoroAlgebra →ₗ⁅ℂ⁆ Module.End ℂ ℂ)
  have hle : Submodule.span (UniversalEnvelopingAlgebra ℂ VirasoroAlgebra) (vacuumRelations 0) ≤
      RingHom.ker ε := by
    rw [Submodule.span_le]
    rintro x (⟨n, -, rfl⟩ | rfl) <;> simp [ε]
  intro h
  rw [VacuumModule.vacuum, Submodule.Quotient.mk_eq_zero] at h
  have h1 := hle h
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

/-- `L_n|0⟩ = 0` in `Vir_c` for every `n ≥ -1`. -/
theorem ι_L_smul_vacuum (c : ℂ) {n : ℤ} (hn : -1 ≤ n) :
    ι ℂ (L n) • VacuumModule.vacuum c = 0 := by
  rw [VacuumModule.vacuum, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
    Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inl ⟨n, hn, rfl⟩)

/-- `L_2 L_{-2}|0⟩ = (c/2)|0⟩` in `Vir_c`, by `[L_2, L_{-2}] = 4 L_0 + C/2`, `L_2|0⟩ = L_0|0⟩ = 0`
and `C|0⟩ = c|0⟩`. -/
theorem ι_L_two_smul_ι_L_neg_two_smul_vacuum (c : ℂ) :
    ι ℂ (L 2) • ι ℂ (L (-2)) • VacuumModule.vacuum c = (c / 2) • VacuumModule.vacuum c := by
  have hb : ⁅L 2, L (-2)⁆ = (4 : ℂ) • L 0 + (1 / 2 : ℂ) • C := by
    have h : mk _ = 0 := (LieSubmodule.Quotient.mk_eq_zero'
      (N := LieSubmodule.lieSpan ℂ _ relations)).mpr (LieSubmodule.subset_lieSpan
        (Set.mem_union_left _ (Set.mem_range_self ((2 : ℤ), (-2 : ℤ)))))
    simp only [map_sub, LieHom.map_lie, sub_sub, sub_eq_zero] at h
    norm_num at h
    simpa [L, C] using h
  have hU : ι ℂ (L 2) * ι ℂ (L (-2)) =
      ι ℂ (L (-2)) * ι ℂ (L 2) + ((4 : ℂ) • ι ℂ (L 0) + (1 / 2 : ℂ) • ι ℂ C) := by
    have h := (ι ℂ (L := VirasoroAlgebra)).map_lie (L 2) (L (-2))
    rw [hb, map_add, map_smul, map_smul, Ring.lie_def] at h
    rw [h]; abel
  rw [smul_smul, hU, add_smul, add_smul, mul_smul, smul_assoc, smul_assoc,
    ι_L_smul_vacuum c (by norm_num : (-1 : ℤ) ≤ 2), smul_zero,
    ι_L_smul_vacuum c (by norm_num : (-1 : ℤ) ≤ 0), smul_zero, ι_C_smul_vacuum, smul_smul,
    zero_add, zero_add]
  congr 1; ring

end VirasoroAlgebra

namespace VertexOperator

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The constant field `E z⁰` (`E_(-1) = E`, other modes `0`). -/
def constField (E : Module.End ℂ V) : VertexOperator ℂ V :=
  of_coeff (fun k => if k = 0 then E else 0) fun x => show BddBelow _ from ⟨0, fun k hk => by
    by_contra h
    exact hk (by simp [show k ≠ 0 by omega])⟩

/-- The coefficients of `E z⁰`. -/
theorem coeff_constField (E : Module.End ℂ V) (k : ℤ) :
    HVertexOperator.coeff (constField E) k = if k = 0 then E else 0 := rfl

/-- The modes of `E z⁰`. -/
theorem ncoeff_constField (E : Module.End ℂ V) (n : ℤ) :
    (constField E)[[n]] = if n = -1 then E else 0 := by
  rw [constField, ncoeff_of_coeff]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- `:E z⁰ F z⁰: = EF z⁰` (left factor first). -/
theorem normalOrder_constField (E F : Module.End ℂ V) :
    normalOrder (constField E) (constField F) = constField (E * F) := by
  apply HVertexOperator.coeff_inj
  funext j
  ext v
  rw [coeff_constField]
  show (∑ᶠ k, normalOrderTerm (constField E) (constField F) j k v) = _
  rw [finsum_eq_single _ 0 fun k hk => by
    simp [normalOrderTerm, ncoeff_constField, hk] ]
  by_cases hj : j = 0 <;> simp [normalOrderTerm, ncoeff_constField, hj]

/-- `E(x, y) = (y, 0)`. -/
def shiftE : Module.End ℂ (ℂ × ℂ) := LinearMap.inl ℂ ℂ ℂ ∘ₗ LinearMap.snd ℂ ℂ ℂ

/-- `F(x, y) = (0, x)`. -/
def shiftF : Module.End ℂ (ℂ × ℂ) := LinearMap.inr ℂ ℂ ℂ ∘ₗ LinearMap.fst ℂ ℂ ℂ

/-- For `a(z) = F`, `a*(z) = E` (non-commuting), `h_{-1} = a*_0 a_{-1} = EF`:
`h_{-1}(1, 0) = (1, 0)`, whereas `FE (1, 0) = 0`. -/
theorem betaGammaCurrentMode_shift :
    betaGammaCurrentMode (constField shiftF) (constField shiftE) (-1) (1, 0) = (1, 0) := by
  rw [betaGammaCurrentMode, betaGammaCurrent, normalOrder_constField, ncoeff_constField, if_pos rfl]
  simp [shiftE, shiftF]

/-- For `a(z) = a*(z) = 1`, `h(z) = 1`: `h_n = δ_{n,-1}`. -/
theorem betaGammaCurrentMode_one (n : ℤ) :
    betaGammaCurrentMode (constField (1 : Module.End ℂ ℂ)) (constField 1) n =
      if n = -1 then 1 else 0 := by
  rw [betaGammaCurrentMode, betaGammaCurrent, normalOrder_constField, mul_one, ncoeff_constField]

end VertexOperator

/-- Every endomorphism of `ℂ` commutes with every other. -/
theorem end_complex_lie (f g : Module.End ℂ ℂ) : ⁅f, g⁆ = 0 := by
  have key : ∀ (φ : Module.End ℂ ℂ) (x : ℂ), φ x = x * φ 1 := fun φ x => by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [Ring.lie_def, sub_eq_zero]
  ext
  rw [Module.End.mul_apply, Module.End.mul_apply, key f (g 1), key g (f 1), mul_comm]

/-- `ℂ` as a vertex algebra: `|0⟩ = 1`, `T = 0`, `Y(a, z) = a · id`. -/
def unitVertexAlgebra : VertexAlgebra ℂ ℂ where
  vacuum := 1
  translation := 0
  Y := LinearMap.toSpanSingleton ℂ _ (constField 1)
  Y_vacuum n := by simp [ncoeff_constField]
  ncoeff_vacuum a n hn := by simp [ncoeff_constField, show n ≠ -1 by omega]
  ncoeff_neg_one_vacuum a := by simp [ncoeff_constField]
  translation_vacuum := rfl
  lie_translation a n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Ring.lie_def]
    · simp [ncoeff_constField, Ring.lie_def, show n - 1 ≠ -1 by omega]
  locality a b := ⟨0, fun m n => by
    rw [Finset.sum_eq_zero]
    intro i _
    rw [end_complex_lie, smul_zero]⟩

namespace ConformalVertexAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (A : ConformalVertexAlgebra V)

/-- `L_{-2}|0⟩ = ω` (so `π(L_{-2}|0⟩) = ω` for `π : Vir_c → V`). -/
theorem virasoroMode_neg_two_vacuum :
    stressCoeff (A.Y A.conformalVector) (-2) A.vacuum = A.conformalVector := by
  simpa only [stressCoeff, show (-2 : ℤ) + 1 = -1 by norm_num] using
    A.ncoeff_neg_one_vacuum A.conformalVector

/-- `L_0 ω = 2 ω`: the conformal vector has degree `2`. -/
theorem virasoroMode_zero_conformalVector :
    stressCoeff (A.Y A.conformalVector) 0 A.conformalVector = (2 : ℂ) • A.conformalVector := by
  rw [A.virasoroMode_zero_apply 2 _ A.conformalVector_mem]; norm_num

/-- `[L_2, L_{-2}] = 4 L_0 + c/2`. -/
theorem lie_virasoroMode_two_neg_two :
    ⁅stressCoeff (A.Y A.conformalVector) 2, stressCoeff (A.Y A.conformalVector) (-2)⁆ =
      (4 : ℂ) • stressCoeff (A.Y A.conformalVector) 0 + (A.centralCharge / 2) • 1 := by
  rw [A.lie_virasoroMode, if_pos (by norm_num)]
  congr 2
  first | (norm_num; done) | (push_cast; ring)

/-- The one-dimensional vertex algebra `ℂ` is not conformal: there `L_0 = ω_(1) = 0`, so
`2ω = 0`. -/
theorem not_exists_unit :
    ¬ ∃ A : ConformalVertexAlgebra ℂ, A.toVertexAlgebra = unitVertexAlgebra := by
  rintro ⟨A, hA⟩
  have hY : A.Y = unitVertexAlgebra.Y := congrArg VertexAlgebra.Y hA
  have hL0 : stressCoeff (A.Y A.conformalVector) 0 = 0 := by
    rw [stressCoeff, hY]; ext; simp [unitVertexAlgebra, ncoeff_constField]
  have h2 := A.virasoroMode_zero_conformalVector
  rw [hL0, LinearMap.zero_apply, eq_comm, smul_eq_zero] at h2
  exact A.conformalVector_ne_zero (h2.resolve_left two_ne_zero)

/-- A conformal vertex algebra is never commutative: `ω_(1) ω = L_0 ω = 2ω ≠ 0`, so no
commutative (in particular no one-dimensional or zero) vertex algebra carries a conformal vector. -/
theorem ncoeff_one_conformalVector_ne_zero :
    ((A.Y A.conformalVector)[[1]]) A.conformalVector ≠ 0 := by
  have h := A.virasoroMode_zero_conformalVector
  simp only [stressCoeff, zero_add] at h
  rw [h]
  exact smul_ne_zero two_ne_zero A.conformalVector_ne_zero

end ConformalVertexAlgebra

namespace QuasiConformalVertexAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (A : QuasiConformalVertexAlgebra V)

/-- `ℂ` with the zero action of `Der O` is quasi-conformal. -/
theorem exists_unit : ∃ A : QuasiConformalVertexAlgebra ℂ, A.toVertexAlgebra = unitVertexAlgebra :=
  ⟨{ toVertexAlgebra := unitVertexAlgebra
     derAction := 0
     exists_annihilate := fun _ => ⟨0, fun _ _ => rfl⟩
     lie_ncoeff := fun m a k => by simp [Ring.lie_def]
     derAction_neg_one := rfl
     iSup_eigenspace := eq_top_iff.2 fun v _ =>
       Submodule.mem_iSup_of_mem 0 (Module.End.mem_eigenspace_iff.2 (by simp))
     locallyNilpotent := fun v => ⟨1, fun l hl _ => by
       rcases l with _ | ⟨D, _ | ⟨D', l⟩⟩
       · simp at hl
       · simp
       · simp at hl⟩ }, rfl⟩

/-- The case `m = 0` of (1): `[L_0, A_(k)] = (T A)_(k+1) + (L_0 A)_(k)`. -/
theorem lie_wittDerivation_zero_ncoeff (a : V) (k : ℤ) :
    ⁅A.derAction (PowerSeries.wittDerivation ℂ 0), (A.Y a)[[k]]⁆ =
      (A.Y (A.translation a))[[k + 1]] +
        (A.Y (A.derAction (PowerSeries.wittDerivation ℂ 0) a))[[k]] := by
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
    Nat.choose_self, Nat.cast_one, Nat.cast_zero, one_smul, sub_self, zero_sub, sub_neg_eq_add,
    sub_zero, A.derAction_neg_one] using A.lie_ncoeff 1 a k

/-- `[L_0, T] = T`: `T` raises the `L_0`-eigenvalue by `1`. -/
theorem lie_wittDerivation_zero_translation :
    ⁅A.derAction (PowerSeries.wittDerivation ℂ 0), A.translation⁆ = A.translation := by
  have h := A.derAction.map_lie (PowerSeries.wittDerivation ℂ 0) (PowerSeries.wittDerivation ℂ (-1))
  rw [PowerSeries.lie_wittDerivation_zero_neg_one, A.derAction_neg_one] at h
  exact h.symm

end QuasiConformalVertexAlgebra

