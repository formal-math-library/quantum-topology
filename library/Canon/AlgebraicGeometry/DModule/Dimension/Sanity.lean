import Canon.AlgebraicGeometry.DModule.Dimension
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.Artinian.Module
import Mathlib.Algebra.Ring.Int.Field
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

noncomputable section

open Filter Topology CategoryTheory IsLocalRing Polynomial AlgebraicGeometry

namespace DModuleDimensionSanity

/-- A closed point of an affine scheme has dimension `0`. Catches `dim(x)` read as the
dimension of the whole scheme, or any closure convention that is not `{x}` for closed
`x`. Catalogue: rt-def-dimension-dim-point-finite-type-k-scheme. -/
theorem pointDim_spec_closedPoint (R : CommRingCat.{0}) (x : Spec R)
    (hx : (show PrimeSpectrum R from x).asIdeal.IsMaximal) : Scheme.pointDim (Spec R) x = 0 := by
  have hc : IsClosed ({x} : Set (Spec R)) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal (R := R) x).2 hx
  rw [Scheme.pointDim, hc.closure_eq]
  refine le_antisymm (topologicalKrullDim_zero_of_discreteTopology _) ?_
  have : Nonempty (TopologicalSpace.IrreducibleCloseds ({x} : Set (Spec R))) :=
    ⟨⟨{⟨x, rfl⟩}, isIrreducible_singleton, isClosed_discrete _⟩⟩
  exact Order.krullDim_nonneg (α := TopologicalSpace.IrreducibleCloseds _)

/-- The generic point `(0)` of `Spec ℤ` has dimension `1`: its closure is all of `Spec ℤ`.
Catches the closure not being taken (the singleton `{x}` has dimension `0`).
Catalogue: rt-def-dimension-dim-point-finite-type-k-scheme. -/
theorem pointDim_spec_int_generic :
    Scheme.pointDim (Spec (CommRingCat.of ℤ))
      (show PrimeSpectrum ℤ from ⟨⊥, Ideal.isPrime_bot⟩) = 1 := by
  have h : closure ({(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℤ)} : Set (PrimeSpectrum ℤ)) =
      Set.univ := by
    rw [PrimeSpectrum.closure_singleton]
    exact PrimeSpectrum.zeroLocus_bot
  change topologicalKrullDim
    (closure ({(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℤ)} : Set (PrimeSpectrum ℤ))) = 1
  rw [h, IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ _).isHomeomorph,
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField

section HilbertSamuel

variable {A M : Type*} [CommRing A] [IsLocalRing A] [AddCommGroup M] [Module A M]

/-- A polynomial agreeing eventually with the Hilbert–Samuel function is the
Hilbert–Samuel polynomial (uniqueness of the classical choice). Catches a polynomial
required to agree for all `p` rather than all large `p` (`p = 0` gives length `0`).
Catalogue: rt-def-hilbert-samuel-multiplicity. -/
theorem hilbertSamuelPoly_eq (Q : ℚ[X])
    (hQ : ∀ᶠ p in atTop, Module.hilbertSamuelFunction A M p ≠ ⊤ ∧
      ((Module.hilbertSamuelFunction A M p).toNat : ℚ) = Q.eval (p : ℚ)) :
    Module.hilbertSamuelPoly A M = Q := by
  have h : ∃ P : ℚ[X], ∀ᶠ p in atTop, Module.hilbertSamuelFunction A M p ≠ ⊤ ∧
      ((Module.hilbertSamuelFunction A M p).toNat : ℚ) = P.eval (p : ℚ) := ⟨Q, hQ⟩
  rw [Module.hilbertSamuelPoly, dif_pos h]
  apply Polynomial.eq_of_infinite_eval_eq
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.choose_spec.and hQ)
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n + N : ℕ) : ℚ)) ?_ ?_
  · intro a b hab
    simpa only [Nat.cast_add, add_left_inj, Nat.cast_inj] using hab
  · intro n
    have := hN (n + N) (by omega)
    change eval _ _ = eval _ _
    rw [← this.1.2, this.2.2]

/-- Over a field `K` (local, `m = 0`), `length(Kⁿ / mᵖ Kⁿ) = n` for `p ≥ 1`. Catches the
graded piece `mᵖM / mᵖ⁺¹M` (value `0`) in place of the partial sum `M / mᵖM`.
Catalogue: rt-def-hilbert-samuel-multiplicity. -/
theorem hilbertSamuelFunction_field (K : Type*) [Field K] (n p : ℕ) (hp : p ≠ 0) :
    Module.hilbertSamuelFunction K (Fin n → K) p = n := by
  have hm : maximalIdeal K = ⊥ := isField_iff_maximalIdeal_eq.1 (Field.toIsField K)
  have h : (maximalIdeal K ^ p • ⊤ : Submodule K (Fin n → K)) = ⊥ := by
    rw [hm, ← Ideal.zero_eq_bot, zero_pow hp, Ideal.zero_eq_bot, Submodule.bot_smul]
  rw [Module.hilbertSamuelFunction, h, (Submodule.quotEquivOfEqBot ⊥ rfl).length_eq,
    Module.length_eq_finrank, Module.finrank_fin_fun]

/-- Test, case `s = 0` (`A = k`, `M = kⁿ`): `d(kⁿ) = 0` and `e(kⁿ) = n` for `n ≠ 0`.
Catches a multiplicity that ignores the module's rank (e.g. `e = 1` always).
Catalogue: rt-def-hilbert-samuel-multiplicity. -/
theorem hilbertSamuel_field (K : Type*) [Field K] (n : ℕ) (hn : n ≠ 0) :
    Module.hilbertSamuelDim K (Fin n → K) = 0 ∧
      Module.hilbertSamuelMultiplicity K (Fin n → K) = n := by
  have hP : Module.hilbertSamuelPoly K (Fin n → K) = C (n : ℚ) := by
    refine hilbertSamuelPoly_eq _ (eventually_atTop.2 ⟨1, fun p hp => ?_⟩)
    rw [hilbertSamuelFunction_field K n p (by omega)]
    simp only [ne_eq, ENat.natCast_ne_top, not_false_eq_true, ENat.toNat_natCast, map_natCast,
      eval_natCast, and_self]
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  refine ⟨?_, ?_⟩
  · rw [Module.hilbertSamuelDim, hP, degree_C hn']
  · rw [Module.hilbertSamuelMultiplicity, hP, natDegree_C, leadingCoeff_C]
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul]

/-- Degenerate case: the zero module has `d = ⊥` and `e = 0`. Catches `d` read as
`natDegree`, giving the zero module dimension `0` like a nonzero finite-length one.
Catalogue: rt-def-hilbert-samuel-multiplicity. -/
theorem hilbertSamuel_subsingleton [Subsingleton M] :
    Module.hilbertSamuelDim A M = ⊥ ∧ Module.hilbertSamuelMultiplicity A M = 0 := by
  have hP : Module.hilbertSamuelPoly A M = 0 := by
    refine hilbertSamuelPoly_eq _ (Eventually.of_forall fun p => ?_)
    rw [Module.hilbertSamuelFunction, Module.length_eq_zero]
    simp only [ne_eq, ENat.zero_ne_top, not_false_eq_true, ENat.toNat_zero, CharP.cast_eq_zero,
      eval_zero, and_self]
  rw [Module.hilbertSamuelDim, Module.hilbertSamuelMultiplicity, hP]
  simp only [degree_zero, natDegree_zero, Nat.factorial_zero, Nat.cast_one, leadingCoeff_zero,
    mul_zero, and_self]

/-- Normalisation `e pᵈ / d!`: a module whose Hilbert–Samuel function is eventually
`p(p+1)/2` (e.g. `A = k[[x, y]]`, `M = A`) has `d = 2` and `e = 1`. Catches the dropped `d!`
normalisation (the bare leading coefficient is `1/2`).
Catalogue: rt-def-hilbert-samuel-multiplicity. -/
theorem hilbertSamuel_of_triangular
    (h : ∀ᶠ p in atTop, ∃ n : ℕ, Module.hilbertSamuelFunction A M p = n ∧ 2 * n = p * (p + 1)) :
    Module.hilbertSamuelDim A M = 2 ∧ Module.hilbertSamuelMultiplicity A M = 1 := by
  have hP : Module.hilbertSamuelPoly A M = C (1 / 2 : ℚ) * X ^ 2 + C (1 / 2) * X + C 0 := by
    refine hilbertSamuelPoly_eq _ (h.mono fun p ⟨n, hn, h2⟩ => ⟨by simp [hn], ?_⟩)
    have h2' : (2 : ℚ) * n = p * (p + 1) := by exact_mod_cast h2
    rw [hn, ENat.toNat_natCast]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    linarith
  have h2 : (1 / 2 : ℚ) ≠ 0 := by norm_num
  refine ⟨?_, ?_⟩
  · rw [Module.hilbertSamuelDim, hP, degree_quadratic h2]
  · rw [Module.hilbertSamuelMultiplicity, hP, natDegree_quadratic h2, leadingCoeff_quadratic h2]
    norm_num

/-- Example, case `s = 1` (`A = M = R` a discrete valuation ring, e.g. `k[[X]]`):
`length(R / mᵖ) = p` for every `p`, so `d(R) = 1` and `e(R) = 1`. Catches the power of `m`
dropped (then `length(R / m) = 1` for every `p`, value `1` at `p = 0`, and then `d = 0`).
Catalogue: rt-def-hilbert-samuel-multiplicity. -/
theorem hilbertSamuel_dvr (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] :
    (∀ p : ℕ, Module.hilbertSamuelFunction R R p = p) ∧
      Module.hilbertSamuelDim R R = 1 ∧ Module.hilbertSamuelMultiplicity R R = 1 := by
  have hf : ∀ p : ℕ, Module.hilbertSamuelFunction R R p = p := fun p => by
    have h : (maximalIdeal R ^ p • ⊤ : Submodule R R) = maximalIdeal R ^ p := by
      rw [smul_eq_mul, Ideal.mul_top]
    rw [Module.hilbertSamuelFunction, h]
    exact IsDiscreteValuationRing.length_quotient_pow_maximalIdeal R p
  have hP : Module.hilbertSamuelPoly R R = X := by
    refine hilbertSamuelPoly_eq _ (Eventually.of_forall fun p => ?_)
    rw [hf]
    simp only [ne_eq, ENat.natCast_ne_top, not_false_eq_true, ENat.toNat_natCast, eval_X,
      and_self]
  refine ⟨hf, ?_⟩
  rw [Module.hilbertSamuelDim, Module.hilbertSamuelMultiplicity, hP]
  simp only [degree_X, natDegree_X, Nat.factorial_one, Nat.cast_one, leadingCoeff_X, mul_one,
    and_self]

example (k : Type*) [Field k] :
    Module.hilbertSamuelDim (PowerSeries k) (PowerSeries k) = 1 ∧
      Module.hilbertSamuelMultiplicity (PowerSeries k) (PowerSeries k) = 1 :=
  (hilbertSamuel_dvr (PowerSeries k)).2

end HilbertSamuel

/-- Agreement: on `ModuleCat R` the categorical length is Mathlib's `Module.length`. Catches
a length counting the members of a chain rather than its steps.
Catalogue: rt-def-module-finite-length. -/
theorem subobjectLength_moduleCat (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module R M] :
    subobjectLength (ModuleCat.of R M) = Module.length R M := by
  rw [subobjectLength, Module.length_eq_height,
    ← Order.height_orderIso (ModuleCat.subobjectModule (ModuleCat.of R M)), OrderIso.map_top]

/-- Concrete value: `ℓ(K²) = 2` in `ModuleCat K`. Catches an off-by-one length (value `3`).
Catalogue: rt-def-module-finite-length. -/
theorem subobjectLength_fin_two (K : Type) [Field K] :
    subobjectLength (ModuleCat.of K (Fin 2 → K)) = 2 := by
  rw [subobjectLength_moduleCat, Module.length_eq_finrank, Module.finrank_fin_fun]
  rfl

/-- Agreement: on `ModuleCat R`, finite length is Mathlib's `IsFiniteLength`. Catches a
series not required to end at `V` (every object would qualify).
Catalogue: rt-def-module-finite-length. -/
theorem isFiniteLengthBySubobjects_moduleCat_iff (R : Type) [Ring R] (M : Type) [AddCommGroup M]
    [Module R M] : IsFiniteLengthBySubobjects (ModuleCat.of R M) ↔ IsFiniteLength R M := by
  rw [isFiniteLength_iff_exists_compositionSeries]
  let e := ModuleCat.subobjectModule (ModuleCat.of R M)
  constructor
  · rintro ⟨s, h0, h1⟩
    refine ⟨⟨s.length, fun i => e (s i), fun i => (apply_covBy_apply_iff e).2 (s.step i)⟩, ?_, ?_⟩
    · change e s.head = ⊥
      rw [h0, OrderIso.map_bot]
    · change e s.last = ⊤
      rw [h1, OrderIso.map_top]
  · rintro ⟨s, h0, h1⟩
    refine ⟨⟨s.length, fun i => e.symm (s i),
      fun i => (apply_covBy_apply_iff e.symm).2 (s.step i)⟩, ?_, ?_⟩
    · change e.symm s.head = ⊥
      rw [h0, OrderIso.map_bot]
    · change e.symm s.last = ⊤
      rw [h1, OrderIso.map_top]

/-- Non-instance: `ℤ` is not of finite length in `ModuleCat ℤ` (it is not artinian).
Catches a series not required to end at `V` (the one-term series `⊥` would witness it).
Catalogue: rt-def-module-finite-length. -/
theorem not_isFiniteLengthBySubobjects_int : ¬ IsFiniteLengthBySubobjects (ModuleCat.of ℤ ℤ) := by
  rw [isFiniteLengthBySubobjects_moduleCat_iff, isFiniteLength_iff_isNoetherian_isArtinian]
  rintro ⟨-, h⟩
  have : IsArtinianRing ℤ := h
  exact Int.not_isField (IsArtinianRing.isField_of_isDomain ℤ)

/-- At a point with noetherian local ring, `O_x^form` is complete for `m_x`. Catches `O_x^form`
read as the uncompleted local ring `O_{X,x}`.
Catalogue: rt-not-rings-convergent-formal-power-series-point. -/
theorem formalStalk_isAdicComplete (X : Scheme.{0}) (x : X)
    [IsNoetherianRing (X.presheaf.stalk x)] :
    IsAdicComplete (maximalIdeal (X.presheaf.stalk x)) (X.formalStalk x) :=
  AdicCompletion.isAdicComplete (maximalIdeal _).fg_of_isNoetherianRing

/-- At a point with noetherian local ring, `O_x^form` is a local ring. Catches a carrier that is
not a local ring (e.g. a polynomial ring, or the completion at a non-maximal ideal).
Catalogue: rt-not-rings-convergent-formal-power-series-point. -/
theorem formalStalk_isLocalRing (X : Scheme.{0}) (x : X)
    [IsNoetherianRing (X.presheaf.stalk x)] : IsLocalRing (X.formalStalk x) :=
  inferInstance

/-- The germ of a function analytic at `a` lies in `O_a^an`. Catches a carrier smaller than the
analytic germs (e.g. only germs of polynomial or constant functions).
Catalogue: rt-not-rings-convergent-formal-power-series-point. -/
theorem mem_analyticGerms {f : ℝ → ℝ} {a : ℝ} (hf : AnalyticAt ℝ f a) :
    (f : (𝓝 a).Germ ℝ) ∈ analyticGerms ℝ a :=
  ⟨f, rfl, hf⟩

/-- Non-instance: the germ of `|x|` at `0` is not a convergent power series. Catches
germs of merely continuous or smooth-away-from-`a` functions.
Catalogue: rt-not-rings-convergent-formal-power-series-point. -/
theorem abs_not_mem_analyticGerms :
    ((fun x : ℝ => |x|) : (𝓝 (0 : ℝ)).Germ ℝ) ∉ analyticGerms ℝ (0 : ℝ) := by
  rintro ⟨f, hf, han⟩
  have heq : f =ᶠ[𝓝 0] fun x => |x| := Germ.coe_eq.1 hf
  exact not_differentiableAt_abs_zero (han.differentiableAt.congr_of_eventuallyEq heq.symm)

/-- Non-instance: the germ at `0` of `expNegInvGlue` (`exp (-1/x)` for `x > 0`, `0` for `x ≤ 0`),
smooth but not analytic at `0`, is not a convergent power series. Separates `O_a^an` from the
germs of smooth functions, and catches germs of merely continuous functions.
Catalogue: rt-not-rings-convergent-formal-power-series-point. -/
theorem expNegInvGlue_not_mem_analyticGerms :
    ((expNegInvGlue : ℝ → ℝ) : (𝓝 (0 : ℝ)).Germ ℝ) ∉ analyticGerms ℝ (0 : ℝ) := by
  rintro ⟨f, hf, han⟩
  exact expNegInvGlue.not_analyticAt_zero (han.congr (Germ.coe_eq.1 hf))

end DModuleDimensionSanity
