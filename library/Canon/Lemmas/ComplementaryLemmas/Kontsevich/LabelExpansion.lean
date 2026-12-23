import Canon.Topology.Knot.Kontsevich.Basic

/-!
# Rational functions expanded at an exponential

A rational function `f (t)` over the rational numbers without a pole at `t = 1` has an expansion
`f (e ^ x)`, a power series in `x`. The expansion is unique and respects sums, products and the
exchange of `t` and `t⁻¹`.

## Main definition

* `ComplementaryLemmas.HairMap.IsLabelSeries f s`: the power series `s` is `f (e ^ x)`.

## Main result

* `ComplementaryLemmas.HairMap.exists_isLabelSeries`: the labels of the hair map have expansions.
-/

noncomputable section

open Polynomial

namespace ComplementaryLemmas.HairMap

/-- The power series `s` is the expansion of the rational function `f (t)` at `t = e ^ x`. -/
def IsLabelSeries (f : RatFunc ℚ) (s : PowerSeries ℚ) : Prop :=
  s * aeval (PowerSeries.exp ℚ) f.denom = aeval (PowerSeries.exp ℚ) f.num

/-- The constant term of a polynomial in `e ^ x` is the value at `1`. -/
theorem constantCoeff_aeval_exp (p : ℚ[X]) :
    PowerSeries.constantCoeff (aeval (PowerSeries.exp ℚ) p) = p.eval 1 := by
  rw [aeval_eq_sum_range, eval_eq_sum_range, map_sum]
  simp

/-- The exponential series is transcendental. -/
theorem aeval_exp_injective : Function.Injective (aeval (R := ℚ) (PowerSeries.exp ℚ)) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra h
  obtain ⟨q, hq, hq'⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p h 1
  rw [hq, map_mul, map_pow] at hp
  rcases mul_eq_zero.1 hp with h₁ | h₁
  · have h₂ := congrArg (PowerSeries.coeff 1) (eq_zero_of_pow_eq_zero h₁)
    simp [PowerSeries.coeff_exp, PowerSeries.coeff_one] at h₂
  · have h₂ := congrArg PowerSeries.constantCoeff h₁
    rw [constantCoeff_aeval_exp, map_zero] at h₂
    exact hq' (dvd_iff_isRoot.2 h₂)

/-- A nonzero polynomial in `e ^ x` is a nonzero power series. -/
theorem algebraMap_aeval_exp_ne_zero {p : ℚ[X]} (hp : p ≠ 0) :
    algebraMap (PowerSeries ℚ) (FractionRing (PowerSeries ℚ)) (aeval (PowerSeries.exp ℚ) p) ≠ 0 :=
  fun h => hp (aeval_exp_injective ((IsFractionRing.injective (PowerSeries ℚ)
    (FractionRing (PowerSeries ℚ)) (h.trans (map_zero _).symm)).trans (map_zero _).symm))

/-- The field of fractions of the power series. -/
abbrev SeriesField : Type := FractionRing (PowerSeries ℚ)

/-- The substitution `t = e ^ x`, with values in the field of fractions of the power series. -/
def expHom : RatFunc ℚ →+* SeriesField :=
  RatFunc.liftRingHom ((algebraMap (PowerSeries ℚ) SeriesField).comp
    (aeval (PowerSeries.exp ℚ)).toRingHom) fun _ hp =>
      mem_nonZeroDivisors_of_ne_zero (algebraMap_aeval_exp_ne_zero (nonZeroDivisors.ne_zero hp))

/-- The value of the substitution. -/
theorem expHom_apply (f : RatFunc ℚ) :
    expHom f = algebraMap (PowerSeries ℚ) SeriesField (aeval (PowerSeries.exp ℚ) f.num) /
      algebraMap (PowerSeries ℚ) SeriesField (aeval (PowerSeries.exp ℚ) f.denom) :=
  RatFunc.liftRingHom_apply _ _ f

/-- The expansion is the value of the substitution. -/
theorem isLabelSeries_iff {f : RatFunc ℚ} {s : PowerSeries ℚ} :
    IsLabelSeries f s ↔ algebraMap (PowerSeries ℚ) SeriesField s = expHom f := by
  rw [expHom_apply, eq_div_iff (algebraMap_aeval_exp_ne_zero f.denom_ne_zero), ← map_mul,
    (IsFractionRing.injective _ _).eq_iff, IsLabelSeries]

/-- The expansion is unique. -/
theorem IsLabelSeries.eq {f : RatFunc ℚ} {s s' : PowerSeries ℚ} (h : IsLabelSeries f s)
    (h' : IsLabelSeries f s') : s = s' :=
  IsFractionRing.injective (PowerSeries ℚ) SeriesField
    ((isLabelSeries_iff.1 h).trans (isLabelSeries_iff.1 h').symm)

/-- The expansion of a sum. -/
theorem IsLabelSeries.add {f g : RatFunc ℚ} {s r : PowerSeries ℚ} (hf : IsLabelSeries f s)
    (hg : IsLabelSeries g r) : IsLabelSeries (f + g) (s + r) := by
  rw [isLabelSeries_iff] at *
  rw [map_add, map_add, hf, hg]

/-- The expansion of a product. -/
theorem IsLabelSeries.mul {f g : RatFunc ℚ} {s r : PowerSeries ℚ} (hf : IsLabelSeries f s)
    (hg : IsLabelSeries g r) : IsLabelSeries (f * g) (s * r) := by
  rw [isLabelSeries_iff] at *
  rw [map_mul, map_mul, hf, hg]

/-- The expansion of a constant. -/
theorem isLabelSeries_ratCast (r : ℚ) : IsLabelSeries r (PowerSeries.C r) := by
  rw [isLabelSeries_iff, map_ratCast]
  exact eq_ratCast ((algebraMap (PowerSeries ℚ) SeriesField).comp PowerSeries.C) r

/-- The expansion of `1`. -/
theorem isLabelSeries_one : IsLabelSeries 1 1 := by
  rw [isLabelSeries_iff, map_one, map_one]

/-- The expansion of `t`. -/
theorem isLabelSeries_X : IsLabelSeries RatFunc.X (PowerSeries.exp ℚ) := by
  rw [IsLabelSeries, RatFunc.num_X, RatFunc.denom_X, aeval_X, map_one, mul_one]

/-- The expansion of `t⁻¹`. -/
theorem isLabelSeries_X_inv :
    IsLabelSeries RatFunc.X⁻¹ (PowerSeries.rescale (-1) (PowerSeries.exp ℚ)) := by
  rw [isLabelSeries_iff, map_inv₀, ← isLabelSeries_iff.1 isLabelSeries_X]
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← map_mul]
  exact (congrArg _ PowerSeries.exp_mul_exp_neg_eq_one).trans (map_one _)

/-- The substitution of `-x` for `x` keeps the nonzero power series. -/
theorem nonZeroDivisors_le_comap_rescale : nonZeroDivisors (PowerSeries ℚ) ≤
    (nonZeroDivisors (PowerSeries ℚ)).comap (PowerSeries.rescale (-1 : ℚ)) :=
  nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ fun s r h => by
    have h' := congrArg (PowerSeries.rescale (-1 : ℚ)) h
    simpa [PowerSeries.rescale_rescale] using h'

/-- The substitution of `-x` for `x`, on the field of fractions of the power series. -/
def negHom : SeriesField →+* SeriesField :=
  IsLocalization.map SeriesField (PowerSeries.rescale (-1 : ℚ)) nonZeroDivisors_le_comap_rescale

/-- The substitution of `-x` for `x` on a power series. -/
theorem negHom_algebraMap (s : PowerSeries ℚ) :
    negHom (algebraMap _ _ s) = algebraMap _ _ (PowerSeries.rescale (-1) s) :=
  IsLocalization.map_eq nonZeroDivisors_le_comap_rescale s

/-- The exchange of `t` and `t⁻¹`, as a ring homomorphism. -/
def invertHom (K : Type*) [Field K] : RatFunc K →+* RatFunc K :=
  (RatFunc.invert K).toRingHom

/-- The exchange of `t` and `t⁻¹` on `t`. -/
theorem invertHom_X (K : Type*) [Field K] : invertHom K RatFunc.X = RatFunc.X⁻¹ := by
  refine (RatFunc.liftAlgHom_apply _ _ _).trans ?_
  rw [RatFunc.num_X, RatFunc.denom_X, aeval_X, map_one, div_one]

/-- **The exchange of `t` and `t⁻¹`** is the exchange of `x` and `-x`. -/
theorem IsLabelSeries.invert {f : RatFunc ℚ} {s : PowerSeries ℚ} (hf : IsLabelSeries f s) :
    IsLabelSeries (RatFunc.invert ℚ f) (PowerSeries.rescale (-1) s) := by
  have key : expHom.comp (invertHom ℚ) = negHom.comp expHom := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors ℚ[X])
      (Polynomial.ringHom_ext (fun r => ?_) ?_)
    · exact (eq_ratCast (((expHom.comp (invertHom ℚ)).comp
        (algebraMap ℚ[X] (RatFunc ℚ))).comp C) r).trans
          (eq_ratCast (((negHom.comp expHom).comp (algebraMap ℚ[X] (RatFunc ℚ))).comp C) r).symm
    · simp only [RingHom.comp_apply, RatFunc.algebraMap_X]
      rw [← isLabelSeries_iff.1 isLabelSeries_X, negHom_algebraMap, invertHom_X]
      exact (isLabelSeries_iff.1 isLabelSeries_X_inv).symm
  rw [isLabelSeries_iff] at *
  rw [← negHom_algebraMap, hf]
  exact (RingHom.congr_fun key f).symm

/-- A rational function with the value `1` at `t = 1` has no zero there. -/
theorem num_eval_ne_zero {A : RatFunc ℚ} (hA : A.eval (RingHom.id ℚ) 1 = 1) :
    A.num.eval 1 ≠ 0 := fun h => by
  rw [RatFunc.eval, eval₂_id, h, zero_div] at hA
  exact zero_ne_one hA

/-- **The labels of the hair map have expansions.** -/
theorem exists_isLabelSeries {A : RatFunc ℚ} (hA : A.num.eval 1 ≠ 0) {f : RatFunc ℚ}
    (hf : f ∈ RatFunc.laurentAdjoinInv A) : ∃ s, IsLabelSeries f s := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with rfl | rfl | rfl
    · exact ⟨_, isLabelSeries_X⟩
    · exact ⟨_, isLabelSeries_X_inv⟩
    · obtain ⟨u, hu⟩ : IsUnit (aeval (PowerSeries.exp ℚ) A.num) := by
        rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_aeval_exp]
        exact isUnit_iff_ne_zero.2 hA
      refine ⟨aeval (PowerSeries.exp ℚ) A.denom * ↑u⁻¹, ?_⟩
      rw [isLabelSeries_iff, map_inv₀, expHom_apply, inv_div, map_mul, div_eq_mul_inv, ← hu]
      refine congrArg _ (eq_inv_of_mul_eq_one_left ?_)
      rw [← map_mul, Units.inv_mul, map_one]
  | algebraMap r => exact ⟨_, (eq_ratCast (algebraMap ℚ (RatFunc ℚ)) r) ▸ isLabelSeries_ratCast r⟩
  | add f g _ _ hf hg => exact ⟨_, hf.choose_spec.add hg.choose_spec⟩
  | mul f g _ _ hf hg => exact ⟨_, hf.choose_spec.mul hg.choose_spec⟩

end ComplementaryLemmas.HairMap
