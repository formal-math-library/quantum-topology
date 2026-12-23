import Canon.Lemmas.Associator.PentagonHexagon.Basic
import Canon.Lemmas.KashiwaraVergne.Associator

/-!
# Power series that agree below a degree, and group-like power series over a free algebra

Auxiliary facts for the hexagon defect of a pentagon solution: how a discrepancy in the lowest
degree passes through products, and group-like power series with coefficients in a free algebra.

## Main results

* `Associator.VanishesBelow.mul_left`, `Associator.VanishesBelow.mul_right`.
* `Associator.IsGroupLikeSeries.primitive_coeff`: the lowest term of a group-like series is
  primitive.
* `Associator.isGroupLikeSeries_eval`, `Associator.isGroupLikeSeries_expSeries`.
-/

open PowerSeries TensorProduct

namespace Associator

section Ring

variable {S : Type*} [Ring S]

/-- All coefficients in degree below `n` are zero. -/
def VanishesBelow (n : ℕ) (f : PowerSeries S) : Prop :=
  ∀ j < n, coeff j f = 0

/-- A left factor leaves a series vanishing below `n`, and multiplies its coefficient of degree
`n` by its constant term. -/
theorem VanishesBelow.mul_left {n : ℕ} {f : PowerSeries S} (hf : VanishesBelow n f)
    (u : PowerSeries S) :
    VanishesBelow n (u * f) ∧ coeff n (u * f) = coeff 0 u * coeff n f := by
  constructor
  · intro j hj
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [hf p.2 (lt_of_le_of_lt (by rw [Finset.mem_antidiagonal] at hp; omega) hj), mul_zero]
  · rw [coeff_mul, Finset.sum_eq_single (0, n)]
    · intro p hp hne
      rw [Finset.mem_antidiagonal] at hp
      have : p.2 < n := by
        by_contra h
        exact hne (Prod.ext (show p.1 = 0 by omega) (show p.2 = n by omega))
      rw [hf p.2 this, mul_zero]
    · simp

/-- A right factor leaves a series vanishing below `n`, and multiplies its coefficient of degree
`n` by its constant term. -/
theorem VanishesBelow.mul_right {n : ℕ} {f : PowerSeries S} (hf : VanishesBelow n f)
    (u : PowerSeries S) :
    VanishesBelow n (f * u) ∧ coeff n (f * u) = coeff n f * coeff 0 u := by
  constructor
  · intro j hj
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [hf p.1 (lt_of_le_of_lt (by rw [Finset.mem_antidiagonal] at hp; omega) hj), zero_mul]
  · rw [coeff_mul, Finset.sum_eq_single (n, 0)]
    · intro p hp hne
      rw [Finset.mem_antidiagonal] at hp
      have : p.1 < n := by
        by_contra h
        exact hne (Prod.ext (show p.1 = n by omega) (show p.2 = 0 by omega))
      rw [hf p.1 this, zero_mul]
    · simp

/-- Between two series with constant term `1` the lowest coefficient does not change. -/
theorem VanishesBelow.sandwich {n : ℕ} {f : PowerSeries S} (hf : VanishesBelow n f)
    {u v : PowerSeries S} (hu : coeff 0 u = 1) (hv : coeff 0 v = 1) :
    VanishesBelow n (u * f * v) ∧ coeff n (u * f * v) = coeff n f := by
  obtain ⟨h1, e1⟩ := hf.mul_left u
  obtain ⟨h2, e2⟩ := h1.mul_right v
  exact ⟨h2, by rw [e2, e1, hu, hv, one_mul, mul_one]⟩

/-- The constant term of a product. -/
theorem coeff_zero_mul' (f g : PowerSeries S) : coeff 0 (f * g) = coeff 0 f * coeff 0 g := by
  simp [coeff_zero_eq_constantCoeff]

/-- The coefficient of degree one of a product of series with constant term `1`. -/
theorem coeff_one_mul' {f g : PowerSeries S} (hf : coeff 0 f = 1) (hg : coeff 0 g = 1) :
    coeff 1 (f * g) = coeff 1 f + coeff 1 g := by
  rw [coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} from rfl,
    Finset.sum_pair (by decide), hf, hg, one_mul, mul_one, add_comm]

/-- The coefficient of degree two of a product of series with constant term `1`. -/
theorem coeff_two_mul' {f g : PowerSeries S} (hf : coeff 0 f = 1) (hg : coeff 0 g = 1) :
    coeff 2 (f * g) = coeff 2 f + coeff 1 f * coeff 1 g + coeff 2 g := by
  rw [coeff_mul, show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} from rfl,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), hf, hg, one_mul, mul_one]
  abel

end Ring

section Free

variable {K : Type*} [Field K] {X : Type*}

/-- The coproduct of a power series over a free algebra splits as `(F ⊗ 1) (1 ⊗ F)`. -/
def IsGroupLikeSeries (F : PowerSeries (FreeAlgebra K X)) : Prop :=
  coeff 0 F = 1 ∧ PowerSeries.map (freeComul K X).toRingHom F =
    PowerSeries.map (Algebra.TensorProduct.includeLeft (R := K) (S := K)).toRingHom F *
      PowerSeries.map (Algebra.TensorProduct.includeRight (R := K)).toRingHom F

/-- Series on the two sides of the tensor square commute. -/
theorem commute_map_includeLeft_includeRight (F G : PowerSeries (FreeAlgebra K X)) :
    Commute (PowerSeries.map (Algebra.TensorProduct.includeLeft (R := K) (S := K)
        (B := FreeAlgebra K X)).toRingHom F)
      (PowerSeries.map (Algebra.TensorProduct.includeRight (R := K)
        (A := FreeAlgebra K X)).toRingHom G) := by
  refine KV.commute_of_coeff fun i j => ?_
  simp [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul]

/-- Products of group-like series are group-like. -/
theorem IsGroupLikeSeries.mul {F G : PowerSeries (FreeAlgebra K X)} (hF : IsGroupLikeSeries F)
    (hG : IsGroupLikeSeries G) : IsGroupLikeSeries (F * G) := by
  refine ⟨by rw [coeff_zero_mul', hF.1, hG.1, one_mul], ?_⟩
  rw [map_mul, hF.2, hG.2, map_mul, map_mul, mul_assoc, mul_assoc]
  congr 1
  rw [← mul_assoc, ← mul_assoc, (commute_map_includeLeft_includeRight G F).eq]

/-- The value of a group-like series at primitive elements is group-like. -/
theorem isGroupLikeSeries_eval {Φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))}
    (hΦ : IsGroupLike Φ) {a b : FreeAlgebra K X}
    (ha : freeComul K X a = a ⊗ₜ[K] 1 + 1 ⊗ₜ[K] a)
    (hb : freeComul K X b = b ⊗ₜ[K] 1 + 1 ⊗ₜ[K] b) : IsGroupLikeSeries (eval Φ a b) := by
  refine ⟨by rw [coeff_eval, hΦ.component_zero, map_one], ?_⟩
  rw [map_eval_pair, map_eval_pair, map_eval_pair, ha, hb, hΦ.eval_add_add] <;>
    simp [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul]

/-- The exponential series of a primitive element is group-like. -/
theorem isGroupLikeSeries_expSeries [Algebra ℚ K] (c : K) {a : FreeAlgebra K X}
    (ha : freeComul K X a = a ⊗ₜ[K] 1 + 1 ⊗ₜ[K] a) : IsGroupLikeSeries (expSeries c a) := by
  refine ⟨by rw [KV.coeff_expSeries]; simp, ?_⟩
  rw [KV.map_expSeries, KV.map_expSeries, KV.map_expSeries, ha, KV.expSeries_add_of_commute] <;>
    simp [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul]

/-- The lowest term of a group-like series is primitive. -/
theorem IsGroupLikeSeries.primitive_coeff {n : ℕ} (hn : n ≠ 0)
    {F : PowerSeries (FreeAlgebra K X)} (hF : IsGroupLikeSeries F)
    (h : VanishesBelow n (F - 1)) :
    freeComul K X (coeff n F) = coeff n F ⊗ₜ[K] 1 + 1 ⊗ₜ[K] coeff n F := by
  set l := PowerSeries.map (Algebra.TensorProduct.includeLeft (R := K) (S := K)
      (A := FreeAlgebra K X) (B := FreeAlgebra K X)).toRingHom
  set r := PowerSeries.map (Algebra.TensorProduct.includeRight (R := K)
      (A := FreeAlgebra K X) (B := FreeAlgebra K X)).toRingHom
  have h2 : coeff n (PowerSeries.map (freeComul K X).toRingHom F) = coeff n (l F * r F) :=
    congrArg (coeff n) hF.2
  have hl : VanishesBelow n (l (F - 1)) := fun j hj => by simp only [l, coeff_map, h j hj, map_zero]
  have hr : VanishesBelow n (r (F - 1)) := fun j hj => by simp only [r, coeff_map, h j hj, map_zero]
  have hsplit : l F * r F = l (F - 1) * r F + r (F - 1) + 1 := by
    rw [map_sub, map_sub, map_one, map_one, sub_mul, one_mul]
    abel
  rw [hsplit, map_add, map_add, (hl.mul_right _).2, coeff_one, if_neg hn, add_zero] at h2
  simpa [l, r, coeff_map, coeff_one, hn, hF.1, Algebra.TensorProduct.one_def] using h2

end Free

end Associator
