import Canon.AlgebraicGeometry.Perverse.LocalConstant
import Mathlib.NumberTheory.Padics.ProperSpace

open MeasureTheory

noncomputable section

namespace StandardHaarMeasureWidening

/-- The Borel `σ`-algebra on `ℚ₂`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), Remarque (3.1.5.8).

Catalogue: rt-not-standard-normalization-haar-measure-implicit-local-constant. -/
instance : MeasurableSpace ℚ_[2] := borel _

/-- `ℚ₂` with its Borel `σ`-algebra is a Borel space.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), Remarque (3.1.5.8).

Catalogue: rt-not-standard-normalization-haar-measure-implicit-local-constant. -/
instance : BorelSpace ℚ_[2] := ⟨rfl⟩

/-- `ℤ₂ ⊂ ℚ₂` is the closed unit ball.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), Remarque (3.1.5.8).

Catalogue: rt-not-standard-normalization-haar-measure-implicit-local-constant. -/
theorem range_padicInt : Set.range (algebraMap ℤ_[2] ℚ_[2]) = Metric.closedBall 0 1 := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [PadicInt.algebraMap_apply, mem_closedBall_zero_iff]
    exact y.2
  · intro hx
    exact ⟨⟨x, mem_closedBall_zero_iff.1 hx⟩, rfl⟩

/-- `ℤ₂` is compact in `ℚ₂`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), Remarque (3.1.5.8).

Catalogue: rt-not-standard-normalization-haar-measure-implicit-local-constant. -/
theorem isCompact_padicInt : IsCompact (Set.range (algebraMap ℤ_[2] ℚ_[2])) := by
  rw [range_padicInt]
  exact isCompact_closedBall 0 1

/-- `ℤ₂` has nonempty interior in `ℚ₂`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), Remarque (3.1.5.8).

Catalogue: rt-not-standard-normalization-haar-measure-implicit-local-constant. -/
theorem interior_padicInt : (interior (Set.range (algebraMap ℤ_[2] ℚ_[2]))).Nonempty := by
  rw [range_padicInt]
  exact ⟨0, mem_interior_iff_mem_nhds.2 (Metric.closedBall_mem_nhds 0 one_pos)⟩

/-- In `ℚ₂`, `2^n ℤ₂` is open: it is the closed ball of radius `2^{-n}` (ultrametric).
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), Remarque (3.1.5.8).

Catalogue: rt-not-standard-normalization-haar-measure-implicit-local-constant. -/
theorem isOpen_padicInt (n : ℕ) : IsOpen (algebraMap ℤ_[2] ℚ_[2] ''
    ((IsLocalRing.maximalIdeal ℤ_[2] ^ n : Ideal ℤ_[2]) : Set ℤ_[2])) := by
  have h : algebraMap ℤ_[2] ℚ_[2] ''
      ((IsLocalRing.maximalIdeal ℤ_[2] ^ n : Ideal ℤ_[2]) : Set ℤ_[2]) =
      Metric.closedBall 0 (((2 : ℕ) : ℝ) ^ (-n : ℤ)) := by
    ext x
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [PadicInt.algebraMap_apply, mem_closedBall_zero_iff]
      exact (PadicInt.norm_le_pow_iff_mem_span_pow y n).2 hy
    · intro hx
      have hx' := mem_closedBall_zero_iff.1 hx
      have h1 : ‖x‖ ≤ 1 := hx'.trans (zpow_le_one_of_nonpos₀ (by norm_num)
        (by simp only [Left.neg_nonpos_iff, Nat.cast_nonneg]))
      refine ⟨⟨x, h1⟩, ?_, rfl⟩
      exact (PadicInt.norm_le_pow_iff_mem_span_pow (⟨x, h1⟩ : ℤ_[2]) n).1 hx'
  rw [h]
  exact IsUltrametricDist.isOpen_closedBall _ (by positivity)

/-- Fact (1): on `ℚ₂` the standard measure exists and `∫_{ℤ₂} dx = 1`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), Remarque (3.1.5.8).
Catalogue: rt-not-standard-normalization-haar-measure-implicit-local-constant. -/
theorem standardHaarMeasure_padicInt :
    IsDiscreteValuationRing.standardHaarMeasure ℤ_[2] ℚ_[2] isCompact_padicInt interior_padicInt
      isOpen_padicInt (Set.range (algebraMap ℤ_[2] ℚ_[2])) = 1 :=
  Measure.addHaarMeasure_self

/-- Fact (2): `ℤ₂ ⊂ ℚ₂` is not of equal characteristic: its residue characteristic is `2`
(`2` lies in the maximal ideal) while `ℚ₂` has not characteristic `2`. The source's `K_t`, the
fraction field of a trait of equal characteristic `p`, has characteristic `p`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), Remarque (3.1.5.8).
Catalogue: rt-not-standard-normalization-haar-measure-implicit-local-constant. -/
theorem mixed_characteristic :
    ((2 : ℕ) : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] ∧ ¬ CharP ℚ_[2] 2 := by
  refine ⟨?_, fun h => ?_⟩
  · rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self _
  · have h2 := @CharP.cast_eq_zero ℚ_[2] _ 2 h
    norm_num at h2

/-- The widening, whole: the standard measure is defined, and normalised, on `ℚ₂`, a field of
characteristic other than `2` whose ring of integers has residue characteristic `2`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), Remarque (3.1.5.8).
Catalogue: rt-not-standard-normalization-haar-measure-implicit-local-constant. -/
theorem standardHaarMeasure_wider :
    IsDiscreteValuationRing.standardHaarMeasure ℤ_[2] ℚ_[2] isCompact_padicInt interior_padicInt
      isOpen_padicInt (Set.range (algebraMap ℤ_[2] ℚ_[2])) = 1 ∧
    ((2 : ℕ) : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] ∧ ¬ CharP ℚ_[2] 2 :=
  ⟨standardHaarMeasure_padicInt, mixed_characteristic⟩

end StandardHaarMeasureWidening
