import Canon.AlgebraicGeometry.Prestack.OneAffine
import Mathlib.Algebra.Ring.Int.Field
import Mathlib.Data.ZMod.Basic

namespace ProAdditiveWidening

open AlgebraicGeometry AffineGroupScheme

/-- The points of `G` with values in a `k`-algebra `R` are the sequences in `R`: a `k`-algebra map
`O(G) → R` is determined by, and may be given by, its values on the coordinates. -/
theorem points_bijective (k : Type) [CommRing k] (R : Type) [CommRing R] [Algebra k R] :
    Function.Bijective fun φ : ProAdditive k →ₐ[k] R => fun n => φ (ProAdditive.coord k n) := by
  refine ⟨fun φ ψ h => ?_, fun a => ?_⟩
  · refine SymmetricAlgebra.algHom_ext (Finsupp.lhom_ext' fun n => LinearMap.ext_ring ?_)
    simpa [ProAdditive.coord] using congrFun h n
  · refine ⟨SymmetricAlgebra.lift (Finsupp.linearCombination k a), funext fun n => ?_⟩
    simp [ProAdditive.coord]

/-- Over a nonzero `k` the coordinates `x_n` of `G` are pairwise distinct. -/
theorem coord_injective (k : Type) [CommRing k] [Nontrivial k] :
    Function.Injective (ProAdditive.coord k) := by
  intro n m h
  by_contra hnm
  obtain ⟨φ, hφ⟩ := (points_bijective k k).2 (Pi.single n 1)
  have h₁ : φ (ProAdditive.coord k n) = 1 := by simpa using congrFun hφ n
  have h₂ : φ (ProAdditive.coord k m) = 0 := by simpa [Ne.symm hnm] using congrFun hφ m
  exact one_ne_zero (h₁.symm.trans ((congrArg φ h).trans h₂))

/-- The dropped assumption fails at `ZMod 2`: it is not of characteristic `0` (`2 = 0` in it). -/
theorem not_charZero_zmod_two : ¬ CharZero (ZMod 2) := fun _ =>
  absurd (Nat.cast_injective (R := ZMod 2) (show ((2 : ℕ) : ZMod 2) = ((0 : ℕ) : ZMod 2) from rfl))
    (by decide)

/-- The module's `G` over `ZMod 2`: its `ZMod 2`-points are exactly the sequences in `ZMod 2`. -/
theorem points_bijective_zmod_two :
    Function.Bijective fun φ : ProAdditive (ZMod 2) →ₐ[ZMod 2] ZMod 2 =>
      fun n => φ (ProAdditive.coord (ZMod 2) n) :=
  points_bijective (ZMod 2) (ZMod 2)

/-- The coordinates of `G` over `ZMod 2` are pairwise distinct. -/
theorem coord_injective_zmod_two : Function.Injective (ProAdditive.coord (ZMod 2)) :=
  coord_injective (ZMod 2)

/-- In `O(G)` over `ZMod 2` squaring is additive on the coordinates:
`(x₀ + x₁)² = x₀² + x₁²`, the trace of a Frobenius that characteristic `0` does not have. -/
theorem coord_add_sq_zmod_two :
    (ProAdditive.coord (ZMod 2) 0 + ProAdditive.coord (ZMod 2) 1) ^ 2 =
      ProAdditive.coord (ZMod 2) 0 ^ 2 + ProAdditive.coord (ZMod 2) 1 ^ 2 := by
  have h2 : (2 : ProAdditive (ZMod 2)) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) (ProAdditive (ZMod 2))) 2,
      show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]
  rw [add_sq, h2, zero_mul, zero_mul, add_zero]

/-- The witness: at the field `k = ZMod 2` the module's `G` has all sequences as its
`ZMod 2`-points, pairwise distinct coordinates and additive squaring, while `ZMod 2` is not of
characteristic `0`. -/
theorem witness_zmod_two :
    ¬ CharZero (ZMod 2) ∧
      Function.Bijective (fun φ : ProAdditive (ZMod 2) →ₐ[ZMod 2] ZMod 2 =>
        fun n => φ (ProAdditive.coord (ZMod 2) n)) ∧
      Function.Injective (ProAdditive.coord (ZMod 2)) ∧
      (ProAdditive.coord (ZMod 2) 0 + ProAdditive.coord (ZMod 2) 1) ^ 2 =
        ProAdditive.coord (ZMod 2) 0 ^ 2 + ProAdditive.coord (ZMod 2) 1 ^ 2 :=
  ⟨not_charZero_zmod_two, points_bijective_zmod_two, coord_injective_zmod_two,
    coord_add_sq_zmod_two⟩

/-- A second instance: over the ring `ℤ`, which is not a field, the coordinates of `G` are
pairwise distinct. -/
theorem witness_int : ¬ IsField ℤ ∧ Function.Injective (ProAdditive.coord ℤ) :=
  ⟨Int.not_isField, coord_injective ℤ⟩

/-- The printed case: over `ℚ`, a field of characteristic `0`, the coordinates of `G` are pairwise
distinct, and squaring is not additive: `(x₀ + x₁)² ≠ x₀² + x₁²` (evaluate at `x₀ = x₁ = 1`). -/
theorem printed_case_rat :
    IsField ℚ ∧ CharZero ℚ ∧ Function.Injective (ProAdditive.coord ℚ) ∧
      (ProAdditive.coord ℚ 0 + ProAdditive.coord ℚ 1) ^ 2 ≠
        ProAdditive.coord ℚ 0 ^ 2 + ProAdditive.coord ℚ 1 ^ 2 := by
  refine ⟨Field.toIsField ℚ, inferInstance, coord_injective ℚ, fun h => ?_⟩
  have hφ : ∀ n, (SymmetricAlgebra.lift (Finsupp.linearCombination ℚ fun _ : ℕ => (1 : ℚ)) :
      ProAdditive ℚ →ₐ[ℚ] ℚ) (ProAdditive.coord ℚ n) = 1 := fun n => by
    simp [ProAdditive.coord]
  have := congrArg (SymmetricAlgebra.lift (Finsupp.linearCombination ℚ fun _ : ℕ => (1 : ℚ)) :
    ProAdditive ℚ →ₐ[ℚ] ℚ) h
  simp only [map_add, map_pow, hφ] at this
  norm_num at this

end ProAdditiveWidening
