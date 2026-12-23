import Canon.Algebra.Lie.BakerCampbellHausdorff
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.TensorProduct.Maps

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped TensorProduct

namespace CompletedFreeAlgebraCharTwo

/-- The source's standing assumption fails at `ZMod 2`: `ZMod 2` carries no structure of a
ℚ-algebra, since `2` would be sent both to `0` and to a unit.
See more: Hazewinkel, *Formal groups and applications*, §14.4, (14.4.10), p. 85 (pdf p. 54).
Catalogue: ht-con-completed-free-associative-and-free-lie-algebras-and-the-ext. -/
theorem not_nonempty_algebra_rat_zmod_two : ¬ Nonempty (Algebra ℚ (ZMod 2)) := by
  rintro ⟨_⟩
  have h := congrArg (algebraMap ℚ (ZMod 2)) (show (2 : ℚ) * 2⁻¹ = 1 by norm_num)
  rw [map_mul, map_one, map_ofNat, show (2 : ZMod 2) = 0 by decide, zero_mul] at h
  exact zero_ne_one h

/-- Over `ZMod 2`, outside the source's ℚ-algebra regime, the extended diagonal sends the square
of the generator `x t` to a series whose `t²`-coefficient is `x² ⊗ 1 + 1 ⊗ x²`: the cross term
`2 (x ⊗ x)` vanishes. Only that coefficient is stated.
See more: Hazewinkel, *Formal groups and applications*, §14.4, (14.4.10), p. 85 (pdf p. 54).
Catalogue: ht-con-completed-free-associative-and-free-lie-algebras-and-the-ext. -/
theorem completedDiagonal_generator_sq_zmod_two :
    PowerSeries.coeff 2 (FreeAlgebra.completedDiagonal (ZMod 2) Unit
        (FreeAlgebra.toCompletion (ZMod 2) Unit (FreeAlgebra.ι (ZMod 2) ()) ^ 2) :
        PowerSeries (FreeAlgebra (ZMod 2) Unit ⊗[ZMod 2] FreeAlgebra (ZMod 2) Unit)) =
      (FreeAlgebra.ι (ZMod 2) () * FreeAlgebra.ι (ZMod 2) ()) ⊗ₜ 1 +
        1 ⊗ₜ (FreeAlgebra.ι (ZMod 2) () * FreeAlgebra.ι (ZMod 2) ()) := by
  have hpow : ∀ (a : FreeAlgebra (ZMod 2) Unit) (n : ℕ),
      PowerSeries.monomial 1 a ^ n = PowerSeries.monomial n (a ^ n) := by
    intro a n
    induction n with
    | zero => ext k; simp
    | succ n ih => rw [pow_succ, pow_succ, ih, PowerSeries.monomial_mul_monomial]
  have hxx : FreeAlgebra.ι (ZMod 2) () ⊗ₜ[ZMod 2] FreeAlgebra.ι (ZMod 2) () +
      FreeAlgebra.ι (ZMod 2) () ⊗ₜ[ZMod 2] FreeAlgebra.ι (ZMod 2) () = 0 := by
    rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]
  rw [FreeAlgebra.completedDiagonal, AlgHom.coe_codRestrict, AlgHom.comp_apply,
    PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map, Subalgebra.coe_val, Subalgebra.coe_pow,
    FreeAlgebra.toCompletion_ι, hpow, PowerSeries.coeff_monomial_same]
  simp [FreeAlgebra.diagonal, sq, add_mul, mul_add]
  rw [add_assoc, ← add_assoc (FreeAlgebra.ι (ZMod 2) () ⊗ₜ[ZMod 2] FreeAlgebra.ι (ZMod 2) ()),
    hxx, zero_add]

/-- The value of the extended diagonal over `ZMod 2` above is not zero: `x² ⊗ 1 + 1 ⊗ x²` goes to
`X²` under the algebra map `Ass_X ⊗ Ass_X → (ZMod 2)[X]` with `x ⊗ 1 ↦ X` and `1 ⊗ x ↦ 0`. So the
witness over `ZMod 2` is not degenerate.
See more: Hazewinkel, *Formal groups and applications*, §14.4, (14.4.10), p. 85 (pdf p. 54).
Catalogue: ht-con-completed-free-associative-and-free-lie-algebras-and-the-ext. -/
theorem completedDiagonal_generator_sq_zmod_two_ne_zero :
    (FreeAlgebra.ι (ZMod 2) () * FreeAlgebra.ι (ZMod 2) ()) ⊗ₜ[ZMod 2]
        (1 : FreeAlgebra (ZMod 2) Unit) +
      (1 : FreeAlgebra (ZMod 2) Unit) ⊗ₜ[ZMod 2]
        (FreeAlgebra.ι (ZMod 2) () * FreeAlgebra.ι (ZMod 2) ()) ≠ 0 := by
  intro h
  have h' := congrArg (Algebra.TensorProduct.lift
    (FreeAlgebra.lift (ZMod 2) fun _ : Unit => (Polynomial.X : Polynomial (ZMod 2)))
    (FreeAlgebra.lift (ZMod 2) fun _ : Unit => (0 : Polynomial (ZMod 2)))
    fun _ _ => Commute.all _ _) h
  simp at h'

/-- Over `ZMod 2`, outside the source's ℚ-algebra regime, the completed free Lie algebra `L^_X`
still holds the generator `x t`: the homogeneous components of `x t` lie in the image of `L_X`.
See more: Hazewinkel, *Formal groups and applications*, §14.4, (14.4.10), p. 85 (pdf p. 54).
Catalogue: ht-con-completed-free-associative-and-free-lie-algebras-and-the-ext. -/
theorem toCompletion_ι_mem_lieCompletion_zmod_two :
    FreeAlgebra.toCompletion (ZMod 2) Unit (FreeAlgebra.ι (ZMod 2) ()) ∈
      FreeLieAlgebra.completion (ZMod 2) Unit := by
  refine (FreeLieAlgebra.mem_completion (ZMod 2) Unit).mpr fun n => ?_
  rw [FreeAlgebra.toCompletion_ι, PowerSeries.coeff_monomial]
  split_ifs
  · exact (LieHom.mem_range _ _).mpr
      ⟨FreeLieAlgebra.of (ZMod 2) (), FreeLieAlgebra.lift_of_apply _ _⟩
  · exact zero_mem _

/-- The source's regime given back: over `ℚ`, a ℚ-algebra as the source assumes, the extended
diagonal sends `(x t)²` to a series whose `t²`-coefficient is `x² ⊗ 1 + 2 (x ⊗ x) + 1 ⊗ x²`, and the
factor `2` of the cross term does not
vanish there, as `2 ≠ 0` in `ℚ`.
See more: Hazewinkel, *Formal groups and applications*, §14.4, (14.4.10), p. 85 (pdf p. 54).
Catalogue: ht-con-completed-free-associative-and-free-lie-algebras-and-the-ext. -/
theorem completedDiagonal_generator_sq_rat :
    Nonempty (Algebra ℚ ℚ) ∧ (2 : ℚ) ≠ 0 ∧
    PowerSeries.coeff 2 (FreeAlgebra.completedDiagonal ℚ Unit
        (FreeAlgebra.toCompletion ℚ Unit (FreeAlgebra.ι ℚ ()) ^ 2) :
        PowerSeries (FreeAlgebra ℚ Unit ⊗[ℚ] FreeAlgebra ℚ Unit)) =
      (FreeAlgebra.ι ℚ () * FreeAlgebra.ι ℚ ()) ⊗ₜ 1 +
        (2 : ℚ) • (FreeAlgebra.ι ℚ () ⊗ₜ[ℚ] FreeAlgebra.ι ℚ ()) +
        1 ⊗ₜ (FreeAlgebra.ι ℚ () * FreeAlgebra.ι ℚ ()) := by
  have hpow : ∀ (a : FreeAlgebra ℚ Unit) (n : ℕ),
      PowerSeries.monomial 1 a ^ n = PowerSeries.monomial n (a ^ n) := by
    intro a n
    induction n with
    | zero => ext k; simp
    | succ n ih => rw [pow_succ, pow_succ, ih, PowerSeries.monomial_mul_monomial]
  refine ⟨⟨inferInstance⟩, two_ne_zero, ?_⟩
  rw [FreeAlgebra.completedDiagonal, AlgHom.coe_codRestrict, AlgHom.comp_apply,
    PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map, Subalgebra.coe_val, Subalgebra.coe_pow,
    FreeAlgebra.toCompletion_ι, hpow, PowerSeries.coeff_monomial_same]
  simp [FreeAlgebra.diagonal, sq, add_mul, mul_add, two_smul]
  abel

end CompletedFreeAlgebraCharTwo
