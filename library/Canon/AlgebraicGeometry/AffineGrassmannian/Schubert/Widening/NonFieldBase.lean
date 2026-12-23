import Canon.AlgebraicGeometry.AffineGrassmannian.Schubert
import Mathlib.Algebra.Ring.Int.Field
import Mathlib.Data.ZMod.Defs
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace OppositeSchubertCellNonFieldBase

open HopfAlgebra AlgebraicGeometry AlgebraicGeometry.AffineGrassmannian

/-- The trivial cocharacter `𝔾_m → 𝔾_m` over `ℤ`, the composite `ℤ[T, T⁻¹] → ℤ → ℤ[T, T⁻¹]` of
counit and unit.

See more: zhu-intro-affine-grassmannians, §2.3, prose.
Catalogue: rt-def-opposite-schubert-cell. -/
def trivialCocharacterInt : LaurentPolynomial ℤ →ₐc[ℤ] LaurentPolynomial ℤ :=
  (Bialgebra.unitBialgHom ℤ _).comp (Bialgebra.counitBialgHom ℤ (LaurentPolynomial ℤ))

/-- `t^0 = 1` in the loop group of `𝔾_m` over `ℤ`.

See more: zhu-intro-affine-grassmannians, §2.3, prose.
Catalogue: rt-def-opposite-schubert-cell. -/
theorem tPow_trivialCocharacterInt :
    tPow ℤ (LaurentPolynomial ℤ) trivialCocharacterInt = 1 :=
  Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ =>
    (LaurentPolynomial.toLaurentSeriesAlgHom ℤ).commutes _))

/-- `(4 : (ℤ/4)[s]) = 0`.

See more: zhu-intro-affine-grassmannians, §2.3, prose.
Catalogue: rt-def-opposite-schubert-cell. -/
theorem four_eq_zero : (4 : Polynomial (ZMod 4)) = 0 := by
  rw [← map_ofNat Polynomial.C 4, show (4 : ZMod 4) = 0 by decide, map_zero]

/-- The unit `1 + 2s` of `(ℤ/4)[s]`, its own inverse.

See more: zhu-intro-affine-grassmannians, §2.3, prose.
Catalogue: rt-def-opposite-schubert-cell. -/
def unitZ4 : (Polynomial (ZMod 4))ˣ where
  val := 1 + 2 * Polynomial.X
  inv := 1 + 2 * Polynomial.X
  val_inv := by linear_combination (Polynomial.X + Polynomial.X ^ 2) * four_eq_zero
  inv_val := by linear_combination (Polynomial.X + Polynomial.X ^ 2) * four_eq_zero

/-- The map `ℤ[T, T⁻¹] → (ℤ/4)[s]`, `T ↦ 1 + 2s`, of `ℤ`-algebras: a point of `𝔾_m((ℤ/4)[s])`.

See more: zhu-intro-affine-grassmannians, §2.3, prose.
Catalogue: rt-def-opposite-schubert-cell. -/
def liftIntZ4 : LaurentPolynomial ℤ →ₐ[ℤ] Polynomial (ZMod 4) :=
  AddMonoidAlgebra.lift ℤ (Polynomial (ZMod 4)) ℤ ((Units.coeHom _).comp (zpowersHom _ unitZ4))

/-- `liftIntZ4 T = 1 + 2s`.

See more: zhu-intro-affine-grassmannians, §2.3, prose.
Catalogue: rt-def-opposite-schubert-cell. -/
theorem liftIntZ4_T : liftIntZ4 (LaurentPolynomial.T 1) = 1 + 2 * Polynomial.X := by
  rw [liftIntZ4, LaurentPolynomial.T, AddMonoidAlgebra.lift_single, one_smul,
    MonoidHom.comp_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one, Units.coeHom_apply]
  rfl

/-- Fact (1), the declaration at the named instance: for `𝔾_m` over the base ring `k = ℤ` and at
`R = ℤ/4`, the opposite Schubert cell `Gr^0(R) = L⁻G(R) · 1` has a point other than the base
point, namely `(1 + 2t⁻¹) G(R[[t]])`: `1 + 2s` is a unit of `R[s]` and `1 + 2t⁻¹ ∉ R[[t]]`.
Not degenerate: the cell is not the one point `t^0 G(O)`.
See more: zhu-intro-affine-grassmannians, §2.3, prose.
Catalogue: rt-def-opposite-schubert-cell. -/
theorem oppositeSchubertCellOver_int_zmod4_exists_ne :
    ∃ x ∈ oppositeSchubertCellOver ℤ (LaurentPolynomial ℤ) (ZMod 4) trivialCocharacterInt,
      x ≠ (QuotientGroup.mk 1 : AffineGrassmannian ℤ (LaurentPolynomial ℤ) (ZMod 4)) := by
  refine ⟨_, ⟨Points.ofAlgHom _ _ liftIntZ4, rfl⟩, fun h => ?_⟩
  dsimp only at h
  rw [tPow_trivialCocharacterInt, map_one, mul_one] at h
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.1 (QuotientGroup.eq.1 h)
  have ha' : ArcGroup.toLoopGroup _ _ _ a⁻¹ =
      NegativeLoopGroup.toLoopGroupOver ℤ (LaurentPolynomial ℤ) (ZMod 4)
        (Points.ofAlgHom _ _ liftIntZ4) := by
    rw [map_inv, ha, mul_one, inv_inv]
  have hT := congrArg (fun u : LoopGroup ℤ (LaurentPolynomial ℤ) (ZMod 4) =>
    ((u : WithConv (LaurentPolynomial ℤ →ₐ[ℤ] LaurentSeries (ZMod 4)))
      (LaurentPolynomial.T 1)).coeff (-1)) ha'
  change (HahnSeries.ofPowerSeries ℤ (ZMod 4)
      (((a⁻¹ : ArcGroup ℤ (LaurentPolynomial ℤ) (ZMod 4)) :
        WithConv (LaurentPolynomial ℤ →ₐ[ℤ] PowerSeries (ZMod 4)))
          (LaurentPolynomial.T 1))).coeff (-1) =
    (Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : ZMod 4) : LaurentSeries (ZMod 4))
      (liftIntZ4 (LaurentPolynomial.T 1))).coeff (-1) at hT
  rw [PowerSeries.coeff_coe, if_pos (by decide), liftIntZ4_T, map_add, map_one, map_mul,
    map_ofNat, Polynomial.aeval_X, two_mul, HahnSeries.coeff_add, HahnSeries.coeff_add,
    HahnSeries.coeff_one, HahnSeries.coeff_single_same, if_neg (by decide : (-1 : ℤ) ≠ 0),
    zero_add] at hT
  exact absurd hT (by decide)

/-- Fact (2), the dropped assumption negated at the same instance: the base ring `k = ℤ` of
`oppositeSchubertCellOver_int_zmod4_exists_ne` is not a field, so it is not the algebraically
closed field of the source's standing assumptions (p. 23).
See more: zhu-intro-affine-grassmannians, §2.3, prose.
Catalogue: rt-def-opposite-schubert-cell. -/
theorem int_not_isField : ¬ IsField ℤ :=
  Int.not_isField

/-- The witness whole: at `k = ℤ` the declaration has a point of `Gr^0(ℤ/4)` other than the base
point, and `k = ℤ` is not a field.
See more: zhu-intro-affine-grassmannians, §2.3, prose.
Catalogue: rt-def-opposite-schubert-cell. -/
theorem widening_nonFieldBase :
    (∃ x ∈ oppositeSchubertCellOver ℤ (LaurentPolynomial ℤ) (ZMod 4) trivialCocharacterInt,
      x ≠ (QuotientGroup.mk 1 : AffineGrassmannian ℤ (LaurentPolynomial ℤ) (ZMod 4))) ∧
      ¬ IsField ℤ :=
  ⟨oppositeSchubertCellOver_int_zmod4_exists_ne, int_not_isField⟩

/-- The definition at an instance inside the source's setting (algebraically closed base field,
p. 23); the membership is by `g = 1`, holds at every `k`, `H` and `λ`, and is not a comparison
with the cell as defined in the source: over `k = AlgebraicClosure ℚ`, with `G = 𝔾_m` (a
reductive group), `t^λ G(O)` lies in `Gr^λ(k)` for `λ = id`.
See more: zhu-intro-affine-grassmannians, §2.3, prose.
Catalogue: rt-def-opposite-schubert-cell. -/
theorem oppositeSchubertCellOver_algClosure_printedCase :
    IsAlgClosed (AlgebraicClosure ℚ) ∧
      (QuotientGroup.mk (LoopGroup.map (AlgebraicClosure ℚ)
          (LaurentPolynomial (AlgebraicClosure ℚ)) (Algebra.ofId _ _)
          (tPow (AlgebraicClosure ℚ) (LaurentPolynomial (AlgebraicClosure ℚ))
            (BialgHom.id (AlgebraicClosure ℚ) _))) :
        AffineGrassmannian (AlgebraicClosure ℚ) (LaurentPolynomial (AlgebraicClosure ℚ))
          (AlgebraicClosure ℚ)) ∈
        oppositeSchubertCellOver (AlgebraicClosure ℚ) (LaurentPolynomial (AlgebraicClosure ℚ))
          (AlgebraicClosure ℚ) (BialgHom.id (AlgebraicClosure ℚ) _) :=
  ⟨inferInstance, ⟨1, by dsimp only; rw [map_one, one_mul]⟩⟩

end OppositeSchubertCellNonFieldBase
