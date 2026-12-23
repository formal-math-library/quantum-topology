import Mathlib.Algebra.Lie.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearMap

namespace LieAlgebraAgreement

/-- The bracket of a Mathlib Lie algebra is bilinear over the scalars: it is the map
`x ↦ y ↦ ⁅x, y⁆` of a bilinear map `L →ₗ[R] L →ₗ[R] L`. Additivity in each argument comes from
`LieRing`, linearity in the second argument from `LieAlgebra.lie_smul`, and linearity in the
first argument from `smul_lie`. This is the bilinearity clause; the
scalars here are any commutative ring, wider than the
printed field of characteristic zero.
See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, §A.1.1,
pdf p. 463.
Catalogue: rt-def-lie-algebra. -/
theorem lieAlgebra_bracket_bilinear (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    ∃ β : L →ₗ[R] L →ₗ[R] L, ∀ x y, β x y = ⁅x, y⁆ :=
  ⟨LinearMap.mk₂ R (fun x y => ⁅x, y⁆) add_lie smul_lie lie_add lie_smul, fun _ _ => rfl⟩

/-- Over a field of characteristic zero, a bilinear map `β` on a vector space meets the axioms of
Mathlib's `LieRing` (`β x x = 0` and the Leibniz form of the Jacobi identity) exactly when it
meets the printed axioms: antisymmetry `β x y = -β y x` and the cyclic Jacobi identity.
Characteristic zero is used only to divide by `2` in passing from antisymmetry to `β x x = 0`.
See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, §A.1.1,
pdf p. 463.
Catalogue: rt-def-lie-algebra. -/
theorem lieRing_axioms_iff_antisymm_jacobi {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (β : V →ₗ[K] V →ₗ[K] V) :
    ((∀ x, β x x = 0) ∧ ∀ x y z, β x (β y z) = β (β x y) z + β y (β x z)) ↔
      ((∀ x y, β x y = -β y x) ∧ ∀ x y z, β x (β y z) + β y (β z x) + β z (β x y) = 0) := by
  constructor
  · rintro ⟨halt, hleib⟩
    have anti : ∀ a b, β a b = -β b a := fun a b => by
      have h := halt (a + b)
      rw [eq_neg_iff_add_eq_zero]
      simpa [halt] using h
    refine ⟨anti, fun x y z => ?_⟩
    rw [anti z (β x y), anti z x, map_neg, hleib x y z]
    abel
  · rintro ⟨anti, hjac⟩
    refine ⟨fun x => ?_, fun x y z => ?_⟩
    · have h : (2 : K) • β x x = 0 := by
        rw [two_smul]
        nth_rewrite 1 [anti x x]
        exact neg_add_cancel _
      exact ((two_ne_zero : (2 : K) ≠ 0).isUnit.smul_eq_zero).mp h
    · have h := hjac x y z
      rw [anti z (β x y), anti z x, map_neg] at h
      rw [← sub_eq_zero]
      convert h using 1
      abel

/-- Over a field of characteristic zero, a bilinear map `β` on a vector space is the bracket of a
Mathlib `LieRing` on the same additive group exactly when it meets the printed axioms:
antisymmetry `β x y = -β y x` and the cyclic Jacobi identity.
See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, §A.1.1,
pdf p. 463.
Catalogue: rt-def-lie-algebra. -/
theorem lieRing_iff_antisymm_jacobi {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (β : V →ₗ[K] V →ₗ[K] V) :
    (∃ I : LieRing V, I.toAddCommGroup = ‹AddCommGroup V› ∧
        ∀ x y, I.toBracket.bracket x y = β x y) ↔
      ((∀ x y, β x y = -β y x) ∧ ∀ x y z, β x (β y z) + β y (β z x) + β z (β x y) = 0) := by
  rw [← lieRing_axioms_iff_antisymm_jacobi]
  constructor
  · rintro ⟨I, hI, hβ⟩
    subst hI
    refine ⟨fun x => ?_, fun x y z => ?_⟩
    · rw [← hβ]
      exact lie_self x
    · simp only [← hβ]
      exact leibniz_lie x y z
  · rintro ⟨halt, hleib⟩
    exact ⟨{ (‹AddCommGroup V›) with
      bracket := fun x y => β x y
      add_lie := fun x y z => by simp
      lie_add := fun x y z => by simp
      lie_self := halt
      leibniz_lie := hleib }, rfl, fun _ _ => rfl⟩

/-- Every Mathlib Lie algebra over a field of characteristic zero is a Lie algebra in the printed
sense: its bracket is a bilinear map that is antisymmetric and meets the cyclic Jacobi identity.
See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, §A.1.1,
p. 463.
Catalogue: rt-def-lie-algebra. -/
theorem lieAlgebra_bracket_antisymm_jacobi (K L : Type*) [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] :
    ∃ β : L →ₗ[K] L →ₗ[K] L, (∀ x y, β x y = ⁅x, y⁆) ∧ (∀ x y, β x y = -β y x) ∧
      ∀ x y z, β x (β y z) + β y (β z x) + β z (β x y) = 0 := by
  obtain ⟨β, hβ⟩ := lieAlgebra_bracket_bilinear K L
  have h := (lieRing_axioms_iff_antisymm_jacobi β).mp
    ⟨fun x => by rw [hβ]; exact lie_self x, fun x y z => by simp only [hβ]; exact leibniz_lie x y z⟩
  exact ⟨β, hβ, h⟩

/-- The hypothesis of characteristic zero in `lieRing_axioms_iff_antisymm_jacobi` cannot be
dropped: over `ZMod 2`, on `ZMod 2 × ZMod 2`, the bilinear map `β x y = (0, x₁ y₁)` is
antisymmetric and meets the cyclic Jacobi identity (every double bracket is `0`), yet
`β (1, 0) (1, 0) = (0, 1) ≠ 0`, so it is no bracket of a Mathlib `LieRing`. The printed
definition's own field has characteristic zero; this declares the width of the agreement.
See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, §A.1.1,
pdf p. 463.
Catalogue: rt-def-lie-algebra. -/
theorem lieRing_axioms_iff_antisymm_jacobi_fails_char_two :
    ¬ ∀ β : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2),
      ((∀ x, β x x = 0) ∧ ∀ x y z, β x (β y z) = β (β x y) z + β y (β x z)) ↔
        ((∀ x y, β x y = -β y x) ∧ ∀ x y z, β x (β y z) + β y (β z x) + β z (β x y) = 0) := by
  intro h
  have key := (h (LinearMap.mk₂ (ZMod 2) (fun x y : ZMod 2 × ZMod 2 => ((0 : ZMod 2), x.1 * y.1))
    (fun a b c => by simp [add_mul]) (fun r a b => by simp [mul_assoc])
    (fun a b c => by simp [mul_add]) (fun r a b => by simp [mul_left_comm]))).mpr
  have hdiag := (key ⟨fun x y => by simp [mul_comm, ZMod.neg_eq_self_mod_two],
    fun x y z => by simp⟩).1 (1, 0)
  simp at hdiag

end LieAlgebraAgreement
