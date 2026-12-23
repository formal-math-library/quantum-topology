import Canon.Algebra.Group.Isomorphism
import Mathlib.RepresentationTheory.Invariants
import Mathlib.LinearAlgebra.Complex.Module

namespace GroupActionInvariants

/-- Mathlib's packaged representation acts by the given action, and is the only `k`-linear
representation that does: a representation `ρ` on `W` equals
`Representation.ofDistribMulAction k G W` exactly when `ρ g w = g • w` for all `g` and `w`. This
pins the action itself, not only its fixed points (for a commutative group the inverse action
is a representation with the same fixed points, in general a different one).
Original citation: Poonen, Rational Points on Varieties, §1.3.4.
See more: Conrad, Galois descent, Definition 2.7; fixed set V^G before Lemma 2.13.
Catalogue: nt-not-invariants-of-a-group-action. -/
theorem ofDistribMulAction_agreement {k G W : Type*} [CommRing k] [Monoid G] [AddCommMonoid W]
    [Module k W] [DistribMulAction G W] [SMulCommClass G k W] (ρ : Representation k G W) :
    ρ = Representation.ofDistribMulAction k G W ↔ ∀ (g : G) (w : W), ρ g w = g • w := by
  constructor
  · rintro rfl g w
    exact Representation.ofDistribMulAction_apply_apply g w
  · intro h
    ext g w
    rw [h g w, Representation.ofDistribMulAction_apply_apply]

/-- A value where the given action and its inverse differ: the units of `ℚ` acting on `ℚ` by
multiplication. The unit `2` sends `1` to `2`, while its inverse sends `1` to `1/2 ≠ 2`; so the
representation is not the one of the inverse action.
Original citation: Poonen, Rational Points on Varieties, §1.3.4.
See more: Conrad, Galois descent, Definition 2.7; fixed set V^G before Lemma 2.13.
Catalogue: nt-not-invariants-of-a-group-action. -/
theorem ofDistribMulAction_units_rat :
    Representation.ofDistribMulAction ℚ ℚˣ ℚ (Units.mk0 2 two_ne_zero) 1 = 2 ∧
      Representation.ofDistribMulAction ℚ ℚˣ ℚ (Units.mk0 2 two_ne_zero)⁻¹ 1 ≠ 2 := by
  refine ⟨?_, ?_⟩
  · rw [Representation.ofDistribMulAction_apply_apply, Units.smul_def, Units.val_mk0,
      smul_eq_mul, mul_one]
  · rw [Representation.ofDistribMulAction_apply_apply, Units.smul_def, Units.val_inv_eq_inv_val,
      Units.val_mk0, smul_eq_mul, mul_one]
    norm_num

/-- A semilinear action of `Aut(L/k)` on an `L`-module `W` (the law `σ(ℓw) = (σℓ)(σw)`, Mathlib's
`SMulDistribClass`) commutes with the scalars of `k`, because each `σ` fixes `k`. This is the
hypothesis `SMulCommClass` under which `W^G` is formed as a `k`-submodule. It is stated as a
theorem, not an instance.
Original citation: Poonen, Rational Points on Varieties, §1.3.4.
See more: Conrad, Galois descent, Definition 2.7; fixed set V^G before Lemma 2.13.
Catalogue: nt-not-invariants-of-a-group-action. -/
theorem smulCommClass_of_smulDistribClass {k L W : Type*} [CommSemiring k] [Semiring L]
    [Algebra k L] [AddCommMonoid W] [Module L W] [Module k W] [IsScalarTower k L W]
    [DistribMulAction (L ≃ₐ[k] L) W] [SMulDistribClass (L ≃ₐ[k] L) L W] :
    SMulCommClass (L ≃ₐ[k] L) k W where
  smul_comm σ c w := by
    rw [← algebraMap_smul L c w, smul_distrib_smul, AlgEquiv.smul_def, AlgEquiv.commutes,
      algebraMap_smul]

/-- In the semilinear regime, `W^G` is the `k`-submodule of vectors fixed by every `σ ∈ Aut(L/k)`,
and its underlying set is Mathlib's `MulAction.fixedPoints`.
Original citation: Poonen, Rational Points on Varieties, §1.3.4.
See more: Conrad, Galois descent, Definition 2.7; fixed set V^G before Lemma 2.13.
Catalogue: nt-not-invariants-of-a-group-action. -/
theorem invariants_semilinear_agreement {k L W : Type*} [Field k] [Field L] [Algebra k L]
    [AddCommGroup W] [Module L W] [Module k W] [IsScalarTower k L W]
    [DistribMulAction (L ≃ₐ[k] L) W] [SMulDistribClass (L ≃ₐ[k] L) L W] :
    letI := smulCommClass_of_smulDistribClass (k := k) (L := L) (W := W)
    (∀ w : W, w ∈ (Representation.ofDistribMulAction k (L ≃ₐ[k] L) W).invariants ↔
        ∀ σ : L ≃ₐ[k] L, σ • w = w) ∧
      ((Representation.ofDistribMulAction k (L ≃ₐ[k] L) W).invariants : Set W) =
        MulAction.fixedPoints (L ≃ₐ[k] L) W := by
  let := smulCommClass_of_smulDistribClass (k := k) (L := L) (W := W)
  refine ⟨fun w => ?_, ?_⟩
  · rw [Representation.mem_invariants]
    simp only [Representation.ofDistribMulAction_apply_apply]
  · ext w
    rw [SetLike.mem_coe, Representation.mem_invariants, MulAction.mem_fixedPoints]
    simp only [Representation.ofDistribMulAction_apply_apply]

/-- For `Gal(ℂ/ℝ)` acting on `ℂ`, `W^G` is a real subspace but not a complex one: `1` is fixed,
while `i • 1 = i` is moved by complex conjugation. A reading of `W^G` as an `L`-subspace fails here.
Original citation: Poonen, Rational Points on Varieties, §1.3.4.
See more: Conrad, Galois descent, Definition 2.7; fixed set V^G before Lemma 2.13.
Catalogue: nt-not-invariants-of-a-group-action. -/
theorem invariants_complex :
    (1 : ℂ) ∈ (Representation.ofDistribMulAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ).invariants ∧
      Complex.I • (1 : ℂ) ∉ (Representation.ofDistribMulAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ).invariants := by
  refine ⟨fun σ => ?_, fun h => ?_⟩
  · rw [Representation.ofDistribMulAction_apply_apply, AlgEquiv.smul_def, map_one]
  · have h1 := h Complex.conjAe
    rw [Representation.ofDistribMulAction_apply_apply, AlgEquiv.smul_def, smul_eq_mul, mul_one,
      Complex.conjAe_coe, Complex.conj_I] at h1
    have h2 := congrArg Complex.im h1
    norm_num at h2

end GroupActionInvariants
