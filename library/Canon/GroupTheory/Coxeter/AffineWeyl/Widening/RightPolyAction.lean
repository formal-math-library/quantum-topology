import Canon.GroupTheory.Coxeter.AffineWeyl

noncomputable section

namespace AffineWeyl.Widening.RightPolyAction

open TensorProduct CoxeterMatrix.Realization

local notation "𝓡" => SymmetricAlgebra (ZMod 3) (Module.Dual (ZMod 3) (ZMod 3))

/-- The standard Coxeter system of type `A₁` (one simple reflection).
See more: Soergel, *Kazhdan–Lusztig-Polynome und unzerlegbare Bimoduln über Polynomringen*,
Notation 3.3.

Catalogue: rt-not-exponential-notation-right-w-action-r-element-1-y. -/
abbrev csA1 : CoxeterSystem (CoxeterMatrix.A 1) (CoxeterMatrix.A 1).Group :=
  (CoxeterMatrix.A 1).toCoxeterSystem

/-- The root `α = 2 · id ∈ 𝔥^*` for `𝔥 = 𝔽₃`.
See more: Soergel, *Kazhdan–Lusztig-Polynome und unzerlegbare Bimoduln über Polynomringen*,
Notation 3.3.

Catalogue: rt-not-exponential-notation-right-w-action-r-element-1-y. -/
def rootF3 : Module.Dual (ZMod 3) (ZMod 3) := (2 : ZMod 3) • LinearMap.id

/-- The value `α(v) = 2 v`.
See more: Soergel, *Kazhdan–Lusztig-Polynome und unzerlegbare Bimoduln über Polynomringen*,
Notation 3.3.

Catalogue: rt-not-exponential-notation-right-w-action-r-element-1-y. -/
theorem rootF3_apply (v : ZMod 3) : rootF3 v = 2 * v := rfl

/-- The realization of `A₁` over `𝔽₃` on `𝔥 = 𝔽₃`: `α^∨ = 1`, `α = 2 · id`.
See more: Soergel, *Kazhdan–Lusztig-Polynome und unzerlegbare Bimoduln über Polynomringen*,
Notation 3.3.

Catalogue: rt-not-exponential-notation-right-w-action-r-element-1-y. -/
def realF3 : (CoxeterMatrix.A 1).Realization (ZMod 3) (ZMod 3) where
  coroot _ := 1
  root _ := rootF3
  root_coroot _ := by rw [rootF3_apply, mul_one]
  isLiftable i i' := by
    have hii : i = i' := Subsingleton.elim _ _
    subst hii
    rw [CoxeterMatrix.diagonal, pow_one]
    refine LinearMap.ext fun v ↦ ?_
    exact Module.involutive_preReflection (by rw [rootF3_apply, mul_one]) v
  twoColorQuantum_eq_zero s t hst := (hst (Subsingleton.elim _ _)).elim

/-- The source's assumption fails: the field `𝔽₃` is not infinite.
See more: Soergel, *Kazhdan–Lusztig-Polynome und unzerlegbare Bimoduln über Polynomringen*,
Notation 3.3.
Catalogue: rt-not-exponential-notation-right-w-action-r-element-1-y. -/
theorem not_infinite_F3 : ¬ Infinite (ZMod 3) :=
  not_infinite_iff_finite.mpr inferInstance

/-- The left action of `s` on `α ∈ R`: `s(α) = -α`.
See more: Soergel, *Kazhdan–Lusztig-Polynome und unzerlegbare Bimoduln über Polynomringen*,
Notation 3.3.

Catalogue: rt-not-exponential-notation-right-w-action-r-element-1-y. -/
theorem polyAction_simple_root :
    realF3.polyAction csA1 (csA1.simple 0) (SymmetricAlgebra.ι (ZMod 3) _ rootF3) =
      -SymmetricAlgebra.ι (ZMod 3) _ rootF3 := by
  simp only [polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
    CoxeterSystem.inv_simple, representation_simple]
  rw [← map_neg]
  congr 1
  refine LinearMap.ext fun v ↦ ?_
  rw [LinearMap.dualMap_apply, Module.preReflection_apply, LinearMap.neg_apply]
  show rootF3 (v - rootF3 v • 1) = -rootF3 v
  simp only [rootF3_apply, smul_eq_mul]
  ring

/-- The declaration evaluated at `s = s⁻¹` over `𝔽₃`: `α^s = s(α) = -α`.
See more: Soergel, *Kazhdan–Lusztig-Polynome und unzerlegbare Bimoduln über Polynomringen*,
Notation 3.3.
Catalogue: rt-not-exponential-notation-right-w-action-r-element-1-y. -/
theorem rightPolyAction_simple_root :
    realF3.rightPolyAction csA1 (csA1.simple 0) (SymmetricAlgebra.ι (ZMod 3) _ rootF3) =
      -SymmetricAlgebra.ι (ZMod 3) _ rootF3 := by
  rw [rightPolyAction, CoxeterSystem.inv_simple]
  exact polyAction_simple_root

/-- The declaration evaluated over the finite field `𝔽₃`: `(1 ⊗ α) · 1_s = -α` in `R_s`.
See more: Soergel, *Kazhdan–Lusztig-Polynome und unzerlegbare Bimoduln über Polynomringen*,
Notation 3.3.
Catalogue: rt-not-exponential-notation-right-w-action-r-element-1-y. -/
theorem tmul_smul_standardBimoduleOne_simple :
    (((1 : 𝓡) ⊗ₜ[ZMod 3] SymmetricAlgebra.ι (ZMod 3) _ rootF3) •
        realF3.standardBimoduleOne csA1 (csA1.simple 0) :
        realF3.StandardBimodule csA1 (csA1.simple 0)) =
      (-SymmetricAlgebra.ι (ZMod 3) _ rootF3 : 𝓡) := by
  change Algebra.TensorProduct.productMap (AlgHom.id (ZMod 3) 𝓡)
      (realF3.polyAction csA1 (csA1.simple 0))
      ((1 : 𝓡) ⊗ₜ SymmetricAlgebra.ι (ZMod 3) _ rootF3) * 1 = _
  rw [Algebra.TensorProduct.productMap_apply_tmul, polyAction_simple_root]
  simp

end AffineWeyl.Widening.RightPolyAction
