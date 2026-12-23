import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.MatrixRepresentation
import Canon.RepresentationTheory.Lie.HarishChandraPair

/-!
# Harish-Chandra pairs of matrix groups

Let `c : K → GL_n` be a homomorphism with regular entries whose derivative is injective, for example
the inclusion of a matrix group in characteristic zero. Then `K`, acting by conjugation, and the
image `𝔨` of its Lie algebra are a Harish-Chandra pair on `𝔤𝔩_n`.
-/

noncomputable section

open HopfAlgebra LieAlgebra ComplementaryLemmas.RegularFunctions

namespace ComplementaryLemmas.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k K n : Type*} [Field k] [Group K] [Fintype n] [DecidableEq n] {S : RegularFunctions k K}
  {c : K →* Matrix n n k} {x : Matrix n n S.Ring}

/-- The action of a group of matrices on all matrices by conjugation. -/
def conj (c : K →* Matrix n n k) : Representation k K (Matrix n n k) where
  toFun κ := LinearMap.mulLeft k (c κ) ∘ₗ LinearMap.mulRight k (c κ⁻¹)
  map_one' := LinearMap.ext fun X ↦ by simp
  map_mul' κ κ' := LinearMap.ext fun X ↦ by simp [mul_assoc]

/-- The value of the conjugation action. -/
theorem conj_apply (c : K →* Matrix n n k) (κ : K) (X : Matrix n n k) :
    conj c κ X = c κ * X * c κ⁻¹ :=
  (mul_assoc _ _ _).symm

/-- A group of matrices, acting on all matrices by conjugation, as a Harish-Chandra pair: `𝔨` is the
image of the Lie algebra of the group under the derivative of the inclusion. -/
def ofMatrix (hx : ∀ κ, x.map (S.eval κ) = c κ) (h : Function.Injective (matrixDifferential hx)) :
    HarishChandraPair k (Matrix n n k) K where
  regular := S
  Ad := MonoidHom.toHomUnits (conj c)
  map_lie κ X Y := by
    have hc : c κ⁻¹ * c κ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    simp only [MonoidHom.coe_toHomUnits, conj_apply, Ring.lie_def, mul_sub, sub_mul, mul_assoc]
    simp only [← mul_assoc (c κ⁻¹) (c κ), hc, one_mul]
  lieAlgebra := (matrixDifferential hx).range
  lieEquiv := LieEquiv.ofInjective _ h
  lieEquiv_adjoint κ ξ := (matrixDifferential_adjoint hx κ ξ).trans (conj_apply c κ _).symm
  exists_hasDerivative X hX := by
    obtain ⟨ℓ, hℓ⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff k X).mp hX)
    exact ⟨ℓ, hℓ, (isAlgebraic_conj hx (conj c) (conj_apply c)).hasDerivative ℓ⟩

end ComplementaryLemmas.HarishChandraPair
