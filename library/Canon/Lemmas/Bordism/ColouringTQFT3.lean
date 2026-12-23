/-
The colouring theory as a unitary topological quantum field theory in three dimensions.
-/
import Canon.Bordism.UnitaryTQFT3
import Canon.Lemmas.Bordism.ColouringVectors3

/-!
# The colouring theory as a unitary theory in three dimensions

For `n` colours the space of a closed oriented surface `Σ` is the Euclidean space on the
colourings of `Σ`, and the vector of a 3-manifold with boundary `Σ` counts its colourings with a
given restriction to `Σ`.  All numbers are exact, so every phase is `1`.

## Main definitions

* `BordismB.UnitaryTQFT3.colouring n`: this theory.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped TensorProduct Manifold ContDiff

noncomputable section

namespace BordismB

open ClosedOrientedManifold Colouring ColouringSurface

/-- Equal vectors differ by the phase `1`. -/
theorem EqUpToPhase.of_eq {V : Type*} [AddCommMonoid V] [Module ℂ V] {x y : V} (h : x = y) :
    EqUpToPhase x y :=
  ⟨1, norm_one, by rw [h, one_smul]⟩

open ColouringTQFT3

/-- The pairing of the colouring theory is the sum of the products of the coordinates. -/
theorem innerₛₗ_comp_conjIso (n : ℕ) (M : ClosedOrientedManifold 2) :
    (innerₛₗ ℂ).comp (conjIso n M).toLinearEquiv.toLinearMap = form n M := by
  refine LinearMap.ext fun (x : EuclideanSpace ℂ (LocallyConstant M.carrier (Fin n))) =>
    LinearMap.ext fun (y : EuclideanSpace ℂ (LocallyConstant M.reverse.carrier (Fin n))) => ?_
  refine (PiLp.inner_apply (conjVector n M x) y).trans (Finset.sum_congr rfl fun c _ => ?_)
  rw [RCLike.inner_apply, mul_comm]
  exact congrArg (· * y c) (Complex.conj_conj (x c))

namespace UnitaryTQFT3

/-- The colouring theory with `n` colours, a unitary topological quantum field theory in three
dimensions: the space of a surface is the Euclidean space on its colourings. -/
def colouring (n : ℕ) : UnitaryTQFT3 where
  H M := EuclideanSpace ℂ (LocallyConstant M.carrier (Fin n))
  unit := unitIso n
  vec s := vector n s
  U f _ := reindex n f
  tensor M N := tensorEquiv n M N
  conj M := conjIso n M
  inner_tensor M N x x' y y' := inner_tensorEquiv M N x x' y y'
  U_trans f _ g _ := .of_eq (funext fun x => reindex_trans f g x)
  U_sumCongr f _ g _ := .of_eq (funext fun p => reindex_sumCongr f g p.1 p.2)
  U_sumComm M N := .of_eq (funext fun p => reindex_sumComm M N p.1 p.2)
  U_sumAssoc M N P := .of_eq (funext fun p => reindex_sumAssoc M N P p.1 p.2.1 p.2.2)
  U_sumEmpty M := .of_eq (funext fun p => reindex_sumEmpty M p.1 p.2)
  conj_U _ _ := .of_eq rfl
  conj_conj M := .of_eq (funext fun x => conjVector_conjVector M x)
  conj_tensor M N := .of_eq (funext fun p => conjVector_tensorEquiv M N p.1 p.2)
  U_vec f _ S₁ S₂ ψ _ h := .of_eq (reindex_vector_mk f S₁ S₂ ψ h)
  vec_empty := .of_eq unitIso_vector_id
  vec_sum s t := .of_eq (vector_sum s t)
  vec_opposite s := .of_eq (vector_opposite s)
  vec_glue s₁ s₂ := .of_eq (unitIso_vector_comp_reverse s₁ s₂)
  vec_cylinder _ := .of_eq (funext fun p => inner_vector_bendIn p.1 p.2)
  vec_glueAlong {M₁ M₂ M₃} s₁ s₂ := .of_eq (by
    rw [innerₛₗ_comp_conjIso]
    exact vector_glueAlong s₁ s₂)

end UnitaryTQFT3

end BordismB

end
