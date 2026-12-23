/-
The de Rham differential of the composite fields of BF-like theories.
-/
import Canon.FieldTheory.BVBFV.CompositeFields
import Canon.FieldTheory.BVBFV.GradedLinearMap
import Canon.FieldTheory.BVBFV.PolarisedManifold
import Canon.Lemmas.Manifold.DifferentialForm.Local

/-!
# The de Rham differential of composite fields

The boundary operator of a BF-like theory acts by the de Rham differential on the composite boundary
fields, a linear vector field of degree one on the space of these fields.

## Main definitions

* `FieldTheoryResults.BVBFV.deRhamField`: this vector field.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {n : ℕ}

/-- The linear map `α ↦ (-1) ^ r dα` on the forms on a closed part of the boundary. -/
def signedDeriv {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] {s : Set N} (hs : IsClosed s) (r : ℤ) (q : ℕ) :
    sideForms n N s q →ₗ[ℝ] sideForms n N s (q + 1) :=
  ((r.negOnePow : ℤˣ) : ℤ) •
    { toFun := fun α => ⟨Manifold.extDeriv (𝓡 n) α.1, α.2.1.extDeriv, fun y hy => by
        rw [Manifold.extDeriv_congr_of_eqOn hs.isOpen_compl
          (η' := (0 : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ)) α.2.2 hy]
        exact congrFun (map_zero (Manifold.extDerivLinear (𝓡 n) N q)) y⟩
      map_add' := fun α β => Subtype.ext (Manifold.extDeriv_add α.2.1 β.2.1)
      map_smul' := fun c α => Subtype.ext (Manifold.extDeriv_smul c α.1) }

/-- The de Rham differential of the composite fields as a linear vector field on them: a form `α`
with a parameter of degree `r` on its left goes to `(-1) ^ r dα`.  Residual fields are constants. -/
def deRhamField (P : PolarisedManifold n) (ι ρ : Type) (deg : ρ → ℕ) :
    GradedLinearMap (compositeSpace n P.N ι ρ P.aPart deg) (compositeSpace n P.N ι ρ P.aPart deg)
      (-1) where
  toFun
    | Sum.inl _ => 0
    | Sum.inr (inA, I, q) =>
        toDegreePart (W := compositeSpace n P.N ι ρ P.aPart deg) (Sum.inr (inA, I, q + 1))
          (by simp only [compositeSpace]; push_cast; ring)
          (signedDeriv (s := bif inA then P.aPart else P.aPartᶜ)
            (by cases inA; exacts [P.isClopen_aPart.2.isClosed_compl, P.isClopen_aPart.1])
            (compositeDegree n inA I.1.length - q) q)

end FieldTheoryResults.BVBFV
