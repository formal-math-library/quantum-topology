/-
The correction of the weight of a composite of weighted bordisms is a Maslov index.
-/
import Canon.Export.TQFT.BoundaryRelation
import Canon.Bordism.Extended

/-!
# The gluing anomaly of weighted bordisms
-/

open scoped Manifold ContDiff
open AlgebraicTopology

noncomputable section

namespace Export

/-- **Gluing anomaly of weighted bordisms.**  Let `S`, `T`, `U` be closed oriented surfaces with
Lagrangian subspaces `L_S`, `L_T`, `L_U`, and let `M` from `S` to `T` and `N` from `T` to `U` be
bordisms with weights.  Each of the three surfaces has one and only one intersection form, and
for these three forms the following holds.  The relations determined by `M` and `N`
are Lagrangian relations; the image of `L_S` under that of `M`, the subspace `L_T`, and the
preimage of `L_U` under that of `N` are Lagrangian subspaces for the form of `T`; `M` and `N`
have a composite along `T`; and for every composite `X` the correction term, the sum of the two
weights minus the weight of `X`, is the Maslov index of these three subspaces in this order.

Catalogue: qt-thm-w-export-gluingdefect-eq
Convention: first real homology is replaced by the Poincaré dual first real cohomology, with the cup product form; the composite is a relation between representatives, and its weight is the sum of the weights minus the correction term. -/
theorem gluingDefect_eq {S T U : BordismB.ExtendedSurface}
    (M : BordismB.ExtendedBordismB S T) (N : BordismB.ExtendedBordismB T U) :
    ∃ (βS : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1))
      (βT : LinearMap.BilinForm ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1))
      (βU : LinearMap.BilinForm ℝ (singularCohomologyB ℝ U.surface.carrier ℝ 1)),
      (∀ β, S.surface.IsCupPairing (p := 1) (q := 1) ℝ β ↔ β = βS) ∧
      (∀ β, T.surface.IsCupPairing (p := 1) (q := 1) ℝ β ↔ β = βT) ∧
      (∀ β, U.surface.IsCupPairing (p := 1) (q := 1) ℝ β ↔ β = βU) ∧
      IsLagrangianRelation βS βT (boundaryRelation M.toBordismB) ∧
      IsLagrangianRelation βT βU (boundaryRelation N.toBordismB) ∧
      βT.IsLagrangianB (relationImage (boundaryRelation M.toBordismB) S.lagrangian) ∧
      βT.IsLagrangianB T.lagrangian ∧
      βT.IsLagrangianB (relationPreimage (boundaryRelation N.toBordismB) U.lagrangian) ∧
      (∃ (X : BordismB.ExtendedBordismB S U)
        (j₁ : M.toBordismB.carrier → X.toBordismB.carrier)
        (j₂ : N.toBordismB.carrier → X.toBordismB.carrier), M.IsGluing N X j₁ j₂) ∧
      ∀ (X : BordismB.ExtendedBordismB S U) (j₁ : M.toBordismB.carrier → X.toBordismB.carrier)
        (j₂ : N.toBordismB.carrier → X.toBordismB.carrier), M.IsGluing N X j₁ j₂ →
        M.weight + N.weight - X.weight =
          βT.maslovIndexB (relationImage (boundaryRelation M.toBordismB) S.lagrangian)
            T.lagrangian (relationPreimage (boundaryRelation N.toBordismB) U.lagrangian) := sorry

end Export

end
