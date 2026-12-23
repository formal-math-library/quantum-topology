import Canon.Lemmas.KhovanovRozansky.InsideTensor

/-!
# Maps tensored with the identity of the part outside

The maps `1 ⊗ F` of the complexes of two marked diagrams that are one outside a disc, for the tests
of the maps assigned to movies.
-/

noncomputable section

namespace KhovanovRozansky.Test

open Supplements MatrixFactorization FurtherTheorems.TangleCobordism

open scoped TensorProduct

variable (n : ℕ) {X Y : Σ P : Diagram.PD, P.Orientation} {L : DiscMatching X Y}

/-- The map `f` of parity and cohomological degree `a` is `1 ⊗ F` for one map `F` of the parts inside
the disc, linear over the polynomials in the marks on its boundary: over these the chains of each
diagram are the tensor product of the common part outside and the part inside, and `F` passes the
part outside with its Koszul sign. -/
def IsTensorWithOutside (hL : L.MatchesOutside) (a : ZMod 2 × ZMod 2)
    (f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n) : Prop :=
  ∃! F : (sourceParts L (outsideEquiv L)).InsideChain n →ₗ[MvPolynomial (BoundaryMark L) ℚ]
      (targetParts L (outsideEquiv L) fun r r' h => (hL.2.2.1 r r' h).1).InsideChain n,
    ∀ o c v, f ((sourceParts L _).tensorEquiv n (outsideOrder L) (Finsupp.single o c ⊗ₜ v)) =
      paritySign (koszul a (∑ z, bidegree n _ (o z))) •
        (targetParts L _ fun r r' h => (hL.2.2.1 r r' h).1).tensorEquiv n (outsideOrder L)
          (Finsupp.single o c ⊗ₜ F v)

theorem isTensorWithOutside_iff (hL : L.MatchesOutside) (hn : 0 < n) {p : ZMod 2} {h : ℤ}
    {f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n} :
    IsTensorWithOutside n hL (p, (h : ZMod 2)) f ↔ IsOutsideIdentity L n p h f := by
  rw [isOutsideIdentity_iff_existsUnique (fun r r' h => (hL.2.2.1 r r' h).1) hn]
  simp only [DividedDiagram.idTensor_eq_iff]
  rfl

end KhovanovRozansky.Test

end
