/-
`GL₃` as a pinned split reductive group.
-/
import Canon.Lemmas.AlgebraicGroup.GLThree.BigCell
import Canon.Lemmas.AlgebraicGroup.GLThree.Coroot
import Canon.Lemmas.AlgebraicGroup.GLThree.RootHom
import Canon.Lemmas.AlgebraicGroup.GLThree.TorusSurjective

/-!
# `GL₃` as a pinned split reductive group

The group `GL₃` over a domain `k`, given by its Hopf algebra `k[GL₃]`, is a split reductive group
(`HopfAlgebra.SplitReductiveGroup`) with the diagonal torus and the root datum
`RootPairingExamples.gl3` of type `A₂`: `gl3Split`. Its standard pinning `gl3Pinning` has the
base `{α, β} = {e₁ - e₂, e₂ - e₃}` of the upper triangular Borel subgroup and the one-parameter
subgroups `x_α(y) = 1 + y E₁₂`, `x_β(y) = 1 + y E₂₃`.
-/

noncomputable section

open HopfAlgebra TensorProduct RootPairingExamples

namespace HopfAlgebra.GLThree

variable {k : Type} [CommRing k]

/-- The one-parameter subgroup of the root with the index `gl3.reflectionPerm r r` is a root
homomorphism for the root `-r`. -/
theorem isRootHom_neg_gl3 (r : Fin 6) :
    IsRootHom (torusGL3 k : GL3 k →ₐ[k] AddMonoidAlgebra k XG) (-gl3.root r)
      (rootHomGL3 k (gl3.reflectionPerm r r)) := by
  have h := isRootHom_gl3 (k := k) (gl3.reflectionPerm r r)
  rwa [show gl3.root (gl3.reflectionPerm r r) = -gl3.root r by fin_cases r <;> decide] at h

/-- The root subgroups of a root `r` of `GL₃` and of `-r` are matched as the upper and lower
unipotent subgroups of `SL₂` are: `x_r(T) x_{-r}(-T⁻¹) x_r(T) = r^∨(T) · x_r(1) x_{-r}(-1) x_r(1)`
over the Laurent polynomials in `T`. -/
theorem matched_gl3 (r : Fin 6) :
    rootPoint (rootHomGL3 k r) (universalUnit k : LaurentPolynomial k) *
        rootPoint (rootHomGL3 k (gl3.reflectionPerm r r))
          (-(↑(universalUnit k)⁻¹ : LaurentPolynomial k)) *
        rootPoint (rootHomGL3 k r) (universalUnit k : LaurentPolynomial k) =
      torusPoint (torusGL3 k : GL3 k →ₐ[k] AddMonoidAlgebra k XG)
          (cocharacterPoint (gl3.coroot' r) (universalUnit k)) *
        (rootPoint (rootHomGL3 k r) (1 : LaurentPolynomial k) *
          rootPoint (rootHomGL3 k (gl3.reflectionPerm r r)) (-1 : LaurentPolynomial k) *
          rootPoint (rootHomGL3 k r) (1 : LaurentPolynomial k)) :=
  mul_inv_eq_iff_eq_mul.mp (coroot_gl3 r)

/-- The negatives of the simple roots `α`, `β` of `GL₃` have the indices `3` and `4`. -/
theorem gl3_reflectionPerm_self (r : Fin 6) : gl3.reflectionPerm r r = r + 3 := by
  fin_cases r <;> rfl

variable [IsDomain k]

/-- `GL₃` over a domain is split reductive, with the diagonal torus and the root datum of
`GL₃`. -/
def gl3Split : SplitReductiveGroup k (GL3 k) (Fin 6) XG XG where
  rootDatum := gl3
  torus := torusGL3 k
  torus_surjective := torus_surjective
  exists_rootHom := ⟨rootHomGL3 k, isRootHom_gl3, coroot_gl3, gl3Base, [3, 4, 5], [0, 1, 2],
    by decide, by decide,
    fun i => by rw [gl3_isPos_iff]; revert i; decide,
    fun i => by rw [gl3_isPos_iff]; revert i; decide, bigCell_isDense⟩

/-- The root datum of `gl3Split` is `RootPairingExamples.gl3`. -/
theorem gl3Split_rootDatum : (gl3Split (k := k)).rootDatum = gl3 := rfl

/-- The torus of `gl3Split` is the diagonal torus. -/
theorem gl3Split_torus : (gl3Split (k := k)).torus = torusGL3 k := rfl

/-- The root datum of `GL₃` is reduced. -/
instance gl3Split_isReduced : (gl3Split (k := k)).rootDatum.IsReduced := gl3_isReduced

/-- The standard pinning of `GL₃`: the upper triangular Borel subgroup with
`x_α(y) = 1 + y E₁₂` and `x_β(y) = 1 + y E₂₃`. -/
def gl3Pinning : (gl3Split (k := k)).Pinning where
  base := gl3Base
  rootHom i := rootHomGL3 k i
  isRootHom i := isRootHom_gl3 i

/-- The base of the standard pinning of `GL₃` is `RootPairingExamples.gl3Base`. -/
theorem gl3Pinning_base : (gl3Pinning (k := k)).base = gl3Base := rfl

/-- The one-parameter subgroups of the standard pinning of `GL₃`. -/
theorem gl3Pinning_rootHom (i : (gl3Pinning (k := k)).base.support) :
    (gl3Pinning (k := k)).rootHom i = rootHomGL3 k i := rfl

end HopfAlgebra.GLThree
