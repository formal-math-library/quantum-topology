import Canon.Cluster.CoordinateSeed
import Canon.Cluster.Scattering.MiddleAlgebra
import Canon.FurtherTheorems.ThetaBases
import Canon.FurtherTheorems.ThetaBases.ClusterComplex

/-!
# Theta functions of global monomials

The theorem of Gross, Hacking, Keel and Kontsevich that the g-vectors of the global monomials on a
cluster variety have theta functions with finitely many terms, and that these theta functions are
the global monomials.
-/

namespace FurtherTheorems.ThetaBases

open Cluster MvPolynomial

/-- **The theta functions of global monomials.** Let `s` be fixed data with an initial seed, the
multipliers `d` and the exchangeable indices `ex`, and let `ε` be its exchange matrix, with any
integers at the pairs of frozen indices, which is a choice of the map `p*`. There is a cluster
scattering diagram with principal coefficients over the field `k` of characteristic `0`. For each of
them let `V` be one of the cluster varieties `A_prin`, `A` and `X`, and let `q` be the g-vector of a
global monomial `f` on `V`; on `A` these are the cluster monomials. Then only finitely many broken
lines with the initial exponent `q` end at any point `Q` inside a chamber of the cluster complex. So
`q` lies in the set `Θ` of `V`, and `ν(ϑ_q)` is exactly `f`: at the general points of the positive
chamber the theta function of `q` is a Laurent polynomial in the coordinates `A i` and `t i` of the
initial torus of `A_prin`, and it is equal to `f` on `A_prin`, on the part `A` where the `t i` are
`1`, and on the quotient `X` with the coordinates `t i` at `A = 1`.

A tropical point `q` of the dual of `A` is the class of the point `(q, 0)` of the dual of `A_prin`,
and those of the dual of `X` are points of the dual of `A_prin`; broken lines and `Θ` for `A` and
`X` are defined through these points, and the chambers of `A_prin` lie over those of `A`.

Catalogue: qt-thm-w-part-cluster-positivity-theta-bases-1
See more: ghkk-canonical-bases-cluster p.67
Convention: `Q` is any point inside a chamber of the cluster complex, generic or not, as Definition 7.2 and Theorem 7.5 of the source have it; at generic points outside of the complex infinitely many broken lines can end, as for the quiver with two vertices and three arrows. -/
theorem thetaFunction_eq_globalMonomial {k : Type*} [Field k] [CharZero k] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (s : CoordinateSeed ι) (d : ι → ℕ+) (hd : ∀ i, s.d i = (d i : ℕ))
    {ex : Finset ι} (hex : ∀ i, i ∈ ex ↔ i ∉ s.frozen) (ε : Matrix ι ι ℤ)
    (hε : ∀ i j, i ∉ s.frozen ∨ j ∉ s.frozen → (ε i j : ℚ) = s.ε i j) :
    let dd : ι ⊕ ι → ℕ+ := Sum.elim d d
    let B := principalCoefficientMatrix (Matrix.of fun i (j : ex) => dualBasisPoint d (ε j) i) d
    let x : ι → FractionRing (MvPolynomial ι k) := fun i =>
      algebraMap (MvPolynomial ι k) _ (X i)
    let z : ι ⊕ ι → FractionRing (MvPolynomial (ι ⊕ ι) k) := fun i =>
      algebraMap (MvPolynomial (ι ⊕ ι) k) _ (X i)
    (∃ 𝔇 : ScatteringDiagram B k, 𝔇.IsClusterDiagram dd) ∧
    ∀ (𝔇 : ScatteringDiagram B k) (h : 𝔇.IsClusterDiagram dd),
      let FinitelyMany : (ι ⊕ ι → ℤ) → Prop := fun q => ∀ (ks : List ex) (Q : ι ⊕ ι → ℝ),
        Q ∘ Sum.inl ∈ interior (fockGoncharovChamber ε ks) →
          Finite (MultiplierBrokenLine 𝔇 dd (dualBasisPoint dd q) Q)
      let ϑ : (ι ⊕ ι → ℝ) → (ι ⊕ ι → ℤ) → (ι ⊕ ι → ℤ) → k := fun Q q a =>
        𝔇.multiplierTheta dd Q (dualBasisPoint dd q) (dualBasisPoint dd a)
      let C : Set (ι ⊕ ι → ℝ) :=
        {Q ∈ interior (positiveChamber (ex.map Function.Embedding.inl)) | LinearIndependent ℚ Q}
      (∀ q f, IsPrincipalClusterMonomial ε ex q f → FinitelyMany q ∧
        dualBasisPoint dd q ∈ 𝔇.thetaIndexSet h ∧ ∃ θ : (ι ⊕ ι → ℤ) →₀ k, (∀ Q ∈ C, ϑ Q q = θ) ∧
          f = θ.sum fun a c => algebraMap k _ c * ∏ i, z i ^ a i) ∧
      (∀ (ks : List ex) q f, IsClusterMonomial ε ks q f → FinitelyMany (Sum.elim q 0) ∧
        dualBasisPoint dd (Sum.elim q 0) ∈ 𝔇.thetaIndexSet h ∧
          ∃ θ : (ι ⊕ ι → ℤ) →₀ k, (∀ Q ∈ C, ϑ Q (Sum.elim q 0) = θ) ∧
            f = θ.sum fun a c => algebraMap k _ c * ∏ i, x i ^ a (.inl i)) ∧
      (∀ q f, IsXGlobalMonomial ε ex q f → FinitelyMany q ∧
        dualBasisPoint dd q ∈ 𝔇.thetaIndexSet h ∧ ∃ θ : (ι ⊕ ι → ℤ) →₀ k, (∀ Q ∈ C, ϑ Q q = θ) ∧
          f = θ.sum fun a c => algebraMap k _ c * ∏ i, x i ^ a (.inr i)) := sorry

end FurtherTheorems.ThetaBases
