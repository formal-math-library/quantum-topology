import Canon.Cluster.Scattering.MultiplierTheta
import Canon.Cluster.Scattering.PrincipalCoefficients
import Mathlib.Data.Finsupp.Basic

/-!
# Theta functions of a seed with frozen indices

For a skew-symmetric seed with the matrix `ε` and exchangeable indices `ex`, the theta functions
of Gross, Hacking, Keel and Kontsevich on `A_prin`, seen in the positive chamber, and those on
the cluster Poisson variety, which are the ones of weight zero.

## Main definitions

* `GarsideBaxter.IsThetaFunction ε ex p θ`: `θ` is the theta function `ϑ_p` on `A_prin`.
* `GarsideBaxter.IsXThetaFunction ε ex l θ`: `θ` is the theta function `ϑ_l` on the cluster
  Poisson variety.
-/

open Cluster

namespace GarsideBaxter

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- For a skew-symmetric seed, with the matrix `ε` and the exchangeable indices `ex`, the Laurent
polynomial `θ` in the variables `A i` and `t i`, the two summands, is the **theta function** of
the exponent `p` on `A_prin`: `ε` is skew-symmetric on all pairs of indices one of which is
exchangeable, there is a cluster scattering diagram with principal coefficients,
and in each of them, at every general point of the positive chamber, the theta function of `p`
has the coefficients of `θ`.  The wall of `j` has the exponent `ε j i` at `A i` and `1` at `t j`;
the entries of two frozen indices do not enter the diagram.

See more: ghkk-canonical-bases-cluster p.40
See more: ghkk-canonical-bases-cluster p.67
See more: ghkk-canonical-bases-cluster p.113
Convention: skew-symmetric seeds, multipliers 1; ε i j = -ε j i is required if i or j is exchangeable, else there is no theta function; frozen–frozen entries are arbitrary; coefficients in ℚ; θ has finite support; a general point has ℚ-independent coordinates; wall of j: ε j i at A i, 1 at t j. -/
def IsThetaFunction (ε : Matrix J J ℤ) (ex : Finset J) (p : J ⊕ J → ℤ)
    (θ : (J ⊕ J → ℤ) →₀ ℚ) : Prop :=
  let B := principalCoefficientMatrix (Matrix.of fun i (j : ex) => ε j.1 i) fun _ => 1
  (∀ i ∈ ex, ∀ j, ε i j = -ε j i) ∧
  (∃ 𝔇 : ScatteringDiagram B ℚ, 𝔇.IsClusterDiagram fun _ => 1) ∧
    ∀ 𝔇 : ScatteringDiagram B ℚ, 𝔇.IsClusterDiagram (fun _ => 1) →
      ∀ Q ∈ interior (positiveChamber (ex.map Function.Embedding.inl)), LinearIndependent ℚ Q →
        ∀ a, 𝔇.multiplierTheta (fun _ => 1) Q p a = θ a

/-- The exponent of the monomial `∏ i, X i ^ n i` pulled back to `A_prin`, where `X i` is
`t i * ∏ j, A j ^ ε i j`. -/
def principalLift (ε : Matrix J J ℤ) (n : J → ℤ) : J ⊕ J → ℤ :=
  Sum.elim (fun i => ∑ j, ε j i * n j) n

/-- For a skew-symmetric seed, with the matrix `ε` and the exchangeable indices `ex`, the Laurent
polynomial `θ` in the variables `X i` is the **theta function** of `l` on the cluster Poisson
variety: pulled back along `X i = t i * ∏ j, A j ^ ε i j` it is the theta function of the
pullback of `X ^ l`.

See more: ghkk-canonical-bases-cluster p.72
See more: goncharov-shen-donaldson-thomas-trasnsformations p.36
Convention: functions on the Poisson variety are those of weight zero on A_prin, it being the quotient by the torus; l is read in this seed's coordinates as a point of A(ℤ^t), ℤ with min as sum; frozen–frozen entries, free in the seed, are those chosen for the lift p* and do not change θ. -/
def IsXThetaFunction (ε : Matrix J J ℤ) (ex : Finset J) (l : J → ℤ) (θ : (J → ℤ) →₀ ℚ) : Prop :=
  IsThetaFunction ε ex (principalLift ε l) (θ.mapDomain (principalLift ε))

end GarsideBaxter
