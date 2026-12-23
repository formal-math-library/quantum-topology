/-
The cluster variables of the quiver of the once punctured disc.
-/
import Canon.Cluster.CoordinateSequence
import Canon.QuantumGroup.ClusterRealisation
import Canon.Skein.QuantumTorus.FractionField

/-!
# Cluster variables of the `D_n`-quiver

The vertices of the `D_n`-quiver are the variables of a first cluster, which generate the quantum
torus `D_n`.  Quantum mutations give further clusters, whose variables lie in the skew field of
fractions of `D_n`.

## Main definition

* `FurtherTheorems.SchraderShapiro.clusterVariable v ks a`: the variable at the vertex `a` in the
  cluster obtained by the mutations `ks`.
-/

namespace FurtherTheorems.SchraderShapiro

open Cluster QuantumGroup.ClusterRealisation Skein

/-- The quantum cluster `X`-variable at the vertex `a` in the cluster that is obtained from the
initial one, that of the `D_n`-quiver, by mutating at the vertices `ks = [k₁, …, k_N]`, first at
`k₁` and last at `k_N`.  It is an element of the skew field of fractions of the quantum torus `D_n`;
the variables of the initial cluster are the generators `X b` of `D_n`, and
`X b X c = q ^ (2 ε c b) X c X b` for the exchange matrix `ε` of the quiver and `q = v ^ 2`.

See more: schrader-shapiro-cluster-realization-u p.13; schrader-shapiro-cluster-realization-u p.5
Convention: an element `x` of `D_n` is the fraction `x /ₒ 1`; only unfrozen vertices are mutated on p.5, and at the others the same formulas are used by default, with `ε k i` rounded down. -/
noncomputable def clusterVariable {k : Type*} [Field k] (v : kˣ) {n : ℕ} (ks : List (DiscVertex n))
    (a : DiscVertex n) : QuantumTorus.FractionField k v (quiverForm (discMatrix n)) :=
  coordinatesAlong (algebraMap k _ ((v ^ 2 : kˣ) : k)) (fun b c => (discMatrix n c b : ℚ) / 2)
    (fun b => DiscTorus.monomial v (Pi.single b 1) /ₒ 1) ks a

end FurtherTheorems.SchraderShapiro
