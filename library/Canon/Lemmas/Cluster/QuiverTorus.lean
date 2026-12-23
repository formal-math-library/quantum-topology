import Canon.Cluster.TriangulationQuiver
import Canon.Lemmas.Skein.QuantumTorus

/-!
# The quantum torus of a quiver

The quantum torus of the form of a skew-symmetric exchange matrix `W` has the relations of a quantum
cluster algebra: its generators `X u` and `X w` commute up to the power `W u w` of `q`.
-/

open Skein.QuantumTorus

namespace Cluster

/-- In the quantum torus of the quiver with the exchange matrix `W` the generators satisfy
`X u X w = q ^ (W u w) X w X u` for `q = v ^ 2`. -/
theorem e_single_mul_e_single {R : Type*} [CommRing R] (v : Rˣ) {I : Type*} [Fintype I]
    [DecidableEq I] {W : Matrix I I ℤ} (hW : W.transpose = -W) (u w : I) :
    e v (quiverForm W) (Pi.single u 1) * e v (quiverForm W) (Pi.single w 1) =
      (((v ^ 2) ^ W u w : Rˣ) : R) •
        (e v (quiverForm W) (Pi.single w 1) * e v (quiverForm W) (Pi.single u 1)) := by
  have h (a b : I) : quiverForm W (Pi.single a 1) (Pi.single b 1) = W a b := by
    simp [quiverForm, TorusModel.form]
  have hs : W w u = -W u w := congrFun (congrFun hW u) w
  rw [e_mul_e_comm, h, h, hs, sub_neg_eq_add, ← two_mul, zpow_mul, zpow_ofNat]

end Cluster
