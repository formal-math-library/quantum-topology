/-
The quantum Frobenius map of a quiver into the algebra of quantum differential operators.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Vertex
import Canon.QuantumGroup.QuantumQuiver.Framed
import Mathlib.Data.Complex.Basic

/-!
# The quantum Frobenius map into `D_q(Mat(Q, d))`

Let `q` be a primitive root of unity of odd order `ℓ > 1`.  The quantum Frobenius map is the central
embedding of the polynomial ring `O(M_fr(Q, d))` into `D_q(Mat(Q, d))` by `ℓ`-th powers, equivariant
for the quantum change of basis at the vertices.

## Main definitions

* `FurtherTheorems.QuiverCentre.IsBasisChange f g T T'`: the homomorphism `g` is `f` after the quantum
  change of basis `T`.
* `FurtherTheorems.QuiverCentre.IsFrobeniusMap ℓ Fr`: the map `Fr` from `O(M_fr(Q, d))` to
  `D_q(Mat(Q, d))` is the quantum Frobenius map.
-/

open QuantumGroup QuantumGroup.QuiverFrobenius

namespace FurtherTheorems.QuiverCentre

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}
  {q : ℂˣ}

/-- The homomorphism `g` is `f` after the **quantum change of basis** `T` at the vertices.  The
matrices `T v`, with inverses `T' v`, satisfy the relations `R T₂ T₁ = T₁ T₂ R` of the coordinates
of the quantum group `GL_d`, and their entries commute with the image of `f`.  The matrix `X` of an
arrow from `v` to `w` goes to `T_v f(X) T_w⁻¹`. -/
def IsBasisChange {B : Type} [Ring B] [Algebra ℂ B] (f g : QuantumQuiverAlgebra q Q d →ₐ[ℂ] B)
    (T T' : ∀ v, Matrix (Fin (d v)) (Fin (d v)) B) : Prop :=
  (∀ v, T v * T' v = 1 ∧ T' v * T v = 1) ∧
    (∀ v w, vertexRMatrix q d v w * legTwo (d v) (T w) * legOne (T v) (d w) =
      legOne (T v) (d w) * legTwo (d v) (T w) * vertexRMatrix q d v w) ∧
    (∀ a v i j, Commute (f a) (T v i j)) ∧
    ∀ x, (QuantumQuiverAlgebra.gen q Q d x).map g =
      T (Q.doubledSource x) * (QuantumQuiverAlgebra.gen q Q d x).map f * T' (Q.doubledTarget x)

/-- The homomorphism `Fr` is the **quantum Frobenius map** from `O(M_fr(Q, d))` to
`D_q(Mat(Q, d))`, for a primitive root of unity `q` of odd order `ℓ > 1`: the central equivariant
embedding by `ℓ`-th powers.  The coordinates of an arrow between different vertices go to the `ℓ`-th
powers of the generators, and so do those in the last row of the matrix of a loop.  The other rows
of a loop are then given by equivariance.

See more: ganev-jordan-safronov p.51
See more: ganev-jordan-safronov p.22
Convention: equivariance for `U_q^L(gl_d)` is put in the dual form, for the coordinates `t_ij` of the quantum group `GL_d`, on which quantum Frobenius is `t_ij ↦ t_ij ^ ℓ`; any unit `q` and any `ℓ` are allowed. -/
structure IsFrobeniusMap (ℓ : ℕ)
    (Fr : QuiverCoordinateRing ℂ Q d →ₐ[ℂ] QuantumQuiverAlgebra q Q d) : Prop where
  /-- The coordinates of an arrow between different vertices go to `ℓ`-th powers. -/
  arrow : ∀ x, Q.doubledSource x ≠ Q.doubledTarget x → ∀ i j,
    Fr (QuiverCoordinateRing.gen ℂ Q d x i j) = QuantumQuiverAlgebra.gen q Q d x i j ^ ℓ
  /-- The coordinates in the last row of the matrix of a loop go to `ℓ`-th powers. -/
  loop : ∀ x, Q.doubledSource x = Q.doubledTarget x → ∀ i, IsTop i → ∀ j,
    Fr (QuiverCoordinateRing.gen ℂ Q d x i j) = QuantumQuiverAlgebra.gen q Q d x i j ^ ℓ
  injective : Function.Injective Fr
  central : ∀ f, Fr f ∈ Subalgebra.center ℂ (QuantumQuiverAlgebra q Q d)
  /-- A quantum change of basis `T` acts on the image by the matrices of the `t_ij ^ ℓ`. -/
  equivariant : ∀ {B : Type} [Ring B] [Algebra ℂ B] {f g : QuantumQuiverAlgebra q Q d →ₐ[ℂ] B}
    {T T' : ∀ v, Matrix (Fin (d v)) (Fin (d v)) B}, IsBasisChange f g T T' → ∀ x,
    (QuiverCoordinateRing.gen ℂ Q d x).map (g.comp Fr) =
      (T (Q.doubledSource x)).map (· ^ ℓ) * (QuiverCoordinateRing.gen ℂ Q d x).map (f.comp Fr) *
        (T' (Q.doubledTarget x)).map (· ^ ℓ)

end FurtherTheorems.QuiverCentre
