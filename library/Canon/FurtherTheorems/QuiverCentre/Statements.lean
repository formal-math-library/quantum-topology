/-
The centre and the Azumaya locus of the quantum differential operators on a quiver: statements.
-/
import Canon.FurtherTheorems.QuiverCentre
import Canon.QuantumGroup.QuantumQuiver.BigCell
import Canon.QuantumGroup.QuantumQuiver.FrobeniusEmbedding
import Canon.QuantumGroup.QuantumQuiver.MomentMap
import Mathlib.Algebra.Azumaya.Defs
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Spectrum.Prime.Basic

/-!
# The algebra `D_q(Mat(Q, d))` at a root of unity of odd order: statements

The algebra of quantum differential operators on the representations of a quiver is finite over its
centre, which quantum Frobenius identifies with the functions on the classical framed
representations, and it is Azumaya over the big cell (Ganev–Jordan–Safronov, Theorem 5.35).

* `FurtherTheorems.QuiverCentre.range_frobenius_eq_center`: the centre.
* `FurtherTheorems.QuiverCentre.isAzumaya_bigCell`: the Azumaya property.
-/

open QuantumGroup
open scoped TensorProduct

namespace FurtherTheorems.QuiverCentre

/-- **The centre of `D_q(Mat(Q, d))` is the Frobenius image of `O(M_fr(Q, d))`.**  Let `q` be a
primitive root of unity of odd order `ℓ > 1` and `Q` a finite quiver with dimension vector `d`.
Here `M_fr(Q, d)` is the whole product of matrix spaces over the doubled arrows, with the polynomial
ring `O(M_fr(Q, d))`, and `D_q(Mat(Q, d))` the algebra before the localisation `D_q(Mat(Q, d))°`.
This algebra is a finitely generated module over its centre.  The quantum Frobenius map `Fr`, an
embedding of `O(M_fr(Q, d))` into `D_q(Mat(Q, d))`, exists, and its image is exactly the centre.

Catalogue: qt-thm-w-part-quantum-frobenius-character-varieties-2
See more: ganev-jordan-safronov p.59
See more: ganev-jordan-safronov p.45
See more: ganev-jordan-safronov p.47 -/
theorem range_frobenius_eq_center {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) {q : ℂˣ}
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) (Q : SourceTargetQuiver.{0, 0}) [DecidableEq Q.I₀]
    [Fintype Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁] (d : Q.I₀ → ℕ) :
    Module.Finite (Subalgebra.center ℂ (QuantumQuiverAlgebra q Q d))
      (QuantumQuiverAlgebra q Q d) ∧
    ∃ Fr : QuiverCoordinateRing ℂ Q d →ₐ[ℂ] QuantumQuiverAlgebra q Q d,
      IsFrobeniusMap ℓ Fr ∧ Fr.range = Subalgebra.center ℂ (QuantumQuiverAlgebra q Q d) :=
  sorry

variable {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) {q : ℂˣ} (hq : IsPrimitiveRoot (q : ℂ) ℓ)
  (Q : SourceTargetQuiver.{0, 0}) [DecidableEq Q.I₀] [Fintype Q.I₀] [Fintype Q.I₁]
  [LinearOrder Q.I₁] (d : Q.I₀ → ℕ)

/-- **`D_q(Mat(Q, d))` is Azumaya over the big cell.**  Let `q` be a primitive root of unity of odd
order `ℓ > 1` and `Q` a finite quiver with dimension vector `d`.  The algebra `D_q(Mat(Q, d))` is
finite over its centre, which is isomorphic to `O(M_fr(Q, d))`.  The multiplicative moment map is
defined on the locus `M_fr(Q, d)°`, over which the algebra is `D_q(Mat(Q, d))°`; by quantum Frobenius
this is a finite module over its centre `O(M_fr(Q, d)°)`.  It is Azumaya at every point that the
moment map takes into the big cell `G° ⊂ GL_d`, that is, into the big cell at every vertex.

Catalogue: qt-thm-w-part-quantum-frobenius-character-varieties-3
See more: ganev-jordan-safronov p.59
Convention: the moment map is defined on the open locus `M_fr(Q, d)°` only, so the preimage of `G°` lies in it, and over it `D_q(Mat(Q, d))` is `D_q(Mat(Q, d))°`; loops, `μ` and `G°` as for `FramedCoordinateRing.momentMap` and `bigCell`. -/
theorem isAzumaya_bigCell :
    let Z := FramedCoordinateRing ℂ Q d
    let Fr := frobeniusEmbedding Q d hℓ hℓ1 hq
    (Nonempty (Subalgebra.center ℂ (QuantumQuiverAlgebra q Q d) ≃ₐ[ℂ] QuiverCoordinateRing ℂ Q d) ∧
      Module.Finite (Subalgebra.center ℂ (QuantumQuiverAlgebra q Q d))
        (QuantumQuiverAlgebra q Q d)) ∧
    Function.Injective Fr ∧
    Fr.range = Subalgebra.center ℂ (DetLocalizedQuantumQuiverAlgebra q Q d) ∧
    ∃ hc : ∀ (z : Z) (a : DetLocalizedQuantumQuiverAlgebra q Q d),
        Fr.toRingHom z * a = a * Fr.toRingHom z,
      letI := Fr.toRingHom.toAlgebra' hc
      Module.Finite Z (DetLocalizedQuantumQuiverAlgebra q Q d) ∧
        ∀ p : PrimeSpectrum Z,
          (∀ v, (FramedCoordinateRing.momentMap ℂ Q d v).map
              (algebraMap Z (Localization.AtPrime p.asIdeal)) ∈
            bigCell (Localization.AtPrime p.asIdeal) (d v)) →
          IsAzumaya (Localization.AtPrime p.asIdeal)
            (Localization.AtPrime p.asIdeal ⊗[Z] DetLocalizedQuantumQuiverAlgebra q Q d) :=
  sorry

end FurtherTheorems.QuiverCentre
