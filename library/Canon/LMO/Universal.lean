import Canon.LMO.Invariant
import Canon.Lemmas.Jacobi.Truncation
import Canon.Bordism.Basic
import Canon.Kirby.Surgery

/-!
# The invariant `Ω` of Le, Murakami and Ohtsuki

The elements `Ω_n(M)` of a closed oriented 3-manifold `M`, one for every `n` in the algebra of
trivalent graphs modulo those of degree greater than `n`, are unified into one formal series of
trivalent graphs,

`Ω(M) = 1 + Ω_1(M)^(1) + Ω_2(M)^(2) + ⋯`,

where `Ω_n(M)^(n)` is the part of degree `n` of `Ω_n(M)`. The elements `Ω_n(M)` are computed from
the Kontsevich integral of a Morse framed link on which surgery gives `M`, and so is the series.
For an integral homology sphere `M` this is the LMO invariant `Z^LMO(M)`.

## Main definitions

* `LMO.omegaSeries.topPart R n`: the part of degree `n` of an element of `A(∅; R)/D_{>n}`.
* `LMO.omegaSeries M L hL hM`: the formal series `Ω(M)`, an element of the completed algebra
  `Â(∅; ℂ)`, computed from a Morse framed link `L` on which surgery gives `M`.
-/

open scoped Manifold

noncomputable section

namespace LMO

open Jacobi

/-- The graphs of degree greater than `n` have no part with `2n` trivalent vertices. -/
theorem omegaSeries.degreeGT_le_ker (R : Type*) [CommRing R] (n : ℕ) :
    (Space.degreeGT R n).restrictScalars R ≤
      LinearMap.ker (Space.vertexProj R Empty (2 * n)) := by
  intro x hx
  have h : Space.Truncated.mk R n x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  exact LinearMap.mem_ker.mpr ((Space.Truncated.mk_eq_zero_iff R n x).mp h (2 * n) le_rfl)

/-- The part of degree `n` of an element of the algebra `A(∅; R)/D_{>n}` of trivalent graphs
modulo those of degree greater than `n`: the part with `2n` trivalent vertices of any combination
of graphs in the class. It is the same for all of them, because the graphs that are set to zero
have more than `2n` trivalent vertices. -/
def omegaSeries.topPart (R : Type*) [CommRing R] (n : ℕ) :
    Space.Truncated R n →ₗ[R] Space R Empty :=
  (((Space.degreeGT R n).restrictScalars R).liftQ (Space.vertexProj R Empty (2 * n))
    (omegaSeries.degreeGT_le_ker R n)).comp
    (Submodule.Quotient.restrictScalarsEquiv R (Space.degreeGT R n)).symm.toLinearMap

/-- The part of degree `n` of the class of a combination of graphs is its part with `2n`
trivalent vertices. -/
theorem omegaSeries.topPart_mk (R : Type*) [CommRing R] (n : ℕ) (x : Space R Empty) :
    omegaSeries.topPart R n (Space.Truncated.mk R n x) = Space.vertexProj R Empty (2 * n) x :=
  rfl

/-- The part of degree `n` of a class is a combination of graphs of degree `n`, that is, with
`2n` trivalent vertices. -/
theorem omegaSeries.topPart_mem (R : Type*) [CommRing R] (n : ℕ) (y : Space.Truncated R n) :
    omegaSeries.topPart R n y ∈ Space.degreePart R n := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact Space.vertexProj_mem R (2 * n) x

/-- The formal series `Ω(M) = 1 + Ω_1(M)^(1) + Ω_2(M)^(2) + ⋯` of trivalent graphs of a closed
oriented 3-manifold `M`, an element of the completed algebra `Â(∅)` with complex coefficients,
computed from a Morse framed link `L` in `ℝ³` such that surgery on `L` gives `M`: its part of
degree zero is the empty graph, and for every `n ≥ 1` its part of degree `n` is the part
`Ω_n(M)^(n)` of degree `n` of the element `Ω_n(M)` of `A(∅)/D_{>n}`, which is computed from `L`.
The degree of a graph is half the number of its trivalent vertices, and the term of index `n` of
a series is its part of degree `n`. When `M` is an integral homology sphere the series is the
LMO invariant `Z^LMO(M)`.

See more: le-murakami-ohtsuki p.30
See more: le-murakami-ohtsuki p.30
See more: ohtsuki-problems-invariants p.155
Convention: `Ω_n(M)` is `LMO.omega n L`, defined by the Kontsevich integral of a Morse framed link `L` presenting `M`; every framed link is isotopic to a Morse one. The value uses `L`, not the two proofs; that it depends on `M` alone is the source's theorem. -/
def omegaSeries (M : BordismB.ClosedOrientedManifold 3) {k : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (_hL : L.toLink.IsMorse)
    (_hM : Kirby.IsSurgery L.toSphere M.carrier M.orientation) : Space.Completed ℂ :=
  ⟨PowerSeries.mk fun n => if n = 0 then 1 else omegaSeries.topPart ℂ n (omega n L),
    fun n => by
      rw [PowerSeries.coeff_mk]
      split_ifs with h0
      · subst h0
        exact Space.one_mem_degreePart ℂ
      · exact omegaSeries.topPart_mem ℂ n (omega n L)⟩

end LMO

end
