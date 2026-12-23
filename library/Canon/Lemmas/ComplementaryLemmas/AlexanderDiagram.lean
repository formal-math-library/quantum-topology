/-
The Alexander polynomial of a knot of the 3-sphere read off a diagram.
-/
import Canon.Lemmas.Alexander.ClosedBraid
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Burau.ConwaySkein
import Canon.Lemmas.Homfly.DiagramInvariant
import Canon.Lemmas.LinkPoly.ConwayDescent
import Canon.LinkPoly.SymmetrizedAlexander

/-!
# The Alexander polynomial of a knot read off a diagram

A diagram of a knot of the 3-sphere determines, by Conway's relations, the Alexander polynomial `Δ`
of the complement of the knot with `Δ(T⁻¹) = Δ(T)` and `Δ(1) = 1`.  Both sides are read off a braid
of which the knot is a closure.

## Main results

* `ComplementaryLemmas.AlexanderDiagram.symmetrizedAlexander_eq_mapDomain`: the diagram computes it.
-/

open scoped Manifold
open Diagram LaurentPolynomial LinkPoly

namespace ComplementaryLemmas.AlexanderDiagram

/-- **The diagram of a knot computes its Alexander polynomial.**  The symmetrised Alexander
polynomial of a diagram of a knot of the 3-sphere, in the variable `T = t ^ (1 / 2)`, is the
Conway-normalised Alexander polynomial of the complement at `t = T ^ 2`. -/
theorem symmetrizedAlexander_eq_mapDomain
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {P : PD} {o : P.Orientation} (hP : P.IsDiagramOfSphere o K) {Δ : ℤ[T;T⁻¹]}
    (hA : Alexander.IsAlexanderPolynomial ↥K.complement Δ)
    (hn : Alexander.IsConwayNormalized Δ) :
    symmetrizedAlexander P o = AddMonoidAlgebra.mapDomain (fun j : ℤ => 2 * j) Δ := by
  obtain ⟨k, n, β, hK, hβ⟩ := Alexander.exists_isClosure_of_knot K
  obtain rfl : Δ = Burau.alexander β := hn.eq_alexander_of_isClosure hA hK hβ
  obtain ⟨w, L, rfl, hL, hiso⟩ := hβ
  have hpos : 0 < n := by
    obtain ⟨f, -⟩ := hL
    exact Nat.pos_of_ne_zero fun h0 => by subst h0; exact (f 0).elim0
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hdiag : (Braid.closureDiagram w).IsDiagramOfSphere (Braid.closureOrientation w) K :=
    ⟨L, hK.trans (Knot.Link.isotopic_toSphere_iff.2 hiso).symm, hL.isDiagramOf⟩
  obtain ⟨-, hcyc⟩ := ColoredJones.isCycleOn_of_isClosure w k ⟨w, L, rfl, hL, hiso⟩
  have hev : Even (((n + 1 - 1 : ℕ) : ℤ) - Multiplicative.toAdd (Braid.BraidGroup.exponentSum
      (n + 1) (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w)))) := by
    rw [Burau.toAdd_exponentSum_mk_eq_wordExponent, Nat.cast_pred (Nat.succ_pos n)]
    exact ColoredJones.even_of_isCycleOn (Nat.succ_pos n) w hcyc
  have hconway : conway P o = conway (Braid.closureDiagram w) (Braid.closureOrientation w) :=
    Homfly.eq_of_isDiagramOfSphere isHomflyPT_conway (D := ⟨P, o⟩) (D' := ⟨_, _⟩) hP hdiag
      (Knot.Link.Equivalent.refl _)
  rw [symmetrizedAlexander, hconway,
    isHomflyPT_conway.apply_closureDiagram_eq_conwayPolynomial w,
    Burau.aeval_conwayPolynomial_of_even _ hev]

end ComplementaryLemmas.AlexanderDiagram
