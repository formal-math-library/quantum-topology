/-
Composite knots and the Jones polynomial one.
-/
import Canon.Knot.ConnectedSum
import Canon.Lemmas.Diagram.PresentsReorient
import Canon.Lemmas.JonesUnknot.LinkSum
import Canon.Lemmas.LinkPoly.JonesBreadth
import Canon.Lemmas.LinkPoly.JonesMonomial
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.MinimalDiagram

/-!
# Composite knots with Jones polynomial one

The Jones polynomial of a connected sum of knots is the product of those of the summands.  If it is
`1`, those are units, and the Jones polynomial of a knot is a unit only if it is `1`.  A diagram
that is not prime is a sum of two diagrams with fewer crossings.  So among the nontrivial knots with
Jones polynomial `1`, if there are any, those with the smallest diagrams have only prime diagrams of
this size.

## Main results

* `ConjectureProofs.JonesUnknot.jones_eq_one_iff_of_isConnectedSum`: the summands.
* `ConjectureProofs.JonesUnknot.isotopic_unknot_of_not_isPrime`: a diagram that is not prime.
* `ConjectureProofs.JonesUnknot.hasPrimeLeastDiagrams_of_jones_eq_one`: the smallest diagrams.
-/

open scoped Manifold

namespace ConjectureProofs.JonesUnknot

open Knot Diagram LinkPoly VolumeConjecture.Expansion

variable {K₁ K₂ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {P₁ P₂ P : PD}
  {o₁ : P₁.Orientation} {o₂ : P₂.Orientation} {o : P.Orientation}

/-- If the Jones polynomials of two knots have the product `1`, both are `1`. -/
theorem jones_eq_one_of_mul_eq_one (h₁ : P₁.numComponentsB = 1) (h₂ : P₂.numComponentsB = 1)
    (h : jones P₁ o₁ * jones P₂ o₂ = 1) : jones P₁ o₁ = 1 ∧ jones P₂ o₂ = 1 :=
  ⟨jones_eq_one_of_isUnit h₁ (.of_mul_eq_one _ h),
    jones_eq_one_of_isUnit h₂ (.of_mul_eq_one_right _ h)⟩

/-- **A connected sum of knots has Jones polynomial `1` exactly when both summands have.** -/
theorem jones_eq_one_iff_of_isConnectedSum (h : Knot.IsConnectedSum K₁ K₂ L)
    (h₁ : P₁.IsDiagramOf o₁ K₁) (h₂ : P₂.IsDiagramOf o₂ K₂) (hP : P.IsDiagramOf o L) :
    jones P o = 1 ↔ jones P₁ o₁ = 1 ∧ jones P₂ o₂ = 1 := by
  obtain ⟨k₁, k₂, k, i₁, i₂, i, hs⟩ := h
  have h0 : ∀ j : Fin 1, ¬j ≠ 0 := fun j hj => hj (Subsingleton.elim _ _)
  rw [JonesUnknot.jones_eq_mul_of_isConnectedSum ⟨k₁, k₂, k, 0, 0, 0, i₁, i₂, i, hs,
    fun j hj => absurd hj (h0 j), fun j hj => absurd hj (h0 j), fun j hj => absurd hj (h0 j)⟩
    h₁ h₂ hP]
  exact ⟨jones_eq_one_of_mul_eq_one h₁.numComponents_eq h₂.numComponents_eq,
    fun ⟨e₁, e₂⟩ => by rw [e₁, e₂, mul_one]⟩

/-- If the Jones polynomial of a knot diagram is `1` for one orientation, it is for the other. -/
theorem jones_eq_one_of_orientation (h : P.numComponentsB = 1) (hV : jones P o = 1)
    (o' : P.Orientation) : jones P o' = 1 :=
  jones_eq_one_of_isUnit h ((hV ▸ associated_jones P o o').isUnit isUnit_one)

/-- **A diagram that is not prime.**  Let every knot with Jones polynomial `1` and a diagram with
fewer crossings than `P` be trivial.  If `P` is a diagram of a knot with Jones polynomial `1` and is
not prime, this knot is trivial. -/
theorem isotopic_unknot_of_not_isPrime
    (hsmall : ∀ (L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (P' : PD) (o' : P'.Orientation),
      P'.IsDiagramOf o' L' → P'.numCrossings < P.numCrossings → jones P' o' = 1 →
        L'.IsotopicB unknot)
    (hP : P.IsDiagramOf o L) (hV : jones P o = 1) (hp : ¬P.IsPrime) : L.IsotopicB unknot := by
  obtain ⟨A, B, a, b, hA, -, hA0, hB0, hi⟩ := PD.exists_iso_connectSum_of_not_isPrime
    (PD.isConnected_of_numComponents_eq_one _ hP.numComponents_eq) hp
  obtain ⟨n₁, n₂, oA, oB, l₁, l₂, L', hlA, hlB, hsum, heq⟩ :=
    PD.exists_isConnectedSum_of_iso_connectSum hA hi hP
  have hnum : A.numCrossings + B.numCrossings = P.numCrossings := hi.numCrossings_eq
  have hcard := hsum.card_eq
  obtain ⟨-, -, -, i₁, i₂, -⟩ := id hsum
  obtain rfl : n₁ = 1 := by have := i₁.pos; have := i₂.pos; omega
  obtain rfl : n₂ = 1 := by omega
  obtain ⟨o', hP'⟩ := Skein.KauffmanSphere.isDiagramOf_of_unorientedEquivalent hP heq.symm
  obtain ⟨eA, eB⟩ := jones_eq_one_of_mul_eq_one hlA.numComponents_eq hlB.numComponents_eq
    ((JonesUnknot.jones_eq_mul_of_isConnectedSum hsum hlA hlB hP').symm.trans
      (jones_eq_one_of_orientation hP.numComponents_eq hV o'))
  obtain ⟨σ, hσ⟩ := hsum.exists_isotopicB_sublink_of_unknot_left (hsmall l₁ A oA hlA (by omega) eA)
  obtain rfl : σ = Equiv.refl _ := Subsingleton.elim _ _
  have hL' : L'.IsotopicB unknot := hσ.trans (hsmall l₂ B oB hlB (by omega) eB)
  exact Link.isotopicB_unknot_of_unorientedEquivalent (heq.symm.trans
    (hL'.trans trivialLink_one_isotopic_unknot.symm).equivalent.unorientedEquivalent)

/-- **The smallest diagrams of a counterexample.**  Let every knot with Jones polynomial `1` and a
diagram with fewer than `n` crossings be trivial.  Then a nontrivial knot with crossing number `n`
and Jones polynomial `1` has only prime diagrams with `n` crossings. -/
theorem hasPrimeLeastDiagrams_of_jones_eq_one {n : ℕ}
    (hsmall : ∀ (L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (P' : PD) (o' : P'.Orientation),
      P'.IsDiagramOf o' L' → P'.numCrossings < n → jones P' o' = 1 → L'.IsotopicB unknot)
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hL : K.IsotopicB L.toSphere) (hn : crossingNumber L = n) (hP : P.IsDiagramOf o L)
    (hV : jones P o = 1) (hK : ¬K.IsotopicB unknot.toSphere) : HasPrimeLeastDiagrams K := by
  intro L' P' o' hL' hP' hmin
  by_contra hp
  have hLL' : L'.UnorientedEquivalent L :=
    Link.unorientedEquivalent_toSphere_iff.1 (hL'.trans hL.equivalent.unorientedEquivalent)
  obtain ⟨q, hq⟩ := Skein.KauffmanSphere.isDiagramOf_of_unorientedEquivalent hP' hLL'
  have hle := crossingNumber_le_of_unorientedEquivalent hLL'.symm
  refine hK (hL.trans (isotopic_unknot_of_not_isPrime (fun M Q r hQ hlt => hsmall M Q r hQ ?_) hq
    ((jones_eq_of_isDiagramOf hq hP).trans hV) hp).toSphere)
  omega

end ConjectureProofs.JonesUnknot
