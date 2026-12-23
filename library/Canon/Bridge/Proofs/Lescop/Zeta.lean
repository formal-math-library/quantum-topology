import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Bridge.Proofs.Lescop.ClosureValue
import Canon.Bridge.Proofs.Lescop.ExponentialValue
import Canon.Bridge.Proofs.Lescop.KnotZeta
import Canon.Lemmas.Braid.YamadaBound
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Lescop.PotentialTransport
import Canon.Lemmas.Lescop.PotentialVogel

/-!
# Lescop's `ζ` of a link of the 3-sphere

Vogel's moves lead from every diagram to a closure diagram and keep the mixed derivative of the
potential polynomial, and on closure diagrams the potential polynomial at exponentials is the
numerator of the word.  So `ζ` read from any diagram of a link is `ζ` of the Alexander–Conway
function of the link in space.

## Main results

* `Lescop.exists_isPotentialPolynomial_of_isDiagramOf`
* `Lescop.isZeta_iff`
-/

noncomputable section

open Complex
open scoped Manifold

namespace Lescop

open Diagram Canon

/-- On a closed braid with two components or more the closure diagram has a potential polynomial,
and its mixed derivative gives `ζ`. -/
theorem exists_isPotentialPolynomial_of_isClosedBraid {n k : ℕ} (hk : 2 ≤ k)
    {w : List (Fin (n + 1 - 1) × Bool)}
    {B : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hB : _root_.Braid.IsClosedBraid w B) :
    ∃ P, IsPotentialPolynomial (_root_.Braid.closureDiagram w)
        (_root_.Braid.closureOrientation w) P ∧
      B.toPeriodOne.HasZeta ((-1) ^ (k - 1) * mixedDerivative P) := by
  have hd := hB.isDiagramOf
  obtain ⟨P, lab, hP, hsurj, hlab, hval⟩ :=
    exists_closurePotential_value w (by rwa [hd.toSphere.card_component])
  obtain ⟨f, hf⟩ := hB
  obtain ⟨φ, hφ, g, hg, hcl, -⟩ := hf.exists_isLabelledClosure
  have hgf : ∀ p q, g p = g q ↔ (_root_.Braid.strandPerm w).SameCycle p q := fun p q =>
    ⟨fun h => (hg p).symm.trans (h ▸ hg q),
      fun h => (hf.1 q).unique ((hg p).trans h) (hg q)⟩
  let e : (_root_.Braid.closureDiagram w).Component ≃ Fin k :=
    Equiv.ofBijective (fun a => g (Function.surjInv hsurj a))
      ⟨fun a b h => by
          rw [← Function.surjInv_eq hsurj a, ← Function.surjInv_eq hsurj b]
          exact (hlab _ _).2 ((hgf _ _).1 h),
        fun j => ⟨lab (f j), (hf.1 _).unique (hg _)
          ((hlab _ _).1 (Function.surjInv_eq hsurj (lab (f j)))).symm⟩⟩
  have he : ∀ p, e (lab p) = g p := fun p =>
    (hgf _ _).2 ((hlab _ _).1 (Function.surjInv_eq hsurj (lab p)))
  have hsymm : ∀ p, e.symm (g p) = lab p := fun p => by rw [← he, e.symm_apply_apply]
  refine ⟨P, hP, hasZeta_mixedDerivative (M := B.toPeriodOne) hk hcl e P fun u hu => ?_⟩
  convert hval u hu using 1
  · exact congrArg (fun a => _ * (exp (u a) - exp (-u a))) (hsymm _)
  · exact congrArg _ (funext fun p => congrArg u (hsymm p))

/-- **`ζ` of a link from a diagram**, for two components or more. -/
theorem exists_isPotentialPolynomial_of_isDiagramOf {k : ℕ} (hk : 2 ≤ k) {D : PD}
    {o : D.Orientation}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (h : D.IsDiagramOf o L) :
    ∃ P, IsPotentialPolynomial D o P ∧
      L.toPeriodOne.HasZeta ((-1) ^ (k - 1) * mixedDerivative P) := by
  obtain ⟨Y, hXY, hY, -⟩ := PD.exists_vogel_chain ⟨D, o⟩
  have key : ∀ Z, Relation.ReflTransGen PD.IsVogelStep ⟨D, o⟩ Z →
      (∃ M : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k,
        Z.1.IsDiagramOf Z.2 M ∧ M.Equivalent L) ∧
      ∀ P, IsPotentialPolynomial Z.1 Z.2 P →
        ∃ Q, IsPotentialPolynomial D o Q ∧ mixedDerivative Q = mixedDerivative P := by
    intro Z hZ
    induction hZ with
    | refl => exact ⟨⟨L, h, .refl L⟩, fun P hP => ⟨P, hP, rfl⟩⟩
    | @tail A C _ hstep ih =>
      obtain ⟨⟨M, hM, hML⟩, hpol⟩ := ih
      obtain ⟨k', M', hM'⟩ := C.1.exists_isDiagramOf C.2
      obtain rfl : k' = k := by
        rw [← hM'.numComponents_eq, ← hstep.numComponents_eq, hM.numComponents_eq]
      refine ⟨⟨M', hM', (hstep.equivalent hM hM').symm.trans hML⟩, fun P hP => ?_⟩
      obtain ⟨Q, hQ, hQP⟩ := exists_isPotentialPolynomial_of_isVogelStep hstep hP
      obtain ⟨R, hR, hRQ⟩ := hpol Q hQ
      exact ⟨R, hR, hRQ.trans hQP⟩
  obtain ⟨⟨M, hM, hML⟩, hpol⟩ := key Y hXY
  obtain ⟨w, hw⟩ := PD.exists_isoCarrying_closureDiagram_of_not_hasDefect hY
  have hc := hM.of_isoCarrying hw
  obtain ⟨N, hN⟩ : ∃ N, Y.1.numCircles (Y.1.seifertResolution Y.2) = N + 1 := by
    obtain ⟨B, f, -⟩ := _root_.Braid.ClosedBraid.exists_isClosedBraid_of_card w
      hc.toSphere.card_component
    exact Nat.exists_eq_succ_of_ne_zero (f ⟨0, by omega⟩).pos.ne'
  revert w
  rw [hN]
  intro w hw hc
  obtain ⟨B, hB⟩ := _root_.Braid.ClosedBraid.exists_isClosedBraid_of_card w
    hc.toSphere.card_component
  obtain ⟨P, hP, hz⟩ := exists_isPotentialPolynomial_of_isClosedBraid hk hB
  obtain ⟨Q, hQ, hQP⟩ := exists_isPotentialPolynomial_of_isoCarrying hw hP
  obtain ⟨R, hR, hRQ⟩ := hpol Q hQ
  refine ⟨R, hR, ?_⟩
  rw [hRQ.trans hQP]
  exact hz.of_isIsotopic
    (Knot.Link.isIsotopic_toPeriodOne_iff_equivalent.2 ((hB.isDiagramOf.equivalent hc).trans hML))

/-- The value that `IsZeta` reads from a diagram is `ζ` of the link in space. -/
theorem hasZeta_of_isDiagramOf {n : ℕ} {D : PD} {o : D.Orientation}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsDiagramOf o L) {z : ℚ}
    (hz : (n = 1 ∧ z = secondDerivative (LinkPoly.symmetrizedAlexander D o) / 2 - 1 / 24) ∨
      (2 ≤ n ∧ ∃ P, IsPotentialPolynomial D o P ∧ z = (-1) ^ (n - 1) * mixedDerivative P)) :
    L.toPeriodOne.HasZeta z := by
  rcases hz with ⟨rfl, rfl⟩ | ⟨hn, P, hP, rfl⟩
  · exact hasZeta_of_isDiagramOf_knot h
  · obtain ⟨Q, hQ, hz⟩ := exists_isPotentialPolynomial_of_isDiagramOf hn h
    have hne : Nonempty (D.Dart ⊕ Fin D.loops) := by
      have : Nonempty D.Component := Fintype.card_pos_iff.1 (by
        rw [h.toSphere.card_component]; omega)
      obtain ⟨⟨⟨d⟩⟩ | i⟩ := this
      exacts [⟨.inl d⟩, ⟨.inr i⟩]
    rwa [IsPotentialPolynomial.unique hne hP hQ]

/-- **`IsZeta` is `ζ` of the Alexander–Conway function.**  For a link of the 3-sphere with a
component, isotopic to the image of a link in space, the value read from its diagrams is `ζ` of
that link. -/
theorem isZeta_iff {n : ℕ} (hn : 0 < n)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (h : L.IsotopicB L₀.toSphere) (z : ℚ) :
    IsZeta L z ↔ L₀.toPeriodOne.HasZeta z := by
  refine ⟨?_, fun hz => ?_⟩
  · rintro ⟨D, o, ⟨L₁, hL₁, hD⟩, hz⟩
    exact (hasZeta_of_isDiagramOf hD hz).of_isIsotopic (Knot.Link.isIsotopic_toPeriodOne
      (Knot.Link.isotopic_of_isotopic_toSphere (hL₁.symm.trans h)))
  obtain ⟨D₀, hD₀⟩ := L₀.exists_isDiagramOf
  obtain ⟨D, o, hD⟩ := PD.exists_presents D₀
  have hdia : D.IsDiagramOf o L₀ := ⟨D₀, hD, hD₀⟩
  have huniq := Canon.Link.existsUnique_hasZeta L₀.toPeriodOne hn.ne'
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · obtain rfl : n = 1 := by omega
    exact ⟨D, o, ⟨L₀, h, hdia⟩, Or.inl ⟨rfl, huniq.unique hz (hasZeta_of_isDiagramOf_knot hdia)⟩⟩
  · obtain ⟨P, hP, hzP⟩ := exists_isPotentialPolynomial_of_isDiagramOf h2 hdia
    exact ⟨D, o, ⟨L₀, h, hdia⟩, Or.inr ⟨h2, P, hP, huniq.unique hz hzP⟩⟩

end Lescop

end
