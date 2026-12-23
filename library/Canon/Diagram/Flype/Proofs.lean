import Canon.Diagram.Flype.Statements
import Canon.Bridge.Proofs.Diagram.Flype
import Canon.Bridge.Proofs.Diagram.Represents
import Canon.Bridge.Proofs.Knot.PrimeLink
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Other.Proofs.Knot.Diagram.Flype.Proofs

/-!
# Proof of the flyping theorem

The flyping theorem for codes of diagrams is read off the flyping theorem for unoriented codes and
links of period one.
-/

noncomputable section

open scoped Manifold

namespace Diagram

namespace PD

/-- A diagram of the link without components has neither crossings nor loops. -/
theorem IsDiagramOfSphere.numCrossings_eq_zero_of_empty {D : PD} {o : D.Orientation}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0}
    (h : D.IsDiagramOfSphere o K) : D.numCrossings = 0 ∧ D.loops = 0 := by
  obtain ⟨k, -, P, ⟨comp, par, hm⟩, -⟩ := h
  refine ⟨?_, hm.2.2.2.2.2.2.trans (by simp)⟩
  by_contra hne
  exact (comp (⟨0, Nat.pos_of_ne_zero hne⟩, 0)).elim0

/-- Two codes without crossings and with equally many loops differ by a relabelling only. -/
theorem iso_of_numCrossings_eq_zero {D D' : PD} (h : D.numCrossings = 0) (h' : D'.numCrossings = 0)
    (hl : D.loops = D'.loops) : D.Iso D' := by
  have : IsEmpty D.Crossing := by rw [Crossing, h]; infer_instance
  exact ⟨hl, finCongr (h.trans h'.symm), fun _ => 0, fun c => isEmptyElim c,
    fun c => isEmptyElim c⟩

/-- The proof of `Diagram.PD.flypeRelated_of_isReduced_of_isAlternating`.

Route: departs from Kindred's proof, which is geometric throughout. The theorem is proved for
unoriented codes and links of period one, `Canon.flypeEquiv_of_isReduced_isAlternating_proved`, and
carried over to our codes and links. That both diagrams have the same number of crossings, the same
writhe and the same number of black faces is read off Khovanov homology and the Kauffman bracket
(`Canon.Flyping.exists_orientedLayouts`, `Canon.Flyping.numBlack_ofDiagram_eq`), where Kindred
argues with definite surfaces. For his Lemmas 3.3 and 3.26, which put one surface in good position
across the other, stands `Canon.Flyping.exists_readings`: one surface is carried across the other in
general position and the intersection is read as a state in each frame. For his Theorem 5.4 stands
`Canon.Flyping.State.flypeEquiv_code`, proved by counting on the two spheres of a state instead of
re-plumbing, and for the intermediate diagram of his Theorem 2.30 the common code of the two states,
`Canon.Flyping.flypeEquiv_of_readings`. That a reduced alternating diagram of a prime link is
connected is `Canon.Flyping.isConnected_of_isPrime`.

The further steps carry the theorem over: a link of the sphere is a link of space
(`Knot.Link.unorientedEquivalent_toSphere_iff`), its diagrams represent that link
(`Diagram.PD.exists_isDiagramOf_iff_represents`), primeness in the sphere gives primeness in space
(`Knot.Link.isPrime_toPeriodOne`), and a flype of unoriented codes is a flype of ours
(`Canon.UnorientedDiagram.FlypeEquiv.flypeRelated`). The link without components is treated apart:
its diagrams are empty. -/
theorem flypeRelated_of_isReduced_of_isAlternating_proved {n : ℕ}
    (L K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (hL : L.IsPrime) (hK : K.UnorientedEquivalent L) (hK' : K'.UnorientedEquivalent L)
    (D D' : PD) (o : D.Orientation) (o' : D'.Orientation)
    (hD : D.IsDiagramOfSphere o K) (hD' : D'.IsDiagramOfSphere o' K')
    (hr : D.IsReduced) (ha : D.IsAlternating) (hr' : D'.IsReduced) (ha' : D'.IsAlternating) :
    D.FlypeRelated D' := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨a, b⟩ := hD.numCrossings_eq_zero_of_empty
    obtain ⟨a', b'⟩ := hD'.numCrossings_eq_zero_of_empty
    exact ⟨D.planar.out, D'.planar.out,
      .rel _ _ (Or.inr (iso_of_numCrossings_eq_zero a a' (b.trans b'.symm)))⟩
  obtain ⟨k, hk, hDk⟩ := hD
  obtain ⟨k', hk', hDk'⟩ := hD'
  have hkL : k.toSphere.UnorientedEquivalent L :=
    hk.symm.equivalent.unorientedEquivalent.trans hK
  have hkk : k'.toPeriodOne.IsIsotopicUnoriented k.toPeriodOne :=
    Knot.Link.isIsotopicUnoriented_toPeriodOne_iff.2
      (Knot.Link.unorientedEquivalent_toSphere_iff.1
        ((hk'.symm.equivalent.unorientedEquivalent.trans hK').trans hkL.symm))
  have hrep : D.toUnoriented.Represents k.toPeriodOne :=
    exists_isDiagramOf_iff_represents.1 ⟨o, hDk⟩
  have hrep' : D'.toUnoriented.Represents k.toPeriodOne :=
    (exists_isDiagramOf_iff_represents.1 ⟨o', hDk'⟩).of_isIsotopicUnoriented hkk
  have hp := Knot.Link.isPrime_toPeriodOne hn.ne' hL hkL
  have hc := (Canon.Flyping.isConnected_of_isPrime hrep hp hr.toUnoriented ha.toUnoriented).2.1
  obtain ⟨-, -, h⟩ := (Canon.flypeEquiv_of_isReduced_isAlternating_proved _ hp _ _ hrep hrep'
    ha.toUnoriented hr.toUnoriented ha'.toUnoriented hr'.toUnoriented).flypeRelated hc
      hr.toUnoriented
      D.isPlanar_toUnoriented D'.isPlanar_toUnoriented
  exact ⟨D.planar.out, D'.planar.out,
    .trans _ _ _ (.rel _ _ (Or.inr D.iso_ofUnoriented_toUnoriented.symm))
      (.trans _ _ _ h (.rel _ _ (Or.inr D'.iso_ofUnoriented_toUnoriented)))⟩

end PD

end Diagram
