/-
Khovanov's detection of the unknot, reduced to a bound on tilde homology modulo two.
-/
import Canon.Khovanov.UnknotDetection.Statements
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Khovanov.UnknotDetection.Proofs.TildeTotal
import Canon.Lemmas.TopologicalTheories.KH.UnitHomology
import Canon.Lemmas.Khovanov.ReducedKnotInvariance
import Canon.Lemmas.Khovanov.ReducedUnknot

/-!
# Detection of the unknot from one bound on dimensions

Suppose that every knot has one diagram and one grid diagram, of the knot or of its mirror image,
with tilde homology over two elements at most `2 ^ (n - 1)` times as large as the reduced Khovanov
cohomology of the diagram over two elements.  Then reduced Khovanov cohomology over the integers
detects the unknot.

## Main results

* `FarTopology.KH.isotopic_unknot_iff_of_tilde_bound`.
-/

open scoped Manifold DirectSum

namespace FarTopology.KH

/-- A knot with infinite cyclic reduced Khovanov cohomology in one diagram is the unknot, given
the bound on the tilde homology modulo two for one diagram and one grid diagram of it. -/
theorem isotopicB_unknot_of_tilde_bound
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {P D : Diagram.PD} {o : P.Orientation} {o' : D.Orientation} (hP : P.IsDiagramOfSphere o K)
    (hD : D.IsDiagramOfSphere o' K) (p : P.Edge) (p' : D.Edge) {n : ℕ} {G : Grid.Diagram n}
    (hG : G.Presents K ∨ G.Presents K.sphereMirror)
    (hbound : Module.finrank (ZMod 2) (⨁ MA : ℤ × ℤ,
        G.gridHomology (ZMod 2) (fun _ => 1) Finset.univ MA.1 fun _ => (MA.2 : ℚ)) ≤
      2 ^ (n - 1) * Module.finrank (ZMod 2)
        (⨁ b : ℤ × ℤ, KhovanovB.reducedHomology (ZMod 2) D o' p' b.1 b.2))
    (e : (DirectSum (ℤ × ℤ) fun ij => KhovanovB.reducedHomology ℤ P o p ij.1 ij.2) ≃+ ℤ) :
    K.IsotopicB Knot.unknot.toSphere := by
  have hiso : ∀ b : ℤ × ℤ, Nonempty (KhovanovB.reducedHomology (ZMod 2) P o p b.1 b.2 ≃ₗ[ZMod 2]
      KhovanovB.reducedHomology (ZMod 2) D o' p' b.1 b.2) := fun b =>
    KhovanovB.nonempty_reducedHomology_equiv_of_isDiagramOfSphere hP hD p p' b.1 b.2
  have h1 : Module.finrank (ZMod 2)
      (⨁ b : ℤ × ℤ, KhovanovB.reducedHomology (ZMod 2) D o' p' b.1 b.2) = 1 := by
    have E := (DFinsupp.mapRange.linearEquiv fun b => (hiso b).some).finrank_eq
    exact E.symm.trans (finrank_reducedHomology_eq_one_of_addEquiv_int o p e (ZMod 2))
  rw [h1] at hbound
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := hG.elim (fun h => h.exists_add_two) fun h => h.exists_add_two
  refine isotopicB_unknot_of_finrank_hatHomology_le_one hG 0 ?_
  rcases hG with hG | hG <;> exact finrank_hatHomology_le_of_tilde hG 0 hbound

/-- **Reduction of the detection of the unknot.**  If every knot has a diagram and a grid diagram,
of it or of its mirror image, with tilde homology over two elements at most `2 ^ (n - 1)` times as
large as reduced Khovanov cohomology over two elements, then reduced Khovanov cohomology over the
integers detects the unknot. -/
theorem isotopic_unknot_iff_of_tilde_bound
    (H : ∀ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      ∃ (D : Diagram.PD) (o : D.Orientation) (p : D.Edge) (n : ℕ) (G : Grid.Diagram n),
        D.IsDiagramOfSphere o K ∧ (G.Presents K ∨ G.Presents K.sphereMirror) ∧
        Module.finrank (ZMod 2) (⨁ MA : ℤ × ℤ,
            G.gridHomology (ZMod 2) (fun _ => 1) Finset.univ MA.1 fun _ => (MA.2 : ℚ)) ≤
          2 ^ (n - 1) * Module.finrank (ZMod 2)
            (⨁ b : ℤ × ℤ, KhovanovB.reducedHomology (ZMod 2) D o p b.1 b.2))
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOfSphere o K) ∧
      ∀ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOfSphere o K → ∀ p : P.Edge,
        (K.IsotopicB Knot.unknot.toSphere ↔ Nonempty
          ((DirectSum (ℤ × ℤ) fun ij => KhovanovB.reducedHomology ℤ P o p ij.1 ij.2) ≃+ ℤ)) := by
  refine ⟨Diagram.PD.exists_isDiagramOfSphere_link K, fun P o hP p => ⟨fun hK =>
    KhovanovB.nonempty_directSum_reducedHomology_addEquiv_of_isotopic_unknot ℤ p hK hP,
      fun ⟨e⟩ => ?_⟩⟩
  obtain ⟨D, o', p', n, G, hD, hG, hbound⟩ := H K
  exact isotopicB_unknot_of_tilde_bound hP hD p p' hG hbound e

end FarTopology.KH
