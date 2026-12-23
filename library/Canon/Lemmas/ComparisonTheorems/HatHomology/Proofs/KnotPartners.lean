/-
Lemmas only: the diagrams of a knot are partners of a reference diagram.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.MovedPartners
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.SamePaths
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.Proofs.KnotDiagrams

/-!
# The diagrams of a knot

Let moves through admissible diagrams lead from one filtered diagram with two basepoints to all
admissible diagrams of a knot.  Every move keeps the diagrams filtered and gives partners, so all
these diagrams are filtered and are partners of each other.

## Main results

* `ComparisonTheorems.HatHomology.isFiltered_and_arePartners`: one diagram of the knot.
-/

open Set Relation HeegaardFloer FloerAnalysis FloerAnalysis.BP FurtherNotions.LinkKnotFloer
open FarFloer.Signs (toBasedDiagram)
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.HatHomology

/-- A filtered diagram is a partner of itself. -/
theorem arePartners_refl {P : BP.MarkedDiagram} (hP : IsFiltered P) : ArePartners P P := by
  have h := isPathIndependent (P := ⟨toBasedDiagram P.1, P.2⟩) hP.1 fun _ hp =>
    notMem_circleSet_of_vanishesOnPeriodic hP.2 hp
  have h' : HasPartners ⟨toBasedDiagram P.1, P.2⟩ ⟨toBasedDiagram P.1, P.2⟩ :=
    fun A A' o' => (h A A' o').imp fun _ ho N => ⟨N, ho N⟩
  exact ⟨h', h'⟩

/-- **Chains of moves through admissible diagrams** from a filtered diagram with as many marks as
basepoints lead to filtered diagrams that are partners of it. -/
theorem exists_finset_arePartners {P : BP.MarkedDiagram} (hk : P.2.card = P.1.k)
    (hP : IsFiltered P) {Q : Σ E : PointedDiagram, Set E.Surface}
    (h : ReflTransGen (fun P Q : Σ E : PointedDiagram, Set E.Surface =>
      PointedDiagram.IsMove P.1 P.2 Q.1 Q.2 ∧ Q.1.IsAdmissible) ⟨P.1, (P.2 : Set P.1.Surface)⟩ Q) :
    ∃ z' : Finset Q.1.Surface, (z' : Set Q.1.Surface) = Q.2 ∧ z'.card = Q.1.k ∧
      IsFiltered ⟨Q.1, z'⟩ ∧ ArePartners P ⟨Q.1, z'⟩ := by
  induction h with
  | refl => exact ⟨P.2, rfl, hk, hP, arePartners_refl hP⟩
  | @tail Q R _ hstep ih =>
    obtain ⟨y, hy, hk, hQ, hPQ⟩ := ih
    have hfin : R.2.Finite := finite_of_isMove hstep.1 (hy ▸ y.finite_toSet)
    have hm : PointedDiagram.IsMove Q.1 (y : Set Q.1.Surface) R.1
        (hfin.toFinset : Set R.1.Surface) := by
      rw [hy, hfin.coe_toFinset]
      exact hstep.1
    have hR : IsFiltered ⟨R.1, hfin.toFinset⟩ :=
      ⟨hstep.2, vanishesOnPeriodic_of_moveStep (P := ⟨Q.1, y⟩) (Q := ⟨R.1, hfin.toFinset⟩) hm hQ.2⟩
    exact ⟨hfin.toFinset, hfin.coe_toFinset,
      card_eq_of_moveSteps (P := ⟨Q.1, y⟩) (Q := ⟨R.1, hfin.toFinset⟩) hk (.single hm), hR,
      hPQ.trans (arePartners_of_isMove (P := ⟨Q.1, y⟩) (Q := ⟨R.1, hfin.toFinset⟩) hk hQ hR hm)⟩

/-- **The diagrams of a knot** are filtered, and they are partners of the reference diagram. -/
theorem isFiltered_and_arePartners {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {P : PointedDiagram}
    {p : P.Surface} (h : IsReference o K P p) (hP : P.k = 1) {D : PointedDiagram} {z : D.Surface}
    (hk : D.k = 1) (hK : D.IsKnotDiagramOf o (fun _ => z) K) (hD : D.IsAdmissible) :
    IsFiltered ⟨D, {z}⟩ ∧ ArePartners ⟨P, {p}⟩ ⟨D, {z}⟩ := by
  have hmoves := (h.areJoined D z hk hK hD).2
  rw [← Finset.coe_singleton p] at hmoves
  obtain ⟨y, hy, -, hF, he⟩ := exists_finset_arePartners (P := ⟨P, {p}⟩)
    ((Finset.card_singleton p).trans hP.symm) h.isFiltered hmoves
  obtain rfl : y = {z} := Finset.coe_injective (hy.trans (Finset.coe_singleton z).symm)
  exact ⟨hF, he⟩

end ComparisonTheorems.HatHomology

end
