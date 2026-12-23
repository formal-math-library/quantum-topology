/-
Every triangulation of a closed connected three-manifold has a marking.
-/
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.TriangulationMarking.Generators
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.TriangulationMarking.LeftGenerators
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.TriangulationMarking.SingleCrossing
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.TriangulationMarking.Splitting
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.TriangulationMarking.Upper

/-!
# Existence of markings

The cut systems left out by two trees give standard generators of the middle surface, and the
loops through the triangles and along the edges outside the trees are free generators of the
bodies.  A generator of the first kind meets one kept circle once, so in the upper body it is the
loop of that edge or its reverse.

* `Gauge.SplittingTorsion.nonempty_triangulationMarking`.
-/

noncomputable section

open Set Function
open Canon Canon.Kuperberg Canon.Kuperberg.TriangulationDiagram
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)
open FramedCover (between map_between)
open scoped Manifold ContDiff

namespace Gauge.SplittingTorsion

variable {n : ℕ} {T : OrientedSingularManifold (Fin n)}

/-- **Every triangulation of a closed connected three-manifold has a marking.** -/
theorem nonempty_triangulationMarking {M : ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
    (f : geometricRealization T.toAbstractSimplicialComplex ≃ₜ M.carrier) :
    Nonempty (TriangulationMarking f) := by
  obtain ⟨g, σ, τ, -, β, hσ, hτ, hσc, hσb, hτc, hτb, -, hβ, hs⟩ := exists_cutSystems f
  obtain ⟨x₀, a, b, freeRight, hgen, ha, hb, hcross, hcircle⟩ :=
    exists_edge_generators f hs β fun i => (congrArg SimpleClosedCurve.range (hβ i)).trans
      (range_curve_upperLoop (σ i))
  obtain ⟨u, w, huw, -⟩ := exists_pair_le
    (lt_of_lt_of_le (by norm_num) ((mem_upperPiece_iff f).1 x₀.2.2))
  have : Nontrivial (Fin n) := ⟨u, w, huw⟩
  obtain ⟨P, hP, hsingle⟩ := exists_vertex_classes_singleCrossing hσc hσb x₀
  obtain ⟨freeLeft, toCentre, hcentre, hleft, hwire⟩ :=
    exists_leftGenerators f hs.isHandlebody_left x₀ hτ hτc hτb
  choose ε R hR using hcircle
  choose c hc using fun i => hwire (σ i) ((R i).map
    ⟨Set.inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩)
  refine ⟨{
    genus := g
    edge := σ
    triangle := τ
    edge_injective := hσ
    triangle_injective := hτ
    edge_tree_connected := hσc
    edge_tree_bridge := hσb
    triangle_tree_connected := hτc
    triangle_tree_bridge := hτb
    splitting := hs
    base := x₀
    a := a
    b := b
    generators := hgen
    freeLeft := freeLeft
    freeRight := freeRight
    map_right_a := ha
    map_right_b := hb
    toVertex := fun v => (P v).map ⟨Subtype.val, continuous_subtype_val⟩
    toVertex_trans := fun e he p hp => map_trans_eq_of_upperEdgeLoop_eq_one P (hP e he) p hp
    map_freeRight := fun i p hp => ?_
    toCentre := toCentre
    toCentre_trans := hcentre
    map_freeLeft := hleft
    conjugator := c
    direction := fun i => -ε i
    map_left_b := fun i => ?_ }⟩
  · intro y h
    obtain ⟨l, t₀, hal, hl⟩ := hcross i
    have hy : FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(upperPiece f), M.carrier)) _ (upperEdgeLoop P (σ i)) = y :=
      map_upperEdgeLoop P (σ i) p hp
    rcases hsingle i l t₀ hl with hz | hz | hz
    · have h1 : freeRight (FreeGroup.of i) = 1 := (ha i).symm.trans (hal.trans hz)
      exact absurd ((map_eq_one_iff _ freeRight.injective).1 h1) (FreeGroup.of_ne_one i)
    · left
      exact (congrArg _ ((ha i).symm.trans (hal.trans hz))).trans hy
    · right
      exact (congrArg _ ((ha i).symm.trans (hal.trans hz))).trans
        ((map_inv _ _).trans (congrArg Inv.inv hy))
  · let ι : C(↥(lowerPiece f ∩ upperPiece f), ↥(lowerPiece f)) :=
      ⟨Set.inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩
    have e : freeLeft.symm (between (((R i).trans (mk (edgeCircle f (σ i)))).map ι)
        ((R i).map ι)) = c i * (wireWord T τ (σ i))⁻¹ * (c i)⁻¹ := by
      refine Eq.trans (congrArg freeLeft.symm ?_) (hc i)
      induction R i using Path.Homotopic.Quotient.ind with | mk A => ?_
      exact congrArg (fun A' => between A' ((mk A).map ι)) (congrArg mk
        (Path.map_trans A (edgeCircle f (σ i)) (continuous_inclusion inter_subset_left)))
    rw [hR i, map_zpow, map_between, map_zpow]
    exact (congrArg (fun x : FreeGroup (Fin g) => x ^ ((ε i : ℤˣ) : ℤ)) e).trans
      (by rw [conj_zpow, inv_zpow', Units.val_neg])

end Gauge.SplittingTorsion
