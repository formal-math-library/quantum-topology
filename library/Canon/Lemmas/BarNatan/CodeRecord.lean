/-
Every code of a link diagram is drawn by a record without ends.
-/
import Canon.BarNatan.LinkCode
import Canon.Lemmas.BarNatan.RegionExists

/-!
# Records of codes

A code `Diagram.PD` is planar by definition, so its arcs form a drawable arc diagram and have
regions.  With the directions of an orientation and any side of each closed curve on the left this
is a record of the code.

## Main results

* `BarNatan.OrientedTangleDiagram.exists_toCode_eq`: every code, its free curves all directed
  `false`, is the code of a record.
-/

namespace BarNatan

/-- The arcs of a code of a link diagram, the crossings being holes with four points. -/
def ArcDiagram.ofPD (P : Diagram.PD) : ArcDiagram (Fin P.numCrossings) (fun _ => 4) 0 where
  pair x := Sum.inr ⟨(P.edge (OrientedTangleDiagram.dartOf x)).1,
    (P.edge (OrientedTangleDiagram.dartOf x)).2⟩
  pair_pair x := by
    refine (congrArg (fun d : P.Dart => (Sum.inr ⟨d.1, d.2⟩ :
      ArcEnd (Fin P.numCrossings) (fun _ => 4) 0)) (P.edge_edge _)).trans ?_
    exact OrientedTangleDiagram.inr_dartOf x
  pair_ne x h := P.edge_ne (OrientedTangleDiagram.dartOf x)
    (congrArg OrientedTangleDiagram.dartOf h)
  loops := P.loops

/-- The arcs of a code are drawable. -/
theorem ArcDiagram.isDrawable_ofPD (P : Diagram.PD) : (ofPD P).IsDrawable := by
  refine isDrawable_of_forall_exists_potential fun z hz _ hin => ?_
  obtain ⟨g, hg, hgz⟩ := Diagram.exists_flow_potential P.edge P.edge_edge P.edge_ne
    ((Diagram.isPlanarPairing_iff P.edge_edge).1 P.planar.out)
    (fun d => z (Sum.inr ⟨d.1, d.2⟩)) (fun d => hz (Sum.inr ⟨d.1, d.2⟩)) hin
  refine ⟨fun x => g (OrientedTangleDiagram.dartOf x), fun x => ?_, fun x => ?_⟩
  · exact (congrArg (fun y => g (OrientedTangleDiagram.dartOf y))
      (rotPerm_inr_dart (P.edge (OrientedTangleDiagram.dartOf x)).1
        (P.edge (OrientedTangleDiagram.dartOf x)).2)).trans (hg _)
  · exact (congrArg (fun y => (z y : ℚ)) (OrientedTangleDiagram.inr_dartOf x).symm).trans
      (hgz _)

namespace OrientedTangleDiagram

/-- Every code, its free curves all directed `false`, is the code of a record. -/
theorem exists_toCode_eq (P : Diagram.PD) (o : P.Orientation) :
    ∃ T : OrientedTangleDiagram [],
      T.toCode = ⟨P, o.out, o.out_edge, o.out_opp, fun _ => false⟩ := by
  obtain ⟨⟨A, n, ⟨region, base, sides⟩, hR⟩, hA⟩ :=
    (ArcDiagram.isDrawable_ofPD P).exists_planarArcCode
  obtain rfl : A = ArcDiagram.ofPD P := hA
  refine ⟨{
    numCrossings := P.numCrossings
    arcs := ArcDiagram.ofPD P
    oddOver := P.oddOver
    regions := n
    region := region
    base := base
    sides := sides
    isRegions := hR
    start := fun x => o.out (dartOf x)
    start_pair := fun x => o.out_edge _
    start_opp := fun c p => o.out_opp (c, p)
    start_outer := fun q => q.elim0
    left := fun l => (sides l).out.1
    left_mem := fun l => Sym2.out_fst_mem _ }, ?_⟩
  have key : ∀ (io : P.Dart → Bool) (h : ∀ c i, io (c, i + 1) = !io (c, i)), io = P.isOver →
      (⟨{ P with isOver := io, isOver_rot := h },
        ⟨o.out, o.out_edge, o.out_opp, fun _ => false⟩⟩ : Σ Q : Diagram.PD, Q.Orientation) =
        ⟨P, o.out, o.out_edge, o.out_opp, fun _ => false⟩ := by
    rintro _ _ rfl
    rfl
  exact key (Diagram.PD.overOfOdd P.oddOver) (Diagram.PD.overOfOdd_rot _)
    (funext fun d => (P.isOver_eq d.1 d.2).symm)

end OrientedTangleDiagram

end BarNatan
