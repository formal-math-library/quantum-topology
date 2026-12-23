/-
Tangle diagrams placed into the holes of a wiring diagram, with regions chosen.
-/
import Canon.Lemmas.BarNatan.PlanarSubst
import Canon.Lemmas.BarNatan.RegionExists
import Canon.Lemmas.BarNatan.TangleOutside

/-!
# Composite tangle diagrams over a wiring diagram

The crossings, the arcs, the over strands and the directions of the strands through marked
points of the tangle diagram obtained by placing tangle diagrams into the holes of a planar arc
diagram depend only on the wiring diagram of the planar arc diagram.  This file builds, for a
wiring diagram that can be drawn in the disk, a tangle diagram with these data, its regions being
chosen; the lemmas on the Khovanov bracket, which does not see the regions, are stated for it.

## Main definitions

* `BarNatan.ArcDiagram.wireAct`, `BarNatan.ArcDiagram.wireActOriented`: a tangle diagram with
  the crossings, arcs and over strands of the diagrams placed into the holes of a wiring diagram.
* `BarNatan.TangleDiagram.CodeIso`, `BarNatan.OrientedTangleDiagram.CodeIso`: two tangle
  diagrams with the same crossings, arcs, over strands and directions, up to relabelling.
-/

namespace BarNatan

/-- The arcs of a tangle diagram can be drawn disjointly in the disk with the small disks around
the crossings removed. -/
theorem TangleDiagram.planar {k : ℕ} (T : TangleDiagram k) : T.arcs.IsDrawable :=
  T.isRegions.1

/-- A wiring diagram that can be drawn in the disk has regions. -/
theorem ArcDiagram.IsDrawable.exists_isRegions {ι : Type} [Fintype ι] [DecidableEq ι]
    {ks : ι → ℕ} {k : ℕ} {D : ArcDiagram ι ks k} (h : D.IsDrawable) :
    ∃ (n : ℕ) (region : ArcEnd ι ks k → Fin n) (base : Option ι → Fin n)
      (sides : Fin D.loops → Sym2 (Fin n)), D.IsRegions n region base sides := by
  obtain ⟨P, rfl⟩ := h.exists_planarArcCode
  exact ⟨_, _, _, _, P.isRegions⟩

/-- Tangle diagrams in disks, placed into the holes of a planar arc diagram, lie in a disk: the
arcs of the arc diagram and of the diagrams, glued along the boundaries of the holes, can be
drawn in the disk. -/
theorem ArcDiagram.isDrawable_subst_arcs {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}
    (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable) (T : ∀ i, TangleDiagram (ks i)) :
    ((D.subst fun i => (T i).arcs).reindex finSigmaFinEquiv).IsDrawable :=
  (ArcDiagram.isDrawable_reindex finSigmaFinEquiv _).2 (hD.subst fun i => (T i).planar)

/-- A tangle diagram with the crossings, the arcs and the over strands of the diagram obtained
by placing the tangle diagram `T i` into the hole `i` of a planar arc diagram with the wiring
diagram `D`, for every `i`.  Its crossings are those of `T 0`, followed by those of `T 1`, and
so on; its regions are chosen among the possible ones. -/
noncomputable def ArcDiagram.wireAct {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}
    (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable) (T : ∀ i, TangleDiagram (ks i)) :
    TangleDiagram k where
  numCrossings := ∑ i, (T i).numCrossings
  arcs := (D.subst fun i => (T i).arcs).reindex finSigmaFinEquiv
  oddOver c := (T (finSigmaFinEquiv.symm c).1).oddOver (finSigmaFinEquiv.symm c).2
  regions := (D.isDrawable_subst_arcs hD T).exists_isRegions.choose
  region := (D.isDrawable_subst_arcs hD T).exists_isRegions.choose_spec.choose
  base := (D.isDrawable_subst_arcs hD T).exists_isRegions.choose_spec.choose_spec.choose
  sides :=
    (D.isDrawable_subst_arcs hD T).exists_isRegions.choose_spec.choose_spec.choose_spec.choose
  isRegions :=
    (D.isDrawable_subst_arcs hD T).exists_isRegions.choose_spec.choose_spec.choose_spec.choose_spec

namespace TangleDiagram

variable {k : ℕ}

/-- Two tangle diagrams have the same crossings, arcs and over strands when they differ by a
relabelling: a renumbering of the crossings together with a rotation of the numbering of the four
darts at each crossing, which carries arcs to arcs and over strands to over strands, and the same
number of closed curves without crossings.  The regions play no part. -/
def CodeIso (T T' : TangleDiagram k) : Prop :=
  T.arcs.loops = T'.arcs.loops ∧ ∃ (e : T.Crossing ≃ T'.Crossing) (r : T.Crossing → Fin 4),
    (∀ x, T'.arcs.pair (relabel e r x) = relabel e r (T.arcs.pair x)) ∧
    ∀ c, T'.oddOver (e c) = (T.oddOver c != decide (r c = 1 ∨ r c = 3))

end TangleDiagram

namespace OrientedTangleDiagram

variable {s : List Bool}

/-- Two oriented tangle diagrams have the same crossings, arcs, over strands and directions of
the strands through marked points when they differ by a relabelling of the crossings and of
their darts which carries arcs to arcs, over strands to over strands and directions to
directions, and have the same number of closed curves without crossings.  The regions and the
directions of the closed curves without crossings play no part. -/
def CodeIso (T T' : OrientedTangleDiagram s) : Prop :=
  T.arcs.loops = T'.arcs.loops ∧
    ∃ (e : Fin T.numCrossings ≃ Fin T'.numCrossings) (r : Fin T.numCrossings → Fin 4),
      (∀ x, T'.arcs.pair (TangleDiagram.relabel e r x) =
        TangleDiagram.relabel e r (T.arcs.pair x)) ∧
      (∀ c, T'.oddOver (e c) = (T.oddOver c != decide (r c = 1 ∨ r c = 3))) ∧
      ∀ x, T'.start (TangleDiagram.relabel e r x) = T.start x

/-- Two records of one oriented tangle diagram have the same crossings, arcs, over strands and
directions. -/
theorem Iso.codeIso {T T' : OrientedTangleDiagram s} (h : T.Iso T') : T.CodeIso T' := by
  obtain ⟨e, r, eL, -, h1, h2, h3, -⟩ := h
  exact ⟨by simpa using Fintype.card_congr eL, e, r, h1, h2, h3⟩

end OrientedTangleDiagram

section ActOriented

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}

/-- The directions of the strands when oriented tangle diagrams are placed into the holes of an
oriented arc diagram, on all marked points of the arc diagram and of the tangle diagrams. -/
def ArcDiagram.actStart (T : ∀ i, OrientedTangleDiagram (ss i)) :
    ArcDiagram.SubstEnd (Fin d) (fun i => (ss i).length) s.length
      (fun i => Fin (T i).numCrossings) (fun _ _ => 4) → Bool :=
  Sum.elim (ArcDiagram.isStart ss s) (fun y => (T y.1).start y.2)

theorem ArcDiagram.actStart_substArc
    (D : ArcDiagram (Fin d) (fun i => (ss i).length) s.length) (hD : D.IsOrientedBy ss s)
    (T : ∀ i, OrientedTangleDiagram (ss i))
    (z : ArcDiagram.SubstEnd (Fin d) (fun i => (ss i).length) s.length
      (fun i => Fin (T i).numCrossings) (fun _ _ => 4)) :
    ArcDiagram.actStart T (ArcDiagram.substArc D (fun i => (T i).arcs) z) =
      !ArcDiagram.actStart T z := by
  rcases z with x | ⟨i, x⟩
  · exact hD x
  · exact (T i).start_pair x

theorem ArcDiagram.actStart_substSeam (T : ∀ i, OrientedTangleDiagram (ss i))
    (z : ArcDiagram.SubstEnd (Fin d) (fun i => (ss i).length) s.length
      (fun i => Fin (T i).numCrossings) (fun _ _ => 4))
    (hz : ArcDiagram.substSeam z ≠ z) :
    ArcDiagram.actStart T (ArcDiagram.substSeam z) = !ArcDiagram.actStart T z := by
  rcases z with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩
  · exact absurd rfl hz
  · change (T i).start (Sum.inl p) = !(!(ss i).get p)
    rw [(T i).start_outer, Bool.not_not]
  · change (!(ss i).get p) = !(T i).start (Sum.inl p)
    rw [(T i).start_outer]
  · exact absurd rfl hz

/-- An oriented tangle diagram with the crossings, the arcs, the over strands and the directions
of the strands through marked points of the diagram obtained by placing the oriented tangle
diagram `T i` into the hole `i` of an oriented planar arc diagram with the wiring diagram `D`,
for every `i`.  Its regions and the directions of its closed curves without crossings are
chosen among the possible ones. -/
noncomputable def ArcDiagram.wireActOriented
    (D : ArcDiagram (Fin d) (fun i => (ss i).length) s.length)
    (hD : D.IsDrawable) (hO : D.IsOrientedBy ss s) (T : ∀ i, OrientedTangleDiagram (ss i)) :
    OrientedTangleDiagram s :=
  { D.wireAct hD (fun i => (T i).toTangleDiagram) with
    start := fun x => ArcDiagram.actStart T
      (ArcDiagram.substIncl (ArcDiagram.reindexEndSymm finSigmaFinEquiv x))
    start_pair := fun x => by
      change ArcDiagram.actStart T (ArcDiagram.substIncl (ArcDiagram.reindexEndSymm
        finSigmaFinEquiv (ArcDiagram.reindexEnd finSigmaFinEquiv
          ((D.subst fun i => (T i).arcs).pair (ArcDiagram.reindexEndSymm finSigmaFinEquiv x))))) = _
      rw [ArcDiagram.reindexEndSymm_reindexEnd, ArcDiagram.substIncl_subst_pair]
      exact through_flip (ArcDiagram.actStart_substArc D hO T)
        (fun y hy => ArcDiagram.actStart_substSeam T y hy) _
    start_opp := fun c p => (T (finSigmaFinEquiv.symm c).1).start_opp (finSigmaFinEquiv.symm c).2 p
    start_outer := fun q => rfl
    left := fun l => (Quot.out ((D.wireAct hD fun i => (T i).toTangleDiagram).sides l)).1
    left_mem := fun l => Sym2.out_fst_mem _ }

/-- The relabelling that renumbers nothing and rotates nothing moves no marked point. -/
theorem TangleDiagram.relabel_refl_zero {k n : ℕ} (x : ArcEnd (Fin n) (fun _ => 4) k) :
    TangleDiagram.relabel (Equiv.refl (Fin n)) (fun _ => 0) x = x := by
  rcases x with q | ⟨c, p⟩
  · rfl
  · exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (add_zero p)))

/-- A result of placing oriented tangle diagrams into the holes of an oriented planar arc
diagram has the crossings, the arcs, the over strands and the directions of the diagram built
from the wiring diagrams alone. -/
theorem OrientedPlanarArcCode.IsActOriented.codeIso {D : OrientedPlanarArcCode (Fin d) ss s}
    {T : ∀ i, OrientedTangleDiagram (ss i)} {U : OrientedTangleDiagram s}
    (h : D.IsActOriented T U) :
    U.CodeIso (D.toPlanarArcCode.toArcDiagram.wireActOriented D.toPlanarArcCode.isRegions.1
      D.oriented T) := by
  obtain ⟨F, hF, rfl⟩ := h
  refine ⟨congrArg ArcDiagram.loops hF.1, Equiv.refl _, fun _ => 0, fun x => ?_, fun c => ?_,
    fun x => ?_⟩
  · exact (congrArg _ (TangleDiagram.relabel_refl_zero x)).trans
      ((congrArg (fun A : ArcDiagram _ _ _ => A.pair x) hF.1).symm.trans
        (TangleDiagram.relabel_refl_zero _).symm)
  · exact (Bool.xor_false _).symm
  · refine (congrArg _ (TangleDiagram.relabel_refl_zero x)).trans ?_
    rcases x with q | ⟨c, p⟩
    · rfl
    · rfl

end ActOriented

end BarNatan
