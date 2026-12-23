import Canon.Lemmas.FiniteTypeFoundations.Join.OrderingPerms
import Canon.Lemmas.FiniteTypeFoundations.QTangle.GlueJoin
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.JoinMaps
import Canon.Lemmas.Jacobi.GaussianParts.Recolour
import Canon.Lemmas.Jacobi.SymmetrizationLegCount
import Canon.Lemmas.StrandChord.GluePull
import Canon.Lemmas.FiniteTypeFoundations.QTangle.LowDegree

/-!
# Numbering the components of a skeleton

Along a numbering of the components of a skeleton, diagrams, chord diagrams and their
symmetrisations are carried to diagrams on the numbered components.

## Main definitions and results

* `FiniteTypeFoundations.joinSpace_symmetrizeClose`: symmetrisation commutes with numbering.
* `FiniteTypeFoundations.completedChordsToJacobi_rename`: so does the map from chord diagrams.
* `FiniteTypeFoundations.QTangleDecomposition.renamed`: a q-tangle diagram with numbered components.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi StrandChord

variable {X : Type} {p : ℕ} (e : X ≃ Fin p) (closed : X → Bool)

/-- A numbering of the components is a joining with one piece to each. -/
theorem isJoining_numbering :
    IsJoining (skeletonKinds closed) (skeletonKinds fun y => closed (e.symm y))
      fun y => [e.symm y] :=
  isJoining_equiv e.symm (fun _ => rfl) (skeletonKinds_interval_or_circle _)

/-- A numbering of intervals. -/
theorem isJoining_numbering_intervals :
    IsJoining (skeletonKinds fun _ : X => false) (skeletonKinds fun _ : Fin p => false)
      fun y => [e.symm y] :=
  isJoining_numbering e fun _ => false

/-- Changing colours along a numbering renames the sites. -/
theorem recolour_numbering_of {k : Type*} [CommRing k] (D : TangleDiagram X) :
    GaussianParts.recolour (κ := fun _ : X => SiteKind.asterisk) (fun _ => rfl) e
        (TangleSpace.of k (fun _ : X => SiteKind.asterisk) D) =
      TangleSpace.of k (colourKinds p)
        (D.join (fun y => [e.symm y]) (isJoining_numbering e fun _ => false).toIsCutting) := by
  rw [GaussianParts.recolour_of, GaussianParts.of_eq_openClass]
  refine congrArg (fun c => GaussianParts.openClass k c (D.graph.cls k)) (funext fun l => ?_)
  exact (TangleDiagram.site_eq_of_mem (D.join _ _) (s := e (D.site l))
    (List.mem_flatMap.mpr ⟨D.site l, by simp, D.mem_legs_site l⟩)).symm

variable [Fintype X] [DecidableEq X]

/-- **Symmetrisation and closing commute with the numbering.** -/
theorem joinSpace_symmetrizeClose (x : TangleSpace ℚ (fun _ : X => SiteKind.asterisk)) :
    joinSpace ℚ (isJoining_numbering e closed) (symmetrizeClose closed x) =
      TangleSpace.closeStrands ℚ (fun _ : Fin p => SiteKind.interval)
        (skeletonKinds fun y => closed (e.symm y))
        (fun y => by cases h : closed (e.symm y) <;> simp [skeletonKinds, h])
        (symmetrization ℚ (List.finRange p) (colourKinds p) (fun _ => SiteKind.interval)
          (List.nodup_finRange p) (fun _ _ => ⟨rfl, rfl⟩)
          (fun t ht => absurd (List.mem_finRange t) ht)
          (GaussianParts.recolour (κ := fun _ : X => SiteKind.asterisk) (fun _ => rfl) e x)) := by
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]
  | hof D =>
    set hcut := (isJoining_numbering e fun _ => false).toIsCutting
    set E := D.join (fun y => [e.symm y]) hcut
    have hsite : ∀ l, E.site l = e (D.site l) := fun l => TangleDiagram.site_eq_of_mem _
      (List.mem_flatMap.mpr ⟨D.site l, by simp, D.mem_legs_site l⟩)
    have hnum : ∀ y, E.numLegs y = D.numLegs (e.symm y) := fun y => by
      simp [E, TangleDiagram.join, TangleDiagram.numLegs]
    rw [symmetrizeClose, LinearMap.comp_apply, symmetrization_of, recolour_numbering_of,
      symmetrization_of]
    simp only [map_smul, map_list_sum, List.map_map]
    refine congrArg₂ (· • ·) ?_ ?_
    · rw [Finset.prod_map_toList, ← List.ofFn_eq_map, List.prod_ofFn]
      exact Fintype.prod_equiv e _ _ fun x => by rw [hnum, e.symm_apply_apply]
    · rw [sum_map_reorderings _ (Finset.nodup_toList _),
        sum_map_reorderings _ (List.nodup_finRange p)]
      refine Finset.sum_congr (Finset.ext fun π => ?_) fun π _ => ?_
      · rw [mem_legPerms]
        refine Iff.trans ?_ mem_legPerms.symm
        refine forall_congr' fun l => ?_
        change _ ↔ E.site (π l) = E.site l ∧ _
        simp only [Finset.mem_toList, Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff,
          and_true, List.mem_finRange]
        exact ⟨fun h => (hsite (π l)).trans ((congrArg e h).trans (hsite l).symm), fun h =>
          e.injective ((hsite (π l)).symm.trans (h.trans (hsite l)))⟩
      · simp only [Function.comp_apply, TangleSpace.closeStrands_of, joinSpace_of]
        refine TangleSpace.of_iso (TangleDiagram.Iso.of_same rfl (fun y => ?_) _ _ _ _ _ _ _ _)
        simp [TangleDiagram.join, TangleDiagram.permLegs]
        exact fun a _ => rfl

variable {R : Type*} [CommRing R]

/-- Closing the strands of the image of chord diagrams on intervals. -/
theorem closeStrands_completedChordsToJacobi {Y : Type} [DecidableEq Y] (closed : Y → Bool)
    (y : CompletedChordAlgebra R Y) (d : ℕ) :
    (completedChordsToJacobi R closed y).1 d =
      TangleSpace.closeStrands R (skeletonKinds fun _ : Y => false) (skeletonKinds closed)
        (fun t => by cases h : closed t <;> simp [skeletonKinds, h])
        ((completedChordsToJacobi R (fun _ => false) y).1 d) := by
  rw [completedChordsToJacobi_apply, completedChordsToJacobi_apply]
  generalize GradedCompletion.component (ChordAlgebra.degreePart R Y) d y = a
  induction a using ChordAlgebra.induction_smul_of with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul_of r D =>
    simp only [map_smul, chordsToJacobi_of, TangleSpace.closeStrands_of]

omit [Fintype X] in
/-- **The map from chord diagrams commutes with the numbering.** -/
theorem completedChordsToJacobi_rename (y : CompletedChordAlgebra R X) (d : ℕ) :
    (completedChordsToJacobi R (fun i => closed (e.symm i))
        (CompletedChordAlgebra.pull R (fun i => some (e.symm i)) y)).1 d =
      joinSpace R (isJoining_numbering e closed) ((completedChordsToJacobi R closed y).1 d) := by
  have hp : Function.Injective fun s : X => (e s, 0) := fun a b h => e.injective (Prod.mk.inj h).1
  have hf : ∀ (i : Fin p) (s : X), some (e.symm i) = some s ↔ e s = i := fun i s => by
    rw [Option.some_inj, Equiv.symm_apply_eq, eq_comm]
  rw [closeStrands_completedChordsToJacobi, closeStrands_completedChordsToJacobi closed,
    ← closeStrands_joinSpace _ _ (isJoining_numbering_intervals e)]
  refine congrArg _ ?_
  rw [completedChordsToJacobi_apply, completedChordsToJacobi_apply,
    CompletedChordAlgebra.component_pull, ChordAlgebra.pull_eq_glue_of_injective hf]
  exact chordsToJacobi_glue hp (isJoining_numbering_intervals e)
    (fun i s hs => by rw [List.mem_singleton.mp hs, e.apply_symm_apply])
    (fun i => ⟨[e.symm i], SiteKind.SameLegs.of_eq _ rfl, List.pairwise_singleton _ _⟩) R _

namespace QTangleDecomposition

variable {X Y : Type} (D : QTangleDecomposition X) (e : X ≃ Y)

/-- The diagram with its components renamed along `e`. -/
def renamed : QTangleDecomposition Y where
  levels := D.levels
  top := D.top
  bottom := D.bottom
  joins := D.joins
  closed i := D.closed (e.symm i)
  walk i := D.walk (e.symm i)
  walk_nodup i := D.walk_nodup _
  covers s hs :=
    ⟨e (D.componentOf ⟨s, hs⟩),
      (D.componentOf_eq_iff ⟨s, hs⟩ _).mp (e.symm_apply_apply _).symm,
      fun i hi => by rw [(D.componentOf_eq_iff ⟨s, hs⟩ _).mpr hi, e.apply_symm_apply]⟩
  walk_ne_nil i := D.walk_ne_nil _
  walk_arc i := D.walk_arc _
  walk_circle i := D.walk_circle _
  walk_start i := D.walk_start _

/-- The components of the renamed diagram. -/
theorem componentOf_renamed (s : D.Strand) :
    (D.renamed e).componentOf s = e (D.componentOf s) :=
  ((D.renamed e).componentOf_eq_iff s _).mpr (by
    change s.1 ∈ D.walk (e.symm (e (D.componentOf s)))
    rw [e.symm_apply_apply]
    exact (D.componentOf_eq_iff s _).mp rfl)

variable [DecidableEq X] [Fintype Y] [DecidableEq Y] {R : Type*} [CommRing R] [Algebra ℚ R]
  (Φ : CompletedChordAlgebra R (Fin 3))

/-- The composite value of the renamed diagram. -/
theorem compositeValue_renamed :
    (D.renamed e).compositeValue Φ =
      CompletedChordAlgebra.pull R (fun i => some (e.symm i)) (D.compositeValue Φ) := by
  have hf : ∀ (i : Y) (s : X), some (e.symm i) = some s ↔ e s = i := fun i s => by
    rw [Option.some_inj, Equiv.symm_apply_eq, eq_comm]
  have hpiece : (D.renamed e).piece = fun s : D.Strand => (e (D.piece s).1, (D.piece s).2) :=
    funext fun s => by
      change ((D.renamed e).componentOf s, _) = _
      rw [componentOf_renamed D e s]
      exact Prod.ext rfl (congrArg (fun x => (D.walk x).idxOf s.1) (e.symm_apply_apply _))
  rw [compositeValue, compositeValue,
    CompletedChordAlgebra.pull_glue_of_injective hf (piece_injective D), hpiece]
  rfl

omit [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- The renamed diagram has the same minima. -/
theorem numMinima_renamed (i : Y) :
    (D.renamed e).numMinima i = D.numMinima (e.symm i) :=
  rfl

/-- The value with powers of `ν` of the renamed diagram, in some order of the components. -/
theorem pull_withNu_renamed [Fintype X] (n : X → ℕ) :
    CompletedChordAlgebra.pull R (fun i => some (e.symm i)) (D.withNu Φ n) =
      (((Finset.univ.toList.map e).map fun i =>
        CompletedChordAlgebra.pull R (fun j => if j = i then some (0 : Fin 1) else none)
          (nu Φ ^ n (e.symm i))).prod * (D.renamed e).compositeValue Φ) := by
  rw [compositeValue_renamed, withNu, map_mul, map_list_prod, List.map_map, List.map_map]
  congr 2
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply, onComponent, CompletedChordAlgebra.pull_pull,
    e.symm_apply_apply, Option.bind_some]
  refine congrArg (fun f => CompletedChordAlgebra.pull R f (nu Φ ^ n x)) (funext fun i => ?_)
  simp only [Equiv.symm_apply_eq]

end QTangleDecomposition

end FiniteTypeFoundations

end
