import Canon.CobordismSingularities.Structured.Proofs.Excision.TuplePath

/-!
# Bordisms with empty stratum of the greatest codimension

At every level the bordisms over spaces of labels of length `k + 1` whose stratum of codimension
`k + 1` is empty are weakly equivalent to those of length `k`, by the map that puts `1` in the new
radial coordinate.

## Main definitions

* `CobordismSingularities.Structured.Excision.topEmptyPart X K m`: these bordisms, at a level.

## Main results

* `CobordismSingularities.Structured.Excision.isWeakEquivalence_toTopEmpty`: the inclusion of the
  shorter length into this part is a weak equivalence.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat
open CobordismSingularities.Reduction (enumPath enumTriple topRetract preimage_map_enumTriple
  preimage_map_topRetract enumTriple_zero topRetract_shift image_shift_topRetract)
open CobordismSingularities.Collar (bulkBody bulkCoord)

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k m l : ℕ} {X : StructuredShape n (k + 1)}

/-- With empty top stratum the identifications of the walls along it are empty. -/
theorem TopEmpty.walls_last {K : Fin n → ℕ} {p : X.Tuple m K l} (hp : TopEmpty p)
    (j : Fin ((Fin.last k : ℕ) + 1)) (β : Fin m) : p.walls (Fin.last k) j β = ∅ := by
  obtain ⟨ι, hW, -⟩ := p.2.2.2.1 (Fin.last k) j β
  refine hW.trans (Set.image_eq_empty.2 (Set.eq_empty_iff_forall_notMem.2 ?_))
  rintro q ⟨zS, hS, -⟩
  exact Set.eq_empty_iff_forall_notMem.1 (hp β) zS hS

/-- At the weights zero a path along an enumeration moves nothing. -/
theorem pathWall_enumPath_zero (e : ℕ → ℕ) (c : ℝ) (W : Set (WallGraph n l)) :
    pathWall (fun t => enumPath e t c) (fun t => enumPath e t 0)
      (fun _ : Fin (l + 1) => (0 : ℝ)) '' W = W := by
  refine (Set.image_congr fun x _ => ?_).trans (Set.image_id W)
  simp [pathWall, pathSource, pathTime, ExtSimplex.stepTime_zero, Reduction.enumPath_zero]

section Levels

variable (X) (K : (Fin n → SimplexCategory)ᵒᵖ)

/-- The bordisms with empty top stratum, at a level. -/
def topEmptyPart (m : ℕ) : ((X.bord.obj m).obj K).Subcomplex where
  obj _ := {p | TopEmpty p}
  map f p hp β := by
    show GraphInf.map f.unop.toOrderHom ⁻¹' p.strata (Fin.last (k + 1)) β = ∅
    rw [show p.strata (Fin.last (k + 1)) β = ∅ from hp β, Set.preimage_empty]

variable {X K}

/-- Two simplices of a level with the same intervals, strata and walls are equal. -/
theorem level_ext {k' : ℕ} {Y : StructuredShape n k'} {L : SimplexCategoryᵒᵖ}
    {p q : ((Y.bord.obj m).obj K).obj L} (hI : p.1.1 = q.1.1)
    (hG : ∀ j β, p.1.2.1 j β = q.1.2.1 j β) (hW : ∀ i j β, p.1.2.2 i j β = q.1.2.2 i j β) :
    p = q :=
  StructuredShape.Tuple.ext hI hG hW

/-- The retraction, on the levels. -/
def retractTopEmpty :
    (topEmptyPart X K m : SSet.{0}) ⟶ ((X.truncate k (Nat.le_succ k)).bord.obj m).obj K where
  app L := TypeCat.ofHom fun p =>
    ⟨(p.1.1.1, fun j β => topRetract k '' p.1.1.2.1 j.castSucc β,
      fun i j β => tailWall k '' p.1.1.2.2 i.castSucc j β), isTuple_retract p.2⟩
  naturality L L' f := by
    ext p : 3
    exact level_ext rfl
      (fun j β => (preimage_map_topRetract f.unop.toOrderHom (p.1.1.2.1 j.castSucc β)).symm)
      fun i j β => (preimage_map_pathWall f.unop.toOrderHom (fun _ => 0)
        (fun _ => Reduction.topTail k 1) (fun _ => Reduction.topTail k 0)
        (p.1.1.2.2 i.castSucc j β)).symm

/-- A simplex with empty top stratum moved along the path. -/
def pathTopEmpty {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (p : (topEmptyPart X K m : SSet.{0}).obj L) : (topEmptyPart X K m : SSet.{0}).obj L :=
  ⟨⟨(p.1.1.1, fun j β => enumTriple (bulkCoord k) w 1 '' p.1.1.2.1 j β,
      fun i j β => pathWall (fun t => enumPath (bulkCoord k) t 1)
        (fun t => enumPath (bulkCoord k) t 0) w '' p.1.1.2.2 i j β), isTuple_pathTop p.2 w⟩,
    fun β => by
      show enumTriple (bulkCoord k) w 1 '' p.1.1.2.1 (Fin.last (k + 1)) β = ∅
      rw [show p.1.1.2.1 (Fin.last (k + 1)) β = ∅ from p.2 β, Set.image_empty]⟩

/-- **The inclusion of the shorter length into the bordisms with empty top stratum is a weak
equivalence**: any map that keeps the intervals and moves the graphs off the new hyperplane. -/
theorem isWeakEquivalence_toTopEmpty
    (ι : ((X.truncate k (Nat.le_succ k)).bord.obj m).obj K ⟶ (topEmptyPart X K m : SSet.{0}))
    (hI : ∀ L q, (ι.app L q).1.1.1 = q.1.1)
    (hG : ∀ L q j β, (ι.app L q).1.1.2.1 j.castSucc β = GraphInf.shift 1 '' q.1.2.1 j β)
    (hW : ∀ L q i j β, (ι.app L q).1.1.2.2 i.castSucc j β = WallGraph.shift '' q.1.2.2 i j β) :
    HigherCat.IsWeakEquivalence ι := by
  refine Reduction.isWeakEquivalence_of_timed ι retractTopEmpty
    (fun L w q => ⟨(q.1.1, fun j β => enumTriple (bulkBody k) w 1 '' q.1.2.1 j β,
      fun i j β => pathWall (fun t => enumPath (bulkBody k) t 1)
        (fun t => enumPath (bulkBody k) t 0) w '' q.1.2.2 i j β), isTuple_pathBody q w⟩)
    (fun f w q => level_ext rfl
      (fun j β => preimage_map_enumTriple f.unop.toOrderHom w 1 (q.1.2.1 j β))
      fun i j β => preimage_map_pathWall f.unop.toOrderHom w _ _ (q.1.2.2 i j β))
    (fun L q => level_ext rfl (fun j β => ?_) fun i j β => ?_)
    (fun L q => level_ext (hI L q).symm (fun j β => ?_) fun i j β => ?_)
    (fun L w p => pathTopEmpty w p)
    (fun f w p => Subtype.ext (level_ext rfl
      (fun j β => preimage_map_enumTriple f.unop.toOrderHom w 1 (p.1.1.2.1 j β))
      fun i j β => preimage_map_pathWall f.unop.toOrderHom w _ _ (p.1.1.2.2 i j β)))
    (fun L p => ?_) fun L p => ?_
  · show enumTriple (bulkBody k) (fun _ => 0) 1 '' q.1.2.1 j β = q.1.2.1 j β
    exact (Set.image_congr fun z _ => enumTriple_zero 1 z).trans (Set.image_id _)
  · exact pathWall_enumPath_zero _ _ _
  · show _ = topRetract k '' (ι.app L q).1.1.2.1 j.castSucc β
    refine Eq.trans ?_ (congrArg (fun A => topRetract k '' A) (hG L q j β)).symm
    exact ((Set.image_image _ _ _).trans (Set.image_congr fun z _ => topRetract_shift z)).symm
  · show _ = tailWall k '' (ι.app L q).1.1.2.2 i.castSucc j β
    refine Eq.trans ?_ (congrArg (fun A => tailWall k '' A) (hW L q i j β)).symm
    exact ((Set.image_image _ _ _).trans (Set.image_congr fun z _ => tailWall_shift z)).symm
  · refine Subtype.ext (level_ext rfl (fun j β => ?_) fun i j β => ?_)
    · exact (Set.image_congr fun z _ => enumTriple_zero 1 z).trans (Set.image_id _)
    · exact pathWall_enumPath_zero _ _ _
  · refine Subtype.ext (level_ext (hI L (retractTopEmpty.app L p)).symm
      (Reduction.forall_fin_top ?_ ?_) fun i => ?_)
    · intro β
      show enumTriple (bulkCoord k) (fun _ => 1) 1 '' p.1.1.2.1 (Fin.last (k + 1)) β = _
      rw [show p.1.1.2.1 (Fin.last (k + 1)) β = ∅ from p.2 β, Set.image_empty]
      exact ((ι.app L (retractTopEmpty.app L p)).2 β).symm
    · intro j β
      exact ((hG L (retractTopEmpty.app L p) j β).trans (image_shift_topRetract _)).symm
    · induction i using Fin.lastCases with
      | last =>
        intro j β
        show _ '' p.1.1.2.2 (Fin.last k) j β = _
        rw [show p.1.1.2.2 (Fin.last k) j β = ∅ from TopEmpty.walls_last p.2 j β, Set.image_empty]
        exact (TopEmpty.walls_last (ι.app L (retractTopEmpty.app L p)).2 j β).symm
      | cast i =>
        intro j β
        exact ((hW L (retractTopEmpty.app L p) i j β).trans (image_shift_tailWall _)).symm

end Levels

end CobordismSingularities.Structured.Excision
