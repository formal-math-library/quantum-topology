/-
The combinatorial types of smoothings placed into the holes of a picture.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Placing.PlacedLoops
import Canon.Lemmas.BarNatan.CurveTable
import Canon.Lemmas.BarNatan.DiskCob3.PicturePlacing
import Canon.Lemmas.BarNatan.DiskCob3.Reading

/-!
# The combinatorial types of placed smoothings

Smoothings are placed into the holes of a picture.  The combinatorial type of the result is made of
their types and of the wiring diagram of the picture.

## Main result

* `BarNatan.ArcPicture.isReading_place`
-/

open Set Metric Topology FurtherNotions Jordan

noncomputable section

namespace BarNatan.ArcPicture

variable {ι : Type} {ks : ι → ℕ} {k : ℕ} {P : ArcPicture ι ks k} (hP : P.IsCollared)
  {D : ArcDiagram ι ks k} (hG : ∀ x, ∃ A ∈ P.arcs, IsArc A (P.mark x) (P.mark (D.pair x)))
  {S : ∀ i, DiskCob3.Smoothing (circlePoints (ks i))} {O : ∀ i, Smoothing (ks i)}
  {c : ∀ i, (O i).Loop → Set ℂ} (hS : ∀ i, (S i).IsReading (O i) (c i))

omit hS in
include hP in
/-- The marked points of the outer circle of a collared picture. -/
theorem mark_outer (q : Fin k) : P.mark (Sum.inl q) = DiskCob3.boundaryPoint k q := by
  refine (congrArg (P.point none) (hP.angle_eq none q)).trans ?_
  simp [HoledDisc.point, hP.start_none, DiskCob3.boundaryPoint]

omit hS in
include hP in
theorem angle_picture (i : ι) (p : Fin (ks i)) :
    (S i).picture.angle (Sum.inl p) = P.angle (Sum.inr ⟨i, p⟩) :=
  (hP.angle_eq (some i) p).symm

include hS in
theorem exists_isArc_picture (i : ι) (x : ArcEnd (Fin 0) (fun i => i.elim0) (ks i)) :
    ∃ A ∈ (S i).picture.arcs, IsArc A ((S i).picture.mark x)
      ((S i).picture.mark ((O i).toArcDiagram.pair x)) := by
  rcases x with q | ⟨i, -⟩
  · obtain ⟨A, hA, h⟩ := (DiskCob3.isReading_iff.1 (hS i)).1 q
    refine ⟨A, hA, ?_⟩
    rw [DiskCob3.Smoothing.mark_picture]
    exact (DiskCob3.Smoothing.mark_picture (S i) _).symm ▸ h
  · exact i.elim0

variable [Fintype ι] [DecidableEq ι]

include hP hG hS in
/-- The components of the result. -/
theorem pieces_actCurve : pieces (P.actCurve fun i => (S i).curve) =
    placedArcs D (fun i => (O i).toArcDiagram) P fun i => (S i).picture := by
  have hθ := angle_picture hP (S := S)
  have hK := exists_isArc_picture hS
  have h : P.actCurve (fun i => (S i).curve) =
      ⋃₀ placedArcs D (fun i => (O i).toArcDiagram) P fun i => (S i).picture := by
    rw [sUnion_placedArcs]
    refine congrArg (⋃₀ P.arcs ∪ ·) (iUnion_congr fun i => ?_)
    rw [DiskCob3.Smoothing.sUnion_picture]
    exact image_congr fun z _ => (inHole_eq_coord (E := fun i => (S i).picture) rfl z).symm
  rw [h]
  exact image_connectedComponentIn_sUnion finite_placedArcs
    (fun _ => isClosed_and_isConnected_of_mem_placedArcs hθ hG hK)
    (pairwiseDisjoint_placedArcs hθ hG hK)

variable {L : Fin D.loops → Set ℂ} (hL : BijOn L univ {A ∈ P.arcs | IsJordanCurve A})
  (hD : D.IsDrawable)

include hG hS hL hD in
/-- **The combinatorial type of placed smoothings.** -/
theorem isReading_place : (place hP S).IsReading (D.smoothing O)
    (placedLoop D (fun i => (O i).toArcDiagram) P (fun i => (S i).picture) L c) := by
  refine DiskCob3.isReading_iff.2 ⟨fun q => ?_, ?_⟩
  · have : IsEmpty (Σ _ : ι, Fin 0) := isEmpty_sigma.2 fun _ => inferInstance
    have h := isArc_seamCurve (angle_picture hP (S := S)) hG (exists_isArc_picture hS)
      (z := Sum.inl (Sum.inl q)) rfl
    have h1 : through (ArcDiagram.substArc D fun i => (O i).toArcDiagram) ArcDiagram.substSeam
        (Sum.inl (Sum.inl q)) = Sum.inl (Sum.inl ((D.smoothing O).pair q)) := by
      rw [hD.smoothing_pair O q]
      refine (ArcDiagram.substIncl_subst_pair D _ (Sum.inl q)).symm.trans ?_
      rw [← ArcDiagram.inl_outerPair]
      rfl
    rw [h1] at h
    refine ⟨_, (pieces_actCurve hP hG hS).symm.subset (Or.inr ⟨Sum.inl (Sum.inl q), rfl⟩), ?_⟩
    rw [← mark_outer hP, ← mark_outer hP]
    exact h
  · have := bijOn_placedLoop (angle_picture hP (S := S)) hG (exists_isArc_picture hS) hL
      fun i => (DiskCob3.isReading_iff.1 (hS i)).2
    rwa [← pieces_actCurve hP hG hS] at this

end BarNatan.ArcPicture

end
