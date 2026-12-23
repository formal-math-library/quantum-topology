/-
Two world sheets on the closed disc.
-/
import Canon.DefectTQFT.FRS.WorldSheet
import Canon.Lemmas.DefectTQFT.FRS.SurfacePairs
import Canon.DefectTQFT.FRS.Witnesses.DiscGeometry

/-!
# World sheets on the disc

The closed unit disc with the orientation of the plane, without insertions, or with one bulk
insertion at the centre and two boundary insertions at the ends of the horizontal diameter.

## Main definitions

* `DefectTQFT.FRS.DiscWitness.plainDisc M`: the disc with the boundary labelled `M`.
* `DefectTQFT.FRS.DiscWitness.disc`: the disc with three insertions.
-/

open CategoryTheory MonoidalCategory MonObj Module Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace

noncomputable section

universe w v u


namespace DefectTQFT.FRS.DiscWitness

theorem isPositivePair_iff (p : Disc) (u v : TangentSpace (𝓡∂ 2) p) :
    IsPositivePair (ClosedBall.orientation 2) p u v ↔
      0 < area (planeVector p u) (planeVector p v) :=
  exists_basis_iff p u v

/-- At a point of the circle a positive boundary vector is a tangent one turning clockwise. -/
theorem isBoundaryPositive_iff {p : Disc} (hp : ‖p.val‖ = 1) (v : TangentSpace (𝓡∂ 2) p) :
    IsBoundaryPositive (ClosedBall.orientation 2) p v ↔
      inner ℝ (planeVector p v) p.val = 0 ∧ 0 < area (planeVector p v) p.val :=
  clockwise_iff hp v

section Sheets

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A]

/-- The disc without insertions, its boundary labelled by the module `M`. -/
def plainDisc (M : Mod C A) : WorldSheet k A where
  carrier := Disc
  orientation := ClosedBall.orientation 2
  Bulk := Empty
  bulkPt := Empty.elim
  bulkPt_interior b := b.elim
  bulkPt_injective b := b.elim
  bulkVec b := b.elim
  bulkVec_ne_zero b := b.elim
  bulkLeft := Empty.elim
  bulkRight := Empty.elim
  bulkField b := b.elim
  bulkField_mem b := b.elim
  Bdry := Empty
  bdryPt := Empty.elim
  bdryPt_boundary b := b.elim
  bdryPt_injective b := b.elim
  bdryVec b := b.elim
  bdryVec_ne_zero b := b.elim
  bdryVec_tangent b := b.elim
  bdryColour := Empty.elim
  bdrySource := Empty.elim
  bdryTarget := Empty.elim
  bdryField b := b.elim
  bdryField_mem b := b.elim
  segmentLabel _ := M
  isLocallyConstant_segmentLabel := IsLocallyConstant.const M
  segmentLabel_near b := b.elim

/-- The disc with a bulk insertion `(U, V, φ)` at the centre, with germ to the right, and the
boundary insertions `(M, N, W, ψ)` at the right and `(N, M, W', ψ')` at the left end of the
horizontal diameter, both with germs downwards.  The lower half of the circle carries `M`. -/
def disc (U V : C) (φ : bulkFields k A U V) (M N : Mod C A) (W W' : C)
    (ψ : boundaryFields k M N W) (ψ' : boundaryFields k N M W') : WorldSheet k A where
  carrier := Disc
  orientation := ClosedBall.orientation 2
  Bulk := Unit
  bulkPt _ := ClosedBall.mk 0 (by simp)
  bulkPt_interior _ := by
    rw [ClosedBall.interior_eq]
    simp
  bulkPt_injective _ _ _ := rfl
  bulkVec _ := discVector _ (EuclideanSpace.single 0 1)
  bulkVec_ne_zero _ := discVector_ne_zero _ (by simp)
  bulkLeft _ := U
  bulkRight _ := V
  bulkField _ := φ.1
  bulkField_mem _ := φ.2
  Bdry := Bool
  bdryPt := diameterEnd
  bdryPt_boundary := diameterEnd_mem_boundary
  bdryPt_injective a b h := by
    have := congrArg (fun x : Disc => x.val 0) h
    cases a <;> cases b <;> simp [val_diameterEnd] at this ⊢ <;> norm_num at this
  bdryVec b := discVector _ (-EuclideanSpace.single 1 1)
  bdryVec_ne_zero b := discVector_ne_zero _ (by simp)
  bdryVec_tangent b :=
    (chart_zero_iff (norm_diameterEnd b) (discVector _ (-EuclideanSpace.single 1 1))).1.2 (by
      rw [planeVector_discVector]
      simp [val_diameterEnd, EuclideanSpace.inner_single_left])
  bdryColour b := if b then W else W'
  bdrySource b := if b then M else N
  bdryTarget b := if b then N else M
  bdryField b := match b with
    | true => ψ.1
    | false => ψ'.1
  bdryField_mem b := match b with
    | true => ψ.2
    | false => ψ'.2
  segmentLabel x := if x.1.val 1 < 0 then M else N
  isLocallyConstant_segmentLabel := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hc : Continuous fun y : ↥((𝓡∂ 2).boundary Disc \ Set.range diameterEnd) => y.1.val 1 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.comp
        (ClosedBall.continuous_val.comp continuous_subtype_val)
    rcases lt_or_gt_of_ne (val_one_ne_zero x) with h | h
    · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with y hy
      simp [hy, h]
    · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with y hy
      simp [not_lt.2 hy.le, not_lt.2 h.le]
  segmentLabel_near b v hv := by
    obtain ⟨h1, h2⟩ := (isBoundaryPositive_iff (norm_diameterEnd b) v).1 hv
    refine ⟨_, exists_pos_chart_mul b h1 h2, fun x hx => ?_⟩
    obtain ⟨r, hr, he⟩ := hx
    simp only [tangentCoord]
    rw [he]
    cases b <;> simp only [Bool.false_eq_true, if_true, if_false]
    · exact ⟨fun h => if_neg (by nlinarith), fun h => if_pos (by nlinarith)⟩
    · exact ⟨fun h => if_pos (by nlinarith), fun h => if_neg (by nlinarith)⟩

end Sheets

end DefectTQFT.FRS.DiscWitness

end
