/-
The bottom tangles with one unknotted component and any framing, and the empty tangle.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Basic
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.BottomArc

/-!
# Unknotted bottom tangles

In the cube the trivial bottom tangle with one component is a half circle in the plane of middle
depth from the right bottom point to the left one, with the blackboard framing.  Turning the disc
coordinate `n` times along the component gives it the framing `n`.

## Main definitions

* `FiniteTypeFoundations.emptyTangle`: the empty tangle in the cube.
* `FiniteTypeFoundations.twistedBottomTangle n`: the unknotted bottom component with framing `n`.
* `FiniteTypeFoundations.unknottedTopTangle`: the unknotted top component with framing `0`.
-/

open Set Topology Metric

noncomputable section

namespace FiniteTypeFoundations

/-- The component of a bottom tangle with one component. -/
abbrev theArc : ArcIndex 0 1 :=
  Sum.inr 0

theorem eq_theArc : ∀ a : ArcIndex 0 1, a = theArc
  | .inl a => a.elim0
  | .inr _ => congrArg _ (Subsingleton.elim _ _)

/-- The empty tangle in the cube. -/
def emptyTangle : BottomTopTangle 0 0 where
  toCobordism := cubeCobordism
  tube a := isEmptyElim a
  isEmbedding_tube := IsEmbedding.of_subsingleton _
  tube_zero a := isEmptyElim a
  tube_one a := isEmptyElim a
  tube_notMem a := isEmptyElim a

/-- The unknotted bottom tangle with one component and framing `n`. -/
def twistedBottomTangle (n : ℤ) : BottomTopTangle 0 1 where
  toCobordism := cubeCobordism
  tube _ := bottomArc.comp (twistDisc n)
  isEmbedding_tube := by
    refine (Continuous.isClosedEmbedding ((bottomArc.comp (twistDisc n)).continuous.comp continuous_snd)
      fun p p' h => ?_).isEmbedding
    refine Prod.ext ?_ (twistDisc_injective n (bottomArc_injective h))
    rcases p.1 with a | a <;> rcases p'.1 with b | b <;>
      first | exact a.elim0 | exact b.elim0 | exact congrArg _ (Subsingleton.elim _ _)
  tube_zero a w := by
    rcases a with a | a
    · exact a.elim0
    obtain rfl : a = 0 := Subsingleton.elim _ _
    change bottomArc (twistDisc n (0, w)) = cubeParam _
    rw [twistDisc_zero, bottomArc_zero]
  tube_one a w := by
    rcases a with a | a
    · exact a.elim0
    obtain rfl : a = 0 := Subsingleton.elim _ _
    change bottomArc (twistDisc n (1, w)) = cubeParam _
    rw [twistDisc_one, bottomArc_one]
  tube_notMem _ t _ h0 h1 := bottomArc_notMem_boundary t _ h0 h1

/-- The half turn of the cube about the second axis, exchanging the top and the bottom face. -/
def cubeTurn : C(↥standardCube, ↥standardCube) :=
  ⟨fun q => ⟨!₂[-((q : Space) 0), (q : Space) 1, -((q : Space) 2)],
    by simp [q.2.1], by simp [q.2.2.1], by simp [q.2.2.2]⟩, by fun_prop⟩

theorem cubeTurn_cubeTurn (q : ↥standardCube) : cubeTurn (cubeTurn q) = q :=
  Subtype.ext (PiLp.ext fun i => by fin_cases i <;> simp [cubeTurn])

theorem cubeTurn_endPoint (e : Bool) (w : closedBall (0 : ℂ) 2) :
    cubeTurn (cubeParam (endPoint (Sum.inr 0 : ArcIndex 0 1) e w)) =
      cubeParam (endPoint (Sum.inl 0 : ArcIndex 1 0) e w) := by
  have him := abs_le.1 ((Complex.abs_im_le_norm (w : ℂ)).trans (mem_closedBall_zero_iff.1 w.2))
  have hre := abs_le.1 ((Complex.abs_re_le_norm (w : ℂ)).trans (mem_closedBall_zero_iff.1 w.2))
  refine Subtype.ext ?_
  show (!₂[-(((endPoint (Sum.inr 0 : ArcIndex 0 1) e w) : Space) 0),
      ((endPoint (Sum.inr 0 : ArcIndex 0 1) e w) : Space) 1,
      -(((endPoint (Sum.inr 0 : ArcIndex 0 1) e w) : Space) 2)] : Space) =
    (endPoint (Sum.inl 0 : ArcIndex 1 0) e w : Space)
  simp only [endPoint, facePoint, squarePoint, modelTop, modelBottom, ArcIndex.isTop,
    ↓reduceIte, Bool.false_eq_true, ContinuousMap.coe_mk]
  rw [projIcc_of_mem _ (show _ ∈ Icc (-1 : ℝ) 1 by
      cases e <;> simp [ArcIndex.endX, ArcIndex.rightEnd, ArcIndex.footWidth, pairPoint] <;>
        constructor <;> linarith),
    projIcc_of_mem _ (show _ ∈ Icc (-1 : ℝ) 1 from ⟨by linarith, by linarith⟩),
    projIcc_of_mem _ (show _ ∈ Icc (-1 : ℝ) 1 by
      cases e <;> simp [ArcIndex.endX, ArcIndex.rightEnd, ArcIndex.footWidth, pairPoint] <;>
        constructor <;> linarith)]
  refine PiLp.ext fun i => ?_
  fin_cases i <;> cases e <;>
    simp [vertical, ArcIndex.endX, ArcIndex.rightEnd, ArcIndex.footWidth, pairPoint] <;> ring

/-- The unknotted top tangle with one component and framing `0`. -/
def unknottedTopTangle : BottomTopTangle 1 0 where
  toCobordism := cubeCobordism
  tube _ := cubeTurn.comp bottomArc
  isEmbedding_tube := by
    refine (Continuous.isClosedEmbedding ((cubeTurn.comp bottomArc).continuous.comp continuous_snd)
      fun p p' h => ?_).isEmbedding
    refine Prod.ext ?_ (bottomArc_injective
      ((Function.LeftInverse.injective cubeTurn_cubeTurn) h))
    rcases p.1 with a | a <;> rcases p'.1 with b | b <;>
      first | exact a.elim0 | exact b.elim0 | exact congrArg _ (Subsingleton.elim _ _)
  tube_zero a w := by
    rcases a with a | a
    · obtain rfl : a = 0 := Subsingleton.elim _ _
      change cubeTurn (bottomArc (0, w)) = cubeParam _
      rw [bottomArc_zero, cubeTurn_endPoint]
    · exact a.elim0
  tube_one a w := by
    rcases a with a | a
    · obtain rfl : a = 0 := Subsingleton.elim _ _
      change cubeTurn (bottomArc (1, w)) = cubeParam _
      rw [bottomArc_one, cubeTurn_endPoint]
    · exact a.elim0
  tube_notMem _ t w h0 h1 h := bottomArc_notMem_boundary t w h0 h1 (by
    rw [mem_boundary_standardCube]
    change cubeTurn (bottomArc (t, w)) ∈ TopManifold.boundary 3 standardCube at h
    rw [mem_boundary_standardCube] at h
    simpa [cubeTurn] using h)

end FiniteTypeFoundations
