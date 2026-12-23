import Canon.CobordismLurie.AnyUniverse
import Canon.CobordismLurie.Equivariant
import Canon.CobordismLurie.EquivariantZigzag
import Canon.Lemmas.CobordismLow.Equivariant.SingularOrbits

/-!
# Equivariant maps out of lifted frames

The frames of a small bundle, lifted to the universe of the target, are a levelwise free
simplicial set over the lifted orthogonal group. So zigzags of equivariant weak homotopy
equivalences of Kan complexes induce weak homotopy equivalences of the equivariant maps out of
them.

## Main results

* `CobordismLurie.LiftedTangential.isLevelwiseFree_liftSSet`: lifting keeps levelwise freeness.
* `CobordismLurie.LiftedTangential.isLevelwiseFree_frames`: the lifted frames are levelwise free.
* `CobordismLurie.LiftedTangential.inducesWeakEquivalences_of_free`: every zigzag induces weak
  homotopy equivalences of the equivariant maps out of a levelwise free simplicial set.
-/

universe w u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord

namespace CobordismLurie.LiftedTangential

/-- Lifting to a larger universe keeps an action levelwise free. -/
theorem isLevelwiseFree_liftSSet {G P : SSet.{0}} [GrpObj G] [ModObj G P]
    (hP : IsLevelwiseFree G P) : IsLevelwiseFree (liftSSet.{w} G) (liftSSet.{w} P) :=
  fun c p _ _ h => ULift.down_injective (hP c (ULift.down p) (congrArg ULift.down h))

/-- The simplicial set at the start of a zigzag is a Kan complex. -/
theorem kanComplex_left {G : SSet.{u}} [GrpObj G] {A B : Mod SSet.{u} G}
    (z : EquivariantZigzag G A B) : SSet.KanComplex A.X := by
  cases z <;> assumption

/-- **Every zigzag of equivariant weak equivalences of Kan complexes induces weak homotopy
equivalences** of the equivariant maps out of a levelwise free simplicial set. -/
theorem inducesWeakEquivalences_of_free {G P : SSet.{u}} [GrpObj G] [ModObj G P]
    (hP : IsLevelwiseFree G P) :
    ∀ {A B : Mod SSet.{u} G} (z : EquivariantZigzag G A B), z.InducesWeakEquivalences P := by
  intro A B z
  induction z with
  | refl => trivial
  | forward hA f hf z ih =>
    have := hA
    have := kanComplex_left z
    exact ⟨CobordismLow.isWeakEquivalence_equivariantPostcomp hP f.hom hf, ih⟩
  | backward hA f hf z ih =>
    have := hA
    have := kanComplex_left z
    exact ⟨CobordismLow.isWeakEquivalence_equivariantPostcomp hP f.hom hf, ih⟩

section Frames

variable {n : ℕ} {X : Type} [TopologicalSpace X] (E : X → Type)
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- The lifted singular complex of the orthonormal frames is levelwise free over that of the
orthogonal group. -/
theorem isLevelwiseFree_frames :
    IsLevelwiseFree
      (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)))
      (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
        (Bundle.orthonormalFrameBundle n E).TotalSpace)) :=
  isLevelwiseFree_liftSSet (CobordismLow.smulApp_frames_injective E)

end Frames

end CobordismLurie.LiftedTangential
