import Canon.CobordismProgram.CalabiYau
import Canon.Lemmas.HigherCat.CoherentReindexEval

/-!
# The values of the lift of a theory on the noncompact part

## Main results

* `CobordismProgram.evalDiscs_family_evalAt`: the family of `evalDiscs` at a disc and a face
  is the value of the theory on that face of the disc.
* `CobordismProgram.family_face_evalAt`: the faces of a family of a lift at a disc are the
  values of its theory on the faces of the disc.
* `CobordismProgram.evalDiscs_theory_evalAt`: its one-dimensional theory has the values of the
  theory on the levels `(k, 0)`.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HigherCat HigherBord Bundle
open HigherCat.NUpleSimplicialSpace (truncation)

noncomputable section

namespace CobordismProgram

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)) (hC : IsSymmetricMonoidalComplete C)

/-- The values of a theory on the discs at a face of a disc are its values on that face. -/
theorem discValues_evalAt (w : Ends × UnitalArrowShape)
    (k : (roundDiscs E : SSet.{0}) _⦋0⦌) :
    discValues E C ≫
        coherentNat.evalAt (F := (Functor.const (Ends × UnitalArrowShape)).obj
            (roundDiscs E : SSet.{0}))
          (G := unitalCellIndex ⋙ Functor.uncurry.obj C) w k =
      coherentNat.evalAt (F := objectsDiagram (ncPart E)) (G := Functor.uncurry.obj C)
        (unitalCellIndex.obj w)
        (withCell (A := ncPart E) (d := unitalCellIndex.obj w)
          (((roundDiscFaces E).app w).app _ k)) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_)
  refine (congrArg (fun t => _ ≫ _ ≫ t) (coherentNat.precomp_evalAt _ _ _)).trans ?_
  refine (congrArg (_ ≫ ·) (coherentNat.reindex_evalAt _ _ _ _ _)).trans ?_
  exact coherentNat.precomp_evalAt _ _ _

/-- The family of the lift of a theory at a face of a disc is the value of the theory there. -/
theorem evalDiscs_family_evalAt (w : Ends × UnitalArrowShape)
    (k : (roundDiscs E : SSet.{0}) _⦋0⦌) :
    evalDiscs E C hC ≫ circleLifts.family E C hC ≫
        coherentNat.evalAt (F := (Functor.const (Ends × UnitalArrowShape)).obj
            (roundDiscs E : SSet.{0}))
          (G := unitalCellIndex ⋙ Functor.uncurry.obj C) w k =
      coherentNat.evalAt (F := objectsDiagram (ncPart E)) (G := Functor.uncurry.obj C)
        (unitalCellIndex.obj w)
        (withCell (A := ncPart E) (d := unitalCellIndex.obj w)
          (((roundDiscFaces E).app w).app _ k)) := by
  have h : evalDiscs E C hC ≫ circleLifts.family E C hC = discValues E C := pullback.lift_fst _ _ _
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (discValues_evalAt E C w k))

/-- The one-dimensional theory of the lift of a theory has the values of the theory. -/
theorem evalDiscs_theory_evalAt (k : (Fin 1 → SimplexCategory)ᵒᵖ)
    (T : (((oneDimensional E).obj (1 : ℕ)).obj k) _⦋0⦌) :
    evalDiscs E C hC ≫ circleLifts.theory E C hC ≫
        symmMonoidalFun.evalAt (A := oneDimensional E) (C ⋙ truncation 1 1) k T =
      symmMonoidalFun.evalAt (A := ncPart E) C ((appendZeroFunctor 1 1).op.obj k) T := by
  have h : evalDiscs E C hC ≫ circleLifts.theory E C hC = theoryRestrict E C :=
    pullback.lift_snd _ _ _
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_)
  refine (congrArg (fun t => _ ≫ _ ≫ t) (coherentNat.precomp_evalAt _ _ _)).trans ?_
  refine (congrArg (_ ≫ ·) (coherentNat.reindex_evalAt _ _ _ _ _)).trans ?_
  exact coherentNat.precomp_evalAt _ _ _

/-- The source (`j = 0`) or target (`j = 1`) of the family of a lift at a disc is the value of
its theory on the boundary circle or on the empty 1-manifold. -/
theorem family_face_evalAt (j : Fin 2) (k : (roundDiscs E : SSet.{0}) _⦋0⦌) :
    circleLifts.family E C hC ≫
        coherentNat.evalAt (F := (Functor.const (Ends × UnitalArrowShape)).obj
            (roundDiscs E : SSet.{0}))
          (G := unitalCellIndex ⋙ Functor.uncurry.obj C)
          ((some j : Ends), ⟨(1, none), Or.inl rfl⟩) k =
      circleLifts.theory E C hC ≫ symmMonoidalFun.evalAt (A := oneDimensional E)
        (C ⋙ truncation 1 1) (op fun _ => ⦋1⦌)
        (((discFace E j).app ⟨(1, none), Or.inl rfl⟩).app _ k) := by
  let w : UnitalArrowShape := ⟨(1, none), Or.inl rfl⟩
  have hc : circleLifts.family E C hC ≫ cellFace E C j =
      circleLifts.theory E C hC ≫ theoryFace E C j := by
    have h := pullback.condition (f := lift (cellFace E C 0) (cellFace E C 1))
      (g := lift (theoryFace E C 0) (theoryFace E C 1))
    revert j
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · have h' := congrArg (· ≫ fst _ _) h
      simp only [Category.assoc, lift_fst] at h'
      exact h'
    · have h' := congrArg (· ≫ snd _ _) h
      simp only [Category.assoc, lift_snd] at h'
      exact h'
  have e1 := coherentNat.postcomp_evalAt
    (F := Prod.sectR (C := Ends) (some j) UnitalArrowShape ⋙
      (Functor.const (Ends × UnitalArrowShape)).obj (roundDiscs E : SSet.{0}))
    (Functor.whiskerRight (heightFace j) (Functor.uncurry.obj C)) w k
  have e2 := coherentNat.reindex_evalAt (Prod.sectR (C := Ends) (some j) UnitalArrowShape)
    ((Functor.const (Ends × UnitalArrowShape)).obj (roundDiscs E : SSet.{0}))
    (unitalCellIndex ⋙ Functor.uncurry.obj C) w k
  have ec : cellFace E C j ≫ coherentNat.evalAt
        (F := (Functor.const UnitalArrowShape).obj (roundDiscs E : SSet.{0}))
        (G := unitalArrowIndex ⋙ Functor.uncurry.obj (C ⋙ truncation 1 1)) w k =
      coherentNat.evalAt (F := (Functor.const (Ends × UnitalArrowShape)).obj
          (roundDiscs E : SSet.{0}))
        (G := unitalCellIndex ⋙ Functor.uncurry.obj C) ((some j : Ends), w) k := by
    refine (Category.assoc _ _ _).trans ((congrArg (fun t => coherentNat.reindex
      (Prod.sectR (C := Ends) (some j) UnitalArrowShape) _ _ ≫ t) e1).trans
        ((Category.assoc _ _ _).symm.trans ?_))
    refine (congrArg (fun t => t ≫ (Functor.uncurry.obj C).map ((heightFace j).app w)) e2).trans ?_
    exact (congrArg (_ ≫ ·) ((Functor.uncurry.obj C).map_id _)).trans (Category.comp_id _)
  have et : theoryFace E C j ≫ coherentNat.evalAt
        (F := (Functor.const UnitalArrowShape).obj (roundDiscs E : SSet.{0}))
        (G := unitalArrowIndex ⋙ Functor.uncurry.obj (C ⋙ truncation 1 1)) w k =
      symmMonoidalFun.evalAt (A := oneDimensional E) (C ⋙ truncation 1 1) (op fun _ => ⦋1⦌)
        (((discFace E j).app w).app _ k) := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_)
    refine (congrArg (fun t => _ ≫ _ ≫ t) (coherentNat.precomp_evalAt _ _ _)).trans ?_
    refine (congrArg (_ ≫ ·) (coherentNat.reindex_evalAt _ _ _ _ _)).trans ?_
    exact coherentNat.precomp_evalAt _ _ _
  exact (congrArg (_ ≫ ·) ec).symm.trans (((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hc).trans (Category.assoc _ _ _))).trans (congrArg (_ ≫ ·) et))

end CobordismProgram
