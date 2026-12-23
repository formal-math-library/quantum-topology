import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CounitArrow
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CounitUpTo
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.DiscEvaluation
import Canon.Lemmas.HigherCat.CoherentNat

/-!
# Counits at one cut

A pair of a theory on objects and 1-morphisms and values on a family of discs has, at a disc and
a cut of its boundary, a triangle and a 2-morphism, made as for the round discs.  Whether this
2-morphism is a counit is natural in the diagram and in the parameters, and a lift over the round
discs is a counit lift exactly when it is a counit at every cut; there the target may be moved by an
invertible 2-morphism.

## Main definitions

* `CobordismProgram.Oriented.IsCounitCut d C y k T`: the pair is a counit at the cut.

## Main results

* `CobordismProgram.Oriented.isCounitLift_roundLifts_iff`: the round discs.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open HigherCat HigherBord Bundle
open CobordismLow.Local (Index)
open CobordismProgram.Noncompact (HasCompleteCells hasCompleteCells pairLevelsCells)

noncomputable section

namespace CobordismProgram.Oriented

/-- The rows of the levels of a complete target are Segal spaces. -/
theorem isSegalSpace_pairLevels {X : NUpleSimplicialSpace.{0} 2} (H : HasCompleteCells X)
    (a : SimplexCategoryᵒᵖ) :
    IsSegalSpace ((pairLevels X).obj a) :=
  (H.segalRow a).of_iso ((pairLevelsCells X).app a).symm

/-- Values on edges after restriction are values at the images. -/
theorem evalEdge_precomp {D : Type} [SmallCategory D] {F F' G : D ⥤ SSet.{0}} (β : F' ⟶ F)
    {d d' : D} (α : d ⟶ d') (x : F'.obj d _⦋0⦌) (φ : (coherentNat F G) _⦋0⦌) :
    (evalEdge α x).app _ ((coherentNat.precomp β G).app _ φ) =
      (evalEdge (G := G) α ((β.app d).app _ x)).app _ φ := by
  rw [← NatTrans.comp_app_apply]
  refine congrArg (fun g : coherentNat F G ⟶ _ ↦ g.app _ φ) ?_
  rw [evalEdge, evalEdge, ← MonoidalClosed.curry_natural_left]
  refine congrArg MonoidalClosed.curry ?_
  ext q ⟨t, ψ⟩
  refine congrArg (fun a ↦ (ψ.1 1 (ComposableArrows.mk₁ α)).app q
    ⟨a, t, SSet.stdSimplex.objEquiv.symm (𝟙 q.unop)⟩) ?_
  exact NatTrans.naturality_apply (β.app d) _ x

variable {K : SSet.{0}} {F F' : Index 2 ⥤ SSet.{0}}
  (d : (Functor.const (Ends × UnitalArrowShape)).obj K ⟶ unitalCellIndex ⋙ F)
  (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1))

/-- The index of the two intervals of a cut. -/
abbrev cutIndex : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ := ((1 : ℕ), op fun _ ↦ ⦋2⦌)

/-- Forgetting the middle of a cut. -/
abbrev cutToArrow : cutIndex ⟶
    (((1 : ℕ), op fun _ ↦ ⦋1⦌) : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ) :=
  Prod.mkHom (𝟙 _) (Quiver.Hom.op (fun _ ↦ SimplexCategory.δ 1 :
    (fun _ : Fin 1 ↦ (⦋1⦌ : SimplexCategory)) ⟶ fun _ ↦ ⦋2⦌))

variable (y : (discLifts d (Functor.uncurry.obj C)) _⦋0⦌) (k : K _⦋0⦌)
  (T : (F.obj (lowIndex.obj cutIndex)) _⦋0⦌)

/-- The path from the value on the composite of the two parts of the cut. -/
def cutPath : HoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌) :=
  pathHoArrow _ (pathMap ((evalEdge (F := lowIndex ⋙ F) (G := lowIndex ⋙ Functor.uncurry.obj C)
    cutToArrow T).app _ ((pullback.snd _ _ : discLifts d (Functor.uncurry.obj C) ⟶ _).app _ y)) ≫
      (C.obj (1 : ℕ)).map (relabelLow ⦋1⦌).op)

/-- The path from the source of the value on a disc to the value on its boundary. -/
def discSourcePath : HoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌) :=
  pathHoArrow _ (pathMap ((evalEdge
    (F := (Functor.const (Ends × UnitalArrowShape)).obj K)
    (G := unitalCellIndex ⋙ Functor.uncurry.obj C)
    (Prod.mkHom (WidePushoutShape.Hom.init 0) (𝟙 _) :
      ((none, ⟨(1, none), Or.inl rfl⟩) : Ends × UnitalArrowShape) ⟶
        (some 0, ⟨(1, none), Or.inl rfl⟩)) k).app _
      ((pullback.fst _ _ : discLifts d (Functor.uncurry.obj C) ⟶ _).app _ y)) ≫
        (C.obj (1 : ℕ)).map (relabelLow ⦋1⦌).op)

/-- The value on a disc, as a 2-morphism. -/
def discArrow : HoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌) :=
  HoArrow.ofEdge (((C.obj (1 : ℕ)).map (relabelHigh ⦋1⦌).op).app _
    ((coherentNat.evalAt (F := (Functor.const (Ends × UnitalArrowShape)).obj K)
      (G := unitalCellIndex ⋙ Functor.uncurry.obj C)
      ((none, ⟨(1, none), Or.inl rfl⟩) : Ends × UnitalArrowShape) k).app _
        ((pullback.fst _ _ : discLifts d (Functor.uncurry.obj C) ⟶ _).app _ y)))

/-- The values on the cut, as a triangle of 1-morphisms. -/
def cutTriangle : ((pairLevels (C.obj (1 : ℕ)) _⦋2⦌) _⦋0⦌) _⦋0⦌ :=
  ((C.obj (1 : ℕ)).map (relabelLow ⦋2⦌).op).app _
    ((coherentNat.evalAt (F := lowIndex ⋙ F) (G := lowIndex ⋙ Functor.uncurry.obj C)
      cutIndex T).app _ ((pullback.snd _ _ : discLifts d (Functor.uncurry.obj C) ⟶ _).app _ y))

/-- The value on the disc, preceded by the identifications of its source with the composite of
the two parts of the cut, is a counit up to an identification of its target. -/
def IsCounitCut : Prop :=
  ∃ v u : HoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌),
    HoArrow.IsComposite u (discSourcePath d C y k) (cutPath d C y T) ∧
      HoArrow.IsComposite u (discArrow d C y k) v ∧
        IsCounitUpTo (C.obj (1 : ℕ)) (cutTriangle d C y T) v

section RoundDiscs

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

/-- Values of a theory on bordisms with their cells, along forgetting the middle of a cut. -/
theorem evalEdge_withCell (T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ ↦ ⦋2⦌)) _⦋0⦌)
    (φ : (coherentNat (Functor.uncurry.obj (oneDimensional E))
      (Functor.uncurry.obj (C ⋙ NUpleSimplicialSpace.truncation 1 1))) _⦋0⦌) :
    (evalEdge (F := objectsDiagram (oneDimensional E))
        (G := Functor.uncurry.obj (C ⋙ NUpleSimplicialSpace.truncation 1 1)) cutToArrow
        (withCell (A := oneDimensional E) (d := cutIndex) T)).app _
        ((coherentNat.precomp (CartesianMonoidalCategory.fst _ _ :
          objectsDiagram (oneDimensional E) ⟶ Functor.uncurry.obj (oneDimensional E)) _).app _ φ) =
      (evalEdge (F := Functor.uncurry.obj (oneDimensional E))
        (G := Functor.uncurry.obj (C ⋙ NUpleSimplicialSpace.truncation 1 1))
        cutToArrow (d := cutIndex) T).app _ φ :=
  evalEdge_precomp (CartesianMonoidalCategory.fst _ _ :
    objectsDiagram (oneDimensional E) ⟶ Functor.uncurry.obj (oneDimensional E)) cutToArrow _ φ

/-- **Counit lifts are the counits at all cuts of the round discs.** -/
theorem isCounitLift_roundLifts_iff (hC : IsSymmetricMonoidalComplete C)
    (y : (discLifts (roundDiscFaces E) (Functor.uncurry.obj C)) _⦋0⦌) :
    IsCounitLift E C hC ((roundLifts E C hC).app _ y) ↔ ∀ k T, IsCircleCut E k T →
      IsCounitCut (F := Functor.uncurry.obj (ncPart E)) (roundDiscFaces E) C y k T := by
  have hX := isSegalSpace_pairLevels (hasCompleteCells hC (1 : ℕ))
  have hfst : (circleLifts.family E C hC).app _ ((roundLifts E C hC).app _ y) =
      (pullback.fst _ _ : discLifts (roundDiscFaces E) (Functor.uncurry.obj C) ⟶ _).app _ y :=
    (NatTrans.comp_app_apply _ _ _ _).symm.trans (congrArg
      (fun g : discLifts (roundDiscFaces E) _ ⟶ _ ↦ g.app _ y)
        ((pullback.lift_fst _ _ _).trans (Category.comp_id _)))
  have hsnd : (circleLifts.theory E C hC).app _ ((roundLifts E C hC).app _ y) =
      (coherentNat.precomp (CartesianMonoidalCategory.fst _ _ :
        objectsDiagram (oneDimensional E) ⟶ Functor.uncurry.obj (oneDimensional E)) _).app _
        ((pullback.snd _ _ : discLifts (roundDiscFaces E) (Functor.uncurry.obj C) ⟶ _).app _ y) :=
    ((NatTrans.comp_app_apply _ _ _ _).symm.trans (congrArg
      (fun g : discLifts (roundDiscFaces E) _ ⟶ _ ↦ g.app _ y)
        (pullback.lift_snd _ _ _))).trans (NatTrans.comp_app_apply _ _ _ _)
  have hv : ∀ k T v, IsCutDiscValue E C hC ((roundLifts E C hC).app _ y) k T v ↔
      IsCircleCut E k T ∧ ∃ u : HoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌),
        HoArrow.IsComposite u (discSourcePath (roundDiscFaces E) C y k)
            (cutPath (F := Functor.uncurry.obj (ncPart E)) (roundDiscFaces E) C y T) ∧
          HoArrow.IsComposite u (discArrow (roundDiscFaces E) C y k) v := fun k T v ↦ by
    unfold IsCutDiscValue cutPath discSourcePath discArrow
    simp only []
    rw [hfst, hsnd]
    have hJ := evalEdge_withCell (E := E) (C := C) T
      ((pullback.snd _ _ : discLifts (roundDiscFaces E) (Functor.uncurry.obj C) ⟶ _).app _ y)
    have hJ' := congrArg (fun P ↦ pathHoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌)
      (pathMap P ≫ (C.obj (1 : ℕ)).map (relabelLow ⦋1⦌).op)) hJ
    exact and_congr_right fun _ ↦ exists_congr fun u ↦ and_congr_left fun _ ↦
      Iff.of_eq (congrArg (HoArrow.IsComposite u _) hJ')
  have ht : ∀ T, cutValue E C hC ((roundLifts E C hC).app _ y) T =
      cutTriangle (F := Functor.uncurry.obj (ncPart E)) (roundDiscFaces E) C y T := fun T ↦ by
    rw [cutValue, hsnd]
    refine congrArg _ ?_
    exact (NatTrans.comp_app_apply _ _ _ _).symm.trans (congrArg
      (fun g : coherentNat (Functor.uncurry.obj (oneDimensional E)) _ ⟶ _ ↦ g.app _ _)
        (coherentNat.precomp_evalAt (CartesianMonoidalCategory.fst _ _ :
          objectsDiagram (oneDimensional E) ⟶ Functor.uncurry.obj (oneDimensional E)) _ _))
  constructor
  · intro h k T hT
    obtain ⟨v, q, e, hcut, hq, hvq, he⟩ := h k T hT
    obtain ⟨-, u, hu₁, hu₂⟩ := (hv k T v).1 hcut
    exact ⟨v, u, hu₁, hu₂, ht T ▸
      (exists_isCounitArrow_iff (hC.2 (1 : ℕ)) (hX _)).1 ⟨q, e, hq, hvq, he⟩⟩
  · intro h k T hT
    obtain ⟨v, u, hu₁, hu₂, hv'⟩ := h k T hT
    obtain ⟨q, e, hq, hvq, he⟩ :=
      (exists_isCounitArrow_iff (hC.2 (1 : ℕ)) (hX _)).2 ((ht T).symm ▸ hv')
    exact ⟨v, q, e, (hv k T v).2 ⟨hT, u, hu₁, hu₂⟩, hq, hvq, he⟩

end RoundDiscs

end CobordismProgram.Oriented

end
