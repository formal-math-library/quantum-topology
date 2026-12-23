import Canon.CobordismGeneral.FramedFunctions.Proofs.Labels
import Canon.CobordismLow.Structured.Proofs.Local.Basic
import Canon.CobordismProgram.Wall.Proofs.Folded.Filtration

/-!
# Forgetting the labels of bordisms with a wall

A class of labelled bordisms kept by scaling the labels down to zero is homotopy equivalent, by
forgetting the labels, to a class of framed bordisms to which it goes and which goes into it with
labels zero.  Having a wall reads only the members and the frames, so forgetting the labels of the
labelled bordisms with a wall is local.

## Main definitions

* `CobordismProgram.Wall.forgetSub A hf`: forgetting the labels on a class.
* `CobordismProgram.Wall.forgetWall n`: forgetting the labels of the bordisms with a wall.

## Main results

* `CobordismProgram.Wall.isWeakEquivalence_forgetSub_app`, `isLocal_forgetWall`.
* `CobordismProgram.Wall.π₀_mk_constLabel_forgetLabels`: labels are no information on components.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Opens (fieldBord)
open CobordismGeneral (labelType forgetLabels constLabel scaleLabels labelHomotopy
  scaleLabels_of_zero scaleLabels_of_one constLabel_forgetLabels)
open CobordismProgram.Excision (sideSub)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Wall

/-- The two ends of a homotopy from the identity are in one component. -/
theorem π₀_mk_eq_of_homotopy {X : SSet.{0}} (H : X ⊗ Δ[1] ⟶ X) (h₀ : SSet.ι₀ ≫ H = 𝟙 X)
    (v : X _⦋0⦌) : SSet.π₀.mk v = SSet.π₀.mk ((SSet.ι₁ ≫ H).app (op ⦋0⦌) v) := by
  let e : X _⦋1⦌ := H.app (op ⦋1⦌)
    (X.map (SimplexCategory.σ 0).op v, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  have hface : ∀ i : Fin 2, X.δ i e =
      H.app (op ⦋0⦌) (v, SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ i)) := fun i ↦ by
    refine (NatTrans.naturality_apply H (SimplexCategory.δ i).op _).symm.trans
      (congrArg (H.app (op ⦋0⦌)) (Prod.ext ?_ ?_))
    · change X.map (SimplexCategory.δ i).op (X.map (SimplexCategory.σ 0).op v) = v
      rw [← Functor.map_comp_apply, ← op_comp, Subsingleton.elim (_ ≫ _) (𝟙 _)]
      simp
    · exact congrArg SSet.stdSimplex.objEquiv.symm (Category.comp_id (SimplexCategory.δ i))
  refine SSet.π₀.sound (SSet.Edge.mk e ?_ ?_)
  · refine (hface 1).trans (Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ _) v))
    exact congrArg (fun t ↦ H.app (op ⦋0⦌) (v, t)) (congrArg SSet.stdSimplex.objEquiv.symm
      (show SimplexCategory.δ 1 = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 by decide))
  · refine (hface 0).trans (congrArg (fun t ↦ H.app (op ⦋0⦌) (v, t)) ?_)
    exact congrArg SSet.stdSimplex.objEquiv.symm
      (show SimplexCategory.δ 0 = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 by decide)

variable {N : ℕ} {L : Type} [TopologicalSpace L] [AddCommGroup L] [Module ℝ L]
  [ContinuousSMul ℝ L] (A : Local.Sub (fieldBord (labelType N L)))
  {B : Local.Sub (fieldBord (frameType N N))}
  (hA : ∀ {d : Local.Index N} {K : SimplexCategoryᵒᵖ}
    {z : ((fieldBord (labelType N L)).obj d).obj K}
    (r : C(Canon.TopologicalSimplex K.unop.len, I)),
      A.Mem z → A.Mem (scaleLabels (z : StructuredFamily (fieldStructure (labelType N L)) _ _ _) r))

include hA in
/-- Scaling the labels down to zero inside the class. -/
def scaleSub (d : Local.Index N) : A.toDiagram.obj d ⊗ Δ[1] ⟶ A.toDiagram.obj d where
  app _ := ↾fun z ↦ ⟨(A.ι.app d ▷ Δ[1] ≫ labelHomotopy L d).app _ z, hA _ z.1.2⟩
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext
    (NatTrans.naturality_apply (A.ι.app d ▷ Δ[1] ≫ labelHomotopy L d) g z)

/-- It starts at the identity. -/
theorem ι₀_scaleSub (d : Local.Index N) : SSet.ι₀ ≫ scaleSub A hA d = 𝟙 _ :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext <|
    scaleLabels_of_zero _ _ fun s ↦ edgeParam_ι₀ z s

include hA in
/-- In such a class a bordism is in the component of its copy with labels zero. -/
theorem π₀_mk_constLabel_forgetLabels {d : Local.Index N} (v : (A.toDiagram.obj d) _⦋0⦌)
    (h : A.Mem (((constLabel (0 : L)).app d).app _ (((forgetLabels N).app d).app _ v.1))) :
    SSet.π₀.mk v = SSet.π₀.mk (X := A.toDiagram.obj d) ⟨_, h⟩ := by
  refine (π₀_mk_eq_of_homotopy _ (ι₀_scaleSub A hA d) v).trans (congrArg _ (Subtype.ext ?_))
  exact scaleLabels_of_one v.1 _ fun s ↦ edgeParam_ι₁ v s

variable {A} (hf : ∀ {d : Local.Index N} {K : SimplexCategoryᵒᵖ} (z : (A.toDiagram.obj d).obj K),
  B.Mem ((((forgetLabels N).app d).app K z.1)))

/-- Forgetting the labels on a class. -/
def forgetSub : A.toDiagram ⟶ B.toDiagram :=
  Local.Sub.lift (A.ι ≫ forgetLabels N) B hf

include hA in
/-- Forgetting the labels is a weak equivalence at every index. -/
theorem isWeakEquivalence_forgetSub_app
    (hz : ∀ {d : Local.Index N} {K : SimplexCategoryᵒᵖ} (z : (B.toDiagram.obj d).obj K),
      A.Mem (((constLabel (0 : L)).app d).app K z.1)) (d : Local.Index N) :
    IsWeakEquivalence ((forgetSub (L := L) hf).app d) := by
  refine isWeakEquivalence_of_homotopyInverse _
    ((Local.Sub.lift (B.ι ≫ constLabel (0 : L)) A hz).app d) ?_ ?_
  · refine (HomotopyClass.mk_eq_of_homotopy
      { h := scaleSub A hA d, h₀ := ι₀_scaleSub A hA d, h₁ := ?_, rel := ?_ }).symm
    · exact SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext <|
        scaleLabels_of_one z.1 _ fun s ↦ edgeParam_ι₁ z s
    · ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx
  · exact congrArg HomotopyClass.mk (SSet.hom_ext fun K ↦ ConcreteCategory.hom_ext _ _ fun z ↦
      Subtype.ext (congrArg (fun f ↦ (f.app d).app K z.1) (constLabel_forgetLabels (0 : L))))

variable (n : ℕ) (L)

/-- Forgetting the labels of the labelled bordisms with a wall. -/
def forgetWall : (sideSub (Folded.labelledWallSide n L)).toDiagram ⟶
    (sideSub (wallSide n)).toDiagram :=
  forgetSub fun z ↦ z.2

/-- **Forgetting the labels of the bordisms with a wall is local.** -/
theorem isLocal_forgetWall : Local.IsLocal (forgetWall L n) :=
  Local.isLocal_of_levelwise <| isWeakEquivalence_forgetSub_app
    (A := sideSub (Folded.labelledWallSide n L)) (B := sideSub (wallSide n))
    (fun _ h ↦ h) (fun z ↦ z.2) fun z ↦ z.2

end CobordismProgram.Wall
