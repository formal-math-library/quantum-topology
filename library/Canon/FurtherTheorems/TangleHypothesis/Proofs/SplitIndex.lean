import Canon.CobordismProgram.Powers.Proofs.HomSpacesExp
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.Proofs.FibrantDirections
import Canon.FurtherTheorems.TangleHypothesis.Proofs.Pointwise
import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying

/-!
# Powers by a multi-index, one direction at a time

A multi-index corepresents the product of the diagram corepresented by the multi-index with its
`i`-th entry replaced by `0` and of a simplex spread along the direction `i`.  An edge of the power
by such a product is invertible as soon as its restrictions to the vertices of the simplex are.

## Main definitions and results

* `FurtherTheorems.TangleHypothesis.splitIndex`, `splitExp`
* `FurtherTheorems.TangleHypothesis.isInvertibleEdge_corep`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite
open CartesianMonoidalCategory (lift toUnit)

noncomputable section

namespace FurtherTheorems.TangleHypothesis

open Canon CobordismProgram.Powers
open Canon.MultiSimplicialSpace (directionFunctor)

attribute [local instance] Functor.functorCategoryMonoidalClosed

/-- Evaluation at a point of the second factor of an exponential by a product is restriction along
the point. -/
theorem ihomCurry_comp_exponentialEval {N : ℕ} (C A Z : MultiSimplicialSpace.{0} N)
    (a : 𝟙_ (MultiSimplicialSpace.{0} N) ⟶ A) :
    ihomCurry C A Z ≫ exponentialEval a =
      (MonoidalClosed.pre (lift (𝟙 C) (toUnit C ≫ a))).app Z := by
  have h : ihomCurry C A Z ≫ exponentialEval a =
      lift (toUnit _ ≫ a) (𝟙 _) ≫ uncurry (ihomCurry C A Z) := by
    rw [exponentialEval, uncurry_eq, CartesianMonoidalCategory.lift_whiskerLeft_assoc,
      CartesianMonoidalCategory.comp_lift_assoc]
    simp
  refine uncurry_injective ?_
  rw [h, uncurry_pre, uncurry_natural_left, uncurry_uncurry_ihomCurry]
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_ <;>
    simp

variable {N : ℕ} (i : Fin N) (l : MultiSimplex N)

/-- A corepresented diagram as a product with a simplex spread along a direction. -/
def splitIndex : mapSpace.corep (op (Function.update l i ⦋0⦌)) ⊗
    spreadShape i (SSet.stdSimplex.{0}.obj (l i)) ⟶
      (mapSpace.corep (op l) : MultiSimplicialSpace.{0} N) where
  app b :=
    { app := fun _ => ↾fun x => (Quiver.Hom.op fun j => if h : j = i then
          eqToHom (congrArg b.unop h) ≫ SSet.stdSimplex.objEquiv x.2.2 ≫
            eqToHom (congrArg l h.symm)
        else x.1.unop j ≫ eqToHom (Function.update_of_ne h _ _) : op l ⟶ b)
      naturality := fun _ _ _ => rfl }
  naturality b b' g := by
    refine SSet.hom_ext fun d => ?_
    ext ⟨g₁, g₀, t⟩
    refine Quiver.Hom.unop_inj (funext fun j => ?_)
    change dite (j = i) _ _ = g.unop j ≫ dite (j = i) _ _
    by_cases h : j = i
    · subst h
      simp only [dif_pos, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    · simp only [dif_neg h]
      exact Category.assoc _ _ _

/-- The splitting of a corepresented diagram is an isomorphism. -/
theorem isIso_splitIndex : IsIso (splitIndex i l) := by
  refine isIso_of_bijective _ fun b d => ⟨?_, ?_⟩
  · rintro ⟨g, g₀, t⟩ ⟨g', g₀', t'⟩ e
    have e := congrFun (congrArg Quiver.Hom.unop e)
    refine Prod.ext (Quiver.Hom.unop_inj (funext fun j => ?_))
      (Prod.ext (ULift.ext _ _ (funext fun _ => Subsingleton.elim _ _)) ?_)
    · by_cases h : j = i
      · have : Subsingleton (b.unop j ⟶ Function.update l i ⦋0⦌ j) := by
          rw [h, Function.update_self]
          infer_instance
        exact Subsingleton.elim _ _
      · exact (cancel_mono (eqToHom (Function.update_of_ne h ⦋0⦌ l))).1
          ((dif_neg h).symm.trans ((e j).trans (dif_neg h)))
    · refine SSet.stdSimplex.objEquiv.injective ?_
      have := (dif_pos rfl).symm.trans ((e i).trans (dif_pos rfl))
      simpa using this
  · intro g
    refine ⟨(Quiver.Hom.op fun j => if h : j = i then
        SimplexCategory.const _ ⦋0⦌ 0 ≫ eqToHom (by rw [h, Function.update_self])
      else g.unop j ≫ eqToHom (Function.update_of_ne h _ _).symm,
      ⟨fun j => SimplexCategory.const _ _ 0⟩, SSet.stdSimplex.objEquiv.symm (g.unop i)),
      Quiver.Hom.unop_inj (funext fun j => ?_)⟩
    change dite (j = i) _ _ = g.unop j
    by_cases h : j = i
    · subst h
      simp
    · simp only [dif_neg h]
      change (dite (j = i) _ _) ≫ _ = _
      simp [dif_neg h]

/-- The splitting at a vertex is the inclusion of the index at it. -/
theorem lift_spreadPoint_comp_splitIndex (v : (SSet.stdSimplex.{0}.obj (l i)) _⦋0⦌) :
    lift (𝟙 _) (toUnit _ ≫ spreadPoint i v) ≫ splitIndex i l =
      mapSpace.corepMap (vertexIndex i l ((SSet.stdSimplex.objEquiv v).toOrderHom 0)).op := by
  refine NatTrans.ext (funext fun b => SSet.hom_ext fun d => ?_)
  ext g
  refine Quiver.Hom.unop_inj (funext fun j => ?_)
  change dite (j = i) _ _ = g.unop j ≫ dite (j = i) _ _
  by_cases h : j = i
  · subst h
    simp only [dif_pos, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
      congrArg (fun t => (SSet.stdSimplex.objEquiv v).toOrderHom t)
        (Subsingleton.elim (α := Fin 1) _ _)))
  · simp only [dif_neg h]
    rfl

variable {i} in
/-- When a space is an exponential by a spread simplicial set, an edge of it is invertible as soon
as its values at the vertices are. -/
theorem isInvertibleEdge_of_isIso {P : SSet.{0}} {B U : MultiSimplicialSpace.{0} N}
    (Ψ : B ⟶ diagramExp (spreadShape i P) U) [IsIso Ψ] {k : MultiSimplex N}
    (hF : (U.direction i k).IsDiscretelyFibrant) (hS : (U.direction i k).IsSegalSpace)
    (f : ((B.direction i k) _⦋1⦌) _⦋0⦌)
    (h : ∀ p : P _⦋0⦌, (U.direction i k).IsInvertibleEdge
      (((Ψ ≫ exponentialEval (spreadPoint i p)).app
        (op ((directionFunctor i k).obj ⦋1⦌))).app (op ⦋0⦌) f)) :
    (B.direction i k).IsInvertibleEdge f := by
  let Φ : B.direction i k ⟶ MultiSimplicialSpace.direction (diagramExp (spreadShape i P) U) i k :=
    Functor.whiskerLeft (directionFunctor i k).op Ψ
  have hI : IsIso Φ := inferInstanceAs (IsIso (Functor.whiskerLeft _ _))
  have := isInvertibleEdge_map (inv Φ)
    (isInvertibleEdge_of_exponentialEval hF hS ((Φ.app _).app _ f) h)
  rwa [← NatTrans.comp_app_apply, ← NatTrans.comp_app, IsIso.hom_inv_id] at this

/-- A corepresented diagram gives the exponential by a simplex of that with a vanishing index. -/
def splitExp (Z : MultiSimplicialSpace.{0} N) : diagramExp (mapSpace.corep (op l)) Z ⟶
    diagramExp (spreadShape i (SSet.stdSimplex.{0}.obj (l i)))
      (diagramExp (mapSpace.corep (op (Function.update l i ⦋0⦌))) Z) :=
  (MonoidalClosed.pre (splitIndex i l)).app Z ≫ ihomCurry _ _ Z

/-- This is an isomorphism. -/
theorem isIso_splitExp (Z : MultiSimplicialSpace.{0} N) : IsIso (splitExp i l Z) := by
  have := isIso_splitIndex i l
  have : IsIso ((MonoidalClosed.pre (splitIndex i l)).app Z) :=
    ⟨(MonoidalClosed.pre (inv (splitIndex i l))).app Z, by
      rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.inv_hom_id, MonoidalClosed.pre_id]
      rfl, by
      rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.hom_inv_id, MonoidalClosed.pre_id]
      rfl⟩
  exact IsIso.comp_isIso' this (Iso.isIso_hom (ihomCurryIso _ _ Z))

/-- Its values at the vertices are the restrictions to them. -/
theorem splitExp_comp_exponentialEval (Z : MultiSimplicialSpace.{0} N)
    (v : (SSet.stdSimplex.{0}.obj (l i)) _⦋0⦌) :
    splitExp i l Z ≫ exponentialEval (spreadPoint i v) = (MonoidalClosed.pre (mapSpace.corepMap
      (vertexIndex i l ((SSet.stdSimplex.objEquiv v).toOrderHom 0)).op)).app Z := by
  rw [← lift_spreadPoint_comp_splitIndex, MonoidalClosed.pre_map, splitExp, Category.assoc,
    ihomCurry_comp_exponentialEval]
  rfl

/-- An edge of the exponential by a corepresented diagram is invertible when its restrictions to
the vertices in the direction are. -/
theorem isInvertibleEdge_corep {Z : MultiSimplicialSpace.{0} N} (hZ : IsInjectivelyFibrant Z)
    (k : MultiSimplex N)
    (hS : (expAlong (directionFunctor i k).op
      (mapSpace.corep (op (Function.update l i ⦋0⦌))) Z).IsSegalSpace)
    (f : ((expAlong (directionFunctor i k).op (mapSpace.corep (op l)) Z) _⦋1⦌) _⦋0⦌)
    (h : ∀ v : Fin ((l i).len + 1), (expAlong (directionFunctor i k).op
      (mapSpace.corep (op (Function.update l i ⦋0⦌))) Z).IsInvertibleEdge
        (((expAlongMap (directionFunctor i k).op
          (mapSpace.corepMap (vertexIndex i l v).op) Z).app _).app (op ⦋0⦌) f)) :
    (expAlong (directionFunctor i k).op (mapSpace.corep (op l)) Z).IsInvertibleEdge f := by
  have := isIso_splitExp i l Z
  refine isInvertibleEdge_of_isIso (splitExp i l Z)
    (isDiscretelyFibrant_direction (isInjectivelyFibrant_diagramExp _ hZ) i k) hS f fun v => ?_
  rw [splitExp_comp_exponentialEval]
  exact h _

end FurtherTheorems.TangleHypothesis
