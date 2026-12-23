import Canon.LanglandsStatement.ExponentialCrystal.Witnesses.PathCategory

/-!
# The ends of paths of exponentials, as maps of lines
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory SSet
open DerivedGeometry CommDGAlgCat CoherentNerve

namespace LanglandsStatement.CyclePoint

variable {k : Type u} [CommRing k] {X Y Z : CyclePoint k} {d d' : SimplexCategoryᵒᵖ}

/-- There is one simplex of maps of free modules of rank one with a given map of algebras and the
end of the path as matrix. -/
theorem exists_frameSimplex (p : (paths X Y).obj d) :
    ∃ F : (frameMaps PUnit.{u + 1} X.alg Y.alg : SSet.{u}).obj d,
      (algebraPart (frameTuple PUnit X.alg) (frameTuple PUnit Y.alg)).app d F.1 = p.1.1.1 ∧
        Frame.simplexMatrix F = fun _ _ => p.2.value :=
  Frame.exists_simplex p.1.1 _

/-- The map of free modules of rank one that multiplies by the end of the path. -/
def frameSimplex (p : (paths X Y).obj d) :
    (frameMaps PUnit.{u + 1} X.alg Y.alg : SSet.{u}).obj d :=
  (exists_frameSimplex p).choose

theorem algebraPart_frameSimplex (p : (paths X Y).obj d) :
    (algebraPart (frameTuple PUnit X.alg) (frameTuple PUnit Y.alg)).app d (frameSimplex p).1 =
      p.1.1.1 :=
  (exists_frameSimplex p).choose_spec.1

theorem simplexMatrix_frameSimplex (p : (paths X Y).obj d) :
    Frame.simplexMatrix (frameSimplex p) = fun _ _ => p.2.value :=
  (exists_frameSimplex p).choose_spec.2

theorem frameSimplex_map (θ : d ⟶ d') (p : (paths X Y).obj d) :
    frameSimplex ((paths X Y).map θ p) =
      (frameMaps PUnit.{u + 1} X.alg Y.alg : SSet.{u}).map θ (frameSimplex p) := by
  refine Frame.simplex_ext ?_ ?_
  · exact (algebraPart_frameSimplex _).trans
      (congrArg (fun F => ((sHom X.alg Y.alg).map θ F).1)
        (Subtype.ext (algebraPart_frameSimplex p).symm : p.1.1 = ⟨_, (frameSimplex p).2.1⟩))
  · refine (simplexMatrix_frameSimplex _).trans (Eq.trans ?_
      (Frame.simplexMatrix_map (frameSimplex p) θ).symm)
    refine Eq.trans ?_ (congrArg (fun M => Matrix.map M ((cycleAlgebra Y.alg.1).map θ).hom)
      (simplexMatrix_frameSimplex p)).symm
    exact funext fun _ => funext fun _ => IsExpPath.value_map _ p.2

theorem frameSimplex_id (X : CyclePoint k) (d : SimplexCategoryᵒᵖ) :
    frameSimplex (idPath X d) = sId (show (frameModules k PUnit.{u + 1}).Obj from X.alg) d := by
  refine Frame.simplex_ext (algebraPart_frameSimplex _) ?_
  have h : sId (show (frameModules k PUnit.{u + 1}).Obj from X.alg) d =
      ((Frame.functor k PUnit.{u + 1}).map X.alg X.alg).app d (sId X.alg d) :=
    (congrArg (fun φ => φ.app d PUnit.unit) ((Frame.functor k PUnit.{u + 1}).map_id X.alg)).symm
  rw [h]
  refine (simplexMatrix_frameSimplex _).trans (Eq.trans ?_
    (Frame.matrix_freeLevel (R := X.alg) (S := X.alg) ((sId X.alg d).1.app d (𝟙 d))).symm)
  exact Matrix.ext fun i j => IsExpPath.value_one.trans (Matrix.one_apply_eq (n := PUnit) i).symm

theorem frameSimplex_comp (p : (paths X Y).obj d) (q : (paths Y Z).obj d) :
    frameSimplex (compPath p q) =
      sComp (X := (show (frameModules k PUnit.{u + 1}).Obj from X.alg))
        (Y := (show (frameModules k PUnit.{u + 1}).Obj from Y.alg))
        (Z := (show (frameModules k PUnit.{u + 1}).Obj from Z.alg))
        (frameSimplex p) (frameSimplex q) := by
  refine Frame.simplex_ext ?_ ?_
  · refine (algebraPart_frameSimplex _).trans ?_
    exact congrArg₂ (fun F G => (sHomComp (tensorForms X.alg.1) (tensorForms Y.alg.1)
      (tensorForms Z.alg.1)).app d (F, G)) (algebraPart_frameSimplex p).symm
        (algebraPart_frameSimplex q).symm
  · refine (simplexMatrix_frameSimplex _).trans (Eq.trans ?_
      (Frame.simplexMatrix_sComp (frameSimplex p) (frameSimplex q) _ rfl).symm)
    have hq : ((frameSimplex q).1.app d (𝟙 d)).algHom = component q.1.1 :=
      congrArg (fun ψ => ψ.app d (𝟙 d)) (algebraPart_frameSimplex q)
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.map_apply, simplexMatrix_frameSimplex,
      simplexMatrix_frameSimplex]
    refine (IsExpPath.value_mul (p.2.map (component q.1.1)) q.2).trans ((mul_comm _ _).trans
      (congrArg (q.2.value * ·) ((IsExpPath.value_map _ p.2).trans ?_)))
    exact congrArg (fun φ => zeroCyclesMap φ p.2.value) hq.symm

variable (k) in
/-- The simplicial functor to free modules of rank one. -/
def toFrames : EnrichedFunctor SSet.{u} (ForgetEnrichment SSet.{u} (CyclePoint k))
    (frameModules k PUnit.{u + 1}).Obj where
  obj X := (ForgetEnrichment.to SSet.{u} X).alg
  map X Y :=
    { app := fun d => ↾fun p => frameSimplex p
      naturality := fun d d' θ => ConcreteCategory.hom_ext _ _ (frameSimplex_map θ) }
  map_id X := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun _ => ?_)
    exact frameSimplex_id (ForgetEnrichment.to SSet.{u} X) d
  map_comp X Y Z := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_)
    exact frameSimplex_comp p.1 p.2

end LanglandsStatement.CyclePoint
