import Canon.Bridge.Proofs.InfinityCat.CatLimits.CellInduction
import Canon.Bridge.Proofs.InfinityCat.CatLimits.StrictPullback
import Canon.Bridge.Proofs.InfinityCat.CoherentColimit.LastVertex
import Canon.Bridge.Proofs.InfinityCat.CoherentColimit.Point
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MoorePoints.GraphFibration
import Canon.Lemmas.DerivedGeometry.DGModule.DiscreteColimits
import Canon.Lemmas.DerivedGeometry.LinearColimit.ComplexSheaf
import Canon.Lemmas.DerivedGeometry.LinearColimit.LastVertexRetraction
import Canon.Lemmas.DerivedGeometry.LinearColimit.PointDiagram
import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Maps out of the complexes of shapes are the cocones in the infinity-category of modules

For a diagram of modules over a field of characteristic zero and a semifree module `S`, the map
from the maps out of the normalised complex of a shape to the cocones with vertex `S` is a weak
equivalence. Both sides are glued from simplices; on a simplex both restrict to the last vertex
by weak equivalences, and on a point both are the maps out of one module.

## Main results

* `DerivedGeometry.map_complexToCoconesApp`: the triangle with maps out of a module.
* `DerivedGeometry.isWeakEquivalence_complexToCocones`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory SSet Limits HomotopicalAlgebra
  InfinityCat SSet.modelCategoryQuillen

noncomputable section

namespace DerivedGeometry

open DGModule (LevelHom levelHom mapSpace precompMap)

variable {k : Type u} [Field k] {𝔄 : Type} [Category.{u} 𝔄] {K : SSet.{u}}
  (p : K ⟶ nerve 𝔄) (W : 𝔄 ⥤ ModuleCat.{u} k) (S : (semifreeModules (groundSemifree k)).Obj)

/-- A map from the maps out of a module to the maps out of the complex, under which the simplices
of cocones are those of a strict cocone, gives the cocones of the strict cocone. -/
theorem map_complexToCoconesApp {C : Over K} {R : (semifreeModules (groundSemifree k)).Obj}
    (U : CoherentNerve.StrictCocone (complexDiagram (C.hom ≫ p) W) R)
    (φ : sHom R S ⟶ (diagramMapsFunctor p W S).obj (op C))
    (h : ∀ (m : SimplexCategory) (f : (sHom R S).obj (op m)),
      complexPrismCocone (C.hom ≫ p) W (S := S) (m := m) (φ.app (op m) f) =
        CoherentNerve.StrictCocone.prismCylinder (U.postcompPrism f)) :
    SSet.uliftFunctor.{u + 1, u}.map φ ≫ complexToCoconesApp p W S C = U.postcompFibre S := by
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun f => ?_)
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
  refine Eq.trans (congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ _)) ?_
  refine altSlice.obj_ext ?_ (comp_const _ _)
  have hid : (SSet.yonedaEquiv (n := n.unop)).symm
      (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.{u + 1}.obj n.unop))) = 𝟙 _ :=
    Equiv.symm_apply_apply _ _
  refine Eq.trans ?_ (h n.unop f.down)
  refine Eq.trans ?_ (Category.id_comp _)
  refine congrArg (· ≫ _) ?_
  refine Eq.trans (congrArg (fun g => MonoidalCategoryStruct.whiskerRight
    (MonoidalCategoryStruct.whiskerLeft _ g) _) hid) ?_
  rw [MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight]

instance kanComplex_sHom_groundModules (M N : (semifreeModules (groundSemifree k)).Obj) :
    SSet.KanComplex (sHom M N) :=
  kanComplex_sHom_semifreeModules _ M N

/-- On the point the maps out of the complex are the cocones. -/
theorem isWeakEquivalence_complexToCocones_point (C : Over K)
    (e : C.left = (Δ[0] : SSet.{u})) :
    HigherCat.IsWeakEquivalence (complexToCoconesApp p W S C) := by
  obtain ⟨L, _, s⟩ := C
  change L = _ at e
  subst e
  let C' : Over K := Over.mk s
  change HigherCat.IsWeakEquivalence (complexToCoconesApp p W S C')
  let q := C'.hom ≫ p
  let M := pointTarget q W
  let φ : sHom M S ⟶ (diagramMapsFunctor p W S).obj (op C') :=
    (mapSpaceIso M S).hom ≫ underlyingSetMap (precompMap (pointProjection q W) S)
  have : IsIso (underlyingSetMap (precompMap (pointProjection q W) S)) := by
    refine ⟨underlyingSetMap (precompMap (pointInclusion q W) S), ?_, ?_⟩
    all_goals ext d F
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F) ((DGModule.levelHom_comp _ _).symm.trans
        ((congrArg (fun ψ => levelHom ψ d) (pointInclusion_projection q W)).trans
          DGModule.levelHom_id))).trans (Category.id_comp _))
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F) ((DGModule.levelHom_comp _ _).symm.trans
        ((congrArg (fun ψ => levelHom ψ d) (pointProjection_inclusion q W)).trans
          DGModule.levelHom_id))).trans (Category.id_comp _))
  have : IsIso φ := @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) this
  have key := (pointLabelling q W).toStrictCocone.isWeakEquivalence_postcompFibre_point
    (complexDiagram_point q W) (fun _ σ j _ s => toStrictCocone_pointLabelling q W σ j s) S
  have h := map_complexToCoconesApp p W S (C := C') (pointLabelling q W).toStrictCocone φ
    fun m f => by
      refine (complexPrismCocone_point q W _).trans ?_
      refine congrArg (fun g => CoherentNerve.StrictCocone.prismCylinder
        ((pointLabelling q W).toStrictCocone.postcompPrism g)) (toMapSimplex_injective ?_)
      refine (toMapSimplex_simplexOfLevelHom _).trans ((Category.assoc _ _ _).symm.trans ?_)
      exact (congrArg (· ≫ toMapSimplex f) ((DGModule.levelHom_comp _ _).symm.trans
        ((congrArg (fun ψ => levelHom ψ _) (pointInclusion_projection q W)).trans
          DGModule.levelHom_id))).trans (Category.id_comp _)
  refine (HigherCat.isWeakEquivalence_of_isIso
    (SSet.uliftFunctor.{u + 1, u}.map φ)).of_comp_left ?_
  exact h.symm ▸ key

variable [Algebra ℚ k]

/-- Restriction of maps out of the complexes along a monomorphism of shapes is a Kan
fibration. -/
theorem fibration_diagramMapsFunctor_map {C C' : Over K} (g : C ⟶ C') [Mono g.left] :
    Fibration ((diagramMapsFunctor p W S).map g.op) := by
  have key : ∀ {L' L : SSet.{u}} {q : L ⟶ nerve 𝔄} {r : L' ⟶ nerve 𝔄} (f : L' ⟶ L) [Mono f]
      (e : f ≫ q = r),
      Fibration (Functor.whiskerRight (precompMap (diagramComplexMapOf q W f e) S)
        (forget AddCommGrpCat.{u})) := by
    intro L' L q r f _ e
    subst e
    rw [diagramComplexMapOf, eqToHom_refl, Category.id_comp, diagramComplexMap_eq_mapBasis]
    exact DGModule.fibration_precompMap_mapBasis _ _ _ (injective_diagramGeneratorPush q W f)
  exact key g.left _

omit [Algebra ℚ k] in
/-- Restriction of maps out of the complexes to the last vertex of a simplex is a weak
equivalence. -/
theorem isWeakEquivalence_precompMap_lastVertex {n : ℕ} (q : (Δ[n] : SSet.{u}) ⟶ nerve 𝔄)
    {r : (Δ[0] : SSet.{u}) ⟶ nerve 𝔄} (e : lastVertexIncl n ≫ q = r) :
    HigherCat.IsWeakEquivalence
      (underlyingSetMap (precompMap (diagramComplexMapOf q W (lastVertexIncl n) e) S)) := by
  subst e
  rw [diagramComplexMapOf, eqToHom_refl, Category.id_comp]
  exact (isMooreEquivalence_precompMap_lastVertex q W S).isWeakEquivalence_underlyingSetMap

omit [Algebra ℚ k] in
/-- Maps out of the complexes are cocones on every simplex. -/
theorem isWeakEquivalence_complexToCocones_simplex {n : ℕ} (s : (Δ[n] : SSet.{u}) ⟶ K) :
    HigherCat.IsWeakEquivalence ((complexToCocones p W S).app (op (Over.mk s))) := by
  let g : Over.mk (lastVertexIncl n ≫ s) ⟶ Over.mk s := Over.homMk (lastVertexIncl n)
  have hF : HigherCat.IsWeakEquivalence
      ((diagramMapsFunctor p W S ⋙ SSet.uliftFunctor.{u + 1, u}).map g.op) :=
    (SSet.Ulift.isWeakEquivalence_iff_higherCat _).1 ((SSet.Ulift.isWeakEquivalence_map_iff _).2
      ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2
        (isWeakEquivalence_precompMap_lastVertex W S (s ≫ p) (Category.assoc _ _ _).symm)))
  have hG := isWeakEquivalence_sliceFamily_lastVertex (complexDiagram p W)
    (CoherentNerve.vertexOf S) s
  refine hG.of_comp_right ?_
  rw [← (complexToCocones p W S).naturality g.op]
  exact hF.comp (isWeakEquivalence_complexToCocones_point p W S _ rfl)

/-- Maps out of the complexes are the cocones. -/
theorem isWeakEquivalence_complexToCocones (C : Over K) :
    HigherCat.IsWeakEquivalence ((complexToCocones p W S).app (op C)) := by
  let F := diagramMapsFunctor p W S ⋙ SSet.uliftFunctor.{u + 1, u}
  let G := sliceFamily (complexDiagram p W) (CoherentNerve.vertexOf S)
  have hFk : ∀ C, SSet.KanComplex (F.obj C) := fun C =>
    (SSet.Ulift.kanComplex_iff _).2 DGModule.kanComplex_mapSpace
  have hGk : ∀ C, SSet.KanComplex (G.obj C) := fun C =>
    kanComplex_sliceFamily_obj (complexDiagram p W) (CoherentNerve.vertexOf S) C
  refine (SSet.isEquivalence_iff_isWeakEquivalence _).1
    (CatLimits.isEquivalence_app_of_simplices (F := F) (G := G) (complexToCocones p W S)
      (fun V => isSheafOnSimplicesOver_diagramMapsFunctor (T := S) (p := p) (W := W) (V := V))
      (isSheafOnSimplicesOver_sliceFamily _ _) (fun n s => ?_) (fun n s => ?_) (fun n s => ?_)
      C)
  · have : Mono (CatLimits.boundaryOver s).left := inferInstanceAs (Mono ∂Δ[n].ι)
    have := fibration_diagramMapsFunctor_map p W S (CatLimits.boundaryOver s)
    have : Fibration (F.map (CatLimits.boundaryOver s).op) :=
      SSet.Ulift.fibration_map ((diagramMapsFunctor p W S).map (CatLimits.boundaryOver s).op)
    exact isIsofibration_of_fibration _
  · have : Mono (CatLimits.boundaryOver s).left := inferInstanceAs (Mono ∂Δ[n].ι)
    exact isIsofibration_sliceFamily_map _ _ _
  · exact (SSet.isEquivalence_iff_isWeakEquivalence _).2
      (isWeakEquivalence_complexToCocones_simplex p W S s)

end DerivedGeometry
