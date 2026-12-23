import Canon.Lemmas.DerivedGeometry.LinearColimit.CyclePush
import Canon.Lemmas.InfinityCat.CoherentPostcompCocone
import Canon.Lemmas.InfinityCat.SliceFamily

/-!
# Maps out of the complexes of shapes as cocones

A simplex of maps out of the normalised complex of a shape gives, through the strict cocone of
the complex, a simplex of cocones under the diagram of modules. This is natural in the shape over
the diagram.

## Main definitions and results

* `DerivedGeometry.complexDiagram p W`: the diagram of modules in the semifree modules.
* `DerivedGeometry.complexToCocones p W S`: the natural map to the cocones with vertex `S`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat

noncomputable section

namespace DerivedGeometry

open DGModule (LevelHom levelMod levelHom)

/-- Strict cocones under equal diagrams with equal values have equal cylinders. -/
theorem cylinder_eq_of_app {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]
    {L : SSet.{u}} {q q' : SSet.uliftFunctor.{u + 1, u}.obj L ⟶ SimplicialNerve C} {b : C}
    (h : q = q') (U : CoherentNerve.StrictCocone q b) (U' : CoherentNerve.StrictCocone q' b)
    (hU : ∀ (e : SimplexCategoryᵒᵖ) (σ : L.obj e) (j : ULift.{u} (Fin (e.unop.len + 1)))
      (d : SimplexCategoryᵒᵖ)
      (s : (CoherentNerve.Chains (↑j : WithTop (ULift.{u} (Fin (e.unop.len + 1)))) ⊤).obj d),
      HEq (U.app σ j s) (U'.app σ j s)) : U.cylinder = U'.cylinder := by
  subst h
  exact congrArg _ (CoherentNerve.StrictCocone.ext_app fun e σ j d s => eq_of_heq (hU e σ j d s))

/-- A restricted composite after a constant simplex, absorbed on the left. -/
theorem sComp_map_sComp_constSimplex {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]
    {A X Y Z : C} {φ : X ⟶ Y} {d₀ d : SimplexCategoryᵒᵖ} (θ : d₀ ⟶ d) (x : (sHom A X).obj d)
    (f : (sHom Y Z).obj d₀) {y : (sHom A Y).obj d}
    (h : CoherentNerve.sComp x (CoherentNerve.constSimplex φ d) = y) :
    CoherentNerve.sComp x
        ((sHom X Z).map θ (CoherentNerve.sComp (CoherentNerve.constSimplex φ d₀) f)) =
      CoherentNerve.sComp y ((sHom Y Z).map θ f) := by
  rw [CoherentNerve.sComp_map, CoherentNerve.map_constSimplex, ← CoherentNerve.sComp_assoc, h]

variable {k : Type u} [Field k] {𝔄 : Type} [Category.{u} 𝔄] {K L : SSet.{u}}
  (p : K ⟶ nerve 𝔄) (W : 𝔄 ⥤ ModuleCat.{u} k) (S : (semifreeModules (groundSemifree k)).Obj)

/-- The diagram of modules, in the semifree modules. -/
abbrev complexDiagram : SSet.uliftFunctor.{u + 1, u}.obj K ⟶
    SimplicialNerve (semifreeModules (groundSemifree k)).Obj :=
  (cycleLabelling p W).diagram

variable {S} in
/-- The simplex of cocones of a simplex of maps out of the complex. -/
def complexPrismCocone {m : SimplexCategory} (F : LevelHom (diagramComplex p W) S (op m)) :
    (SSet.uliftFunctor.{u + 1, u}.obj K ⊗ SSet.stdSimplex.{u + 1}.obj m) ⊗ Δ[1] ⟶
      SimplicialNerve (semifreeModules (groundSemifree k)).Obj :=
  CoherentNerve.StrictCocone.prismCylinder
    ((diagramComplexCocone p W).postcompPrism (simplexOfLevelHom F))

variable {p W S}

theorem ι₀_complexPrismCocone {m : SimplexCategory}
    (F : LevelHom (diagramComplex p W) S (op m)) :
    ι₀ ≫ complexPrismCocone p W F = fst _ _ ≫ complexDiagram p W :=
  CoherentNerve.StrictCocone.ι₀_prismCylinder (p := complexDiagram p W) _

theorem ι₁_complexPrismCocone {m : SimplexCategory}
    (F : LevelHom (diagramComplex p W) S (op m)) :
    ι₁ ≫ complexPrismCocone p W F = snd _ _ ≫ SSet.stdSimplex.isTerminalObj₀.from _ ≫
      SSet.const (CoherentNerve.vertexOf S) :=
  (CoherentNerve.StrictCocone.ι₁_prismCylinder (p := complexDiagram p W) _).trans
    (congrArg (snd _ _ ≫ ·) (comp_const _ _).symm)

/-- The simplices of cocones are natural in the simplex. -/
theorem whiskerLeft_complexPrismCocone {m m' : SimplexCategory} (θ : m ⟶ m')
    (F : LevelHom (diagramComplex p W) S (op m')) :
    (SSet.uliftFunctor.{u + 1, u}.obj K ◁ SSet.stdSimplex.map θ) ▷ Δ[1] ≫
        complexPrismCocone p W F =
      complexPrismCocone p W (DGModule.pullbackMap θ.op F) := by
  have hF : simplexOfLevelHom (DGModule.pullbackMap θ.op F) =
      (sHom (show (semifreeModules (groundSemifree k)).Obj from diagramComplex p W) S).map θ.op
        (simplexOfLevelHom F) :=
    toMapSimplex_injective ((toMapSimplex_simplexOfLevelHom _).trans
      ((toMapSimplex_map θ.op _).trans
        (congrArg (DGModule.pullbackMap θ.op) (toMapSimplex_simplexOfLevelHom F))).symm)
  rw [complexPrismCocone, complexPrismCocone, hF,
    ← CoherentNerve.StrictCocone.comap_postcompPrism]
  change _ ≫ CoherentNerve.StrictCocone.lowerPrism K m' ▷ Δ[1] ≫ _ =
    CoherentNerve.StrictCocone.lowerPrism K m ▷ Δ[1] ≫ _
  rw [← comp_whiskerRight_assoc, CoherentNerve.StrictCocone.lowerPrism_natural,
    comp_whiskerRight_assoc, CoherentNerve.StrictCocone.cylinder_comap]
  rfl

/-- The simplices of cocones are natural in the shape. -/
theorem whiskerRight_complexPrismCocone {q : L ⟶ nerve 𝔄} (g : L ⟶ K) (e : g ≫ p = q)
    {m : SimplexCategory} (F : LevelHom (diagramComplex p W) S (op m)) :
    (SSet.uliftFunctor.{u + 1, u}.map g ▷ SSet.stdSimplex.obj m) ▷ Δ[1] ≫
        complexPrismCocone p W F =
      complexPrismCocone q W (levelHom (diagramComplexMapOf p W g e) (op m) ≫ F) := by
  subst e
  have hF : simplexOfLevelHom (levelHom (diagramComplexMapOf p W g rfl) (op m) ≫ F) =
      CoherentNerve.sComp (CoherentNerve.constSimplex (diagramComplexArrow p W g) (op m))
        (simplexOfLevelHom F) :=
    toMapSimplex_injective ((toMapSimplex_simplexOfLevelHom _).trans
      ((toMapSimplex_sComp _ _).trans (congrArg₂ (· ≫ ·)
        ((toMapSimplex_constSimplex_moduleHom _).trans
          (congrArg (fun φ => levelHom φ (op m)) (Category.id_comp _).symm))
        (toMapSimplex_simplexOfLevelHom F))).symm)
  rw [complexPrismCocone, complexPrismCocone, hF]
  change _ ≫ CoherentNerve.StrictCocone.lowerPrism K m ▷ Δ[1] ≫ _ = _
  refine Eq.trans (show _ = CoherentNerve.StrictCocone.lowerPrism L m ▷ Δ[1] ≫
    SSet.uliftFunctor.{u + 1, u}.map (g ▷ SSet.stdSimplex.obj m) ▷ Δ[1] ≫
      ((diagramComplexCocone p W).postcompPrism (simplexOfLevelHom F)).cylinder from rfl) ?_
  rw [CoherentNerve.StrictCocone.cylinder_comap]
  refine congrArg (CoherentNerve.StrictCocone.lowerPrism L m ▷ Δ[1] ≫ ·)
    (cylinder_eq_of_app (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => rfl) _ _
      fun e σ j d s => heq_of_eq ?_)
  exact (sComp_map_sComp_constSimplex _ _ _
    (diagramComplexCocone_app_comp p W g σ.1 j s)).symm

variable (p W S)

/-- The map from the maps out of the complex to the cocones, on a shape. -/
def complexToCoconesApp (C : Over K) :
    SSet.uliftFunctor.{u + 1, u}.obj ((diagramMapsFunctor p W S).obj (op C)) ⟶
      sliceOver (SSet.const (CoherentNerve.vertexOf S) : (Δ[0] : SSet.{u + 1}) ⟶
          SimplicialNerve (semifreeModules (groundSemifree k)).Obj)
        (shapeDiagram (complexDiagram p W) C) where
  app m := ↾fun F => SSet.yonedaEquiv (sliceOver.hom
    (complexPrismCocone (C.hom ≫ p) W (S := S) (m := m.unop) F.down)
    (SSet.stdSimplex.isTerminalObj₀.from _) (ι₀_complexPrismCocone _) (ι₁_complexPrismCocone _))
  naturality m m' φ := ConcreteCategory.hom_ext _ _ fun F => by
    refine Eq.trans ?_ (SSet.yonedaEquiv_naturality φ.unop (sliceOver.hom
      (complexPrismCocone (C.hom ≫ p) W (S := S) (m := m.unop) F.down) _
        (ι₀_complexPrismCocone _) (ι₁_complexPrismCocone _))).symm
    refine congrArg SSet.yonedaEquiv ((sliceOver.comp_hom _ _ _ _ _).trans ?_).symm
    exact sliceOver_hom_congr (whiskerLeft_complexPrismCocone φ.unop F.down)

/-- The natural map from maps out of the complexes to cocones with vertex `S`. -/
def complexToCocones :
    diagramMapsFunctor p W S ⋙ SSet.uliftFunctor.{u + 1, u} ⟶
      sliceFamily (complexDiagram p W) (CoherentNerve.vertexOf S) where
  app C := complexToCoconesApp p W S C.unop
  naturality C C' g := SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun F => by
    refine (congrArg SSet.yonedaEquiv ((sliceOver.hom_restrict
      (q := shapeDiagram (complexDiagram p W) C.unop) _
      (shapeDiagram_comp (complexDiagram p W) g.unop) _ _ _ _).trans
      (sliceOver_hom_congr (whiskerRight_complexPrismCocone g.unop.left
        (by rw [← Category.assoc, Over.w]) F.down)))).symm.trans (SSet.yonedaEquiv_comp _ _)

end DerivedGeometry
