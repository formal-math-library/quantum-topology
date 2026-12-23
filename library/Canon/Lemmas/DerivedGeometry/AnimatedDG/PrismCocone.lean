import Canon.Lemmas.DerivedGeometry.AnimatedDG.PrismFamily
import Canon.Lemmas.DerivedGeometry.AnimatedDG.StrictCocone
import Canon.Lemmas.InfinityCat.CoherentPostcompCocone
import Canon.Lemmas.InfinityCat.SliceFamily

/-!
# Strict families of points as simplices of cocones

A simplex of strict families of points of a diagram of polynomial algebras in a semifree algebra
`S` is a family of points on a prism, and so a simplex of cocones with vertex `S`. This is natural
in the shape over the diagram.

## Main definitions and results

* `DerivedGeometry.strictPointsFunctor p S`: the strict families, as a functor of the shapes.
* `DerivedGeometry.pointsToCocones p S`: the natural map to the cocones with vertex `S`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {K L : SSet.{u}} {p q : K ⟶ nerve (PolynomialAlgebraCat k)}
  {S : SemifreeObj k}

/-- The cocone of a family commutes with restriction of the shape. -/
theorem pointsStrictCocone_comap (c : PointsFamily p (cycleAlgebra S.1)) (f : L ⟶ K) :
    (pointsStrictCocone c).comap f = pointsStrictCocone (c.restrict f) := by
  exact (pointsLabelling c).comap_toStrictCocone f

/-- The cocone of a restricted family is the restricted cocone. -/
theorem whiskerRight_pointsCocone (c : PointsFamily p (cycleAlgebra S.1)) (f : L ⟶ K) :
    SSet.uliftFunctor.{u + 1, u}.map f ▷ Δ[1] ≫ pointsCocone c = pointsCocone (c.restrict f) :=
  ((pointsStrictCocone c).cylinder_comap f).trans
    (congrArg CoherentNerve.StrictCocone.cylinder (pointsStrictCocone_comap c f))

/-- Families with the same points have the same cocone. -/
theorem pointsCocone_congr (h : p = q) (c : PointsFamily p (cycleAlgebra S.1))
    (c' : PointsFamily q (cycleAlgebra S.1))
    (hc : ∀ (n : SimplexCategoryᵒᵖ) (σ : K.obj n),
      (⟨diagramSource p σ, c.point σ⟩ :
        Σ a : PolynomialAlgebraCat k, a.Ring →ₐ[k] (cycleAlgebra S.1).obj n) =
          ⟨diagramSource q σ, c'.point σ⟩) :
    pointsCocone c = pointsCocone c' := by
  subst h
  refine congrArg pointsCocone (PointsFamily.ext ?_)
  funext n σ
  exact eq_of_heq (Sigma.mk.inj_iff.1 (hc n σ)).2

/-- A strict family moved along an equality of diagrams has the same points. -/
theorem eqToHom_strictPoints_app (h : p = q) (T : CommDGAlgCat.{u} k) {m : SimplexCategoryᵒᵖ}
    (c : (strictPoints p T).obj m) {n : SimplexCategoryᵒᵖ} (σ : K.obj n) :
    (⟨diagramSource q σ,
      PointsFamily.point ((eqToHom (congrArg (fun r => strictPoints r T) h) :
        strictPoints p T ⟶ strictPoints q T).app m c) σ⟩ :
      Σ a : PolynomialAlgebraCat k, a.Ring →ₐ[k] (cycleAlgebra ((tensorForms T).obj m)).obj n) =
    ⟨diagramSource p σ, PointsFamily.point c σ⟩ := by
  subst h
  rfl

theorem sigma_pointsFamily_ext {B : SimplicialObject (CommAlgCat.{u} k)}
    {c c' : PointsFamily p B}
    (hc : ∀ (n : SimplexCategoryᵒᵖ) (σ : K.obj n),
      (⟨diagramSource p σ, c.point σ⟩ : Σ a : PolynomialAlgebraCat k, a.Ring →ₐ[k] B.obj n) =
        ⟨diagramSource p σ, c'.point σ⟩) : c = c' := by
  refine PointsFamily.ext ?_
  funext n σ
  exact eq_of_heq (Sigma.mk.inj_iff.1 (hc n σ)).2

variable (p) (T : CommDGAlgCat.{u} k)

/-- Restriction of strict families between shapes over `K`. -/
def strictPointsMap {C C' : Over K} (g : C ⟶ C') :
    strictPoints (C'.hom ≫ p) T ⟶ strictPoints (C.hom ≫ p) T :=
  strictPointsRestrict g.left ≫
    eqToHom (congrArg (fun r => strictPoints r T) (by rw [← Category.assoc, Over.w]))

theorem strictPointsMap_point {C C' : Over K} (g : C ⟶ C') {m : SimplexCategoryᵒᵖ}
    (c : (strictPoints (C'.hom ≫ p) T).obj m) {n : SimplexCategoryᵒᵖ} (σ : C.left.obj n) :
    (⟨diagramSource (C.hom ≫ p) σ, PointsFamily.point ((strictPointsMap p T g).app m c) σ⟩ :
      Σ a : PolynomialAlgebraCat k, a.Ring →ₐ[k] (cycleAlgebra ((tensorForms T).obj m)).obj n) =
    ⟨diagramSource (C'.hom ≫ p) (g.left.app n σ), PointsFamily.point c (g.left.app n σ)⟩ :=
  eqToHom_strictPoints_app (by rw [← Category.assoc, Over.w]) T
    (PointsFamily.restrict g.left c) σ

/-- The strict families of points, as a functor of the shapes over `K`. -/
def strictPointsFunctor : (Over K)ᵒᵖ ⥤ SSet.{u} where
  obj C := strictPoints (C.unop.hom ≫ p) T
  map g := strictPointsMap p T g.unop
  map_id C := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun c =>
    sigma_pointsFamily_ext fun _ σ => strictPointsMap_point p T (𝟙 C.unop) c σ
  map_comp g g' := SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun c =>
    sigma_pointsFamily_ext fun _ σ => (strictPointsMap_point p T (g'.unop ≫ g.unop) c σ).trans
      ((strictPointsMap_point p T g.unop c _).symm.trans
        (strictPointsMap_point p T g'.unop ((strictPointsMap p T g.unop).app m c) σ).symm)

variable {p} {T}

/-- The simplex of cocones of a simplex of strict families. -/
def prismCocone {m : SimplexCategory}
    (c : PointsFamily p (cycleAlgebra ((tensorForms S.1).obj (op m)))) :
    (SSet.uliftFunctor.{u + 1, u}.obj K ⊗ SSet.stdSimplex.{u + 1}.obj m) ⊗ Δ[1] ⟶ DGAlgebra k :=
  CoherentNerve.StrictCocone.prismCylinder (p := polynomialDiagram p)
    (pointsStrictCocone (prismPoints c))

theorem ι₀_prismCocone {m : SimplexCategory}
    (c : PointsFamily p (cycleAlgebra ((tensorForms S.1).obj (op m)))) :
    ι₀ ≫ prismCocone c = fst _ _ ≫ polynomialDiagram p :=
  CoherentNerve.StrictCocone.ι₀_prismCylinder (p := polynomialDiagram p) _

theorem ι₁_prismCocone {m : SimplexCategory}
    (c : PointsFamily p (cycleAlgebra ((tensorForms S.1).obj (op m)))) :
    ι₁ ≫ prismCocone c = snd _ _ ≫ SSet.stdSimplex.isTerminalObj₀.from _ ≫
      SSet.const (CoherentNerve.vertexOf S) :=
  (CoherentNerve.StrictCocone.ι₁_prismCylinder (p := polynomialDiagram p) _).trans
    (congrArg (snd _ _ ≫ ·) (comp_const _ _).symm)

/-- The simplices of cocones are natural in the simplex. -/
theorem whiskerLeft_prismCocone {m m' : SimplexCategory} (θ : m ⟶ m')
    (c : PointsFamily p (cycleAlgebra ((tensorForms S.1).obj (op m')))) :
    (SSet.uliftFunctor.{u + 1, u}.obj K ◁ SSet.stdSimplex.map θ) ▷ Δ[1] ≫ prismCocone c =
      prismCocone (c.postcomp (cycleAlgebraMap ((tensorForms S.1).map θ.op))) := by
  change _ ≫ CoherentNerve.StrictCocone.lowerPrism K m' ▷ Δ[1] ≫ pointsCocone (prismPoints c) = _
  rw [← comp_whiskerRight_assoc, CoherentNerve.StrictCocone.lowerPrism_natural,
    comp_whiskerRight_assoc, whiskerRight_pointsCocone]
  refine congrArg (_ ≫ ·) (pointsCocone_congr rfl _ _ fun n z => ?_)
  exact congrArg (Sigma.mk _) (point_restrict_prismPoints θ c z)

/-- The simplices of cocones are natural in the shape. -/
theorem whiskerRight_prismCocone {C C' : Over K} (g : C ⟶ C') {m : SimplexCategory}
    (c : PointsFamily (C'.hom ≫ p) (cycleAlgebra ((tensorForms S.1).obj (op m)))) :
    (SSet.uliftFunctor.{u + 1, u}.map g.left ▷ SSet.stdSimplex.obj m) ▷ Δ[1] ≫ prismCocone c =
      prismCocone (S := S) ((strictPointsMap p S.1 g).app (op m) c) := by
  change _ ≫ CoherentNerve.StrictCocone.lowerPrism C'.left m ▷ Δ[1] ≫
    pointsCocone (prismPoints c) = _
  refine Eq.trans (show _ = CoherentNerve.StrictCocone.lowerPrism C.left m ▷ Δ[1] ≫
    SSet.uliftFunctor.{u + 1, u}.map (g.left ▷ SSet.stdSimplex.obj m) ▷ Δ[1] ≫
      pointsCocone (prismPoints c) from rfl) ?_
  rw [whiskerRight_pointsCocone]
  refine congrArg (_ ≫ ·) (pointsCocone_congr
    (by rw [whiskerRight_fst_assoc, ← Category.assoc g.left, Over.w]) _ _ fun n z => ?_)
  exact (congrArg (fun w : Σ a : PolynomialAlgebraCat k,
      a.Ring →ₐ[k] (cycleAlgebra ((tensorForms S.1).obj (op m))).obj n =>
    (⟨w.1, (CommDGAlgCat.degreeZeroCycles.map
      (collapseForms S.1 (SSet.stdSimplex.objEquiv z.2).op)).hom.comp w.2⟩ :
        Σ a : PolynomialAlgebraCat k, a.Ring →ₐ[k] (cycleAlgebra S.1).obj n))
    (strictPointsMap_point p S.1 g c z.1)).symm

variable (p S)

/-- The map from strict families to cocones, on a shape. -/
def pointsToCoconesApp (C : Over K) :
    SSet.uliftFunctor.{u + 1, u}.obj (strictPoints (C.hom ≫ p) S.1) ⟶
      sliceOver (SSet.const (CoherentNerve.vertexOf S) : (Δ[0] : SSet.{u + 1}) ⟶ DGAlgebra k)
        (shapeDiagram (polynomialDiagram p) C) where
  app m := ↾fun c => SSet.yonedaEquiv (sliceOver.hom (prismCocone (S := S) (m := m.unop) c.down)
    (SSet.stdSimplex.isTerminalObj₀.from _) (ι₀_prismCocone _) (ι₁_prismCocone _))
  naturality m m' φ := ConcreteCategory.hom_ext _ _ fun c => by
    refine Eq.trans ?_ (SSet.yonedaEquiv_naturality φ.unop (sliceOver.hom
      (prismCocone (S := S) (m := m.unop) c.down) _ (ι₀_prismCocone _) (ι₁_prismCocone _))).symm
    refine congrArg SSet.yonedaEquiv ((sliceOver.comp_hom _ _ _ _ _).trans ?_).symm
    exact sliceOver_hom_congr (whiskerLeft_prismCocone φ.unop c.down)

/-- The natural map from strict families to cocones with vertex `S`. -/
def pointsToCocones :
    strictPointsFunctor p S.1 ⋙ SSet.uliftFunctor.{u + 1, u} ⟶
      sliceFamily (polynomialDiagram p) (CoherentNerve.vertexOf S) where
  app C := pointsToCoconesApp p S C.unop
  naturality C C' g := SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun c => by
    refine (congrArg SSet.yonedaEquiv ((sliceOver.hom_restrict
      (q := shapeDiagram (polynomialDiagram p) C.unop) _
      (shapeDiagram_comp (polynomialDiagram p) g.unop) _ _ _ _).trans
      (sliceOver_hom_congr (whiskerRight_prismCocone g.unop c.down)))).symm.trans
        (SSet.yonedaEquiv_comp _ _)

end DerivedGeometry
