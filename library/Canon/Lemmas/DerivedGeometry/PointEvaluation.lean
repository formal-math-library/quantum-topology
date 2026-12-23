import Canon.DerivedGeometry.DGPointRing
import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.SimplicialAlgebras
import Canon.Lemmas.DerivedGeometry.AnimatedDG.PolynomialCycles
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.PointRing
import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.DiagramValues

/-!
# Evaluation of polynomial algebras at discrete points

A map `f` from a polynomial algebra to an algebra `K` gives an edge of animated algebras from the
polynomial dg algebra to the constant simplicial algebra of `K`, whose map on components is `f`.

## Main results

* `DerivedGeometry.PointEvaluation.pointMap_evaluationEdge`: the map on components;
* `DerivedGeometry.PointEvaluation.injective_mk_constant`: constants have distinct components.
-/

universe u

open CategoryTheory SSet Simplicial Opposite CommDGAlgCat MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry.PointEvaluation

variable {k : Type u} [CommRing k] [Algebra ℚ k] (a : PolynomialAlgebraCat k) {K : CommAlgCat.{u} k}

/-- The polynomial dg algebra, as an object. -/
abbrev polynomialVertex : (DGAlgebra k) _⦋0⦌ := algebraVertex (polynomialDGAlgebra k a.arity)

/-- The point of the point over the polynomial dg algebra. -/
def polynomialPoint : (Prestack.dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨((toAnimated k).app _ (polynomialVertex a), polynomialVertex a), rfl⟩

/-- The cycles of a polynomial algebra with forms, as its elements. -/
def cyclesToRing (d : SimplexCategoryᵒᵖ) :
    (cycleAlgebra (polynomialDGAlgebra k a.arity).1).obj d →ₐ[k] a.Ring :=
  (AlgEquiv.ofBijective (tautologicalPoint a d) (bijective_tautologicalPoint a d)).symm.toAlgHom

/-- A constant cycle is its element. -/
theorem cyclesToRing_tautologicalPoint (d : SimplexCategoryᵒᵖ) (x : a.Ring) :
    cyclesToRing a d (tautologicalPoint a d x) = x :=
  (AlgEquiv.ofBijective (tautologicalPoint a d)
    (bijective_tautologicalPoint a d)).symm_apply_apply x

/-- The element of a cycle does not change along the simplices. -/
theorem cyclesToRing_map {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (z : (cycleAlgebra (polynomialDGAlgebra k a.arity).1).obj d) :
    cyclesToRing a d' (((cycleAlgebra (polynomialDGAlgebra k a.arity).1).map θ).hom z) =
      cyclesToRing a d z := by
  obtain ⟨x, rfl⟩ := (bijective_tautologicalPoint a d).2 z
  rw [cyclesToRing_tautologicalPoint]
  exact (congrArg (cyclesToRing a d') (AlgHom.congr_fun (map_tautologicalPoint a θ) x)).trans
    (cyclesToRing_tautologicalPoint a d' x)

variable (f : a.Ring →ₐ[k] K)

/-- A point of the cycles goes to the values of `f` at its elements. -/
def evaluationTuples : cyclePoints (polynomialDGAlgebra k a.arity).1 ⟶
    (simplicialPoints k).obj ((Functor.const _).obj K) where
  app b := ObjectProperty.homMk
    { app := fun d => ↾fun (g : b.unop.Ring →ₐ[k]
          (cycleAlgebra (polynomialDGAlgebra k a.arity).1).obj d) =>
        (fun i => f (cyclesToRing a d (g (MvPolynomial.X i))) : Fin b.unop.arity → K)
      naturality := fun d d' θ => by
        ext g
        funext i
        exact congrArg f (cyclesToRing_map a θ _) }
  naturality b b' φ := by
    refine InducedCategory.hom_ext (NatTrans.ext (funext fun d => ?_))
    ext (g : b.unop.Ring →ₐ[k] (cycleAlgebra (polynomialDGAlgebra k a.arity).1).obj d)
    funext i
    let h : b.unop.Ring →ₐ[k] K := f.comp ((cyclesToRing a d).comp g)
    exact AlgHom.congr_fun (MvPolynomial.aeval_unique h)
      (polyMap φ.unop (MvPolynomial.X i))

/-- The spaces of points of the polynomial dg algebra, as a diagram. -/
def pointsDiagram : ProductDiagram k :=
  ⟨cyclePoints (polynomialDGAlgebra k a.arity).1,
    takesToPoint_cyclePoints _, takesToProduct_cyclePoints _⟩

/-- The map of diagrams of `f`, as a chain. -/
abbrev evaluationChain : ComposableArrows (ProductDiagram k) 1 :=
  ComposableArrows.mk₁ (ObjectProperty.homMk (evaluationTuples a f) :
    pointsDiagram a ⟶ (ProductDiagram.ofSimplicialAlgebra k).obj ((Functor.const _).obj K))

omit [Algebra ℚ k] in
/-- The diagram of points gives the animated algebra of the dg algebra. -/
theorem toAnimated_pointsDiagram :
    (ProductDiagram.toAnimated k).app (op ⦋0⦌) (ComposableArrows.mk₀ (pointsDiagram a)) =
      (toAnimated k).app _ (polynomialVertex a) := by
  refine Subtype.ext (((SSet.diagramVertex_homOfVertex_eq _).symm.trans ?_).trans
    (SSet.diagramVertex_homOfVertex_eq _))
  refine congrArg SSet.diagramVertex ?_
  refine Eq.trans ?_ (toPresheaves_vertex (polynomialVertex a)).symm
  refine Eq.trans ?_
    ((homOfVertex_curry (diagramsToSpaces _) _).trans (diagramsToSpaces_const _ _))
  change SSet.homOfVertex ((MonoidalClosed.curry (diagramsToSpaces (PolynomialAlgebraCat k))).app _
    ((nerveMap (ObjectProperty.ι _)).app _ (ComposableArrows.mk₀ (pointsDiagram a)))) = _
  congr 2

/-- The edge from the polynomial dg algebra to `K` of `f`. -/
def evaluationEdge : SSet.Edge (X := (Prestack.point k).points) (polynomialPoint a).1.1
    ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ ((Functor.const SimplexCategoryᵒᵖ).obj K))) :=
  ((nerve.edgeMk (ObjectProperty.homMk (evaluationTuples a f) :
      pointsDiagram a ⟶ (ProductDiagram.ofSimplicialAlgebra k).obj
        ((Functor.const _).obj K))).map (ProductDiagram.toAnimated k)).ofEq
    (toAnimated_pointsDiagram a)
    (by
      rw [← nerveMap_ofSimplicialAlgebra_comp_toAnimated]
      exact congrArg ((ProductDiagram.toAnimated k).app _) (ComposableArrows.ext₀ rfl))

omit [Algebra ℚ k] in
/-- The component of a cycle is that of the point it gives. -/
theorem cycleComponent_heq {Y : Prestack k} (v : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (x : zeroCycles (algebraOf ((Prestack.dgPoints.algebra Y).app _ v)).1) :
    Prestack.dgPoints.cycleComponent v x ≍
      (π₀.mk (componentPoint (a := (⟨1⟩ : PolynomialAlgebraCat k)) (MvPolynomial.aeval fun _ => x)) :
        π₀ (pointsSpace (algebraOf ((Prestack.dgPoints.algebra Y).app _ v)).1 ⟨1⟩)) :=
  cast_heq _ _

/-- On components the edge of `f` is `f`. -/
theorem pointMap_evaluationEdge
    (x : zeroCycles (algebraOf ((Prestack.dgPoints.algebra (Prestack.point k)).app _
      (polynomialPoint a))).1) :
    (pointMap (animatedAlgebras.piZero k) (Prestack.point k).proj (evaluationEdge a f)).hom
        (Prestack.dgPoints.cycleComponent (polynomialPoint a) x) ≍
      (π₀.mk (X := (((simplicialPoints k).obj ((Functor.const SimplexCategoryᵒᵖ).obj K)).obj
        (op ⟨1⟩)).obj) (fun _ => f (show a.Ring from x.1))) := by
  let τ := (ProductDiagram.toAnimated k).app (op ⦋1⦌) (evaluationChain a f)
  refine (Prestack.pointMap_apply_heq (evaluationEdge a f) τ rfl _
    (π₀.mk (componentPoint (a := (⟨1⟩ : PolynomialAlgebraCat k))
        (MvPolynomial.aeval fun _ => x)) :
      π₀ (pointsSpace (polynomialDGAlgebra k a.arity).1 ⟨1⟩)) (cycleComponent_heq _ x)).trans (heq_of_eq ?_)
  let x₀ : Fin 2 × (PolynomialAlgebraCat k)ᵒᵖ := (0, op ⟨1⟩)
  let x₁ : Fin 2 × (PolynomialAlgebraCat k)ᵒᵖ := (1, op ⟨1⟩)
  let j : x₀ ⟶ x₁ := (homOfLE (Fin.zero_le (1 : Fin 2)), 𝟙 _)
  have h := valuesFunctor_diagrams_map (k := k) (m := op ⦋1⦌)
    isProductInvariant_componentsFunctor.constant (evaluationChain a f) (x := x₀) (y := x₁) j
  refine Eq.trans ?_
    ((congrArg (fun e => e (π₀.mk (componentPoint (a := (⟨1⟩ : PolynomialAlgebraCat k))
        (MvPolynomial.aeval fun _ => x)) :
      π₀ (pointsSpace (polynomialDGAlgebra k a.arity).1 ⟨1⟩))) h).trans ?_)
  · exact rfl
  · refine congrArg π₀.mk (funext fun i => congrArg f ?_)
    refine Eq.trans ?_ (cyclesToRing_tautologicalPoint a (op ⦋0⦌) (show a.Ring from x.1))
    refine congrArg (cyclesToRing a (op ⦋0⦌)) ?_
    refine Eq.trans
      (congrArg (constCycle (op ⦋0⦌)) (MvPolynomial.aeval_X (fun _ : Fin 1 => x) i)) ?_
    exact Subtype.ext rfl

/-- The value of `f` on the classes of the cycles of the polynomial dg algebra. -/
def evaluationHom : zeroHomology (algebraOf ((Prestack.dgPoints.algebra (Prestack.point k)).app _
    (polynomialPoint a))).1 →ₐ[k] K :=
  Ideal.Quotient.liftₐ _ (f.comp (zeroCycles (polynomialDGAlgebra k a.arity).1).val)
    fun x ⟨b, hb, e⟩ => by
      have hb0 : b = 0 := CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg one_ne_zero hb
      rw [hb0, map_zero] at e
      exact (congrArg f e.symm).trans (map_zero f)

omit [Algebra ℚ k] in
/-- The constants of an algebra lie in different components of the space at one variable. -/
theorem injective_mk_constant (K : CommAlgCat.{u} k) :
    Function.Injective fun c : K =>
      (π₀.mk (X := (((simplicialPoints k).obj ((Functor.const SimplexCategoryᵒᵖ).obj K)).obj
        (op ⟨1⟩)).obj) (fun _ => c)) := fun c c' h => by
  let X := (((simplicialPoints k).obj ((Functor.const SimplexCategoryᵒᵖ).obj K)).obj (op ⟨1⟩)).obj
  let value : π₀ X → K := π₀.lift (fun v => (show Fin 1 → K from v) 0) fun v v' e => by
    exact congrArg (fun v : Fin 1 → K => v 0)
      ((show X.δ 1 e.edge = X.δ 0 e.edge from rfl) ▸ e.src_eq.symm.trans rfl |>.trans e.tgt_eq)
  exact congrArg value h

end DerivedGeometry.PointEvaluation
end
