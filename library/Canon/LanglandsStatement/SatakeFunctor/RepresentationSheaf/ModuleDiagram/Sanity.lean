import Canon.LanglandsStatement.SatakeFunctor.RepresentationSheaf.ModuleDiagram
import Canon.Lemmas.DerivedGeometry.FlatDescent.CoCartesianEdges
import Canon.Lemmas.DerivedGeometry.SmoothDescent.PairEdgeInjective
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.PairSimplices

/-!
# Tests for diagrams of modules over varying algebras

At an object the diagram of a functor has the module of that object, and along a map it has the
map of modules, with its map of algebras below.  Base change goes to base change, and a map goes
to a coCartesian edge exactly when it makes its target the base change of its source.  A functor
is known from its diagram.  Any way of extending its maps to the polynomial forms that keeps the
constants gives the same diagram.
-/

namespace LanglandsStatement.ModuleDiagramSanity

universe u

open CategoryTheory Simplicial Opposite DerivedGeometry SSet InfinityCat

variable {k : Type u} [CommRing k] {C : Type (u + 1)} [Category.{u} C] (P : C ⥤ SemifreePair k)

/-- At an object the diagram has the module of that object. -/
theorem app_mk₀ (c : C) : (semifreeDiagram P).app (op ⦋0⦌) (ComposableArrows.mk₀ c) =
    tupleVertex (P.obj c).tuple :=
  congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋0⦌))
    (ComposableArrows.ext₀ rfl)

/-- Along a map of the index category the algebras are those of the functor. -/
theorem toAlgebra_app_mk₁ {c d : C} (f : c ⟶ d) :
    (moduleFamilyToAlgebra k).app _
        ((semifreeDiagram P).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      (algebraEdge (SemifreePair.algMap (P.map f))).edge := by
  refine Eq.trans (congrArg ((moduleFamilyToAlgebra k).app _) ?_)
    (SemifreePair.toAlgebra_edge (P.map f))
  exact congrArg ((SemifreePair.toFamily k).app (op ⦋1⦌)) (nerveMap_app_mk₁ P f)

/-- The diagram restricts along functors. -/
theorem nerveMap_comp {D : Type (u + 1)} [Category.{u} D] (F : D ⥤ C) :
    nerveMap F ≫ semifreeDiagram P = semifreeDiagram (F ⋙ P) :=
  rfl

/-- The map of a module to its base change goes to the edge of the base change. -/
theorem app_toBaseChange {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1)
    (M : SemifreeModule R.1.obj) :
    (semifreeDiagram (𝟭 (SemifreePair k))).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (SemifreePair.toBaseChange φ M)) =
      baseChangeEdge φ 1 fun _ => M :=
  SemifreePair.edge_toBaseChange φ M

/-- A functor is known from its diagram. -/
theorem semifreeDiagram_injective :
    Function.Injective (semifreeDiagram (k := k) (C := C)) := by
  intro P Q h
  have key : ∀ {c d : C} (f : c ⟶ d), Arrow.mk (P.map f) = Arrow.mk (Q.map f) := fun {c d} f =>
    SemifreePair.arrowMk_eq_of_edge_eq _ _
      ((congrArg ((SemifreePair.toFamily k).app (op ⦋1⦌)) (nerveMap_app_mk₁ P f)).symm.trans
        ((ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌))
          (ComposableArrows.mk₁ f)).trans
            (congrArg ((SemifreePair.toFamily k).app (op ⦋1⦌)) (nerveMap_app_mk₁ Q f))))
  exact CategoryTheory.Functor.ext (fun c => congrArg (fun a : Arrow (SemifreePair k) => a.left) (key (𝟙 c)))
    fun c d f => ((Arrow.mk_eq_mk_iff _ _).1 (key f)).2.2

/-- Any functor that extends the maps of `P` to the polynomial forms and keeps the constants gives
the diagram of `P`. -/
theorem semifreeDiagram_eq_of_constants (Q : C ⥤ (moduleTuples k).Obj)
    (e : ∀ c, Q.obj c = (P.obj c).tuple)
    (hQ : ∀ {c d : C} (f : c ⟶ d) (n : SimplexCategoryᵒᵖ), (P.obj c).tuple.constants n ≫
      (eqToHom (e c).symm ≫ Q.map f ≫ eqToHom (e d) :
        Quiver.Hom (V := (moduleTuples k).Obj) (P.obj c).tuple (P.obj d).tuple).1.app n =
          SemifreePair.tupleHom (P.map f) ≫ (P.obj d).tuple.constants n) :
    semifreeDiagram P = nerveMap Q ≫ CoherentNerve.ofNerve (moduleTuples k).Obj := by
  obtain rfl : Q = P ⋙ SemifreePair.toTuples k ⋙ tupleConstantForms k := by
    refine CategoryTheory.Functor.ext e fun c d f => ?_
    let G : Quiver.Hom (V := (moduleTuples k).Obj) (P.obj c).tuple (P.obj d).tuple :=
      eqToHom (e c).symm ≫ Q.map f ≫ eqToHom (e d)
    have key : G = (SemifreePair.toTuples k ⋙ tupleConstantForms k).map (P.map f) := by
      refine Subtype.ext (NatTrans.ext (funext fun n => SemifreeTuple.hom_ext_constants ?_ ?_
        ((hQ f n).trans (constants_tupleExtension (SemifreePair.tupleHom (P.map f)) n).symm)))
      · refine (CommDGAlgCat.tensor_hom_ext ?_ ?_).trans
          (tupleExtension_algHom (SemifreePair.tupleHom (P.map f)) n).symm
        · exact (congrArg ModuleTuple.Hom.algHom (hQ f n)).trans (constIncl_formsMap _ n).symm
        · exact (G.2 n (SimplexCategory.const n.unop ⦋0⦌ 0).op).trans (formsIncl_formsMap _ n).symm
      · exact ((Category.id_comp _).symm.trans ((congrArg ModuleTuple.Hom.indexHom (hQ f n)).trans
          (Category.comp_id _))).trans
            (tupleExtension_indexHom (SemifreePair.tupleHom (P.map f)) n).symm
    have aux : ∀ {X X' Y Y' : (moduleTuples k).Obj} (h : X = X') (h' : Y = Y') (g : X ⟶ Y),
        g = eqToHom h ≫ (eqToHom h.symm ≫ g ≫ eqToHom h') ≫ eqToHom h'.symm := by
      rintro X _ Y _ rfl rfl g
      simp
    exact (aux (e c) (e d) (Q.map f)).trans
      (congrArg (fun g => eqToHom (e c) ≫ g ≫ eqToHom (e d).symm) key)
  rfl

variable [Algebra ℚ k]

/-- A map goes to a coCartesian edge exactly when it makes its target the base change of its
source, up to quasi-isomorphism. -/
theorem isCoCartesianEdge_iff {c d : C} (f : c ⟶ d) :
    IsCoCartesianEdge (moduleFamilyProj k)
        ((semifreeDiagram P).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) ↔
      DGModule.quasiIsomorphisms (P.obj d).alg.1.obj
        (DGModule.baseChangeLift (DGModuleOver.Hom.algHom (P.map f))
          (DGModuleOver.Hom.map (P.map f))) := by
  refine Iff.trans (iff_of_eq (congrArg _ ?_))
    (SemifreePair.isCoCartesianEdge_edge_proj_iff (P.map f))
  exact congrArg ((SemifreePair.toFamily k).app (op ⦋1⦌)) (nerveMap_app_mk₁ P f)

end LanglandsStatement.ModuleDiagramSanity
