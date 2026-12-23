import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiagramPointsTotal
import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.Points
import Canon.Lemmas.InfinityCat.MarkedDescent.ContravariantNerveUnder
import Canon.Lemmas.InfinityCat.SpacesComponents
import Mathlib.CategoryTheory.Category.ULift

/-!
# The simplicial algebra of the elements of a diagram of spaces

A diagram `X` of Kan complexes on polynomial algebras has a diagram of polynomial algebras, of
shape the contravariant relative nerve of `X`: a simplex is a chain of algebras with compatible
simplices of the values.  Its simplicial algebra is functorial in `X`, and the pairs of a simplex
and a map from a polynomial algebra to the first one map naturally both to the values of `X` and
to the tuples in that simplicial algebra.  For the diagram of tuples in a simplicial algebra the
simplices give a map back to it.

See more: Lurie, *Higher topos theory*, Lemma 5.5.8.14 and Corollary 5.5.9.3.

## Main definitions

* `DerivedGeometry.elementsDiagram X`, `DerivedGeometry.elementsAlgebra k`,
  `DerivedGeometry.elementsPairs k`.
* `DerivedGeometry.elementsEvaluation k`, `DerivedGeometry.elementsPairsToTuples k`: the two maps.
* `DerivedGeometry.elementsCounit k`: the map back to a simplicial algebra.
-/

universe u

open CategoryTheory Opposite Simplicial MvPolynomial InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The values of a diagram, over a small copy of the polynomial algebras. -/
abbrev elementsValues (X : (PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u}) :
    (AsSmall.{u} (PolynomialAlgebraCat k))ᵒᵖ ⥤ SSet.{u} :=
  AsSmall.down.op ⋙ X ⋙ ObjectProperty.ι _

/-- The simplicial set of elements of a diagram. -/
abbrev elementsShape (X : (PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u}) : SSet.{u} :=
  relativeContravariantNerve (elementsValues X)

/-- A simplex of the elements, as its chain and family. -/
abbrev elementsSimplex {X : (PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u}}
    {n : SimplexCategoryᵒᵖ} (σ : (elementsShape X).obj n) :
    ContravariantNerveSimplex (elementsValues X) n.unop :=
  σ

/-- A polynomial algebra in the small copy. -/
abbrev smallPolynomial (a : PolynomialAlgebraCat k) : AsSmall.{u} (PolynomialAlgebraCat k) :=
  AsSmall.up.obj a

/-- The diagram of polynomial algebras of the elements. -/
def elementsDiagram (X : (PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u}) :
    elementsShape X ⟶ nerve (PolynomialAlgebraCat k) where
  app _ := ↾fun σ => (elementsSimplex σ).chain ⋙ AsSmall.down
  naturality _ _ _ := rfl

/-- The map out of the algebra of a diagram at a point. -/
theorem desc_app_jointIncl {K : SSet.{u}} (p : K ⟶ nerve (PolynomialAlgebraCat k))
    {B : SimplicialObject (CommAlgCat.{u} k)} (c : PointsFamily p B) {n : SimplexCategoryᵒᵖ}
    (σ : K.obj n) (x : (diagramSource p σ).Ring) :
    ((diagramAlgebra.desc p c).app n).hom (jointIncl (diagramSource p (n := n)) σ x) =
      c.point σ x :=
  DFunLike.congr_fun (jointDesc_comp_jointIncl (fun τ => c.point (n := n) τ) σ) x

variable {X Y Z : (PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u}}

/-- The transition along an operator, in the chain of a simplex of elements. -/
theorem diagramTransition_elementsDiagram {n l : SimplexCategoryᵒᵖ}
    (σ : (elementsShape X).obj n)
    (θ : n ⟶ l) :
    diagramTransition (elementsDiagram X) θ σ = AsSmall.down.map ((elementsSimplex σ).chain.map
      (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0)))) :=
  Category.comp_id _

/-- A map of diagrams maps the elements, over the polynomial algebras. -/
abbrev elementsShapeMap (φ : X ⟶ Y) : elementsShape X ⟶ elementsShape Y :=
  relativeContravariantNerve.map (𝟭 _)
    (Functor.whiskerLeft AsSmall.down.op (Functor.whiskerRight φ (ObjectProperty.ι _)))

theorem elementsShapeMap_diagram (φ : X ⟶ Y) :
    elementsShapeMap φ ≫ elementsDiagram Y = elementsDiagram X :=
  rfl

theorem elementsShapeMap_comp (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    elementsShapeMap (φ ≫ ψ) = elementsShapeMap φ ≫ elementsShapeMap ψ := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun σ => ?_
  exact ContravariantNerveSimplex.ext rfl (heq_of_eq (funext fun _ => funext fun _ => rfl))

/-- The points of the algebra of the elements of the target at the elements of the source. -/
def elementsFamilyMap (φ : X ⟶ Y) :
    PointsFamily (elementsDiagram X) (diagramAlgebra (elementsDiagram Y)) :=
  (diagramAlgebra.points (elementsDiagram Y)).restrict (elementsShapeMap φ)

variable (k) in
/-- **The simplicial algebra of the elements of a diagram**, functorially. -/
def elementsAlgebra : ((PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u}) ⥤
    SimplicialObject (CommAlgCat.{u} k) where
  obj X := diagramAlgebra (elementsDiagram X)
  map φ := diagramAlgebra.desc _ (elementsFamilyMap φ)
  map_id X := by
    refine diagramAlgebra.hom_ext _ ((diagramAlgebra.points_postcomp_desc _ _).trans ?_)
    rfl
  map_comp φ ψ := by
    refine diagramAlgebra.hom_ext _ ((diagramAlgebra.points_postcomp_desc _ _).trans ?_)
    refine PointsFamily.ext (funext fun n => funext fun σ => ?_)
    refine AlgHom.ext fun x => Eq.symm ?_
    change ((diagramAlgebra.desc _ (elementsFamilyMap ψ)).app n).hom
      (((diagramAlgebra.desc _ (elementsFamilyMap φ)).app n).hom
        (jointIncl (diagramSource (elementsDiagram _) (n := n)) σ x)) = _
    refine (congrArg ((diagramAlgebra.desc _ (elementsFamilyMap ψ)).app n).hom
      (desc_app_jointIncl _ (elementsFamilyMap φ) σ x)).trans ?_
    change ((diagramAlgebra.desc _ (elementsFamilyMap ψ)).app n).hom
      (jointIncl (diagramSource (elementsDiagram _) (n := n))
        ((elementsShapeMap φ).app n σ) x) = _
    refine (desc_app_jointIncl _ (elementsFamilyMap ψ) ((elementsShapeMap φ).app n σ) x).trans ?_
    exact (DFunLike.congr_fun ((diagramAlgebra.points (elementsDiagram _)).point_congr
      (ConcreteCategory.congr_hom (NatTrans.congr_app (elementsShapeMap_comp φ ψ) n) σ)) x).symm

/-- Precomposition on the pairs of a simplex and a map to its first algebra. -/
def diagramPointsPrecomp {K : SSet.{u}} (p : K ⟶ nerve (PolynomialAlgebraCat k))
    {a b : PolynomialAlgebraCat k} (f : b ⟶ a) :
    diagramPointsTotal p a ⟶ diagramPointsTotal p b where
  app _ := ↾fun d => ⟨d.1, f ≫ d.2⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ =>
    Sigma.ext rfl (heq_of_eq (Category.assoc _ _ _).symm)

/-- A map of diagrams maps the pairs. -/
def elementsPairsMap (φ : X ⟶ Y) (a : PolynomialAlgebraCat k) :
    diagramPointsTotal (elementsDiagram X) a ⟶ diagramPointsTotal (elementsDiagram Y) a where
  app n := ↾fun d => ⟨(elementsShapeMap φ).app n d.1, d.2⟩
  naturality _ _ _ := rfl

variable (k) in
/-- The pairs of an element and a map to its algebra, as a diagram in the algebra mapped from. -/
def elementsPairs : ((PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u}) ⥤
    (PolynomialAlgebraCat k)ᵒᵖ ⥤ SSet.{u} where
  obj X :=
    { obj := fun a => diagramPointsTotal (elementsDiagram X) a.unop
      map := fun f => diagramPointsPrecomp _ f.unop
      map_id := fun _ => SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
        Sigma.ext rfl (heq_of_eq (Category.id_comp _))
      map_comp := fun _ _ => SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
        Sigma.ext rfl (heq_of_eq (Category.assoc _ _ _)) }
  map φ := { app := fun a => elementsPairsMap φ a.unop, naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The simplices under an object are pairs of a simplex and a map to its first algebra. -/
def underToPairs (X : (PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u})
    (a : PolynomialAlgebraCat k) :
    relativeContravariantNerve
        (relativeContravariantNerve.underDiagram (elementsValues X) (smallPolynomial a)) ⟶
      diagramPointsTotal (elementsDiagram X) a where
  app n := ↾fun s =>
    let t : ContravariantNerveSimplex
        (relativeContravariantNerve.underDiagram (elementsValues X) (smallPolynomial a)) n.unop := s
    ⟨(relativeContravariantNerve.underForget (elementsValues X) (smallPolynomial a)).app n s,
      (t.chain.obj 0).hom.down⟩
  naturality n l θ := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    refine congrArg (Sigma.mk ((elementsShape X).map θ
      ((relativeContravariantNerve.underForget (elementsValues X) (smallPolynomial a)).app n s))) ?_
    let t : ContravariantNerveSimplex
        (relativeContravariantNerve.underDiagram (elementsValues X) (smallPolynomial a)) n.unop := s
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (Category.comp_id _).symm)
    exact (congrArg ULift.down
      (Under.w (t.chain.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0)))))).symm

instance isIso_underToPairs (X : (PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u})
    (a : PolynomialAlgebraCat k) : IsIso (underToPairs X a) := by
  have : ∀ n, IsIso ((underToPairs X a).app n) := fun n => by
    refine (CategoryTheory.isIso_iff_bijective _).2 ⟨fun s t h => ?_, fun ⟨σ, v⟩ => ?_⟩
    · obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 h
      refine relativeContravariantNerve.underForget_injective _ h₁ ?_
      have key : ∀ {p q : AsSmall.{u} (PolynomialAlgebraCat k)} (_ : p = q)
          (g : smallPolynomial a ⟶ p) (g' : smallPolynomial a ⟶ q),
          g.down ≍ g'.down → g ≍ g' := by
        rintro p _ rfl g g' hg
        exact heq_of_eq (ULift.ext _ _ (eq_of_heq hg))
      exact key (congrArg (fun z : ContravariantNerveSimplex (elementsValues X) n.unop =>
        z.chain.obj 0) h₁) _ _ h₂
    · obtain ⟨s, hs, hv⟩ := relativeContravariantNerve.exists_underSimplex _
        (a := smallPolynomial a) (elementsSimplex σ) ⟨v⟩
      refine ⟨s, Sigma.ext hs ?_⟩
      have key : ∀ {p q : AsSmall.{u} (PolynomialAlgebraCat k)} (_ : p = q)
          (g : smallPolynomial a ⟶ p) (g' : smallPolynomial a ⟶ q),
          g ≍ g' → g.down ≍ g'.down := by
        rintro p _ rfl g g' hg
        rw [eq_of_heq hg]
      exact key (congrArg (fun z : ContravariantNerveSimplex (elementsValues X) n.unop =>
        z.chain.obj 0) hs) _ ⟨v⟩ hv
  exact NatIso.isIso_of_isIso_app _

/-- The values act by iterated maps on composites. -/
theorem elementsValues_map_comp (X : (PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u})
    {a b c : PolynomialAlgebraCat k} (v : a ⟶ b) (t : b ⟶ c) {l : SimplexCategoryᵒᵖ}
    (y : (X.obj (op c)).obj.obj l) :
    (X.map (v ≫ t).op).hom.app l y = (X.map v.op).hom.app l ((X.map t.op).hom.app l y) := by
  rw [op_comp, X.map_comp]
  rfl

/-- The value at `a` of a pair of a simplex and a map from `a`. -/
def elementsPairValue (X : (PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u})
    (a : PolynomialAlgebraCat k)
    {n : SimplexCategoryᵒᵖ} (d : (diagramPointsTotal (elementsDiagram X) a).obj n) :
    (X.obj (op a)).obj.obj n :=
  (X.map d.2.op).hom.app n ((elementsSimplex d.1).family n.unop (𝟙 _))

theorem elementsPairValue_underToPairs (X : (PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u})
    (a : PolynomialAlgebraCat k) {n : SimplexCategoryᵒᵖ}
    (s : (relativeContravariantNerve
      (relativeContravariantNerve.underDiagram (elementsValues X) (smallPolynomial a))).obj n) :
    elementsPairValue X a ((underToPairs X a).app n s) =
      (relativeContravariantNerve.desc
        (relativeContravariantNerve.underCone (elementsValues X) (smallPolynomial a))).app n s :=
  rfl

/-- The pairs evaluate to the values. -/
def pairsEvaluation (X : (PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u})
    (a : PolynomialAlgebraCat k) :
    diagramPointsTotal (elementsDiagram X) a ⟶ (X.obj (op a)).obj where
  app _ := ↾fun d => elementsPairValue X a d
  naturality n l θ := by
    refine ConcreteCategory.hom_ext _ _ fun d => ?_
    obtain ⟨σ, v⟩ := d
    have key : ∀ ρ : l.unop ⟶ n.unop, ρ = θ.unop →
        (X.map ((v ≫ AsSmall.down.map ((elementsSimplex σ).chain.map
          (homOfLE (Fin.zero_le (ρ.toOrderHom 0))))).op)).hom.app l
            ((elementsSimplex σ).family l.unop ρ) =
          (X.obj (op a)).obj.map θ
            ((X.map v.op).hom.app n ((elementsSimplex σ).family n.unop (𝟙 _))) := by
      rintro _ rfl
      refine (elementsValues_map_comp X v _ _).trans ?_
      exact (congrArg ((X.map v.op).hom.app l)
        (relativeContravariantNerve.compat_id (elementsSimplex σ) θ.unop)).trans
          (NatTrans.naturality_apply (X.map v.op).hom θ _)
    refine Eq.trans ?_ (key _ (Category.id_comp θ.unop))
    change (X.map (v ≫ diagramTransition (elementsDiagram X) θ σ).op).hom.app l
      ((elementsSimplex σ).family l.unop (𝟙 _ ≫ θ.unop)) = _
    refine congrArg (fun g => (X.map g).hom.app l
      ((elementsSimplex σ).family l.unop (𝟙 _ ≫ θ.unop))) ?_
    exact congrArg (fun t => (v ≫ t).op) (diagramTransition_elementsDiagram σ θ)

theorem underToPairs_evaluation (X : (PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u})
    (a : PolynomialAlgebraCat k) :
    underToPairs X a ≫ pairsEvaluation X a =
      relativeContravariantNerve.desc
        (relativeContravariantNerve.underCone (elementsValues X) (smallPolynomial a)) :=
  rfl

variable (k) in
/-- **The pairs evaluate to the values**, naturally. -/
def elementsEvaluation :
    elementsPairs k ⟶ (Functor.whiskeringRight _ _ _).obj (ObjectProperty.ι _) where
  app X :=
    { app := fun a => pairsEvaluation X a.unop
      naturality := fun a b f => by
        refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun d => ?_
        exact elementsValues_map_comp X f.unop d.2 _ }
  naturality X Y φ := by
    refine NatTrans.ext (funext fun a => SSet.hom_ext fun n =>
      ConcreteCategory.hom_ext _ _ fun d => ?_)
    exact (congr(((($(φ.naturality d.2.op)).hom).app n)
      ((elementsSimplex d.1).family n.unop (𝟙 _)))).symm

/-- The pairs give tuples in the simplicial algebra of the elements. -/
def pairsToTuples (X : (PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u})
    (a : PolynomialAlgebraCat k) :
    diagramPointsTotal (elementsDiagram X) a ⟶
      (tupleSpace (diagramAlgebra (elementsDiagram X)) a.arity).obj where
  app n := ↾fun d => fun i =>
    jointIncl (diagramSource (elementsDiagram X) (n := n)) d.1 (polyMap d.2 (MvPolynomial.X i))
  naturality n l θ := by
    refine ConcreteCategory.hom_ext _ _ fun d => funext fun i => ?_
    obtain ⟨σ, v⟩ := d
    change jointIncl (diagramSource (elementsDiagram X) (n := l)) ((elementsShape X).map θ σ)
        (polyMap (diagramTransition (elementsDiagram X) θ σ) (polyMap v (MvPolynomial.X i))) =
      diagramOperator (elementsDiagram X) θ
        (jointIncl (diagramSource (elementsDiagram X) (n := n)) σ (polyMap v (MvPolynomial.X i)))
    exact (DFunLike.congr_fun (jointMap_comp_jointIncl
      (Q := diagramSource (elementsDiagram X) (n := l))
      ((elementsShape X).map θ) (diagramTransition (elementsDiagram X) θ) σ) _).symm

variable (k) in
/-- **The pairs give tuples in the simplicial algebra of the elements**, naturally. -/
def elementsPairsToTuples :
    elementsPairs k ⟶ elementsAlgebra k ⋙ simplicialPoints k ⋙
      (Functor.whiskeringRight _ _ _).obj (ObjectProperty.ι _) where
  app X :=
    { app := fun a => pairsToTuples X a.unop
      naturality := fun a b f => by
        refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun d => funext fun i => ?_
        change ((jointIncl (diagramSource (elementsDiagram X) (n := n)) d.1).comp
            (polyMap d.2)) (polyMap f.unop (MvPolynomial.X i)) =
          aeval (fun j => jointIncl (diagramSource (elementsDiagram X) (n := n)) d.1
            (polyMap d.2 (MvPolynomial.X j))) (polyMap f.unop (MvPolynomial.X i))
        exact DFunLike.congr_fun
          (aeval_unique ((jointIncl (diagramSource (elementsDiagram X) (n := n)) d.1).comp
            (polyMap d.2)))
          (polyMap f.unop (MvPolynomial.X i)) }
  naturality X Y φ := by
    refine NatTrans.ext (funext fun a => SSet.hom_ext fun n =>
      ConcreteCategory.hom_ext _ _ fun d => funext fun i => ?_)
    exact (DFunLike.congr_fun
      (jointDesc_comp_jointIncl (fun σ => (elementsFamilyMap φ).point (n := n) σ) d.1)
      (polyMap d.2 (MvPolynomial.X i))).symm

/-- A simplex of the tuples in a simplicial algebra gives a point at its first vertex. -/
def elementsPointsFamily (B : SimplicialObject (CommAlgCat.{u} k)) :
    PointsFamily (elementsDiagram ((simplicialPoints k).obj B)) B where
  point {n} σ := aeval ((elementsSimplex σ).family n.unop (𝟙 _) :
    Fin (diagramSource (elementsDiagram ((simplicialPoints k).obj B)) σ).arity → B.obj n)
  map_point {n l} θ σ := by
    refine algHom_ext fun i => ?_
    refine (congrArg (B.map θ).hom (aeval_X _ i)).trans ?_
    have key : ∀ ρ : l.unop ⟶ n.unop, ρ = θ.unop →
        (B.map θ).hom ((elementsSimplex σ).family n.unop (𝟙 _) i) =
          aeval ((elementsSimplex σ).family l.unop ρ :
              Fin (AsSmall.down.obj ((elementsSimplex σ).chain.obj (ρ.toOrderHom 0))).arity
                → B.obj l)
            (polyMap (AsSmall.down.map ((elementsSimplex σ).chain.map
              (homOfLE (Fin.zero_le (ρ.toOrderHom 0)))))
              (MvPolynomial.X i)) := by
      rintro _ rfl
      exact (congrFun (relativeContravariantNerve.compat_id (elementsSimplex σ) θ.unop) i).symm
    exact key _ (Category.id_comp θ.unop)

variable (k) in
/-- **The map back to a simplicial algebra** from the algebra of the elements of its tuples. -/
def elementsCounit : simplicialPoints k ⋙ elementsAlgebra k ⟶ 𝟭 _ where
  app B := diagramAlgebra.desc _ (elementsPointsFamily B)
  naturality B B' φ := by
    refine diagramAlgebra.hom_ext _ (PointsFamily.ext (funext fun n => funext fun σ =>
      algHom_ext fun i => ?_))
    change (diagramAlgebra.desc _ (elementsPointsFamily B')).app n
        ((diagramAlgebra.desc _ (elementsFamilyMap ((simplicialPoints k).map φ))).app n
          (jointIncl _ σ (MvPolynomial.X i))) =
      (φ.app n).hom ((diagramAlgebra.desc _ (elementsPointsFamily B)).app n
        (jointIncl _ σ (MvPolynomial.X i)))
    rw [desc_app_jointIncl, desc_app_jointIncl]
    refine (desc_app_jointIncl _ (elementsPointsFamily B') _ _).trans ?_
    exact (aeval_X _ i).trans (congrArg (φ.app n).hom (aeval_X _ i)).symm

/-- The evaluation of the tuples factors through the map back. -/
theorem pairsToTuples_counit (B : SimplicialObject (CommAlgCat.{u} k))
    (a : PolynomialAlgebraCat k) :
    pairsToTuples ((simplicialPoints k).obj B) a ≫
        (((simplicialPoints k).map ((elementsCounit k).app B)).app (op a)).hom =
      pairsEvaluation ((simplicialPoints k).obj B) a := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun d => funext fun i => ?_
  exact DFunLike.congr_fun (jointDesc_comp_jointIncl
    (fun σ => (elementsPointsFamily B).point (n := n) σ) d.1) (polyMap d.2 (MvPolynomial.X i))

end DerivedGeometry

end
