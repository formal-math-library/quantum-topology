import Canon.DerivedGeometry.SimplicialAlgebras
import Canon.DerivedGeometry.DG.Comparison
import Canon.Lemmas.DerivedGeometry.EtaleLift.PointsInvertible
import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.CircleExtension
import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.ConstantAlgebras
import Canon.Lemmas.FurtherTheory.SimplicialAlgebras.VertexFunctions
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.SpacesEdgeEquivalence
import Canon.Lemmas.LanglandsSpectral.LS.DiagramCurry
import Canon.Lemmas.SSet.CodiscreteMaps

/-!
# Tests of simplicial algebras as animated algebras

The map takes a simplicial algebra to its animated algebra, whose space at a polynomial algebra
in `n` variables is that of `n`-tuples; a map of algebras acts on tuples.  On a constant
simplicial algebra the points are the discrete sets of algebra maps, and on the algebra of
degree-zero cycles of the forms of a dg algebra they are the points of that dg algebra.

Polynomial maps act on the image by substitution, so it knows the ring operations.  Maps that are
homotopy equivalences on tuples go to invertible edges: the functions on the vertices of simplices
become equivalent to the zero algebra, whereas the ground ring does not, and the extension by a
circle is not discrete.
-/

namespace DerivedGeometry.SimplicialAlgebrasSanity

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open FurtherTheory (vertexFunctions)

variable {k : Type u} [CommRing k]

/-- A simplicial algebra goes to the animated algebra of its tuples. -/
theorem ofSimplicialAlgebraFunctor_vertex (B : SimplicialObject (CommAlgCat.{u} k)) :
    SSet.homOfVertex ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ B)).1 = spacesOfFunctor ((simplicialPoints k).obj B) :=
  (homOfVertex_curry (simplicialPointsMap k) _).trans (simplicialPointsMap_const k B)

/-- The image of a simplicial algebra is its animated algebra. -/
theorem ofSimplicialAlgebraFunctor_eq (B : SimplicialObject (CommAlgCat.{u} k)) :
    (animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ B) =
      animatedOfSimplicial B := by
  exact Subtype.ext ((SSet.diagramVertex_homOfVertex_eq _).symm.trans
    (congrArg SSet.diagramVertex (ofSimplicialAlgebraFunctor_vertex B)))

/-- At each level the points in `n` variables are the `n`-tuples of that level. -/
theorem points_eq (B : SimplicialObject (CommAlgCat.{u} k)) (n : ℕ) (d : SimplexCategoryᵒᵖ) :
    (((simplicialPoints k).obj B).obj (op ⟨n⟩)).obj.obj d = (Fin n → B.obj d) :=
  rfl

/-- A map of simplicial algebras acts on tuples, coordinate by coordinate. -/
theorem edge_acts_on_tuples (n : ℕ) {B B' : SimplicialObject (CommAlgCat.{u} k)} (φ : B ⟶ B')
    (v : Fin n → B.obj (op ⦋0⦌)) :
    let e : SSet.infinityCategoryOfSpaces.{u} _⦋1⦌ := (simplicialPointsMap k).app (op ⦋1⦌)
      ((opEdge (𝟙 (⟨n⟩ : PolynomialAlgebraCat k)), ComposableArrows.mk₁ φ) :
        (opIndex (PolynomialAlgebraCat k) ⊗
          (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1})) _⦋1⦌)
    (SSet.infinityCategoryOfSpaces.edgeMap e).app (op ⦋0⦌)
        (show (SSet.simplexSpace e 0) _⦋0⦌ from v) =
      (show (SSet.simplexSpace e 1) _⦋0⦌ from fun i => (φ.app (op ⦋0⦌)).hom (v i)) := by
  intro e
  let x : ComposableArrows (AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ) 1 :=
    opEdge (𝟙 (⟨n⟩ : PolynomialAlgebraCat k))
  let y : ComposableArrows (SimplicialObject (CommAlgCat.{u} k)) 1 := ComposableArrows.mk₁ φ
  have h := CoherentNerve.underlying_ofOrderFunctor_map_edgePath
    (CoherentNerve.down.{u} 1 ⋙ Functor.prod' x y ⋙ simplicialPointsPair k)
    (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (show (0 : Fin 2) ≤ 1 from Fin.zero_le _)
  rw [CoherentNerve.underlying_map] at h
  rw [SSet.infinityCategoryOfSpaces.edgeMap]
  refine (congrArg (fun g => g.app (op ⦋0⦌) v) (congrArg InducedCategory.Hom.hom h)).trans ?_
  funext i
  change (φ.app (op ⦋0⦌)).hom (substTuple (𝟙 (⟨n⟩ : PolynomialAlgebraCat k)) v i) = _
  exact congrArg (fun w => (φ.app (op ⦋0⦌)).hom (w i)) (substTuple_id ⟨n⟩ v)

/-- On a constant simplicial algebra the points are the algebra maps. -/
theorem exists_equiv_const (A : CommAlgCat.{u} k) (R : PolynomialAlgebraCat k)
    (d : SimplexCategoryᵒᵖ) :
    Nonempty ((((simplicialPoints k).obj ((Functor.const _).obj A)).obj (op R)).obj.obj d ≃
      ((pointsFunctor (k := k) A).obj (op R)).obj.obj d) :=
  ⟨{ toFun := fun v => MvPolynomial.aeval v
     invFun := fun g i => (show R.Ring →ₐ[k] A from g) (MvPolynomial.X i)
     left_inv := fun v => funext fun i => MvPolynomial.aeval_X v i
     right_inv := fun _ => MvPolynomial.algHom_ext fun i => MvPolynomial.aeval_X _ i }⟩

/-- The points of a connective dg algebra are those of the simplicial algebra of the degree-zero
cycles of its forms. -/
theorem nonempty_cyclePoints_iso (R : CommDGAlgCat.{u} k) :
    Nonempty (cyclePoints R ≅ (simplicialPoints k).obj (cycleAlgebra R)) := by
  refine ⟨NatIso.ofComponents (fun a => ObjectProperty.isoMk _ (NatIso.ofComponents (fun d =>
    Equiv.toIso
    { toFun := fun (g : a.unop.Ring →ₐ[k] (cycleAlgebra R).obj d) i => g (MvPolynomial.X i)
      invFun := MvPolynomial.aeval
      left_inv := fun g => MvPolynomial.algHom_ext fun i => MvPolynomial.aeval_X _ i
      right_inv := fun v => funext fun i => MvPolynomial.aeval_X v i }) ?_)) ?_⟩
  · intro d d' θ
    ext g
    rfl
  · intro a b f
    refine InducedCategory.hom_ext (NatTrans.ext (funext fun d => ?_))
    ext (g : a.unop.Ring →ₐ[k] (cycleAlgebra R).obj d)
    funext i
    exact congrArg (fun h => DFunLike.coe (F := a.unop.Ring →ₐ[k] (cycleAlgebra R).obj d) h
      (polyMap f.unop (MvPolynomial.X i)))
      (MvPolynomial.algHom_ext fun j => MvPolynomial.aeval_X _ j : MvPolynomial.aeval
        (fun j => g (MvPolynomial.X j)) = g).symm

/-- The spaces of the image of a simplicial algebra are the tuples in it: the simplicial operators
act coordinatewise, and a map of polynomial algebras by evaluation of its polynomials. -/
theorem exists_tuples_equiv (B : SimplicialObject (CommAlgCat.{u} k)) :
    let p := SSet.homOfVertex ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ B)).1
    ∃ e : ∀ (R : PolynomialAlgebraCat k) (d : SimplexCategoryᵒᵖ),
        (spaceAt p R).obj d ≃ (Fin R.arity → B.obj d),
      (∀ R {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (v : (spaceAt p R).obj d) i,
        e R d' ((spaceAt p R).map θ v) i = (B.map θ).hom (e R d v i)) ∧
      ∀ {R S : PolynomialAlgebraCat k} (f : R ⟶ S) d (v : (spaceAt p S).obj d) i,
        e R d ((spaceMap p f).app d v) i =
          MvPolynomial.aeval (e S d v) (polyMap f (MvPolynomial.X i)) := by
  intro p
  have h : p = spacesOfFunctor ((simplicialPoints k).obj B) := ofSimplicialAlgebraFunctor_vertex B
  clear_value p
  subst h
  refine ⟨fun R d => Equiv.refl (Fin R.arity → B.obj d), fun R d d' θ v i => rfl,
    fun f d v i => ?_⟩
  rw [spaceMap_spacesOfFunctor]
  rfl

/-- The image of a simplicial algebra knows its ring operations: on the space at two variables
`x ↦ x₀ x₁` multiplies and `x ↦ x₀ + x₁` adds. -/
theorem exists_spaceMap_mul_add (B : SimplicialObject (CommAlgCat.{u} k)) :
    let p := SSet.homOfVertex ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ B)).1
    let m : (⟨1⟩ : PolynomialAlgebraCat k) ⟶ ⟨2⟩ :=
      MvPolynomial.aeval fun _ => MvPolynomial.X 0 * MvPolynomial.X 1
    let s : (⟨1⟩ : PolynomialAlgebraCat k) ⟶ ⟨2⟩ :=
      MvPolynomial.aeval fun _ => MvPolynomial.X 0 + MvPolynomial.X 1
    ∃ (e₁ : ∀ d, (spaceAt p ⟨1⟩).obj d ≃ (Fin 1 → B.obj d))
      (e₂ : ∀ d, (spaceAt p ⟨2⟩).obj d ≃ (Fin 2 → B.obj d)), ∀ d v,
        e₁ d ((spaceMap p m).app d v) 0 = e₂ d v 0 * e₂ d v 1 ∧
          e₁ d ((spaceMap p s).app d v) 0 = e₂ d v 0 + e₂ d v 1 := by
  intro p m s
  obtain ⟨e, -, he⟩ := exists_tuples_equiv B
  have h : ∀ q : MvPolynomial (Fin 2) k,
      polyMap (MvPolynomial.aeval fun _ => q :
          (⟨1⟩ : PolynomialAlgebraCat k) ⟶ ⟨2⟩) (MvPolynomial.X 0) = q := fun q =>
    MvPolynomial.aeval_X _ 0
  refine ⟨fun d => e ⟨1⟩ d, fun d => e ⟨2⟩ d, fun d v => ⟨?_, ?_⟩⟩
  · refine (he m d v (0 : Fin 1)).trans
      ((congrArg _ (h _)).trans ?_)
    exact (map_mul _ _ _).trans
      (congr_arg₂ _ (MvPolynomial.aeval_X _ _) (MvPolynomial.aeval_X _ _))
  · refine (he s d v (0 : Fin 1)).trans
      ((congrArg _ (h _)).trans ?_)
    exact (map_add _ _ _).trans
      (congr_arg₂ _ (MvPolynomial.aeval_X _ _) (MvPolynomial.aeval_X _ _))

/-- At `n` variables a map of simplicial algebras goes to the edge of spaces that acts on tuples
coordinate by coordinate. -/
theorem image_edge_acts_on_tuples (n : ℕ) {B B' : SimplicialObject (CommAlgCat.{u} k)}
    (φ : B ⟶ B') (v : Fin n → B.obj (op ⦋0⦌)) :
    let e : SSet.infinityCategoryOfSpaces.{u} _⦋1⦌ :=
      (SSet.evalAt SSet.infinityCategoryOfSpaces.{u}
          (opVertex (⟨n⟩ : PolynomialAlgebraCat k))).app (op ⦋1⦌)
        ((animatedAlgebras.ι k).app (op ⦋1⦌)
          ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋1⦌)
            (ComposableArrows.mk₁ φ)))
    ∃ (h : (Fin n → B.obj (op ⦋0⦌)) = (SSet.simplexSpace e 0) _⦋0⦌)
      (h' : (SSet.simplexSpace e 1) _⦋0⦌ = (Fin n → B'.obj (op ⦋0⦌))),
      cast h' ((SSet.infinityCategoryOfSpaces.edgeMap e).app (op ⦋0⦌) (cast h v)) =
        fun i => (φ.app (op ⦋0⦌)).hom (v i) := by
  intro e
  have he : e = (simplicialPointsMap k).app (op ⦋1⦌)
      ((opEdge (𝟙 (⟨n⟩ : PolynomialAlgebraCat k)), ComposableArrows.mk₁ φ) :
        (opIndex (PolynomialAlgebraCat k) ⊗
          (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1})) _⦋1⦌) := by
    refine Eq.trans (ConcreteCategory.congr_hom (NatTrans.congr_app
      (SSet.curry_comp_evalAt (simplicialPointsMap k) (opVertex _)) (op ⦋1⦌)) _) ?_
    refine congrArg (fun x => (simplicialPointsMap k).app (op ⦋1⦌)
      ((x, ComposableArrows.mk₁ φ) : (opIndex (PolynomialAlgebraCat k) ⊗
        (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1})) _⦋1⦌)) ?_
    exact ComposableArrows.ext₁ rfl rfl (by simp [opEdge]; rfl)
  clear_value e
  subst he
  exact ⟨rfl, rfl, edge_acts_on_tuples n φ v⟩

/-- A map of simplicial algebras whose maps of tuples are homotopy equivalences goes to an
invertible edge. -/
theorem isInvertibleEdge_of_tuples {B B' : SimplicialObject (CommAlgCat.{u} k)} (φ : B ⟶ B')
    (h : ∀ R, InfinityCat.IsHomotopyEquivalence (((simplicialPoints k).map φ).app R).hom) :
    InfinityCat.IsInvertibleEdge ((nerve.edgeMk φ).map
      (animatedAlgebras.ofSimplicialAlgebraFunctor k)) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  let E := ((nerve.edgeMk φ).map (animatedAlgebras.ofSimplicialAlgebraFunctor k)).edge
  refine InfinityCat.isInvertibleEdge_of_edge_eq (f := SSet.Edge.mk' E) rfl
    (InfinityCat.isInvertibleEdge_fullSubcomplex E ((InfinityCat.isInvertibleEdge_iff_edge _).2 ?_))
  have e : MonoidalClosed.curry (simplicialPointsMap k) =
      nerveMap (simplicialPoints k) ≫ kanPresheaves (PolynomialAlgebraCat k) := by
    rw [← LanglandsSpectral.curry_diagramsToSpaces, ← MonoidalClosed.curry_natural_left]
    refine congrArg MonoidalClosed.curry ?_
    ext d p
    rfl
  refine cast (congrArg _ ?_) (isInvertibleEdge_kanPresheaves ((simplicialPoints k).map φ) h)
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋1⦌)) _).symm
  exact congrArg ((kanPresheaves _).app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl (by simp; rfl))

/-- The tuples of functions on vertices form a contractible space, so the algebra of these
functions goes to an animated algebra equivalent to that of the zero algebra. -/
theorem vertexFunctions_equivalent_zero :
    ∃ e : SSet.Edge (X := (animatedAlgebras k : SSet.{u + 1}))
      ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (vertexFunctions k)))
      ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ ((Functor.const _).obj (CommAlgCat.of k PUnit.{u + 1})))),
      InfinityCat.IsInvertibleEdge e := by
  let φ : vertexFunctions k ⟶ (Functor.const _).obj (CommAlgCat.of k PUnit.{u + 1}) :=
    { app := fun d => CommAlgCat.ofHom
        { toFun := fun _ => PUnit.unit
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl
          commutes' := fun _ => rfl }
      naturality := fun _ _ _ => rfl }
  refine ⟨(nerve.edgeMk φ).map _, isInvertibleEdge_of_tuples φ fun R => ?_⟩
  let X := (((simplicialPoints k).obj (vertexFunctions k)).obj R).obj
  let T := Fin R.unop.arity → k
  let i : X ⟶ SSet.codisc T :=
    { app := fun d => ↾fun (v : Fin R.unop.arity → Fin (d.unop.len + 1) → k) j a => v a j
      naturality := fun _ _ _ => rfl }
  let r : SSet.codisc T ⟶ X :=
    { app := fun d => ↾fun (v : Fin (d.unop.len + 1) → T) a j => v j a
      naturality := fun _ _ _ => rfl }
  let g : (((simplicialPoints k).obj ((Functor.const _).obj
      (CommAlgCat.of k PUnit.{u + 1}))).obj R).obj ⟶ X :=
    { app := fun d => ↾fun _ => fun _ _ => (0 : k)
      naturality := fun _ _ _ => rfl }
  refine ⟨g, ⟨?_⟩, ?_⟩
  · exact SSet.homotopyComp (SSet.codisc.homotopy
      (((((simplicialPoints k).map φ).app R).hom ≫ g) ≫ i) (𝟙 X ≫ i)) r
  · have : g ≫ (((simplicialPoints k).map φ).app R).hom = 𝟙 _ := by
      ext d v
      exact funext fun _ => rfl
    rw [this]
    exact ⟨SSet.RelativeMorphism.Homotopy.refl _⟩

/-- A non-example: the ground ring and the zero algebra go to inequivalent animated algebras. -/
theorem not_equivalent_zero [Nontrivial k]
    (e : SSet.Edge (X := (animatedAlgebras k : SSet.{u + 1}))
      ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ ((Functor.const _).obj (CommAlgCat.of k k))))
      ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ ((Functor.const _).obj (CommAlgCat.of k PUnit.{u + 1}))))) :
    ¬ InfinityCat.IsInvertibleEdge e := by
  intro he
  let a := opVertex (⟨1⟩ : PolynomialAlgebraCat k)
  obtain ⟨f, g, ⟨H⟩, -⟩ := InfinityCat.exists_isHomotopyEquivalence_of_isInvertibleEdge
    ((he.map (animatedAlgebras.ι k)).map (SSet.evalAt SSet.infinityCategoryOfSpaces.{u} a))
  have hv : ∀ B : SimplicialObject (CommAlgCat.{u} k),
      (SSet.evalAt SSet.infinityCategoryOfSpaces.{u} a).app _ ((animatedAlgebras.ι k).app _
        ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ B))) =
      (spacesOfFunctor ((simplicialPoints k).obj B)).app _ a := fun B =>
    (SSet.evalAt_app_eq_homOfVertex_app _ a).trans
      (congrArg (fun p => p.app _ a) (ofSimplicialAlgebraFunctor_vertex B))
  have key : ∀ (x y : InfinityCat.Kan.{u}) (_ : x = ((simplicialPoints k).obj
      ((Functor.const _).obj (CommAlgCat.of k k))).obj (op ⟨1⟩)) (_ : y = ((simplicialPoints k).obj
      ((Functor.const _).obj (CommAlgCat.of k PUnit.{u + 1}))).obj (op ⟨1⟩))
      (f : x.obj ⟶ y.obj) (g : y.obj ⟶ x.obj), SSet.Homotopy (f ≫ g) (𝟙 _) → False := by
    rintro x y rfl rfl f g H
    have h : ∀ v : Fin 1 → k, (show Fin 1 → k from (f ≫ g).app (op ⦋0⦌) v) = v := fun v => by
      exact congrArg (fun w => (show Fin 1 → k from SSet.yonedaEquiv w))
        (SSet.vertex_comp_eq_of_homotopy_const
          (X := (Functor.const SimplexCategoryᵒᵖ).obj (Fin 1 → k)) (T := Fin 1 → k)
          ((SSet.yonedaEquiv (n := ⦋0⦌)).symm v) H)
    have hs : Subsingleton (Fin 1 → PUnit.{u + 1}) := inferInstance
    have h01 : (fun _ : Fin 1 => (0 : k)) = fun _ => 1 :=
      (h _).symm.trans ((congrArg (fun w => (show Fin 1 → k from g.app (op ⦋0⦌) w))
        (hs.elim _ _)).trans (h _))
    exact zero_ne_one (congrFun h01 0)
  refine key (InfinityCat.vertexKan _) (InfinityCat.vertexKan _) ?_ ?_ f.hom g H
  · exact congrArg InfinityCat.vertexKan (hv _)
  · exact congrArg InfinityCat.vertexKan (hv _)

/-- The extension by a circle goes to an animated algebra with values that are not discrete. -/
theorem circle_spaceAt_ne_const [Nontrivial k] (T : Type u) :
    IsEmpty (spaceAt (SSet.homOfVertex ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app
        (op ⦋0⦌) (ComposableArrows.mk₀ (CircleExtension.circleAlgebra k))).1)
      (⟨1⟩ : PolynomialAlgebraCat k) ≅ (Functor.const SimplexCategoryᵒᵖ).obj T) := by
  rw [ofSimplicialAlgebraFunctor_vertex, spaceAt_spacesOfFunctor]
  refine ⟨fun e => ?_⟩
  have hb := (e.app (op ⦋1⦌)).toEquiv.injective
  let c : CircleExtension.cocycles k (Fin 2) :=
    ⟨fun a b => ((b : ℕ) : k) - ((a : ℕ) : k), fun a b d => by ring⟩
  let X := (((simplicialPoints k).obj (CircleExtension.circleAlgebra k)).obj (op ⟨1⟩)).obj
  let x : X _⦋1⦌ := fun _ : Fin 1 => TrivSqZeroExt.inr c
  let y : X _⦋1⦌ := fun _ : Fin 1 => (0 : TrivSqZeroExt k (CircleExtension.cocycles k (Fin 2)))
  let θ : op ⦋1⦌ ⟶ op ⦋0⦌ := (SimplexCategory.δ (0 : Fin 2)).op
  have : Subsingleton (CircleExtension.cocycles k (Fin 1)) := ⟨fun a b => Subtype.ext
    (funext fun i => funext fun j => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain rfl : j = 0 := Subsingleton.elim _ _
      have ha := a.2 0 0 0
      have hb := b.2 0 0 0
      linear_combination ha - hb)⟩
  have hend : X.map θ x = X.map θ y := by
    funext i
    change CircleExtension.levelMap θ.unop.toOrderHom (TrivSqZeroExt.inr c) =
      CircleExtension.levelMap θ.unop.toOrderHom 0
    rw [map_zero, CircleExtension.levelMap, TrivSqZeroExt.map_inr, ← TrivSqZeroExt.inr_zero k]
    exact congrArg TrivSqZeroExt.inr (Subsingleton.elim _ _)
  have hxy : x = y := hb
    ((NatTrans.naturality_apply e.hom θ x).symm.trans
      ((congrArg (e.hom.app (op ⦋0⦌)) hend).trans (NatTrans.naturality_apply e.hom θ y)))
  have h' : (c.1 0 1 : k) = 0 := congrArg
    (fun z : Fin 1 → TrivSqZeroExt k (CircleExtension.cocycles k (Fin 2)) => (z 0).snd.1 0 1) hxy
  simp [c] at h'

/-- On constant simplicial algebras the map is, up to natural equivalence, the embedding of
algebras as discrete animated algebras. -/
theorem const_is_discrete_embedding :
    InfinityCat.AreNaturallyEquivalent (animatedAlgebras.ofAlgebraFunctor k)
      (nerveMap (Functor.const SimplexCategoryᵒᵖ) ≫
        animatedAlgebras.ofSimplicialAlgebraFunctor k) :=
  areNaturallyEquivalent_ofAlgebraFunctor_const k

end DerivedGeometry.SimplicialAlgebrasSanity
