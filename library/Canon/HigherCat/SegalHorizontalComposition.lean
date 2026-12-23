import Canon.HigherCat.SegalComposite
import Mathlib.CategoryTheory.Whiskering

/-!
# Horizontal composition in an n-fold Segal space, `n ≥ 2`

In an (n+2)-fold Segal space `X` a pair of composable arrows is the pair of edges of a triangle,
uniquely up to a unique isomorphism; horizontal composition is the long edge of that triangle.
Every triangle then gives an isomorphism from its long edge to the composite of its edges, the
tetrahedra give the associator and the degenerate triangles the unitors.

## Main definitions

* `HigherCat.NUpleSimplicialSpace.compCell`: the cell of a triangle.
* `HigherCat.NUpleSimplicialSpace.unitArrow`, `leftUnitorNatIso`, `rightUnitorNatIso`.
* `HigherCat.NUpleSimplicialSpace.associatorNatIso`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

namespace NUpleSimplicialSpace

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsNFoldSegal X)

/-- The long edge of a triangle is the composite of its two edges, naturally in the triangle. -/
noncomputable def triangleCell (x y z : X.Obj) :
    X.longEdge x y z ≅ X.twoEdges x y z ⋙ horizontalComp hX x y z :=
  have := isEquivalence_twoEdges hX x y z
  (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (X.twoEdges x y z).asEquivalence.unitIso (X.longEdge x y z) ≪≫
      Functor.associator _ _ _

/-- The isomorphism given by a triangle `t` with edges `f`, `g` and long edge `k`. -/
noncomputable def compCell {x y z : X.Obj} (t : FibreCat X ![x, y, z]) {f : ArrowCat X x y}
    {g : ArrowCat X y z} {k : ArrowCat X x z} (h₁ : (X.firstEdge x y z).obj t = f)
    (h₂ : (X.secondEdge x y z).obj t = g) (h₃ : (X.longEdge x y z).obj t = k) :
    k ≅ (horizontalComp hX x y z).obj (f, g) :=
  eqToIso h₃.symm ≪≫ (triangleCell hX x y z).app t ≪≫
    eqToIso (congrArg (horizontalComp hX x y z).obj (Prod.ext h₁ h₂))

/-- A family of triangles gives a natural isomorphism from the long edge to the composite of
the two edges. -/
noncomputable def cellNatIso {D : Type*} [Category D] {x y z : X.Obj}
    (T : D ⥤ FibreCat X ![x, y, z]) {f : D ⥤ ArrowCat X x y} {g : D ⥤ ArrowCat X y z}
    {k : D ⥤ ArrowCat X x z} (h₁ : T ⋙ X.firstEdge x y z = f)
    (h₂ : T ⋙ X.secondEdge x y z = g) (h₃ : T ⋙ X.longEdge x y z = k) :
    k ≅ f.prod' g ⋙ horizontalComp hX x y z :=
  eqToIso h₃.symm ≪≫ Functor.isoWhiskerLeft T (triangleCell hX x y z) ≪≫
    eqToIso (by rw [← h₁, ← h₂]; rfl)

/-- The natural isomorphism of a family of triangles has their cells as components. -/
theorem cellNatIso_app {D : Type*} [Category D] {x y z : X.Obj}
    (T : D ⥤ FibreCat X ![x, y, z]) {f : D ⥤ ArrowCat X x y} {g : D ⥤ ArrowCat X y z}
    {k : D ⥤ ArrowCat X x z} (h₁ : T ⋙ X.firstEdge x y z = f)
    (h₂ : T ⋙ X.secondEdge x y z = g) (h₃ : T ⋙ X.longEdge x y z = k) (d : D) :
    (cellNatIso hX T h₁ h₂ h₃).app d =
      compCell hX (T.obj d) (Functor.congr_obj h₁ d) (Functor.congr_obj h₂ d)
        (Functor.congr_obj h₃ d) := by
  subst h₁ h₂ h₃
  ext
  simp [cellNatIso, compCell]

/-- The object of the category of the vertex `x` given by `x` itself, with the constant path. -/
noncomputable def vertexSelf (X : NUpleSimplicialSpace.{u} (n + 2)) (x : X.Obj) :
    FibreCat X ![x] :=
  SSet.yonedaEquiv (hoPullback.lift
    (f := (X.vertices 0).app (op (zeroIndex (n + 1))))
    (g := (X.vertexPoint ![x]).app (op (zeroIndex (n + 1))))
    (a := (X.objPoint x).app (op (zeroIndex (n + 1)))) (b := 𝟙 Δ[0]) (by
      show (X.objPoint x).app (op (zeroIndex (n + 1))) ≫
          (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app (op (zeroIndex (n + 1))) =
        𝟙 Δ[0] ≫ (X.objPoint x).app (op (zeroIndex (n + 1)))
      rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id, NatTrans.id_app]
      exact (Category.comp_id _).trans (Category.id_comp _).symm))

/-- The unit arrow of `x`: the degenerate edge on `x` with constant paths. -/
noncomputable def unitArrow (X : NUpleSimplicialSpace.{u} (n + 2)) (x : X.Obj) :
    ArrowCat X x x :=
  (X.degenerateEdge x).obj (vertexSelf X x)

/-- The only isomorphism between two objects of the category of a vertex. -/
noncomputable def vertexIso {x : X.Obj} (p q : FibreCat X ![x]) : p ≅ q :=
  have := isEquivalence_star_vertex hX x p
  (Functor.star (FibreCat X ![x])).preimageIso (Iso.refl _)

/-- The unit arrow is the degenerate edge on every point of the fibre of the vertex, by the
image of the only isomorphism there. -/
noncomputable def unitIso {x : X.Obj} (p : FibreCat X ![x]) :
    unitArrow X x ≅ (X.degenerateEdge x).obj p :=
  (X.degenerateEdge x).mapIso (vertexIso hX _ p)

/-- The constant functor at a unit arrow is a functor of degenerate edges, uniquely. -/
noncomputable def unitNatIso {D : Type*} [Category D] {x : X.Obj}
    (V : D ⥤ FibreCat X ![x]) :
    (Functor.const D).obj (unitArrow X x) ≅ V ⋙ X.degenerateEdge x :=
  NatIso.ofComponents (fun d => unitIso hX (V.obj d)) fun {d d'} f => by
    refine (Category.id_comp _).trans ?_
    refine Eq.trans ?_ ((X.degenerateEdge x).map_comp (vertexIso hX _ (V.obj d)).hom (V.map f))
    exact congrArg (X.degenerateEdge x).map
      ((vertexHom_unique hX x (vertexSelf X x) (V.obj d')).1.elim _ _)

/-- The isomorphism of a functor of pairs given by isomorphisms of the two components. -/
noncomputable def pairNatIso {D E E' : Type*} [Category D] [Category E] [Category E']
    {F F' : D ⥤ E} {G G' : D ⥤ E'} (α : F ≅ F') (β : G ≅ G') : F.prod' G ≅ F'.prod' G' :=
  NatIso.ofComponents (fun d => Iso.prod (α.app d) (β.app d)) fun f =>
    Prod.ext (α.hom.naturality f) (β.hom.naturality f)

/-- A natural isomorphism of unitor shape: the pair of components is changed by two natural
isomorphisms and the composite is then contracted. -/
noncomputable def unitorShape {D A B C : Type*} [Category D] [Category A] [Category B]
    [Category C] {F F' : D ⥤ A} {G G' : D ⥤ B} {H : D ⥤ C} {P : A × B ⥤ C} (u : F ≅ F')
    (v : G ≅ G') (c : H ≅ F'.prod' G' ⋙ P) : F.prod' G ⋙ P ≅ H :=
  Functor.isoWhiskerRight (pairNatIso u v) P ≪≫ c.symm

/-- The family of degenerate triangles `0, 0, 1` of the arrows from `x` to `y`. -/
noncomputable def leftDegenerate (X : NUpleSimplicialSpace.{u} (n + 2)) (x y : X.Obj) :
    ArrowCat X x y ⥤ FibreCat X ![x, x, y] :=
  X.triangleFunctor ![x, y] 0 0 1 le_rfl (by decide)

/-- The family of degenerate triangles `0, 1, 1` of the arrows from `x` to `y`. -/
noncomputable def rightDegenerate (X : NUpleSimplicialSpace.{u} (n + 2)) (x y : X.Obj) :
    ArrowCat X x y ⥤ FibreCat X ![x, y, y] :=
  X.triangleFunctor ![x, y] 0 1 1 (by decide) le_rfl

/-- The cell of the degenerate triangles `0, 0, 1`. -/
noncomputable def leftDegenerateCell (x y : X.Obj) :
    𝟭 (ArrowCat X x y) ≅
      (X.vertexFunctor ![x, y] 0 ⋙ X.degenerateEdge x).prod' (𝟭 _) ⋙ horizontalComp hX x x y :=
  cellNatIso hX (leftDegenerate X x y)
    ((X.triangleFunctor_firstEdge ![x, y] 0 0 1 le_rfl (by decide)).trans
      (X.edgeFunctor_self ![x, y] 0))
    ((X.triangleFunctor_secondEdge ![x, y] 0 0 1 le_rfl (by decide)).trans
      (X.edgeFunctor_pair x y))
    ((X.triangleFunctor_longEdge ![x, y] 0 0 1 le_rfl (by decide)).trans
      (X.edgeFunctor_pair x y))

/-- The cell of the degenerate triangles `0, 1, 1`. -/
noncomputable def rightDegenerateCell (x y : X.Obj) :
    𝟭 (ArrowCat X x y) ≅
      (𝟭 _).prod' (X.vertexFunctor ![x, y] 1 ⋙ X.degenerateEdge y) ⋙ horizontalComp hX x y y :=
  cellNatIso hX (rightDegenerate X x y)
    ((X.triangleFunctor_firstEdge ![x, y] 0 1 1 (by decide) le_rfl).trans
      (X.edgeFunctor_pair x y))
    ((X.triangleFunctor_secondEdge ![x, y] 0 1 1 (by decide) le_rfl).trans
      (X.edgeFunctor_self ![x, y] 1))
    ((X.triangleFunctor_longEdge ![x, y] 0 1 1 (by decide) le_rfl).trans
      (X.edgeFunctor_pair x y))

/-- The left unitor: the degenerate triangle `0, 0, 1` on an arrow. -/
noncomputable def leftUnitorNatIso (x y : X.Obj) :
    ((Functor.const (ArrowCat X x y)).obj (unitArrow X x)).prod' (𝟭 _) ⋙
      horizontalComp hX x x y ≅ 𝟭 (ArrowCat X x y) :=
  unitorShape (unitNatIso hX (X.vertexFunctor ![x, y] 0)) (Iso.refl _) (leftDegenerateCell hX x y)

/-- The right unitor: the degenerate triangle `0, 1, 1` on an arrow. -/
noncomputable def rightUnitorNatIso (x y : X.Obj) :
    (𝟭 _).prod' ((Functor.const (ArrowCat X x y)).obj (unitArrow X y)) ⋙
      horizontalComp hX x y y ≅ 𝟭 (ArrowCat X x y) :=
  unitorShape (Iso.refl _) (unitNatIso hX (X.vertexFunctor ![x, y] 1)) (rightDegenerateCell hX x y)

section Bracketing

variable {D A B C E F G : Type*} [Category D] [Category A] [Category B] [Category C] [Category E]
  [Category F] [Category G]

/-- A composite of three bracketed to the left, for two compositions. -/
noncomputable def bracketLeft (P : A × B ⥤ E) (Q : E × C ⥤ G) : (A × B) × C ⥤ G :=
  (CategoryTheory.Prod.fst _ _ ⋙ P).prod' (CategoryTheory.Prod.snd _ _) ⋙ Q

/-- A composite of three bracketed to the right, for two compositions. -/
noncomputable def bracketRight (P : B × C ⥤ F) (Q : A × F ⥤ G) : (A × B) × C ⥤ G :=
  (CategoryTheory.Prod.fst _ _ ⋙ CategoryTheory.Prod.fst _ _).prod'
      ((CategoryTheory.Prod.fst _ _ ⋙ CategoryTheory.Prod.snd _ _).prod'
        (CategoryTheory.Prod.snd _ _) ⋙ P) ⋙ Q

/-- Two bracketings of three functors agree when all four pairs among six functors are composed
by natural isomorphisms. -/
noncomputable def bracketIso {P₁ : A × B ⥤ E} {Q₁ : E × C ⥤ G} {P₂ : B × C ⥤ F} {Q₂ : A × F ⥤ G}
    {a : D ⥤ A} {b : D ⥤ B} {c : D ⥤ C} {e : D ⥤ E} {f : D ⥤ F} {g : D ⥤ G}
    (α : e ≅ a.prod' b ⋙ P₁) (β : g ≅ e.prod' c ⋙ Q₁) (γ : g ≅ a.prod' f ⋙ Q₂)
    (δ : f ≅ b.prod' c ⋙ P₂) :
    (a.prod' b).prod' c ⋙ bracketLeft P₁ Q₁ ≅ (a.prod' b).prod' c ⋙ bracketRight P₂ Q₂ :=
  Functor.isoWhiskerRight (pairNatIso α.symm (Iso.refl c)) Q₁ ≪≫ β.symm ≪≫ γ ≪≫
    Functor.isoWhiskerRight (pairNatIso (Iso.refl a) δ) Q₂

end Bracketing

/-- The composite bracketed to the left. -/
noncomputable def compLeft (w x y z : X.Obj) :
    (ArrowCat X w x × ArrowCat X x y) × ArrowCat X y z ⥤ ArrowCat X w z :=
  bracketLeft (horizontalComp hX w x y) (horizontalComp hX w y z)

/-- The composite bracketed to the right. -/
noncomputable def compRight (w x y z : X.Obj) :
    (ArrowCat X w x × ArrowCat X x y) × ArrowCat X y z ⥤ ArrowCat X w z :=
  bracketRight (horizontalComp hX x y z) (horizontalComp hX w x z)

/-- On a tetrahedron both bracketings of its three edges are the long edge, by the cells of
its faces. -/
noncomputable def tetrahedronIso (w x y z : X.Obj) :
    X.threeEdges w x y z ⋙ compLeft hX w x y z ≅ X.threeEdges w x y z ⋙ compRight hX w x y z :=
  bracketIso
    (cellNatIso (x := w) (y := x) (z := y) hX
      (X.triangleFunctor ![w, x, y, z] 0 1 2 (by decide) (by decide))
      (X.triangleFunctor_firstEdge ![w, x, y, z] 0 1 2 _ _)
      (X.triangleFunctor_secondEdge ![w, x, y, z] 0 1 2 _ _)
      (X.triangleFunctor_longEdge ![w, x, y, z] 0 1 2 _ _))
    (cellNatIso (x := w) (y := y) (z := z) hX
      (X.triangleFunctor ![w, x, y, z] 0 2 3 (by decide) (by decide))
      (X.triangleFunctor_firstEdge ![w, x, y, z] 0 2 3 _ _)
      (X.triangleFunctor_secondEdge ![w, x, y, z] 0 2 3 _ _)
      (X.triangleFunctor_longEdge ![w, x, y, z] 0 2 3 _ _))
    (cellNatIso (x := w) (y := x) (z := z) hX
      (X.triangleFunctor ![w, x, y, z] 0 1 3 (by decide) (by decide))
      (X.triangleFunctor_firstEdge ![w, x, y, z] 0 1 3 _ _)
      (X.triangleFunctor_secondEdge ![w, x, y, z] 0 1 3 _ _)
      (X.triangleFunctor_longEdge ![w, x, y, z] 0 1 3 _ _))
    (cellNatIso (x := x) (y := y) (z := z) hX
      (X.triangleFunctor ![w, x, y, z] 1 2 3 (by decide) (by decide))
      (X.triangleFunctor_firstEdge ![w, x, y, z] 1 2 3 _ _)
      (X.triangleFunctor_secondEdge ![w, x, y, z] 1 2 3 _ _)
      (X.triangleFunctor_longEdge ![w, x, y, z] 1 2 3 _ _))

/-- The associator of horizontal composition, a natural isomorphism between the two bracketings
of three composable arrows: the one that at the three consecutive edges of every tetrahedron is
given by the cells of its four faces (`associator_tetrahedron`). Since every chain of three
arrows is, up to isomorphism, that of a tetrahedron, it is the only such isomorphism.

See more: lurie-classification-tft-cobordism-hypothesis p.41
See more: calaque-scheimbauer-infinity-n-cobordisms p.14 -/
noncomputable def associatorNatIso (w x y z : X.Obj) :
    compLeft hX w x y z ≅ compRight hX w x y z :=
  have := isEquivalence_threeEdges hX w x y z
  ((Functor.whiskeringLeft _ _ _).obj (X.threeEdges w x y z)).preimageIso
    (tetrahedronIso hX w x y z)

end NUpleSimplicialSpace

end HigherCat
