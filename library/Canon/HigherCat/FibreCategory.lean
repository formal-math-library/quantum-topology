import Canon.HigherCat.ComponentCategory
import Canon.HigherCat.VertexFibre
import Canon.Lemmas.HigherCat.VertexFibre

/-!
# Categories of simplices with given vertices

For objects `a 0, …, a m` of an (n+2)-uple simplicial space `X` the simplices of the first
direction with these vertices form an (n+1)-uple simplicial space; the category of its objects
and path components of arrows is `FibreCat X a`. Monotone maps of vertices act by functors,
strictly compatibly with composition; edges, triangles and vertices are the ones used below.

## Main definitions

* `HigherCat.NUpleSimplicialSpace.FibreCat X a`, `ArrowCat X x y`.
* `HigherCat.NUpleSimplicialSpace.faceFunctor`, `edgeFunctor`, `triangleFunctor`,
  `vertexFunctor`, `degenerateEdge`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

namespace NUpleSimplicialSpace

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 2))

/-- The category of simplices of the first direction with vertices `a` and the path components
of the arrows of the next direction between them. -/
abbrev FibreCat {m : ℕ} (a : Fin (m + 1) → X.Obj) : Type u :=
  ComponentCat (X.vertexFibre a)

/-- The category of the objects of the space of arrows from `x` to `y` and the path components
of the homotopy fibres of its space of 1-morphisms: the fibre over the pair `x, y` is
`X.homSpace x y` by definition (`vertexFibre_pair`). -/
abbrev ArrowCat (x y : X.Obj) : Type u :=
  FibreCat X ![x, y]

/-- The functor between categories of simplices given by a monotone map `φ` of vertices under
which the vertices agree: a simplex goes to its restriction along `φ` and a path component to
its image. Edges, triangles and degeneracies are instances.

Convention: the functor that a simplicial operator induces on these categories, every vertex fixed; horizontal composition is assembled from its instances in `HigherCat.NUpleSimplicialSpace.horizontalComp`, where a fixed middle vertex gives the source's composite, the triangles over fixed outer vertices being these over all middle vertices.

See more: calaque-scheimbauer-infinity-n-cobordisms p.14
See more: lurie-classification-tft-cobordism-hypothesis p.41 -/
noncomputable def faceFunctor {l m : ℕ} (φ : ⦋l⦌ ⟶ ⦋m⦌) {a : Fin (m + 1) → X.Obj}
    {b : Fin (l + 1) → X.Obj} (h : ∀ i, b i = a (φ.toOrderHom i)) :
    FibreCat X a ⥤ FibreCat X b :=
  componentMap (X.vertexFibreMap φ h)

/-- The identity of the vertices gives the identity functor. -/
theorem faceFunctor_id {m : ℕ} {φ : ⦋m⦌ ⟶ ⦋m⦌} (hφ : φ = 𝟙 ⦋m⦌) {a : Fin (m + 1) → X.Obj}
    (h : ∀ i, a i = a (φ.toOrderHom i)) : X.faceFunctor φ h = 𝟭 (FibreCat X a) := by
  subst hφ
  exact (congrArg componentMap (X.vertexFibreMap_id a h)).trans (componentMap_id _)

/-- Monotone maps of vertices act functorially. -/
theorem faceFunctor_comp {k l m : ℕ} {φ : ⦋l⦌ ⟶ ⦋m⦌} {ψ : ⦋k⦌ ⟶ ⦋l⦌} {χ : ⦋k⦌ ⟶ ⦋m⦌}
    (e : ψ ≫ φ = χ) {a : Fin (m + 1) → X.Obj} {b : Fin (l + 1) → X.Obj}
    {c : Fin (k + 1) → X.Obj} (h : ∀ i, b i = a (φ.toOrderHom i))
    (h' : ∀ i, c i = b (ψ.toOrderHom i)) (h'' : ∀ i, c i = a (χ.toOrderHom i)) :
    X.faceFunctor φ h ⋙ X.faceFunctor ψ h' = X.faceFunctor χ h'' := by
  subst e
  exact (componentMap_comp _ _).symm.trans
    (congrArg componentMap (X.vertexFibreMap_comp φ ψ h h'))

section Shapes

variable {m : ℕ} (a : Fin (m + 1) → X.Obj)

/-- The edge from the vertex `i` to the vertex `j`. -/
noncomputable def edgeFunctor (i j : Fin (m + 1)) (h : i ≤ j) :
    FibreCat X a ⥤ ArrowCat X (a i) (a j) :=
  X.faceFunctor (b := ![a i, a j]) (SimplexCategory.mkOfLe i j h)
    (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

/-- The triangle on the vertices `i`, `j`, `k`. -/
noncomputable def triangleFunctor (i j k : Fin (m + 1)) (h : i ≤ j) (h' : j ≤ k) :
    FibreCat X a ⥤ FibreCat X ![a i, a j, a k] :=
  X.faceFunctor (SimplexCategory.mkOfLeComp i j k h h')
    fun t => by fin_cases t <;> rfl

/-- The vertex `i`. -/
noncomputable def vertexFunctor (i : Fin (m + 1)) : FibreCat X a ⥤ FibreCat X ![a i] :=
  X.faceFunctor (SimplexCategory.const ⦋0⦌ ⦋m⦌ i) fun t => by fin_cases t; rfl

end Shapes

/-- The degenerate edge on a vertex. -/
noncomputable def degenerateEdge (x : X.Obj) : FibreCat X ![x] ⥤ ArrowCat X x x :=
  X.faceFunctor (b := ![x, x]) (SimplexCategory.σ 0) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

/-- The first edge of a triangle. -/
noncomputable def firstEdge (x y z : X.Obj) : FibreCat X ![x, y, z] ⥤ ArrowCat X x y :=
  X.edgeFunctor ![x, y, z] 0 1 (by decide)

/-- The second edge of a triangle. -/
noncomputable def secondEdge (x y z : X.Obj) : FibreCat X ![x, y, z] ⥤ ArrowCat X y z :=
  X.edgeFunctor ![x, y, z] 1 2 (by decide)

/-- The long edge of a triangle. -/
noncomputable def longEdge (x y z : X.Obj) : FibreCat X ![x, y, z] ⥤ ArrowCat X x z :=
  X.edgeFunctor ![x, y, z] 0 2 (by decide)

section ShapeLemmas

variable {m : ℕ} (a : Fin (m + 1) → X.Obj) (i j k : Fin (m + 1)) (h : i ≤ j) (h' : j ≤ k)

/-- The first edge of the triangle on `i`, `j`, `k`. -/
theorem triangleFunctor_firstEdge :
    X.triangleFunctor a i j k h h' ⋙ X.firstEdge (a i) (a j) (a k) = X.edgeFunctor a i j h :=
  X.faceFunctor_comp (by ext t; fin_cases t <;> rfl) _ _ _

/-- The second edge of the triangle on `i`, `j`, `k`. -/
theorem triangleFunctor_secondEdge :
    X.triangleFunctor a i j k h h' ⋙ X.secondEdge (a i) (a j) (a k) = X.edgeFunctor a j k h' :=
  X.faceFunctor_comp (by ext t; fin_cases t <;> rfl) _ _ _

/-- The long edge of the triangle on `i`, `j`, `k`. -/
theorem triangleFunctor_longEdge :
    X.triangleFunctor a i j k h h' ⋙ X.longEdge (a i) (a j) (a k) =
      X.edgeFunctor a i k (h.trans h') :=
  X.faceFunctor_comp (by ext t; fin_cases t <;> rfl) _ _ _

/-- An edge from a vertex to itself is degenerate. -/
theorem edgeFunctor_self :
    X.edgeFunctor a i i le_rfl = X.vertexFunctor a i ⋙ X.degenerateEdge (a i) :=
  (X.faceFunctor_comp (by ext t; fin_cases t <;> rfl) _ _ _).symm

/-- The vertex `0` of the edge on `i`, `j`. -/
theorem edgeFunctor_vertex_zero :
    X.edgeFunctor a i j h ⋙ X.vertexFunctor ![a i, a j] 0 = X.vertexFunctor a i :=
  X.faceFunctor_comp (by ext t; fin_cases t; rfl) _ _ _

/-- The vertex `1` of the edge on `i`, `j`. -/
theorem edgeFunctor_vertex_one :
    X.edgeFunctor a i j h ⋙ X.vertexFunctor ![a i, a j] 1 = X.vertexFunctor a j :=
  X.faceFunctor_comp (by ext t; fin_cases t; rfl) _ _ _

/-- The triangle `0, 0, 1` of the edge on `i`, `j` is the triangle on `i`, `i`, `j`. -/
theorem edgeFunctor_triangle_left :
    X.edgeFunctor a i j h ⋙ X.triangleFunctor ![a i, a j] 0 0 1 le_rfl (by decide) =
      X.triangleFunctor a i i j le_rfl h :=
  X.faceFunctor_comp (by ext t; fin_cases t <;> rfl) _ _ _

/-- The triangle `0, 1, 1` of the edge on `i`, `j` is the triangle on `i`, `j`, `j`. -/
theorem edgeFunctor_triangle_right :
    X.edgeFunctor a i j h ⋙ X.triangleFunctor ![a i, a j] 0 1 1 (by decide) le_rfl =
      X.triangleFunctor a i j j h le_rfl :=
  X.faceFunctor_comp (by ext t; fin_cases t <;> rfl) _ _ _

end ShapeLemmas

/-- An arrow is the edge of itself. -/
theorem edgeFunctor_pair (x y : X.Obj) :
    (X.edgeFunctor ![x, y] 0 1 (by decide) : ArrowCat X x y ⥤ ArrowCat X x y) = 𝟭 _ :=
  X.faceFunctor_id (by ext t; fin_cases t <;> rfl) _

end NUpleSimplicialSpace

end HigherCat
