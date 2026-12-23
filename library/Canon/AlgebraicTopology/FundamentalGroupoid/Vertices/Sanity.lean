import Canon.AlgebraicTopology.FundamentalGroupoid.Vertices
import Canon.AlgebraicTopology.FundamentalGroupoid.Functor
import Canon.AlgebraicTopology.FundamentalGroupoid.BasedLoops
import Canon.Lemmas.FundamentalGroup.Circle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.Contractible

/-!
# Tests for the fundamental groupoid on a set of vertices

The objects of `Topology.fundamentalGroupoidOn X V` are the points of `V`, and its morphisms are
the classes of the paths of `X` between points of `V`, composed by concatenation.  It maps fully
faithfully to the fundamental groupoid of `X`, by an equivalence when `V` is the whole space,
and the endomorphisms of a vertex form the fundamental group at that vertex.  For the vertices
of a simplicial complex this is the groupoid of the sources.  On the unit interval with its two
end points as vertices there is exactly one morphism between any two vertices, although no path
inside the set of vertices joins them; on the discrete space with two points there is no
morphism between the two points; on the circle the endomorphisms of a vertex form an infinite
cyclic group.
-/

namespace Topology

universe u

open CategoryTheory

section general

variable {X : Type u} [TopologicalSpace X] {V : Set X}

/-- The objects of the fundamental groupoid on `V` are the points of `V`. -/
theorem fundamentalGroupoidOn_nonempty_equiv_obj (X : Type u) [TopologicalSpace X] (V : Set X) :
    Nonempty (fundamentalGroupoidOn X V ≃ V) :=
  ⟨Equiv.refl _⟩

/-- Every morphism between two vertices is the class of a path of `X` between them. -/
theorem fundamentalGroupoidOn_hom_exists_homOfPath {v w : V}
    (p : @Quiver.Hom (fundamentalGroupoidOn X V) _ v w) :
    ∃ f : Path (v : X) (w : X), p = fundamentalGroupoidOn.homOfPath f := by
  obtain ⟨q⟩ := p
  induction q using Quotient.inductionOn with | h f => exact ⟨f, rfl⟩

/-- Two paths between vertices give the same morphism exactly when they are homotopic with fixed
end points. -/
theorem fundamentalGroupoidOn_homOfPath_eq_iff {v w : V} (f g : Path (v : X) (w : X)) :
    (fundamentalGroupoidOn.homOfPath f : @Quiver.Hom (fundamentalGroupoidOn X V) _ v w) =
      fundamentalGroupoidOn.homOfPath g ↔ f.Homotopic g := by
  constructor
  · intro h
    exact Path.Homotopic.Quotient.eq.1 (congrArg InducedCategory.Hom.hom h)
  · intro h
    exact congrArg InducedCategory.homMk (Path.Homotopic.Quotient.eq.2 h)

/-- The composite of the classes of two paths is the class of their concatenation. -/
theorem fundamentalGroupoidOn_homOfPath_comp {v w z : V} (f : Path (v : X) (w : X))
    (g : Path (w : X) (z : X)) :
    CategoryStruct.comp (obj := fundamentalGroupoidOn X V) (X := v) (Y := w) (Z := z)
      (fundamentalGroupoidOn.homOfPath f) (fundamentalGroupoidOn.homOfPath g) =
      fundamentalGroupoidOn.homOfPath (f.trans g) :=
  rfl

/-- The identity of a vertex is the class of the constant path. -/
theorem fundamentalGroupoidOn_id (v : V) :
    CategoryStruct.id (obj := fundamentalGroupoidOn X V) v =
      fundamentalGroupoidOn.homOfPath (Path.refl (v : X)) :=
  rfl

/-- The inverse of the class of a path is the class of the reversed path. -/
theorem fundamentalGroupoidOn_inv_homOfPath {v w : V} (f : Path (v : X) (w : X)) :
    Groupoid.inv (obj := fundamentalGroupoidOn X V) (X := v) (Y := w)
      (fundamentalGroupoidOn.homOfPath f) = fundamentalGroupoidOn.homOfPath f.symm :=
  rfl

/-- The fundamental groupoid on `V` maps to the fundamental groupoid of the space by a full and
faithful functor that is the inclusion of `V` on objects. -/
theorem fundamentalGroupoidOn_exists_functor (X : Type u) [TopologicalSpace X] (V : Set X) :
    ∃ F : fundamentalGroupoidOn X V ⥤ fundamentalGroupoid.obj (TopCat.of X),
      F.Full ∧ F.Faithful ∧ ∀ v : V, (F.obj v).as = v :=
  ⟨inducedFunctor fun v : V => FundamentalGroupoid.mk (v : X),
    (fullyFaithfulInducedFunctor fun v : V => FundamentalGroupoid.mk (v : X)).full,
    (fullyFaithfulInducedFunctor fun v : V => FundamentalGroupoid.mk (v : X)).faithful,
    fun _ => rfl⟩

/-- When every point is a vertex, the fundamental groupoid on the vertices is equivalent to the
fundamental groupoid of the space. -/
theorem fundamentalGroupoidOn_univ_exists_functor (X : Type u) [TopologicalSpace X] :
    ∃ F : fundamentalGroupoidOn X Set.univ ⥤ fundamentalGroupoid.obj (TopCat.of X),
      F.IsEquivalence ∧ ∀ v : (Set.univ : Set X), (F.obj v).as = v := by
  refine ⟨inducedFunctor fun v : (Set.univ : Set X) => FundamentalGroupoid.mk (v : X), ?_,
    fun _ => rfl⟩
  exact
    { faithful := (fullyFaithfulInducedFunctor
        fun v : (Set.univ : Set X) => FundamentalGroupoid.mk (v : X)).faithful
      full := (fullyFaithfulInducedFunctor
        fun v : (Set.univ : Set X) => FundamentalGroupoid.mk (v : X)).full
      essSurj := ⟨fun a => ⟨(⟨a.as, trivial⟩ : (Set.univ : Set X)), ⟨Iso.refl _⟩⟩⟩ }

/-- The endomorphisms of a vertex are the elements of the fundamental group of the space at that
vertex, and composition is the product of the group. -/
theorem fundamentalGroupoidOn_exists_equiv_end (v : fundamentalGroupoidOn X V) :
    ∃ e : (v ⟶ v) ≃ fundamentalGroupAt X ((show V from v) : X),
      (∀ f : Path ((show V from v) : X) ((show V from v) : X),
        e (fundamentalGroupoidOn.homOfPath f) = BasedLoopClass.mk f) ∧
      ∀ p q, e (p ≫ q) = e p * e q :=
  ⟨InducedCategory.homEquiv, fun _ => rfl, fun _ _ => rfl⟩

/-- In a simply connected space there is exactly one morphism between any two vertices. -/
theorem fundamentalGroupoidOn_nonempty_unique_hom [SimplyConnectedSpace X] (v w : V) :
    Nonempty (Unique (@Quiver.Hom (fundamentalGroupoidOn X V) _ v w)) :=
  ⟨{ default := fundamentalGroupoidOn.homOfPath (PathConnectedSpace.somePath (v : X) (w : X))
     uniq := fun p => by
       obtain ⟨f, rfl⟩ := fundamentalGroupoidOn_hom_exists_homOfPath p
       exact (fundamentalGroupoidOn_homOfPath_eq_iff _ _).2
         (SimplyConnectedSpace.paths_homotopic _ _) }⟩

end general

/-- The groupoid of the sources: for a simplicial complex `K` in a real normed space, a
polyhedral complex whose cells are simplices, the objects of the fundamental groupoid of the
space of `K` on its vertices are the vertices of `K`. -/
theorem fundamentalGroupoidOn_simplicialComplex_nonempty_equiv_obj {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Geometry.SimplicialComplex ℝ E) :
    Nonempty (fundamentalGroupoidOn K.space (Subtype.val ⁻¹' K.vertices) ≃ K.vertices) :=
  ⟨{ toFun := fun v => ⟨((show (Subtype.val ⁻¹' K.vertices : Set K.space) from v) : E),
       (show (Subtype.val ⁻¹' K.vertices : Set K.space) from v).2⟩
     invFun := fun x => (⟨⟨x, K.vertices_subset_space x.2⟩, x.2⟩ :
       (Subtype.val ⁻¹' K.vertices : Set K.space))
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }⟩

/-- The unit interval with its two end points as vertices, a complex with one edge: there is
exactly one morphism between any two vertices.  The morphism between the two end points is the
class of a path that leaves the set of vertices. -/
theorem fundamentalGroupoidOn_unitInterval_nonempty_unique_hom
    (v w : fundamentalGroupoidOn unitInterval {0, 1}) : Nonempty (Unique (v ⟶ w)) := by
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, unitInterval.zero_mem⟩
  exact fundamentalGroupoidOn_nonempty_unique_hom (X := unitInterval) (V := {0, 1}) v w

/-- The discrete space with two points, both vertices: there is no morphism from one point to
the other. -/
theorem fundamentalGroupoidOn_bool_isEmpty_hom (v w : fundamentalGroupoidOn Bool Set.univ)
    (hvw : v ≠ w) : IsEmpty (v ⟶ w) := by
  refine ⟨fun p => ?_⟩
  obtain ⟨f, -⟩ := fundamentalGroupoidOn_hom_exists_homOfPath (X := Bool) (V := Set.univ) p
  have h := PreconnectedSpace.constant inferInstance f.continuous (x := 0) (y := 1)
  rw [f.source, f.target] at h
  exact hvw (Subtype.ext h)

/-- The circle: for any set of vertices, the endomorphisms of a vertex correspond to the
integers, composition corresponding to addition. -/
theorem fundamentalGroupoidOn_circle_exists_equiv_end (V : Set Circle)
    (v : fundamentalGroupoidOn Circle V) :
    ∃ e : (v ⟶ v) ≃ ℤ, ∀ p q, e (p ≫ q) = e p + e q := by
  obtain ⟨e, -, he⟩ := fundamentalGroupoidOn_exists_equiv_end (X := Circle) (V := V) v
  have d : fundamentalGroupAt Circle ((show V from v) : Circle) ≃*
      (FundamentalGroup Circle ((show V from v) : Circle))ᵐᵒᵖ :=
    { toFun := fun a => MulOpposite.op (FundamentalGroup.fromPath a)
      invFun := fun b => FundamentalGroup.toPath b.unop
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  let c : fundamentalGroupAt Circle ((show V from v) : Circle) ≃* Multiplicative ℤ :=
    d.trans ((MulEquiv.op (Circle.fundamentalGroupEquiv _)).trans MulOpposite.opMulEquiv.symm)
  refine ⟨e.trans (c.toEquiv.trans Multiplicative.toAdd), fun p q => ?_⟩
  simp only [Equiv.trans_apply, he, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, map_mul,
    toAdd_mul]

end Topology
