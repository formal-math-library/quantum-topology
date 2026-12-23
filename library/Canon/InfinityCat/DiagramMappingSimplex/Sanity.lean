import Canon.InfinityCat.DiagramMappingSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Tests for the mapping simplex of a contravariant diagram

A vertex over `c` is a vertex of `G c`; the simplices of `G c` lie over the constant chain and are
told apart; in an edge over a map `f` of `C` the face at the last vertex is the restricted
simplex and the other end is pushed forward along `f`; the zero diagram has no simplices.  The
simplices over a constant chain are exactly those of the value, a constant diagram gives the
product with the nerve, and for the standard simplices an edge over the first coface ends at
the vertex `1` of the interval.  Two vertices are joined over a map exactly when the first is the
image of a vertex joined to the second.
-/

namespace InfinityCat.DiagramMappingSimplexSanity

open CategoryTheory Simplicial Opposite

universe v u

variable {C : Type u} [Category.{v} C] (G : C ⥤ SSet.{max u v})

/-- The simplices of `G c` lie over the constant chain. -/
theorem base_inclusion (c : C) (d : SimplexCategoryᵒᵖ) (σ : (G.obj c).obj d) :
    (diagramMappingSimplex.base G).app d ((diagramMappingSimplex.inclusion G c).app d σ) =
      (Functor.const _).obj (op c) :=
  rfl

/-- The simplices of `G c` are told apart. -/
theorem inclusion_injective (c : C) (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((diagramMappingSimplex.inclusion G c).app d) :=
  fun _ _ h => eq_of_heq (Sigma.ext_iff.1 h).2

/-- Every vertex comes from a vertex of the value at its object. -/
theorem vertex_eq (x : (diagramMappingSimplex G) _⦋0⦌) :
    ∃ (c : C) (σ : (G.obj c) _⦋0⦌), x = (diagramMappingSimplex.inclusion G c).app (op ⦋0⦌) σ := by
  obtain ⟨c, σ⟩ := x
  obtain ⟨a, rfl⟩ : ∃ a, c = ComposableArrows.mk₀ a := ⟨_, ComposableArrows.ext₀ rfl⟩
  exact ⟨a.unop, σ, Sigma.ext (ComposableArrows.ext₀ rfl) HEq.rfl⟩

/-- The source of an edge over `f` is pushed forward along `f`. -/
theorem edge_source {c c' : C} (f : c' ⟶ c) (σ : (G.obj c') _⦋1⦌) :
    HEq ((diagramMappingSimplex G).δ 1
      (⟨ComposableArrows.mk₁ f.op, σ⟩ : ContravariantSimplex G (op ⦋1⦌))).2
      ((G.map f).app (op ⦋0⦌) ((G.obj c').δ 1 σ)) :=
  HEq.rfl

/-- The target of an edge keeps the restricted simplex. -/
theorem edge_target {c c' : C} (f : c' ⟶ c) (σ : (G.obj c') _⦋1⦌) :
    HEq ((diagramMappingSimplex G).δ 0
      (⟨ComposableArrows.mk₁ f.op, σ⟩ : ContravariantSimplex G (op ⦋1⦌))).2
      ((G.map (𝟙 c')).app (op ⦋0⦌) ((G.obj c').δ 0 σ)) :=
  HEq.rfl

/-- A diagram with no simplices has an empty family. -/
theorem isEmpty_of_empty (h : ∀ c d, IsEmpty ((G.obj c).obj d)) (d : SimplexCategoryᵒᵖ) :
    IsEmpty ((diagramMappingSimplex G).obj d) :=
  ⟨fun x => (h _ d).false x.2⟩

/-- Every vertex of a value gives a vertex of the family, over its object. -/
theorem exists_vertex {c : C} (σ : (G.obj c) _⦋0⦌) :
    ∃ x : (diagramMappingSimplex G) _⦋0⦌,
      (diagramMappingSimplex.base G).app (op ⦋0⦌) x = ComposableArrows.mk₀ (op c) :=
  ⟨(diagramMappingSimplex.inclusion G c).app _ σ, ComposableArrows.ext₀ rfl⟩

/-- The simplices over the constant chain at `c` are exactly those of `G c`. -/
theorem existsUnique_inclusion (c : C) (d : SimplexCategoryᵒᵖ)
    (x : (diagramMappingSimplex G).obj d)
    (hx : (diagramMappingSimplex.base G).app d x = (Functor.const _).obj (op c)) :
    ∃! σ : (G.obj c).obj d, (diagramMappingSimplex.inclusion G c).app d σ = x := by
  obtain ⟨a, τ⟩ := x
  change a = _ at hx
  subst hx
  exact ⟨τ, rfl, fun σ h => eq_of_heq (Sigma.ext_iff.1 h).2⟩

/-- For a map `f : c' ⟶ c` a vertex `x` over `c` is joined to a vertex `z` over `c'`, by an edge
over `f`, exactly when `x` is the image of a vertex joined to `z`. -/
theorem exists_edge_iff {c c' : C} (f : c' ⟶ c) (x : (G.obj c) _⦋0⦌) (z : (G.obj c') _⦋0⦌) :
    (∃ e : SSet.Edge ((diagramMappingSimplex.inclusion G c).app _ x)
        ((diagramMappingSimplex.inclusion G c').app _ z),
      (diagramMappingSimplex.base G).app _ e.edge = ComposableArrows.mk₁ f.op) ↔
    ∃ y : (G.obj c') _⦋0⦌, Nonempty (SSet.Edge y z) ∧ (G.map f).app _ y = x := by
  constructor
  · rintro ⟨e, he⟩
    have hs := e.src_eq
    have ht := e.tgt_eq
    generalize e.edge = s at he hs ht
    obtain ⟨a, σ⟩ := s
    change a = _ at he
    subst he
    refine ⟨(G.obj c').δ 1 σ, ⟨SSet.Edge.mk σ rfl ?_⟩, eq_of_heq (Sigma.ext_iff.1 hs).2⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (G.map_id c') _) _).symm.trans
      (eq_of_heq (Sigma.ext_iff.1 ht).2)
  · rintro ⟨y, ⟨e⟩, rfl⟩
    refine ⟨SSet.Edge.mk (⟨ComposableArrows.mk₁ f.op, e.edge⟩ : ContravariantSimplex G (op ⦋1⦌))
      (Sigma.ext (ComposableArrows.ext₀ rfl) (heq_of_eq ?_))
      (Sigma.ext (ComposableArrows.ext₀ rfl) (heq_of_eq ?_)), rfl⟩
    · exact congrArg ((G.map f).app _) e.src_eq
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (G.map_id c') _) _).trans e.tgt_eq

/-- A constant diagram gives the product of its value with the nerve of the opposite category. -/
theorem exists_product_of_const (K : SSet.{max u v}) :
    ∃ q : diagramMappingSimplex ((Functor.const C).obj K) ⟶ K,
      (∀ c, diagramMappingSimplex.inclusion ((Functor.const C).obj K) c ≫ q = 𝟙 K) ∧
      ∀ d, Function.Bijective fun x =>
        ((diagramMappingSimplex.base ((Functor.const C).obj K)).app d x, q.app d x) :=
  ⟨{ app := fun _ => ↾fun x => x.2, naturality := fun _ _ _ => rfl }, fun _ => rfl, fun _ =>
    ⟨fun x y h => by
      obtain ⟨a, σ⟩ := x
      obtain ⟨b, τ⟩ := y
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h
      rfl,
    fun p => ⟨⟨p.1, p.2⟩, rfl⟩⟩⟩

/-- In the diagram of standard simplices an edge over `δ 0 : ⦋0⦌ ⟶ ⦋1⦌` has its source at the
vertex `1` of the interval, so not at the vertex `0`. -/
theorem stdSimplex_edge_source (σ : (SSet.stdSimplex.{0}.obj ⦋0⦌) _⦋1⦌) :
    let e : ContravariantSimplex SSet.stdSimplex.{0} (op ⦋1⦌) :=
      ⟨ComposableArrows.mk₁ (SimplexCategory.δ (0 : Fin 2)).op, σ⟩
    HEq ((diagramMappingSimplex SSet.stdSimplex.{0}).δ 1 e).2
        (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2) : (SSet.stdSimplex.{0}.obj ⦋1⦌) _⦋0⦌) ∧
      (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2) : (SSet.stdSimplex.{0}.obj ⦋1⦌) _⦋0⦌) ≠
        SSet.stdSimplex.obj₀Equiv.symm 0 := by
  refine ⟨(edge_source SSet.stdSimplex.{0} _ σ).trans (heq_of_eq ?_), fun h => ?_⟩
  · obtain rfl : σ = SSet.stdSimplex.const 0 0 (op ⦋1⦌) := by
      apply SSet.stdSimplex.ext
      intro i
      exact Subsingleton.elim (α := Fin 1) _ _
    apply SSet.stdSimplex.ext
    intro i
    fin_cases i
    rfl
  · exact absurd (SSet.stdSimplex.obj₀Equiv.symm.injective h) (by decide)

end InfinityCat.DiagramMappingSimplexSanity
