import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.InfinityCat.AltSlice
import Canon.InfinityCat.ClassifyingDiagram
import Canon.InfinityCat.OperadAlgebra

/-!
# Unit maps of commutative algebra objects

A commutative algebra object `A` of an ∞-operad `q : P ⟶ N(Fin_*)` has a unit: its value at the
map from `{*}` to `{*, 1}`, an operation of `P` without inputs.  In a symmetric monoidal
∞-category such an operation with target `A` is a map from the unit object to `A`.

## Main definitions

* `InfinityCat.nullaryOperations q`: the simplicial set of operations of `P` without inputs.
* `InfinityCat.algebraUnit q`: the map sending a commutative algebra object to its unit.
* `InfinityCat.HasUnit q A η`: the unit of `A` is equivalent to `η`.
* `InfinityCat.algebrasWithUnit q η`: the space of commutative algebra objects equipped with an
  equivalence of their unit with the operation `η`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Limits Opposite

namespace InfinityCat

variable {P : SSet.{u}} (q : P ⟶ NFin.{u})

/-- The map `Δ[1] ⟶ N(Fin_*)` of the edge from `{*}` to `{*, 1}`. -/
noncomputable def unitArrow : (Δ[1] : SSet.{u}) ⟶ NFin.{u} :=
  yonedaEquiv.symm (NFin.fold 0).edge

/-- The simplicial set of *nullary operations* of `q : P ⟶ N(Fin_*)`: the fibre, in the
simplicial set of arrows of `P`, over the arrow from `{*}` to `{*, 1}`.  Its vertices are the
edges of `P` over that arrow, the operations without inputs with every possible target. -/
noncomputable def nullaryOperations : ((ihom (Δ[1] : SSet.{u})).obj P).Subcomplex :=
  fibre ((ihom (Δ[1] : SSet.{u})).map q) (homVertexEquiv (Δ[1] : SSet.{u}) NFin.{u} unitArrow)

/-- Restriction along a map `f` carries the vertex of a map `g` to the vertex of the
composite. -/
theorem pre_app_vertex {K L : SSet.{u}} (f : K ⟶ L) (S : SSet.{u}) (g : L ⟶ S) :
    ((MonoidalClosed.pre f).app S).app (op ⦋0⦌) (homVertexEquiv L S g) = homVertexEquiv K S (f ≫ g) := rfl

/-- Restriction along a map `f` carries the fibre over the vertex of a map `g` to the fibre
over the vertex of the composite. -/
theorem pre_app_mem_fibre {K L C S : SSet.{u}} (f : K ⟶ L) (p : C ⟶ S) (g : L ⟶ S)
    {Δ : SimplexCategoryᵒᵖ} {s : ((ihom L).obj C).obj Δ}
    (hs : s ∈ (fibre ((ihom L).map p) (homVertexEquiv L S g)).obj Δ) :
    ((MonoidalClosed.pre f).app C).app Δ s ∈
      (fibre ((ihom K).map p) (homVertexEquiv K S (f ≫ g))).obj Δ := by
  obtain ⟨d, hd⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hs
  refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨d, ?_⟩
  have e₁ := NatTrans.naturality_apply ((MonoidalClosed.pre f).app S) d.op (homVertexEquiv L S g)
  have e₂ := congrArg (((MonoidalClosed.pre f).app S).app Δ) hd
  have e₃ := ConcreteCategory.congr_hom (congr_app ((MonoidalClosed.pre f).naturality p) Δ) s
  rw [pre_app_vertex] at e₁
  simp only [NatTrans.comp_app, comp_apply] at e₃
  exact e₁.symm.trans (e₂.trans e₃)

/-- The *unit* of a commutative algebra object: its restriction along the arrow from `{*}` to
`{*, 1}`, as a map from commutative algebra objects to nullary operations.

See more: lurie-ha p.718
Convention: any map `q` to `N(Fin_*)` is allowed; for a symmetric monoidal ∞-category the value is the source's unit map from the unit object to the algebra, composed with the operation without inputs of the unit object. -/
noncomputable def algebraUnit :
    (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) ⟶ (nullaryOperations q : SSet.{u}) :=
  Subcomplex.lift ((operadAlgebras (𝟙 NFin.{u}) q).ι ≫ (MonoidalClosed.pre unitArrow).app P)
    (by
      rintro Δ _ ⟨s, rfl⟩
      exact Category.comp_id unitArrow.{u} ▸ pre_app_mem_fibre unitArrow q (𝟙 _) s.2.1)

/-- The commutative algebra object `A` *has unit* `η`: the nullary operation `η` is isomorphic
to the unit of `A`, compatibly with its target.

See more: lurie-ha p.720 ; lurie-ha p.718
Convention: `η` stands for the map out of the unit object, an operation without inputs; any map `q` to `N(Fin_*)` is allowed. -/
def HasUnit (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌)
    (η : (nullaryOperations q : SSet.{u}) _⦋0⦌) : Prop :=
  SSet.VertexIso _ η ((algebraUnit q).app _ A)

/-- The space of *commutative algebra objects with unit `η`*, for a nullary operation `η` of
`q`: the homotopy fibre over `η` of the map from the core of the ∞-category of commutative
algebra objects to the core of the nullary operations that takes the unit.  A vertex is a
commutative algebra object with an equivalence from `η` to its unit, an equivalence of nullary
operations, so of their targets compatibly with the operations.

See more: lurie-ha p.720 ; lurie-ha p.717
Convention: the algebra structures with `η` as unit map, identifications included, form this space, the homotopy fibre over `η` of taking the unit; the source's `q` is `Pr^L`, an operation without inputs to `E` being a map from the unit object to `E`; any map `q` to `N(Fin_*)` is allowed. -/
noncomputable def algebrasWithUnit (η : (nullaryOperations q : SSet.{u}) _⦋0⦌) : SSet.{u} :=
  pullback (coreMap (algebraUnit q))
    (altSlice.forget (const (X := (Δ[0] : SSet.{u}))
      (Y := (core (nullaryOperations q : SSet.{u}) : SSet.{u}))
      ⟨η, fun e => isInvertibleEdge_of_edge_eq
        (by rw [Subsingleton.elim e (SimplexCategory.σ 0)]; rfl) (isInvertibleEdge_id η)⟩))

end InfinityCat
