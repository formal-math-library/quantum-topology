import Canon.Bridge.Proofs.IntegralTransform.Surface.BordismChains
import Canon.Lemmas.IntegralTransform.Surface.ChainTuples
import Canon.Bridge.Proofs.IntegralTransform.Surface.PerfectChains

/-!
# Diagrams of mapping stacks on chains of simplices of the diagonal bordisms

For a map of perfect stacks `X ⟶ S`, a chain in the category of simplices of the diagonal bordisms
gives a diagram of tuples of mapping stacks, as perfect stacks over `S`, on the intervals of the
chain, whose positions are the first vertices and which commutes strictly with the simplicial
operators.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 6.

## Main definitions

* `DerivedGeometry.SurfaceTFT.elementsDiagram f hX hS E`

## Main results

* `DerivedGeometry.SurfaceTFT.elementsDiagram_comp_toFinPtd`: it lies over the first vertices.
* `DerivedGeometry.SurfaceTFT.elementsDiagram_map`: compatibility with the operators.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat Bundle HigherBord IntegralTransform.Surface
open CobordismGeneral.FirstVertex DerivedGeometry.Prestack

noncomputable section

namespace DerivedGeometry.SurfaceTFT

variable {k : Type u} [CommRing k] {X S : Prestack k} (f : X ⟶ S)
  (hX : IsPerfectQC X) (hS : IsPerfectQC S)
  {T : Type} [TopologicalSpace T] (E : T → Type)
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {n : SimplexCategoryᵒᵖ} (c : (nerve (diagonalBordisms.{u} E).Elements).obj n)

/-- The operators from the first simplex of a chain to the others. -/
def elementsOperators :
    (Functor.const _).obj (c.obj 0).1 ⟶ c ⋙ CategoryOfElements.π _ where
  app i := (c.map (homOfLE (Fin.zero_le i))).1
  naturality i j h := by
    show 𝟙 _ ≫ (c.map (homOfLE (Fin.zero_le j))).1 =
      (c.map (homOfLE (Fin.zero_le i))).1 ≫ (c.map h).1
    rw [Category.id_comp, ← CategoryOfElements.comp_val, ← c.map_comp]
    exact congrArg (fun φ => (c.map φ).1) (Subsingleton.elim _ _)

/-- The pointed sets at the first vertices of a chain. -/
abbrev elementsVertices : Fin (n.unop.len + 1) ⥤ FinPtd.{u + 2} :=
  cellVertices (c.obj 0).2 (elementsOperators E c)

/-- The pointed sets at the first vertices are the chain of the first vertices. -/
theorem elementsVertices_eq :
    elementsVertices E c = (firstVertex _ ≫ diagonalBordisms.base.{u} E).app n c :=
  rfl

/-- **The diagram of tuples of mapping stacks of a chain of simplices.** -/
def elementsDiagram : SpanShape.{u + 1} n.unop.len ⥤ PointedTuple (PerfectOver S) :=
  tupleDiagram (perfectStacks f hX hS (cellChain (c.obj 0).2 (elementsOperators E c)))

/-- The diagram lies over the first vertices. -/
theorem elementsDiagram_comp_toFinPtd :
    elementsDiagram f hX hS E c ⋙ PointedTuple.toFinPtd =
      SpanShape.lastFunctor n.unop.len ⋙ (firstVertex _ ≫ diagonalBordisms.base.{u} E).app n c :=
  rfl

/-- The diagrams of chains of operators out of equal simplices agree. -/
theorem tupleDiagram_cellChain_congr {N : ℕ} {d d' : SimplexCategoryᵒᵖ}
    {x : DiagonalCell.{u} E d} {x' : DiagonalCell.{u} E d'} (θ : d ⟶ d') (hx : x.map θ = x')
    {cells : Fin (N + 1) ⥤ SimplexCategoryᵒᵖ} {ψ' : (Functor.const _).obj d' ⟶ cells}
    {ψ : (Functor.const _).obj d ⟶ cells} (hψ : (Functor.const _).map θ ≫ ψ' = ψ) :
    (tupleDiagram (perfectStacks f hX hS (cellChain x' ψ')) :
        SpanShape.{u + 1} N ⥤ PointedTuple (PerfectOver S)) =
      tupleDiagram (perfectStacks f hX hS (cellChain x ψ)) := by
  subst hx hψ
  exact congrArg (fun C => tupleDiagram (perfectStacks f hX hS C)) (cellChain_map x θ ψ')

/-- **The diagrams commute strictly with the simplicial operators.** -/
theorem elementsDiagram_map {m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) :
    elementsDiagram f hX hS E ((nerve (diagonalBordisms.{u} E).Elements).map θ c) =
      SpanShape.map θ.unop ⋙ elementsDiagram f hX hS E c := by
  let g := θ.unop.toOrderHom
  let C := cellChain (c.obj 0).2 (elementsOperators E c)
  have h₁ : cellChain (c.obj 0).2 (cells := g.monotone.functor ⋙ c ⋙ CategoryOfElements.π _)
      (Functor.whiskerLeft g.monotone.functor (elementsOperators E c)) = C.select g :=
    cellChain_select _ _ g
  have h : tupleDiagram (perfectStacks f hX hS (cellChain (c.obj 0).2
      (cells := g.monotone.functor ⋙ c ⋙ CategoryOfElements.π _)
      (Functor.whiskerLeft g.monotone.functor (elementsOperators E c)))) =
        SpanShape.map θ.unop ⋙ elementsDiagram f hX hS E c :=
    ((congrArg (fun D => tupleDiagram (perfectStacks f hX hS D)) h₁).trans
      (congrArg tupleDiagram (perfectStacks_select f hX hS C g))).trans
        (tupleDiagram_select (perfectStacks f hX hS C) θ.unop).symm
  refine Eq.trans ?_ h
  refine tupleDiagram_cellChain_congr f hX hS E (c.map (homOfLE (Fin.zero_le _))).1
    (c.map (homOfLE (Fin.zero_le _))).2 ?_
  ext i
  show (c.map _).1 ≫ (c.map _).1 = (c.map _).1
  rw [← CategoryOfElements.comp_val, ← c.map_comp]
  exact congrArg (fun φ => (c.map φ).1) (Subsingleton.elim _ _)

end DerivedGeometry.SurfaceTFT
