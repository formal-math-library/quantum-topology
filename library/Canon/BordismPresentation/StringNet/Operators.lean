/-
The maps and operators of Kirillov's comparison of string nets with the Turaev–Viro model.
-/
import Canon.BordismPresentation.StringNet.Decomposition
import Canon.BordismPresentation.StringNet.Space
import Canon.StringNet.Cylinder
import Canon.StringNet.EdgeMove
import Canon.StringNet.VertexMove

/-!
# From the state space to string nets, loops around punctures and cylinders

For a cell decomposition drawn on a surface this file says when a linear map from the state space
is the map that colours the dual graph, when an operator on the string nets of a punctured
surface adds a small weighted loop around a puncture, and when an operator between the state
spaces of two decompositions of one surface is the Turaev–Viro state sum of the cylinder.

## Main definitions

* `BordismPresentation.StringNet.IsDualGraphMap`: the map `π_Δ` into `Z_SN(Σ ∖ Δ⁰)`.
* `BordismPresentation.StringNet.IsLoopAddition`: the operator adds to a graph a small loop around
  a puncture, coloured as in Figure 6 of the source.
* `BordismPresentation.StringNet.IsPlaquette`: the operator `B_p`.
* `BordismPresentation.StringNet.IsCylinderOperator`: the operator `f_{Δ'Δ}`.
-/

open CategoryTheory MonoidalCategory TensorCat Set
open scoped Manifold

universe w s v u t

namespace BordismPresentation.StringNet

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S}

section DualGraphMap

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- The linear map `π` from the state space of the cell decomposition `Δ` to the string-net space
`H^string_Δ` of the surface without the vertices of `Δ` is the first map of Kirillov's (5.2),
which his Lemma 5.3 says is bijective; followed by the inclusion in the surface it is (5.1). A
tensor product of morphisms, one for every 2-cell, with the labelling `l`, has a dual graph
coloured by them, and goes to the class of each such graph times the product over the edges of the
square roots `r (l e)` of the dimensions. There is exactly one such map, and it is an isomorphism:
`BordismPresentation.StringNet.exists_isDualGraphMap_iff`.

See more: kirillov-string-net-turaev-viro p.12
See more: kirillov-string-net-turaev-viro p.11
Convention: the first arrow of (5.2), into `H^string(Σ − Δ⁰)`, the map of Lemma 5.3; followed by the inclusion it is `π_Δ` of (5.1). The dual graph may be drawn in any position, and that one exists is part of the condition; the square roots are the argument `r`, equal on dual objects. -/
def IsDualGraphMap [IsAlgClosed k] [CharZero k] [IsSpherical C] [IsFusion k C]
    (Δ : CellDecomposition σ M base) (o : _root_.StringNet.Orientation M)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i})
    (π : _root_.StringNet.stateSpace k C M o base →ₗ[k] NetSpace k C σ (range Δ.point)ᶜ) : Prop :=
  ∀ (l : E → SimpleClass C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 (fun e => (l e).out) f),
    (∃ G, IsDualGraph Δ o (fun e => (l e).out) ψ G) ∧
    ∀ G, IsDualGraph Δ o (fun e => (l e).out) ψ G →
      π (_root_.StringNet.labelIncl k C M o base.1 l
          (PiTensorProduct.tprod k ψ : _root_.StringNet.labelSpace k C M o base.1 l)) =
        (∏ᶠ e : E, r.1 (l e)) • netClass k σ (Finsupp.single G 1)

end DualGraphMap

/-- The graph `G'` is the graph `G` on a surface without the points `P` with a loop around the point
`p`, coloured `X`: some disc, meeting `P` in its centre `p` alone and missing `G`, contains of `G'`
just the loop along its rim, run counterclockwise, with one vertex on it coloured by the
coevaluation, and outside this disc the two graphs coincide. -/
def IsLoopAround {P : Set S} (p : S) (X : C) (G G' : ColouredGraph C σ Pᶜ) : Prop :=
  ∃ h : ℂ → S, IsEmbeddedDisc σ univ h ∧ h ⟨1 / 2, 1 / 2⟩ = p ∧
    h '' unitSquare ∩ P = {p} ∧ Disjoint G.support (h '' unitSquare) ∧
    G.toGraphData.AgreeOutside G'.toGraphData (h '' unitSquare) ∧
    G'.support ∩ h '' unitSquare ⊆ h '' (rim '' Icc (0 : ℝ) 1) ∧
    ∃ (v : Fin G'.numVertices) (e : Fin G'.numEdges), G'.vertex v = h (rim 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, G'.edge e t = h (rim t)) ∧ G'.colour e = X ∧
      G'.halfEdges v = [(e, true), (e, false)] ∧
      ∃ hl : lineObj [(X, true), (X, false)] = lineObj (G'.ends v),
        G'.vertexColour v = turnOn (X, true) ≫ eqToHom hl

/-- The operator `B` on the string-net space of a surface without the points `P` adds to the
coloured graph `G` a small loop around the puncture `p`, coloured as in Figure 6: the loop is a
dashed line, which stands for the sum over the simple objects `i` of the loops coloured `i`, each
with the dimension `d_i` as its coefficient, and it is divided by `D²`, the sum of the squares of
all the dimensions. For finite `P` exactly one operator does this for every graph, by
`BordismPresentation.StringNets.existsUnique_isLoopAddition`.

See more: kirillov-string-net-turaev-viro p.9
See more: kirillov-string-net-turaev-viro p.10
Convention: the loop has a vertex with the coevaluation, runs counterclockwise (harmless in the sum), may lie anywhere and must exist. Outside spherical fusion categories in characteristic zero `d_i` is 0 where the dimension is no unique scalar, infinite sums are 0, 0⁻¹ = 0; `P` is any set. -/
def IsLoopAddition (P : Set S) (p : S) (B : Module.End k (NetSpace k C σ Pᶜ))
    (G : ColouredGraph C σ Pᶜ) : Prop :=
  (∀ i : SimpleClass C, ∃ G', IsLoopAround p i.out G G') ∧
    ∀ G' : SimpleClass C → ColouredGraph C σ Pᶜ, (∀ i, IsLoopAround p i.out G (G' i)) →
      B (netClass k σ (Finsupp.single G 1)) =
          (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ •
        ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out • netClass k σ
            (Finsupp.single (G' i) 1)

/-- The operator `B` on the string-net space of a surface without the points `P` is `B_p`: it adds
to every coloured graph a small loop around the puncture `p`, coloured as in Figure 6, so it sends
the graph to the sum over the simple objects `i` of the graph with a loop around `p` coloured `i`,
weighted by the dimension `d_i` and divided by the sum of the squares of all the dimensions. For a
spherical fusion category and each of finitely many punctures there is exactly one such operator:
`BordismPresentation.StringNets.existsUnique_isPlaquette`. These operators are projectors that
commute, and the vectors that all of them fix are the string nets of the surface with the points
filled in: `BordismPresentation.StringNets.exists_projectors`.

See more: kirillov-string-net-turaev-viro p.9
See more: kirillov-string-net-turaev-viro p.10
Convention: the loop may be drawn in any position, and that one exists is part of the condition. Outside spherical fusion categories in characteristic zero the defaults are: `d_i` is 0 where the dimension is no unique scalar, infinite sums are 0 and 0⁻¹ = 0; `P` may be any set of points. -/
def IsPlaquette (P : Set S) (p : S) (B : Module.End k (NetSpace k C σ Pᶜ)) : Prop :=
  ∀ G : ColouredGraph C σ Pᶜ, IsLoopAddition k P p B G

section Cylinder

/-- The darts of the coarser of two drawn decompositions are those of the finer one extended: the
path along the dart `x` of the first begins with the path along the dart `ι x` of the second. -/
def Extends {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
    {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
    {base : {b : F → D // ∀ f, M.face (b f) = f}}
    {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
    (Δ : CellDecomposition σ M base) (Δ' : CellDecomposition σ M' base') (ι : D → D') : Prop :=
  ∀ x, ∃ φ : ℝ → ℝ, φ 0 = 0 ∧ StrictMonoOn φ (Icc 0 1) ∧ ContinuousOn φ (Icc 0 1) ∧
    MapsTo φ (Icc 0 1) (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, Δ.arc x (φ t) = Δ'.arc (ι x) t

variable [IsAlgClosed k] [CharZero k] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i})
  (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})

/-- The operator of the cylinder between two cell decompositions drawn on one closed oriented
surface: `IsCylinderOperator k r Dg Δ o Δ' o' f` says that `f` is the Turaev–Viro state sum of
`Σ × [0, 1]`, cut into cells that give `Δ` at the bottom and `Δ'` at the top. It is the state sum of
every polytope decomposition of the cylinder with these two ends, which is what the moves M1, M2, M3
of Balsam and Kirillov and their inverses make of a triangulation, by
`TuraevViro.DecomposedCylinder.IsPolytopeDecomposition.isOperator_iff`. The pieces are the product
cylinders over the decompositions of the surface and the cylinders of the elementary moves, each
move erasing a vertex of valency two or an edge with two different ends and two different faces, or
undoing this; they may be glued in any number and order, and the state sum of glued cylinders is the
composite. The normalisation is that of Balsam and Kirillov, from square roots `r` of the dimensions
and `Dg` of the sum of their squares. On the empty surface, whose decompositions have no cells, the
operator is the identity of the ground field.

See more: kirillov-string-net-turaev-viro p.12
See more: kirillov-balsam-turaev-viro-extended-tqft p.19
Convention: `f_{Δ,Δ′} = Z(Σ × I)`, with `Σ × I` glued from products and a layer per move M1, M2 or inverse, as in Lemma 5.2; M2 erases edges with two different ends, loops follow by composing; that the cut does not matter is proved in the tests. At a move orientations and first sides match. -/
inductive IsCylinderOperator :
    ∀ {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
      {base : {b : F → D // ∀ f, M.face (b f) = f}} (_ : CellDecomposition σ M base)
      (o : _root_.StringNet.Orientation M) {D' V' E' F' : Type t} [Finite D']
      {M' : CombinatorialMapB D' V' E' F'} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
      (_ : CellDecomposition σ M' base') (o' : _root_.StringNet.Orientation M'),
      (_root_.StringNet.stateSpace k C M o base →ₗ[k]
        _root_.StringNet.stateSpace k C M' o' base') → Prop
  | product {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
      {base : {b : F → D // ∀ f, M.face (b f) = f}} (Δ : CellDecomposition σ M base)
      (o : _root_.StringNet.Orientation M) :
      IsCylinderOperator Δ o Δ o (_root_.StringNet.cylinderStateSum k M o base r)
  | glue {D V E F D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D] [Finite D₁] [Finite D₂]
      {M : CombinatorialMapB D V E F} {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
      {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {o : _root_.StringNet.Orientation M}
      {o₁ : _root_.StringNet.Orientation M₁} {o₂ : _root_.StringNet.Orientation M₂}
      {base : {b : F → D // ∀ f, M.face (b f) = f}}
      {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
      {base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}} {Δ : CellDecomposition σ M base}
      {Δ₁ : CellDecomposition σ M₁ base₁} {Δ₂ : CellDecomposition σ M₂ base₂}
      {f : _root_.StringNet.stateSpace k C M o base →ₗ[k]
        _root_.StringNet.stateSpace k C M₁ o₁ base₁}
      {g : _root_.StringNet.stateSpace k C M₁ o₁ base₁ →ₗ[k]
        _root_.StringNet.stateSpace k C M₂ o₂ base₂} :
      IsCylinderOperator Δ o Δ₁ o₁ f → IsCylinderOperator Δ₁ o₁ Δ₂ o₂ g →
      IsCylinderOperator Δ o Δ₂ o₂ (g ∘ₗ f)
  | eraseVertex {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
      {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
      {o : _root_.StringNet.Orientation M} {o' : _root_.StringNet.Orientation M'}
      {base : {b : F → D // ∀ f, M.face (b f) = f}}
      {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
      {Δ : CellDecomposition σ M base} {Δ' : CellDecomposition σ M' base'} {ι : D' → D} {d : D}
      (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
      (hb : ∀ f, base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f)) : Extends Δ' Δ ι →
      IsCylinderOperator Δ o Δ' o' (_root_.StringNet.eraseVertexStateSum k h ho hb base'.2 r Dg)
  | addVertex {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
      {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
      {o : _root_.StringNet.Orientation M} {o' : _root_.StringNet.Orientation M'}
      {base : {b : F → D // ∀ f, M.face (b f) = f}}
      {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
      {Δ : CellDecomposition σ M base} {Δ' : CellDecomposition σ M' base'} {ι : D' → D} {d : D}
      (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
      (hb : ∀ f, base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f)) : Extends Δ' Δ ι →
      IsCylinderOperator Δ' o' Δ o (_root_.StringNet.addVertexStateSum k h ho hb base'.2 r Dg)
  | eraseEdge {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
      {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
      {o : _root_.StringNet.Orientation M} {o' : _root_.StringNet.Orientation M'}
      {base : {b : F → D // ∀ f, M.face (b f) = f}}
      {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
      {Δ : CellDecomposition σ M base} {Δ' : CellDecomposition σ M' base'} {ι : D' → D} {d : D}
      (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x)) (hd : base.1 (M.face d) = d)
      (hd' : base.1 (M.face (M.flip d)) = M.flip d)
      (hb : ∀ f, ι (base'.1 f) = (M.rot⁻¹ * M.flip) d ∨
        base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f)) : Extends Δ' Δ ι →
      IsCylinderOperator Δ o Δ' o' (_root_.StringNet.eraseEdgeStateSum k h ho hd hd' hb base'.2 r)
  | addEdge {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
      {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
      {o : _root_.StringNet.Orientation M} {o' : _root_.StringNet.Orientation M'}
      {base : {b : F → D // ∀ f, M.face (b f) = f}}
      {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
      {Δ : CellDecomposition σ M base} {Δ' : CellDecomposition σ M' base'} {ι : D' → D} {d : D}
      (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x)) (hd : base.1 (M.face d) = d)
      (hd' : base.1 (M.face (M.flip d)) = M.flip d)
      (hb : ∀ f, ι (base'.1 f) = (M.rot⁻¹ * M.flip) d ∨
        base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f)) : Extends Δ' Δ ι →
      IsCylinderOperator Δ' o' Δ o (_root_.StringNet.addEdgeStateSum k h ho hd hd' hb base'.2 r)
  | empty {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
      {M' : CombinatorialMapB D' V' E' F'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
      {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} (Δ : CellDecomposition σ M base)
      (o : _root_.StringNet.Orientation M) (Δ' : CellDecomposition σ M' base')
      (o' : _root_.StringNet.Orientation M')
      (f : _root_.StringNet.stateSpace k C M o base →ₗ[k]
        _root_.StringNet.stateSpace k C M' o' base') : IsEmpty S →
      (∀ l ψ l' ψ', f (_root_.StringNet.labelIncl k C M o base.1 l
          (PiTensorProduct.tprod k ψ : _root_.StringNet.labelSpace k C M o base.1 l)) =
        _root_.StringNet.labelIncl k C M' o' base'.1 l'
          (PiTensorProduct.tprod k ψ' : _root_.StringNet.labelSpace k C M' o' base'.1 l')) →
      IsCylinderOperator Δ o Δ' o' f

end Cylinder

end BordismPresentation.StringNet
