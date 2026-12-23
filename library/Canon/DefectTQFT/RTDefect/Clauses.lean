/-
Comparisons of defect theories with the theories of the regions.
-/
import Canon.CategoryTheory.Monoidal.Frobenius
import Canon.DGGPR.DecoratedCobordism
import Canon.DefectTQFT.RT.Theory
import Canon.DefectTQFT.Bord.Spheres
import Canon.DefectTQFT.RTDefect.Data.Sides
import Canon.DefectTQFT.RTDefect.SimplexSign
import Canon.DefectTQFT.RTDefect.Theory
import Canon.Manifold.Orientation.Prod
import Canon.TensorCat.SymmetricFrobenius
import Canon.TensorCat.TwistPivotal

/-!
# Comparing a defect theory with the theories of its regions

A defect surface or bordism in which one region label occurs and nothing else is one of the
theory of that region, and closed walls in such a bordism are drawn there as a ribbon graph: the
graph dual to a triangulation of the walls with totally ordered vertices, lying flat on them, with
the product or the coproduct of the algebra of colours at each triangle.

## Main definitions

* `DefectTQFT.RTDefect.IsThickening`: thickenings of a surface in an oriented 3-manifold.
* `DefectTQFT.RTDefect.openFace T s`: the open simplex of a face.
* `DefectTQFT.RTDefect.HasTriangleSign T a b c σ`: the sign of an ordered triangle.
* `DefectTQFT.RTDefect.IsWallDeletion`, `DefectTQFT.RTDefect.IsSlabReplacement`: deleting a
  surface stratum, and replacing two parallel ones by one, as changes of labels.
* `DefectTQFT.RTDefect.DefectSurface.IsBulk`, `DefectTQFT.RTDefect.DefectSurface.plain`.
* `DefectTQFT.RTDefect.IsBulkComparison`, `DefectTQFT.RTDefect.EvaluatesWallsByGraphs`: the laws
  of a comparison with given spaces and maps of decorated surfaces.
* `DefectTQFT.RTDefect.BulkIdentification`: agreement with the Reshetikhin–Turaev theory of a
  region.
* `DefectTQFT.RTDefect.IsInvisibleWall`, `DefectTQFT.RTDefect.IsWallFusion`,
  `DefectTQFT.RTDefect.IsEvaluatedByGraphs`: the laws of walls.

The namespace of `DefectTQFT.RTDefect.IsEvaluatedByGraphs` holds what its law speaks of: drawings of
dual graphs (`IsDualGraphDrawing`), ribbon graphs on a thickened surface (`IsWallGraph`) and
parametrisations of walls (`IsWallParametrisation`).
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory DGGPR TensorCat

noncomputable section

universe v u w

namespace DefectTQFT.RTDefect

section WallGraphs

open BordismB MonObj ComonObj RibbonGraphB Set Module

/-- The standard orientation of the plane: `(1, 0)`, `(0, 1)` is a positive basis. -/
def planeOrientation : Orientation ℝ (ℝ × ℝ) (Fin (finrank ℝ (ℝ × ℝ))) :=
  ((Basis.finTwoProd ℝ).reindex
    (finCongr (by simp [Module.finrank_prod] : 2 = finrank ℝ (ℝ × ℝ)))).orientation

/-- The standard orientation of the line: `1` is positive. -/
def lineOrientation : Orientation ℝ ℝ (Fin (finrank ℝ ℝ)) :=
  ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation

/-- `Φ` thickens the surface `F` in the oriented manifold `(X, o)`: it is smooth, injective on
`F × {0}` and, at its points, preserves the orientation of `F × ℝ`. -/
def IsThickening {F : ClosedOrientedManifold 2} {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
    (o : Manifold.Orientation (𝓡∂ (2 + 1)) X) (Φ : F.carrier × ℝ → X) : Prop :=
  ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞ Φ ∧ Function.Injective (fun x => Φ (x, 0)) ∧
    ∀ x, (F.orientation.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) lineOrientation)).PreservesAt o
      Φ (x, 0)

variable {F : ClosedOrientedManifold 2}

/-- The points of the triangulated space that lie in the open simplex with vertex set `s`: their
positive barycentric coordinates are those of the vertices in `s`. -/
def openFace {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    (s : Finset (Fin T.numVertices)) : Set X :=
  T.toHomeomorph '' {y | ∀ i, 0 < (y : Fin T.numVertices → ℝ) i ↔ i ∈ s}

/-- `a < b < c` span a triangle of `T` of sign `σ` for the orientation of `F`. -/
def HasTriangleSign (T : TriangulationB F.carrier) (a b c : Fin T.numVertices) (σ : ℤˣ) : Prop :=
  a < b ∧ b < c ∧ HasSimplexSign T F.orientation ![a, b, c] σ

/-- The curve `φ` is attached by its parameter `s` to the point `x` of the base `top` of the
square `κ`, crossing that base in the direction from the bottom to the top of the square. -/
def IsAttachedAt (φ : ℝ → F.carrier) (κ : ℝ × ℝ → F.carrier) (s x : ℝ) (top : Bool) : Prop :=
  φ s = κ (x, level top) ∧
    ∃ a : ℝ, ∃ b > (0 : ℝ), mfderiv 𝓘(ℝ, ℝ) (𝓡 2) φ s 1 =
      a • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ (x, level top) (1, 0) +
        b • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ (x, level top) (0, 1)

/-- The squares `square a b c` of the triangles `a < b < c` and the ribbons `core i j` of the edges
`i < j` are a drawing on the oriented surface `F` of the graph dual to its triangulation `T` with
totally ordered vertices.  Each triangle carries a square, placed with the orientation of `F`, and
the ribbon of each edge runs across it between the squares of its two triangles, so oriented that
its direction followed by that of the edge is positive.  A positive triangle `a < b < c` so has
one ribbon in, that of `ac`, and two out, of `bc` on the left and `ab` on the right; a negative
one has these two in and that of `ac` out.

The vertices of the dual graph are widened to squares; the first parameter of a square runs from
left to right. -/
def IsEvaluatedByGraphs.IsDualGraphDrawing (T : TriangulationB F.carrier)
    (square : Fin T.numVertices → Fin T.numVertices → Fin T.numVertices → ℝ × ℝ → F.carrier)
    (core : Fin T.numVertices → Fin T.numVertices → ℝ → F.carrier) : Prop :=
  (∀ a b c σ, HasTriangleSign T a b c σ →
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (square a b c) ∧ InjOn (square a b c) unitSquare ∧
      square a b c '' unitSquare ⊆ openFace T {a, b, c} ∧
      ∀ q ∈ unitSquare, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation).PreservesAt
        F.orientation (square a b c) q) ∧
  (∀ i j, i < j → ({i, j} : Finset (Fin T.numVertices)) ∈ T.faces →
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (core i j) ∧ InjOn (core i j) (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (core i j) s 1 ≠ 0) ∧
      core i j (1 / 2) ∈ openFace T {i, j} ∧
      ∀ s ∈ Icc (0 : ℝ) 1, s ≠ 1 / 2 →
        ∃ t ∈ T.faces, t.card = 3 ∧ i ∈ t ∧ j ∈ t ∧ core i j s ∈ openFace T t) ∧
  (∀ i j i' j', i < j → i' < j' →
    ({i, j} : Finset (Fin T.numVertices)) ∈ T.faces →
    ({i', j'} : Finset (Fin T.numVertices)) ∈ T.faces →
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, core i j s = core i' j' s' → i = i' ∧ j = j') ∧
  (∀ i j a b c σ, i < j → ({i, j} : Finset (Fin T.numVertices)) ∈ T.faces →
    HasTriangleSign T a b c σ → ∀ s ∈ Icc (0 : ℝ) 1,
      core i j s ∈ square a b c '' unitSquare → s = 0 ∨ s = 1) ∧
  (∀ a b c, HasTriangleSign T a b c 1 →
    ∃ x y z : ℝ, x ∈ Ioo (0 : ℝ) 1 ∧ y ∈ Ioo (0 : ℝ) 1 ∧ z ∈ Ioo (0 : ℝ) 1 ∧ y < z ∧
      IsAttachedAt (core a c) (square a b c) 1 x false ∧
      IsAttachedAt (core b c) (square a b c) 0 y true ∧
      IsAttachedAt (core a b) (square a b c) 0 z true) ∧
  ∀ a b c, HasTriangleSign T a b c (-1) →
    ∃ x y z : ℝ, x ∈ Ioo (0 : ℝ) 1 ∧ y ∈ Ioo (0 : ℝ) 1 ∧ z ∈ Ioo (0 : ℝ) 1 ∧ y < z ∧
      IsAttachedAt (core a c) (square a b c) 0 x true ∧
      IsAttachedAt (core b c) (square a b c) 1 y false ∧
      IsAttachedAt (core a b) (square a b c) 1 z false

/-- The figure in `X` is an **`A`-coloured ribbon graph dual to the triangulation `T`** of the
surface `F` thickened by `Φ : F × ℝ → X`: the image of a drawing of the dual graph, framed by
the surface, every ribbon coloured by `A`, the square of a negative triangle by `μ` and that of
a positive one by `Δ`.

The thickening preserves the orientation of `F × ℝ`, so the front of the graph is the target side
of the surface.  At a triangle with two ribbons in, the product, the edge from its middle to its
last vertex gives the first factor. -/
def IsEvaluatedByGraphs.IsWallGraph {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C)
    [FrobeniusObj A] {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
    [IsManifold (𝓡∂ (2 + 1)) ∞ X] (o : Manifold.Orientation (𝓡∂ (2 + 1)) X)
    (Φ : F.carrier × ℝ → X) (T : TriangulationB F.carrier) (G : DGGPR.BordismFigure C X) : Prop :=
  IsThickening o Φ ∧
    ∃ square core, IsDualGraphDrawing T square core ∧
      G.1 = {z | ∃ i j, i < j ∧ ({i, j} : Finset (Fin T.numVertices)) ∈ T.faces ∧
        ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
          z = ⟨Φ (core i j s, 0),
            a • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun r => Φ (core i j r, 0)) s 1,
            b • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun r => Φ (core i j s, r)) 0 1 +
              c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun r => Φ (core i j r, 0)) s 1, A⟩} ∧
      G.2 = {w | ∃ i j l σ, HasTriangleSign T i j l σ ∧
        IsSameCoupon (fun q : unitSquare => Φ (square i j l q, 0)) w.1 ∧
          w.2 = if σ = 1 then Arrow.mk Δ[A] else Arrow.mk μ[A]}

end WallGraphs

variable {D : DefectData.{u} 3}

section Surgery

variable {M N : DefectObj D}

/-- The simplices `F` are a connected surface stratum of the bordism `P` with label `x` which is
closed, meets no stratum of lower dimension and does not reach the ends. -/
def IsClosedWall (P : DefectBordism M N) (F : Finset (Finset ℕ)) (x : D.Label 2) : Prop :=
  F.Nonempty ∧ (∀ s ∈ F, P.complex.label s = some ⟨2, x⟩) ∧
    (∀ s ∈ F, ∀ t ⊆ s, t.Nonempty → t ∈ F) ∧
    (∀ s ∈ F, ∀ t, P.complex.label t = some ⟨2, x⟩ → (s ∩ t).Nonempty → t ∈ F) ∧
    (∀ v, {v} ∈ F → v ∉ P.inMap '' M.complex.vertices ∧ v ∉ P.outMap '' N.complex.vertices) ∧
    ∀ v w, {v} ∈ F → {w} ∈ F → Relation.ReflTransGen (fun p q => {p, q} ∈ F) v w

/-- The Euler characteristic of the surface with the simplices `F`: vertices less edges plus
triangles. -/
def wallEulerChar (F : Finset (Finset ℕ)) : ℤ :=
  ∑ s ∈ F, (-1) ^ (s.card + 1)

open Classical in
/-- `P'` is `P` with the simplices `G` given the bulk label `r`: the complexes and ends are the
same and off `G` nothing changes. -/
def IsFilling (P P' : DefectBordism M N) (G : Finset (Finset ℕ)) (r : D.Label 3) : Prop :=
  P'.inMap = P.inMap ∧ P'.outMap = P.outMap ∧
    (∀ s, P'.complex.label s = if s ∈ G then some ⟨3, r⟩ else P.complex.label s) ∧
    ∀ s, (s ∉ G ∨ s.card = 4) → P'.complex.orient s = P.complex.orient s

/-- **Deleting a wall**: in some triangulations, `P'` arises from `P` by deleting one connected
surface stratum of label `x` that is closed, meets no stratum of lower dimension, does not reach the
ends and lies between regions of label `r`, and merging the regions beside it: the stratum gets the
label `r`, and all else stays.  It is a relation between bordisms up to equivalence.

What is deleted is a closed wall, `DefectTQFT.RTDefect.IsClosedWall`: that `F` is all of it follows
from the labels beside `F`. -/
def IsWallDeletion (W W' : DefectBordism M N) (x : D.Label 2) (r : D.Label 3) : Prop :=
  ∃ (P P' : DefectBordism M N) (F : Finset (Finset ℕ)), W.Equivalent P ∧ W'.Equivalent P' ∧
    (F.Nonempty ∧ (∀ s ∈ F, P.complex.label s = some ⟨2, x⟩) ∧
      (∀ s ∈ F, ∀ t ⊆ s, t.Nonempty → t ∈ F) ∧
      (∀ v, ({P.inMap v} ∈ F → M.complex.label {v} = none) ∧
        ({P.outMap v} ∈ F → N.complex.label {v} = none)) ∧
      ∀ v w, {v} ∈ F → {w} ∈ F → Relation.ReflTransGen (fun p q => {p, q} ∈ F) v w) ∧
    (∀ s ∈ F, ∀ t ∉ F, s ⊆ t → ∀ l ∈ P.complex.label t, l = ⟨3, r⟩) ∧ IsFilling P P' F r

/-- `G` is the inside of the staircase triangulation of the product of the surface `F` with an
interval, the copy at the upper end renamed by `up`: its simplices join a part of a simplex of `F`
to the copy of a later part. -/
def IsStaircase (F : Finset (Finset ℕ)) (up : ℕ → ℕ) (G : Finset (Finset ℕ)) : Prop :=
  ∀ s, s ∈ G ↔ ∃ A B : Finset ℕ, A.Nonempty ∧ B.Nonempty ∧ A ∪ B ∈ F ∧
    (∀ a ∈ A, ∀ b ∈ B, a ≤ b) ∧ s = A ∪ B.image up

/-- The signs `o` orient the staircase over `F` as the product of the surface with the interval:
the copy has the signs of `F`, and so has the simplex over a triangle with a new last vertex, the
copy of its last one. -/
def IsProductOriented (F : Finset (Finset ℕ)) (up : ℕ → ℕ) (o : Finset ℕ → ℤˣ) : Prop :=
  ∀ s ∈ F, s.card = 3 → o (s.image up) * relabelSign up s = o s ∧
    ∀ c ∈ s, (∀ b ∈ s, b ≤ c) → o (insert (up c) s) * shuffleSign s {up c} = o s

open Classical in
/-- **Replacing a slab by a wall**: in some triangulations `W` has two parallel closed surface
strata, without lines, around a product region of label `q`: the first, of label `x`, leads from
regions of label `r` into the product, and the second, of label `y`, out of it into regions of
label `r'`, which is `r` unless it is named.  In `W'` the product and both strata give way to one
stratum of label `z`, which leads from `r` to `r'`, with the orientation of the first.  The
integer `χ` is the Euler characteristic of the surface.

The product is a staircase triangulation of the surface times an interval, the first stratum at
its lower and the second at its upper end.  This is a relation between bordisms up to
equivalence. -/
def IsSlabReplacement (W W' : DefectBordism M N) (x y z : D.Label 2) (r q : D.Label 3) (χ : ℤ)
    (r' : D.Label 3 := r) : Prop :=
  ∃ (P P' : DefectBordism M N) (F₀ F₁ G : Finset (Finset ℕ)) (up : ℕ → ℕ),
    W.Equivalent P ∧ W'.Equivalent P' ∧ IsClosedWall P F₀ x ∧ IsClosedWall P F₁ y ∧
      (LeadsBetween x r q ∧ LeadsBetween y q r' ∧ LeadsBetween z r r') ∧
      χ = wallEulerChar F₀ ∧ Disjoint F₀ F₁ ∧
      (Set.InjOn up {v | {v} ∈ F₀} ∧ F₁ = F₀.image (Finset.image up)) ∧
      IsStaircase F₀ up G ∧
      (∀ s ∈ G, P.complex.label s = some ⟨3, q⟩) ∧
      (∀ t ∈ P.complex.faces, t ∉ G ∪ (F₀ ∪ F₁) →
        ((∃ s ∈ F₀, s ⊆ t) → P.complex.label t = some ⟨3, r⟩) ∧
          ((∃ s ∈ F₁, s ⊆ t) → P.complex.label t = some ⟨3, r'⟩)) ∧
      IsProductOriented F₀ up P.complex.orient ∧
      P'.inMap = P.inMap ∧ P'.outMap = P.outMap ∧
      (∀ s, P'.complex.label s =
        if s ∈ F₀ then some ⟨2, z⟩ else if s ∈ G ∪ F₁ then some ⟨3, r'⟩ else P.complex.label s) ∧
      ∀ s, (s ∉ F₁ ∪ G ∨ s.card = 4) → P'.complex.orient s = P.complex.orient s

end Surgery

/-- The defect surface `S` has no stratum of dimension below two and every region has the label
`r`. -/
def DefectSurface.IsBulk (S : DefectSurface D) (r : D.Label 3) : Prop :=
  ∀ s x, S.shape.complex.label s = some x → x = ⟨3, r⟩

/-- A defect surface without its strata: the surface with its Lagrangian subspace and no marked
point. -/
def DefectSurface.plain (C : Type w) (S : DefectSurface D) : DecoratedSurface C where
  toExtendedSurface := S.toExtendedSurface
  marks := ∅
  finite_marks := Set.finite_empty
  injOn_pt := Set.injOn_empty _

variable {k : Type v} [Field k] {C : Type w} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] (Zd : DefectTheory k D) (obj : DecoratedSurface C → ModuleCat.{v} k)
  (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
  (μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T))
  (u : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty) (r : D.Label 3)

/-- The family `app` of isomorphisms, from the spaces of the surfaces on which only the region
label `r` occurs to the spaces `obj` of the same extended surfaces, is a comparison with the data
`(obj, map, μ, u)` on decorated surfaces: it is natural for the bordisms in which only `r` occurs,
seen as bordisms with the empty ribbon graph and the same weight, carries the isomorphisms of
disjoint unions to `μ` and those of empty surfaces to `u`. -/
def IsBulkComparison (app : ∀ S : DefectSurface D, S.IsBulk r → (Zd.obj S ≅ obj (S.plain C))) :
    Prop :=
  (∀ {S T : DefectSurface D} (hS : S.IsBulk r) (hT : T.IsBulk r)
      (M : DefectCobordism S T), (∀ s x, M.shape.complex.label s = some x → x = ⟨3, r⟩) →
      (∃ G : CobordismGraph (S := S.plain C) (S' := T.plain C) M.toBordismB,
        G.figure = (∅, ∅)) ∧
      ∀ G : CobordismGraph (S := S.plain C) (S' := T.plain C) M.toBordismB, G.figure = (∅, ∅) →
        Zd.map M ≫ (app T hT).hom =
          (app S hS).hom ≫ map (S := S.plain C) (T := T.plain C) ⟨M.toBordismB, G, M.weight⟩) ∧
  (∀ {S T U : DefectSurface D} (h : DefectSurface.IsSum S T U) (hS : S.IsBulk r)
      (hT : T.IsBulk r) (hU : U.IsBulk r) (e : U.plain C = (S.plain C).sum (T.plain C)),
      (Zd.μ h).hom ≫ (app U hU).hom ≫ eqToHom (congrArg obj e) =
        ((app S hS).hom ⊗ₘ (app T hT).hom) ≫ (μ (S.plain C) (T.plain C)).hom) ∧
  ∀ {U : DefectSurface D} (h : DefectSurface.IsEmptySurface U) (hU : U.IsBulk r)
      (e : U.plain C = DecoratedSurface.empty),
      (Zd.ε h).hom ≫ (app U hU).hom ≫ eqToHom (congrArg obj e) = u.hom

/-- The map `Φ : F × ℝ → M` **parametrises the walls** of `M`: it is a thickening of the oriented
surface `F`, connected or not, whose middle is the union of the strata of dimension two, and there
it carries some triangulation of `F` to theirs with the same signs.

The graphs of walls are drawn on smoothly embedded surfaces, so the walls are asked to be such; the
orientation is that of the strata, and the second coordinate is the normal. -/
def IsEvaluatedByGraphs.IsWallParametrisation {S T : DefectSurface D} (M : DefectCobordism S T)
    (F : BordismB.ClosedOrientedManifold 2) (Φ : F.carrier × ℝ → M.toBordismB.carrier) : Prop :=
  IsThickening M.toBordismB.orientation Φ ∧
    ∃ (T₀ : TriangulationB F.carrier) (w : Fin T₀.numVertices → Fin M.triangulation.numVertices),
      TriangulationB.IsOfClass (𝓡 2) 1 T₀ ∧ Function.Injective w ∧
      (∀ t, t ∈ T₀.faces ↔ t.Nonempty ∧
        ∃ x, M.shape.complex.label (t.image fun a => M.vertex (w a)) = some ⟨2, x⟩) ∧
      (∀ s x, M.shape.complex.label s = some ⟨2, x⟩ →
        (s : Set ℕ) ⊆ Set.range fun a => M.vertex (w a)) ∧
      (∀ (y : ↥(⋃ s ∈ T₀.faces, AbstractSimplicialComplex.closedFace s))
        (z : ↥(⋃ s ∈ M.triangulation.faces, AbstractSimplicialComplex.closedFace s)),
        (∀ a, (z : Fin M.triangulation.numVertices → ℝ) (w a) =
          (y : Fin T₀.numVertices → ℝ) a) →
        Φ (T₀.toHomeomorph y, 0) = M.triangulation.toHomeomorph z) ∧
      ∀ a : Fin 3 → Fin T₀.numVertices, StrictMono (fun j => M.vertex (w (a j))) →
        Finset.univ.image a ∈ T₀.faces →
          HasSimplexSign T₀ F.orientation a
            (M.shape.complex.orient (Finset.univ.image fun j => M.vertex (w (a j))))

/-- A wall with the label `x` is **invisible** to the theory: it lies between regions of one label
`r`, and its presence is that of no wall at all: deleting a closed wall with this label, so that the
regions beside it merge, changes the value of no defect bordism. In the defect theory of
`DefectTQFT.RTDefect.exists_rtDefectTheory_proved` the wall labelled by the tensor unit, as an
algebra, is invisible.

See more: fsv-bicategories-boundary-conditions p.7
See more: kmrs-domain-walls-between p.3
Convention: interior walls without lines, as in the result's (iii), so no law for walls with lines or ends; one at a time, in any bordism where its deletion leaves one of the same surfaces; the regions that merge may be one; equal weights, up to equivalence; a wall between different regions is never invisible. -/
def IsInvisibleWall (x : D.Label 2) : Prop :=
  LeadsBetween x r r ∧
    ∀ (S T : DefectSurface D) (M M' : DefectCobordism S T),
      IsWallDeletion M.shape M'.shape x r → M.weight = M'.weight → Zd.map M = Zd.map M'

/-- Where a wall `x`, from regions of label `r` to a slab of label `q`, and a wall `y`, from the
slab to regions of label `r'`, are parallel, one wall `z` can replace them, and this multiplies the
value of the defect bordism by `c` to the power of the Euler characteristic of the wall. -/
def HasFusionFactor (x y z : D.Label 2) (q : D.Label 3) (c : k) (r' : D.Label 3) : Prop :=
  ∀ (S T : DefectSurface D) (M M' : DefectCobordism S T) (χ : ℤ),
    IsSlabReplacement M.shape M'.shape x y z r q χ r' → M.weight = M'.weight →
      Zd.map M' = c ^ χ • Zd.map M

/-- **Fusion of walls**: walls `x` from regions of label `r` to regions of label `q` and walls `y`
from these to regions of label `r'` fuse to walls `z` from `r` to `r'`.  Such walls exist between
the regions of any two ribbon equivalent categories: one there and one back fuse, in both orders, to
the invisible wall (theorem `DefectTQFT.RTDefect.exists_rtDefectTheory_proved`).  Where a wall `x`
and a wall `y` are parallel, with a slab of label `q` between them, one wall `z` can replace them.
This multiplies the value of the defect bordism by `c` to the power `χ`, the Euler characteristic of
the wall: with `z` it is `c ^ χ` times the value with `x` and `y`, which is `(c⁻¹) ^ χ` times that
with `z`, as `c` is not zero.  The label `r'` is `r` unless it is named, as for walls that enclose a
slab in one region.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.1
Convention: replacing `x`, `y` by `z` multiplies the value by `c^χ`, as in the result's (v): `Z(z) = c^χ Z(x, y)`, `c ≠ 0`; x: r→q, y: q→r', z: r→r' are asserted, r' = r by default; closed connected walls without lines around a product slab, first normal in, second out, z oriented as the first; equal weights. -/
def IsWallFusion (x y z : D.Label 2) (q : D.Label 3) (c : k) (r' : D.Label 3 := r) : Prop :=
  ((LeadsBetween x r q ∧ LeadsBetween y q r' ∧ LeadsBetween z r r') ∧ c ≠ 0) ∧
    HasFusionFactor Zd r x y z q c r'

open IsEvaluatedByGraphs (IsWallGraph IsWallParametrisation) in
/-- The law of graphs for the family `app`: in a bordism with regions of label `r` and walls of
label `x`, closed, without lines and smoothly parametrised, every `C¹` triangulation of the walls
has an `A`-coloured graph dual to it, and the value of the bordism is that of the graph under `map`.

The front of the graph is the side that the normal points to; at a triangle with two ribbons in,
the product, the edge from its middle to its last vertex gives the first factor. -/
def EvaluatesWallsByGraphs
    (app : ∀ S : DefectSurface D, S.IsBulk r → (Zd.obj S ≅ obj (S.plain C))) (A : C)
    [FrobeniusObj A] (x : D.Label 2) : Prop :=
  ∀ (S T : DefectSurface D) (hS : S.IsBulk r) (hT : T.IsBulk r) (M : DefectCobordism S T),
    (∀ s y, M.shape.complex.label s = some y → y = ⟨2, x⟩ ∨ y = ⟨3, r⟩) →
    ∀ (F : BordismB.ClosedOrientedManifold 2) (Φ : F.carrier × ℝ → M.toBordismB.carrier),
      IsWallParametrisation M F Φ →
      ∀ T' : TriangulationB F.carrier, TriangulationB.IsOfClass (𝓡 2) 1 T' →
        (∃ G : CobordismGraph (S := S.plain C) (S' := T.plain C) M.toBordismB,
          IsWallGraph A M.toBordismB.orientation Φ T' G.figure) ∧
        ∀ G : CobordismGraph (S := S.plain C) (S' := T.plain C) M.toBordismB,
          IsWallGraph A M.toBordismB.orientation Φ T' G.figure →
          Zd.map M ≫ (app T hT).hom =
            (app S hS).hom ≫ map (S := S.plain C) (T := T.plain C) ⟨M.toBordismB, G, M.weight⟩

section ReshetikhinTuraev

variable [BraidedCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {d : k}

/-- **Agreement with the Reshetikhin–Turaev theory of a region**: the defect theory `Zd` agrees
with the Reshetikhin–Turaev theory `Z` of `(C, θ, d)` where only the region label `r` occurs.
That is, there are isomorphisms from the spaces of surfaces of that label alone to those of `Z` on
the same extended surfaces, natural for the bordisms in which only `r` occurs, seen as bordisms
with the empty ribbon graph and the same weight, and compatible with the monoidal structures.
Such isomorphisms for all labels of regions make `Zd` a defect extension of these theories. The
defect theory of `DefectTQFT.RTDefect.exists_rtDefectTheory_proved` agrees in this way with the
theories of all its regions.

See more: crs-orbifolds-reshetikhin-turaev p.13
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.44
Convention: Definition 4.1 for one region label `r`, with its isomorphism, a monoidal natural one, as data; asked on surfaces and bordisms without strata below the top, as the result's (i) words it; any defect data with a region label `r`: in the source, those whose labels come from a single category. -/
def BulkIdentification (Zd : DefectTheory k D) (Z : RTTheory k θ d) (r : D.Label 3) :=
  { app : ∀ S : DefectSurface D, S.IsBulk r → (Zd.obj S ≅ Z.obj (S.plain C)) //
    IsBulkComparison Zd Z.obj Z.map Z.μ Z.unit r app }

/-- **Evaluation by graphs of `A`**, a Δ-separable symmetric Frobenius algebra in the category of a
region, of the walls of a label `x` that leads from regions of label `r` to regions of label `r`.
In a bordism with such regions and any number of these walls, closed, without lines and smoothly
parametrised, every `C¹` triangulation of the walls has a graph of `A` dual to it, and the value of
the bordism is that of this graph in the Reshetikhin–Turaev theory `Z` of the region.

For every modular category there are theories with such walls for all Δ-separable symmetric
Frobenius algebras, and for no others: `DefectTQFT.RTDefect.exists_isEvaluatedByGraphs_iff`.

See more: crs-orbifolds-reshetikhin-turaev p.13
See more: kmrs-domain-walls-between p.14
Convention: for the walls of any label `x` with these sides; the source's label is `A` itself; graphs dual to any `C¹` triangulation with ordered vertices; walls closed, without lines, as the result's (iv) asks, smoothly parametrised; values compared by `η`; ribbons lie in the wall, front to its normal. -/
def IsEvaluatedByGraphs {Zd : DefectTheory k D} {Z : RTTheory k θ d} {r : D.Label 3}
    (η : BulkIdentification Zd Z r) (A : C) [FrobeniusObj A]
    (x : {x : D.Label 2 // LeadsBetween x r r}) : Prop :=
  (∃ h : IsTwist θ, letI := twistPivotal θ h; IsDeltaSeparableSymmetric A) ∧
    EvaluatesWallsByGraphs Zd Z.obj Z.map r η.val A x

end ReshetikhinTuraev

end DefectTQFT.RTDefect

end
