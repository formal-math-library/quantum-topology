/-
Modular functors.
-/
import Canon.Lemmas.Bordism.LabeledOperations
import Canon.Lemmas.Bordism.MarkedSphere
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Modular functors

A modular functor, in the sense of Walker and of Andersen and Ueno, gives a finite-dimensional
complex vector space to each closed oriented surface with marked points which carry labels from
a finite set with an involution, and a linear map to each morphism of such surfaces.  Disjoint
unions go to tensor products; when a surface is glued at two of its marked points, the space of
the glued surface is the direct sum, over the labels `μ`, of the spaces of the surface with the
labels `μ` and `μ̂` at the two points; and the spaces of the empty surface and of the spheres
with one and with two marked points are prescribed.

A modular functor may carry two further structures.  A duality pairs the space of each labelled
marked surface perfectly with the space of its orientation reversal with the dual labels.  A
unitary structure gives each space a Hermitian inner product for which the morphisms act
unitarily.  Both are compatible with disjoint unions and glueings, and a unitary structure on a
modular functor with duality is compatible with the duality: a square of identifications of the
spaces with their duals commutes.

## Main definitions

* `BordismB.ModularFunctor Λ`: the modular functors based on the label set `Λ`.
* `BordismB.ModularFunctor.Duality V`: the duality pairings on the modular functor `V`; a
  modular functor with duality is a modular functor together with such pairings.
* `BordismB.ModularFunctor.Unitary V D`: the unitary structures on the modular functor `V`,
  taken without a duality (`D = none`) or with one (`D = some D'`).

The operations on labelled marked surfaces which the axioms use are in
`Canon.Lemmas.Bordism.LabeledOperations`.
-/

open CategoryTheory
open ModularFunctor (LabelSet)
open scoped Manifold ContDiff TensorProduct DirectSum

noncomputable section

namespace BordismB

open MarkedSurface

/-- A **modular functor** based on the label set `Λ`, a finite set with an involution
`μ ↦ μ̂` and a distinguished label `0` fixed by it: a functor `V` from the category of
`Λ`-labelled marked surfaces to the finite-dimensional complex vector spaces, with the data and
the properties MF1 to MF5.

* MF1, disjoint union.  For two labelled marked surfaces `X`, `Y` an isomorphism `unionIso X Y`
  from `V(X ⊔ Y)` onto `V(X) ⊗ V(Y)` is given, natural in the two surfaces (`unionIso_map`): a
  morphism `f ⊔ g` acts as `V(f) ⊗ V(g)`; and these isomorphisms are associative: for three
  labelled marked surfaces the two ways to split `V((X ⊔ Y) ⊔ Z)` and `V(X ⊔ (Y ⊔ Z))` into
  `V(X) ⊗ (V(Y) ⊗ V(Z))` agree through the map which `V` gives to the morphism moving the
  brackets.
* MF2, glueing.  Let `S'` be the glueing of the marked surface `S` at the ordered pair `(p, q)`
  of its marked points with respect to a glueing map `c`, exhibited by glueing data `G`, and let
  `l` label the marked points of `S'`, which are the other marked points of `S`.  An isomorphism
  `glueIso G l`, the glueing isomorphism, from `V(S', l)` onto the direct sum over the labels
  `μ` of the spaces `V(S, μ, μ̂, l)` is given, where `(μ, μ̂, l)` labels `p` by `μ`, `q` by `μ̂`
  and the other points by `l`; its inverse is the factorization isomorphism.  The glueing
  isomorphisms respect the glueing of morphisms (`glueIso_map`): a morphism glued from
  morphisms of the surfaces with the labels `(μ, μ̂, l)` acts summand by summand.  They do not
  depend on the glueing map (`glueIso_glueingMap`): for the glueings of `S` at `(p, q)` with
  respect to two glueing maps, the two isomorphisms agree through the map of a morphism of the
  glued surfaces which is glued from the identity of `S`.  They respect disjoint unions
  (`glueIso_sum_left`, `glueIso_sum_right`): on a disjoint union of which one surface is
  glued, the glueing isomorphism is the one of that surface tensored with the identity.  They
  are associative (`glueIso_comm`): for two glueings at disjoint pairs of points, carried out
  in either order, the two decompositions of the space of the twice glued surface agree.
* MF3, empty surface.  The space of a labelled marked surface whose surface is empty has
  dimension `1`.
* MF4, sphere with one marked point.  For the sphere `S²` with one marked point, a ray at it
  and the zero Lagrangian subgroup, the space has dimension `1` when the label of the point is
  `0` and dimension `0` otherwise.
* MF5, sphere with two marked points.  For the sphere `S²` with two marked points, rays at
  them and the zero Lagrangian subgroup, with the labels `λ` at the first point and `μ` at the
  second, the space has dimension `1` when `λ = μ̂` and dimension `0` otherwise.

See more: andersen-ueno-rt-from-cft p.6
See more: andersen-ueno-rt-from-cft p.7
See more: andersen-ueno-rt-from-cft p.6
See more: andersen-ueno-rt-from-cft p.7
Convention: glueings in relation form (`BordismB.MarkedSurface.Glueing`): an isomorphism is given for every marked surface with glueing data; labellings which agree point by point are compared through the map of the identity morphism; the sphere is the unit sphere of `ℝ³`, with any marked points and rays. -/
structure ModularFunctor (Λ : Type) [LabelSet Λ] [Finite Λ] extends
    Labeled Λ ⥤ FGModuleCat.{0} ℂ where
  /-- MF1: the isomorphism from the space of a disjoint union onto the tensor product of the
  spaces of the two surfaces. -/
  unionIso (X Y : Labeled Λ) : obj (X.sum Y) ≃ₗ[ℂ] obj X ⊗[ℂ] obj Y
  /-- MF1: the isomorphisms of disjoint unions are natural: the disjoint union of two morphisms
  `f` and `g` acts as the tensor product of their maps. -/
  unionIso_map {X X' Y Y' : Labeled Λ} (f : X ⟶ X') (g : Y ⟶ Y') (h : X.sum Y ⟶ X'.sum Y')
    (hh : h.toMorphism = Morphism.sum f.toMorphism g.toMorphism) (x : obj (X.sum Y)) :
    unionIso X' Y' (map h x) =
      TensorProduct.map (map f).hom.hom (map g).hom.hom (unionIso X Y x)
  /-- MF1: the isomorphisms of disjoint unions are associative. -/
  unionIso_assoc (X Y Z : Labeled Λ) (x : obj ((X.sum Y).sum Z)) :
    TensorProduct.assoc ℂ (obj X) (obj Y) (obj Z)
        (TensorProduct.map (unionIso X Y).toLinearMap LinearMap.id (unionIso (X.sum Y) Z x)) =
      TensorProduct.map LinearMap.id (unionIso Y Z).toLinearMap
        (unionIso X (Y.sum Z) (map (Labeled.sumAssoc X Y Z) x))
  /-- MF2: the glueing isomorphism, from the space of the glued surface onto the direct sum
  over the labels `μ` of the spaces of the surface with the labels `(μ, μ̂, l)`. -/
  glueIso {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') (l : S'.points → Λ) :
    obj (Labeled.mk S' l) ≃ₗ[ℂ] ⨁ μ : Λ, obj (Labeled.mk S (G.label l μ))
  /-- MF2: the glueing isomorphisms respect the glueing of morphisms: a morphism `f'` of the
  glued surfaces which is glued from the morphisms `f μ` acts on the summand of `μ` as
  `f μ`. -/
  glueIso_map {S S' T T' : MarkedSurface} {p q : S.points} {p₂ q₂ : T.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    {c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : T.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q₂ : T.surface.carrier))}
    (G : S.Glueing p q c S') (G₂ : T.Glueing p₂ q₂ c₂ T') (l : S'.points → Λ)
    (l₂ : T'.points → Λ) (f' : Labeled.mk S' l ⟶ Labeled.mk T' l₂)
    (f : ∀ μ, Labeled.mk S (G.label l μ) ⟶ Labeled.mk T (G₂.label l₂ μ))
    (hf : ∀ μ, G.IsGluedMorphism G₂ (f μ).toMorphism f'.toMorphism)
    (x : obj (Labeled.mk S' l)) (μ : Λ) :
    glueIso G₂ l₂ (map f' x) μ = map (f μ) (glueIso G l x μ)
  /-- MF2: the glueing isomorphism does not depend on the glueing map: for glueing data `G`,
  `G₂` of `S` at `(p, q)` with respect to two glueing maps `c`, `c₂` and a morphism `f'` of the
  glued surfaces which is glued from the identity of `S`, the glueing isomorphisms of `G` and
  of `G₂` agree through the map of `f'`. -/
  glueIso_glueingMap {S S' S'' : MarkedSurface} {p q : S.points}
    {c c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') (G₂ : S.Glueing p q c₂ S'') (l : S'.points → Λ)
    (l₂ : S''.points → Λ) (f' : Labeled.mk S' l ⟶ Labeled.mk S'' l₂)
    (ι : ∀ μ, Labeled.mk S (G.label l μ) ⟶ Labeled.mk S (G₂.label l₂ μ))
    (hι : ∀ μ, (ι μ).toMorphism = Morphism.id S)
    (hf : G.IsGluedMorphism G₂ (Morphism.id S) f'.toMorphism)
    (x : obj (Labeled.mk S' l)) (μ : Λ) :
    glueIso G₂ l₂ (map f' x) μ = map (ι μ) (glueIso G l x μ)
  /-- MF2: the glueing isomorphisms respect disjoint unions, the glued surface first: for
  glueing data `G'` of `S ⊔ T` onto `S' ⊔ T` which are `G` on `S` and the identity on `T`, the
  glueing isomorphism of `G'` is the one of `G` tensored with the identity of `V(T)`. -/
  glueIso_sum_left {S S' T : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    {c' : Module.RaySpace (TangentSpace (𝓡 2) (S.sumInl T p : (S.union T).surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (S.sumInl T q : (S.union T).surface.carrier))}
    (G : S.Glueing p q c S')
    (G' : (S.union T).Glueing (S.sumInl T p) (S.sumInl T q) c' (S'.union T)) (l : S'.points → Λ)
    (m : T.points → Λ)
    (ι : ∀ μ, Labeled.mk (S.union T) (G'.label ((Labeled.mk S' l).sum (Labeled.mk T m)).label μ) ⟶
      (Labeled.mk S (G.label l μ)).sum (Labeled.mk T m))
    (hι : ∀ μ, (ι μ).toMorphism = Morphism.id (S.union T))
    (hG : ∀ y, G'.collapse y = Sum.map G.collapse id y)
    (x : obj ((Labeled.mk S' l).sum (Labeled.mk T m))) (μ : Λ) :
    unionIso (Labeled.mk S (G.label l μ)) (Labeled.mk T m)
        (map (ι μ) (glueIso G' _ x μ)) =
      TensorProduct.map
        (DirectSum.component ℂ Λ (fun μ => obj (Labeled.mk S (G.label l μ))) μ ∘ₗ
          (glueIso G l).toLinearMap)
        LinearMap.id (unionIso (Labeled.mk S' l) (Labeled.mk T m) x)
  /-- MF2: the glueing isomorphisms respect disjoint unions, the glued surface second: for
  glueing data `G'` of `T ⊔ S` onto `T ⊔ S'` which are the identity on `T` and `G` on `S`, the
  glueing isomorphism of `G'` is the identity of `V(T)` tensored with the one of `G`. -/
  glueIso_sum_right {S S' T : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    {c' : Module.RaySpace (TangentSpace (𝓡 2) (T.sumInr S p : (T.union S).surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (T.sumInr S q : (T.union S).surface.carrier))}
    (G : S.Glueing p q c S')
    (G' : (T.union S).Glueing (T.sumInr S p) (T.sumInr S q) c' (T.union S')) (l : S'.points → Λ)
    (m : T.points → Λ)
    (ι : ∀ μ, Labeled.mk (T.union S) (G'.label ((Labeled.mk T m).sum (Labeled.mk S' l)).label μ) ⟶
      (Labeled.mk T m).sum (Labeled.mk S (G.label l μ)))
    (hι : ∀ μ, (ι μ).toMorphism = Morphism.id (T.union S))
    (hG : ∀ y, G'.collapse y = Sum.map id G.collapse y)
    (x : obj ((Labeled.mk T m).sum (Labeled.mk S' l))) (μ : Λ) :
    unionIso (Labeled.mk T m) (Labeled.mk S (G.label l μ))
        (map (ι μ) (glueIso G' _ x μ)) =
      TensorProduct.map LinearMap.id
        (DirectSum.component ℂ Λ (fun μ => obj (Labeled.mk S (G.label l μ))) μ ∘ₗ
          (glueIso G l).toLinearMap)
        (unionIso (Labeled.mk T m) (Labeled.mk S' l) x)
  /-- MF2: the glueing isomorphisms are associative: when `S` is glued at `(p, q)` and then at
  the points over `(a, b)`, or at `(a, b)` and then at the points over `(p, q)`, with the same
  twice glued surface and the same collapse onto `S` off the seams, the two decompositions of
  its space into the spaces of `S` with the labels `μ`, `μ̂` at `p`, `q` and `ν`, `ν̂` at `a`,
  `b` agree. -/
  glueIso_comm {S S₁ S₂ S₁₂ : MarkedSurface} {p q a b : S.points} {a₁ b₁ : S₁.points}
    {p₂ q₂ : S₂.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    {d : Module.RaySpace (TangentSpace (𝓡 2) (a : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (b : S.surface.carrier))}
    {d₁ : Module.RaySpace (TangentSpace (𝓡 2) (a₁ : S₁.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (b₁ : S₁.surface.carrier))}
    {c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : S₂.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q₂ : S₂.surface.carrier))}
    (G₁ : S.Glueing p q c S₁) (G₁₂ : S₁.Glueing a₁ b₁ d₁ S₁₂) (G₂ : S.Glueing a b d S₂)
    (G₂₁ : S₂.Glueing p₂ q₂ c₂ S₁₂) (l : S₁₂.points → Λ)
    (ι : ∀ μ ν, Labeled.mk S (G₁.label (G₁₂.label l ν) μ) ⟶
      Labeled.mk S (G₂.label (G₂₁.label l μ) ν))
    (hι : ∀ μ ν, (ι μ ν).toMorphism = Morphism.id S)
    (ha : G₁.collapse a₁ = a) (hb : G₁.collapse b₁ = b) (hp : G₂.collapse p₂ = p)
    (hq : G₂.collapse q₂ = q)
    (hG : ∀ y ∉ Set.range G₁₂.seam, G₁₂.collapse y ∉ Set.range G₁.seam →
      G₁.collapse (G₁₂.collapse y) = G₂.collapse (G₂₁.collapse y))
    (x : obj (Labeled.mk S₁₂ l)) (μ ν : Λ) :
    map (ι μ ν) (glueIso G₁ (G₁₂.label l ν) (glueIso G₁₂ l x ν) μ) =
      glueIso G₂ (G₂₁.label l μ) (glueIso G₂₁ l x μ) ν
  /-- MF3: the space of the empty surface has dimension `1`. -/
  finrank_empty (X : Labeled Λ) (hX : IsEmpty X.toMarkedSurface.surface.carrier) :
    Module.finrank ℂ (obj X) = 1
  /-- MF4: the space of the sphere with one marked point `x` has dimension `1` when the label
  of `x` is `0`, and dimension `0` otherwise. -/
  finrank_sphere_one (P : Finset (ClosedOrientedManifold.sphere 2).carrier)
    (r : ∀ x : P, Module.RaySpace
      (TangentSpace (𝓡 2) (x : (ClosedOrientedManifold.sphere 2).carrier)))
    (l : P → Λ) (x : P) (hx : ∀ z : P, z = x) :
    (l x = LabelSet.one → Module.finrank ℂ (obj (Labeled.mk (markedSphere P r) l)) = 1) ∧
      (l x ≠ LabelSet.one → Module.finrank ℂ (obj (Labeled.mk (markedSphere P r) l)) = 0)
  /-- MF5: the space of the sphere with two marked points `x`, `y` has dimension `1` when the
  label of `x` is the dual of the label of `y`, and dimension `0` otherwise. -/
  finrank_sphere_two (P : Finset (ClosedOrientedManifold.sphere 2).carrier)
    (r : ∀ x : P, Module.RaySpace
      (TangentSpace (𝓡 2) (x : (ClosedOrientedManifold.sphere 2).carrier)))
    (l : P → Λ) (x y : P) (hxy : x ≠ y) (h : ∀ z : P, z = x ∨ z = y) :
    (l x = LabelSet.dual (l y) →
        Module.finrank ℂ (obj (Labeled.mk (markedSphere P r) l)) = 1) ∧
      (l x ≠ LabelSet.dual (l y) →
        Module.finrank ℂ (obj (Labeled.mk (markedSphere P r) l)) = 0)

/-- A **duality** on the modular functor `V` based on the label set `Λ`: the data by which `V`
satisfies the duality axiom MF-D, the orientation reversal axiom, so that `V` with these data
is a modular functor with duality.  Write `−Σ` for the orientation reversal of a marked surface
`Σ` and `λ̂` for the labelling of `−Σ` by the duals of the labels of `λ`.  For every labelled
marked surface `(Σ, λ)` a pairing

`⟨·,·⟩ : V(Σ, λ) ⊗ V(−Σ, λ̂) → ℂ`

is given.  Each pairing is perfect: it induces isomorphisms `V(Σ, λ) ≅ V(−Σ, λ̂)*` and
`V(−Σ, λ̂) ≅ V(Σ, λ)*`.  The pairings are natural (`pairing_map`): a morphism `f` and its
orientation reversal `-f` preserve them, so that `V` takes orientation reversal to the passage
to the dual space on morphisms as well.  The pairings are compatible

* with orientation reversal (`pairing_reverse`): the pairing of `(−Σ, λ̂)` is the pairing of
  `(Σ, λ)` with its two arguments exchanged, so that the isomorphism `V(−Σ, λ̂) ≅ V(Σ, λ)*` of
  the one is the adjoint of the isomorphism `V(Σ, λ) ≅ V(−Σ, λ̂)*` of the other;
* with disjoint unions (`pairing_sum`): on pure tensors, the pairing of a disjoint union is the
  product of the pairings of the two surfaces;
* with glueings (`pairing_glue`): through the glueing isomorphisms of a glued surface and of
  its orientation reversal, the pairing is the sum over the labels `μ` of the pairings of the
  summands `V(Σ, μ, μ̂, λ)` and `V(−Σ, μ̂, μ, λ̂)`.

See more: andersen-ueno-rt-from-cft p.7
See more: andersen-ueno-rt-from-cft p.2
See more: andersen-ueno-rt-from-cft p.7
See more: andersen-ueno-rt-from-cft p.2
Convention: the induced isomorphisms are `x ↦ ⟨x, ·⟩` for `(Σ, λ)` and for `(−Σ, λ̂)`, adjoint when `⟨y, x⟩ = ⟨x, y⟩`; `−(−Σ)` and `Σ`, `−Σ₁ ⊔ −Σ₂` and `−(Σ₁ ⊔ Σ₂)`, and labellings equal point by point, are compared through the identity morphisms; a reversed glueing has the same collapse. -/
structure ModularFunctor.Duality {Λ : Type} [LabelSet Λ] [Finite Λ] (V : ModularFunctor Λ) where
  /-- The pairing `⟨·,·⟩ : V(Σ, λ) ⊗ V(−Σ, λ̂) → ℂ`. -/
  pairing (X : Labeled Λ) : V.obj X →ₗ[ℂ] V.obj X.reverse →ₗ[ℂ] ℂ
  /-- The pairings induce isomorphisms `V(Σ, λ) ≅ V(−Σ, λ̂)*` and `V(−Σ, λ̂) ≅ V(Σ, λ)*`. -/
  isPerfPair (X : Labeled Λ) : (pairing X).IsPerfPair
  /-- The pairings are natural: a morphism `f` and its orientation reversal `f'`, the morphism
  `-f` of the reversed surfaces, preserve the pairings. -/
  pairing_map {X Y : Labeled Λ} (f : X ⟶ Y) (f' : X.reverse ⟶ Y.reverse)
    (hf : f'.toMorphism = f.toMorphism.reverse) (x : V.obj X) (y : V.obj X.reverse) :
    pairing Y (V.map f x) (V.map f' y) = pairing X x y
  /-- Compatibility with orientation reversal: the pairing of the orientation reversal of `X`
  is the pairing of `X` with its arguments exchanged. -/
  pairing_reverse (X : Labeled Λ) (x : V.obj X) (y : V.obj X.reverse) :
    pairing X.reverse y (V.map X.reverseReverse x) = pairing X x y
  /-- Compatibility with disjoint unions: the pairing of `X ⊔ Y` is the product of the
  pairings of `X` and of `Y`. -/
  pairing_sum (X Y : Labeled Λ) (x₁ : V.obj X) (x₂ : V.obj Y)
    (y₁ : V.obj X.reverse) (y₂ : V.obj Y.reverse) :
    pairing (X.sum Y) ((V.unionIso X Y).symm (x₁ ⊗ₜ x₂))
        (V.map (X.reverseSum Y) ((V.unionIso X.reverse Y.reverse).symm (y₁ ⊗ₜ y₂))) =
      pairing X x₁ y₁ * pairing Y x₂ y₂
  /-- Compatibility with glueings: for glueing data `G` of `S` onto `S'` and glueing data `G'`
  of the orientation reversals with the same collapse, the pairing of the glued surface is the
  sum over the labels `μ` of the pairings of the summand of `μ` with the summand of `μ̂`. -/
  pairing_glue {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    {c' : Module.RaySpace (TangentSpace (𝓡 2) (S.reversePoint p : S.opposite.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (S.reversePoint q : S.opposite.surface.carrier))}
    (G : S.Glueing p q c S')
    (G' : S.opposite.Glueing (S.reversePoint p) (S.reversePoint q) c' S'.opposite)
    (l : S'.points → Λ)
    (ι : ∀ μ, Labeled.mk S.opposite (G'.label (Labeled.mk S' l).reverse.label (LabelSet.dual μ)) ⟶
      (Labeled.mk S (G.label l μ)).reverse)
    (hι : ∀ μ, (ι μ).toMorphism = Morphism.id S.opposite) (hG : ∀ y, G'.collapse y = G.collapse y)
    (x : V.obj (Labeled.mk S' l)) (y : V.obj (Labeled.mk S' l).reverse) :
    pairing (Labeled.mk S' l) x y =
      ∑ᶠ μ : Λ, pairing (Labeled.mk S (G.label l μ)) (V.glueIso G l x μ)
        (V.map (ι μ) (V.glueIso G' _ y (LabelSet.dual μ)))

/-- A **unitary structure** on the modular functor `V` based on the label set `Λ`, taken with
the duality `D'` when `D = some D'` and without a duality when `D = none`: the data by which `V`
satisfies the unitarity axiom MF-U.

1. For every labelled marked surface `(Σ, λ)` the space `V(Σ, λ)` carries a Hermitian inner
   product `(·,·)`, given as the core of an inner product space over `ℂ`.
2. Morphisms act unitarily (`inner_map`): the linear map of a morphism of labelled marked
   surfaces preserves the inner products.
3. Compatibility with disjoint unions (`inner_sum`): on pure tensors, the inner product of a
   disjoint union is the product of the inner products of the two surfaces.
4. Compatibility with glueings (`inner_glue`): through the glueing isomorphism, the inner
   product of the glued surface is the sum over the labels `μ` of the inner products of the
   summands `V(Σ, μ, μ̂, λ)`.
5. Compatibility with duality (`compatible`), a condition only when `V` is taken with a
   duality, with pairings `⟨·,·⟩ : V(Σ, λ) ⊗ V(−Σ, λ̂) → ℂ`: for every labelled marked surface
   `(Σ, λ)` the square

   `V(Σ, λ) → V(−Σ, λ̂)*`, `V(Σ, λ) → V(Σ, λ)*`, `V(−Σ, λ̂)* → V(−Σ, λ̂)`, `V(Σ, λ)* → V(−Σ, λ̂)`

   commutes, `R⁻¹ ∘ D = E ∘ R` as conjugate-linear maps from `V(Σ, λ)` to `V(−Σ, λ̂)`.  Here
   `R : V(X) → V(X)*` is the conjugate-linear bijection `v ↦ (·, v)` of the inner product of a
   labelled marked surface `X`, the top arrow `D` is `v ↦ ⟨v, ·⟩`, and the bottom arrow `E` is
   the inverse of `w ↦ ⟨·, w⟩`.  In terms of vectors: when `w` in `V(−Σ, λ̂)` is the image
   `E (R v)` of `v`, that is `⟨u, w⟩ = (u, v)` for all `u` in `V(Σ, λ)`, then `D v = R w`, that
   is `⟨v, t⟩ = (t, w)` for all `t` in `V(−Σ, λ̂)`.

See more: andersen-ueno-rt-from-cft p.7
See more: andersen-ueno-rt-from-cft p.7
Convention: inner products are Mathlib's `InnerProductSpace.Core`, conjugate-linear in the first argument; the source's `(x, y)` is `inner y x`; the isomorphisms of MF1 and MF2 are asked to be unitary; the square has the arrows of the entry and is stated on vectors; the duality is an optional argument. -/
structure ModularFunctor.Unitary {Λ : Type} [LabelSet Λ] [Finite Λ] (V : ModularFunctor Λ)
    (D : Option V.Duality) where
  /-- The Hermitian inner product of `V(Σ, λ)`. -/
  core (X : Labeled Λ) : InnerProductSpace.Core ℂ (V.obj X)
  /-- Morphisms act unitarily: the map of a morphism preserves the inner products. -/
  inner_map {X Y : Labeled Λ} (f : X ⟶ Y) (x y : V.obj X) :
    (core Y).inner (V.map f x) (V.map f y) = (core X).inner x y
  /-- Compatibility with disjoint unions: the inner product of `X ⊔ Y` is the product of the
  inner products of `X` and of `Y`. -/
  inner_sum (X Y : Labeled Λ) (x₁ y₁ : V.obj X) (x₂ y₂ : V.obj Y) :
    (core (X.sum Y)).inner ((V.unionIso X Y).symm (x₁ ⊗ₜ x₂))
        ((V.unionIso X Y).symm (y₁ ⊗ₜ y₂)) =
      (core X).inner x₁ y₁ * (core Y).inner x₂ y₂
  /-- Compatibility with glueings: the inner product of the glued surface is the sum over the
  labels `μ` of the inner products of the summands. -/
  inner_glue {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') (l : S'.points → Λ) (x y : V.obj (Labeled.mk S' l)) :
    (core (Labeled.mk S' l)).inner x y =
      ∑ᶠ μ : Λ, (core (Labeled.mk S (G.label l μ))).inner (V.glueIso G l x μ)
        (V.glueIso G l y μ)
  /-- Compatibility with duality: when `V` is taken with the duality `D'`, the square of the
  identifications of `V(Σ, λ)` and `V(−Σ, λ̂)` with their duals commutes: a vector `w` with
  `⟨u, w⟩ = (u, v)` for all `u` has `⟨v, t⟩ = (t, w)` for all `t`. -/
  compatible (D' : V.Duality) (hD : D' ∈ D) (X : Labeled Λ) (v : V.obj X) (w : V.obj X.reverse)
    (h : ∀ u : V.obj X, (core X).inner v u = D'.pairing X u w) (t : V.obj X.reverse) :
    D'.pairing X v t = (core X.reverse).inner w t

end BordismB
