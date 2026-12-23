/-
Spatial refinements of a diagram in the Burnside category.
-/
import Canon.BoxMap.Induced
import Canon.Burnside.Bicategory
import Canon.HomotopyCoherent.Diagram
import Canon.Lemmas.Burnside.LaxComp
import Mathlib.CategoryTheory.Bicategory.Functor.StrictlyUnitary
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete

/-!
# Spatial refinements

Let `F` be a strictly unitary lax 2-functor from a small category `C`, seen as a 2-category
with only identity 2-morphisms, to the Burnside category. A `k`-dimensional spatial refinement
of `F` is a homotopy coherent diagram of wedges of `k`-dimensional spheres, one sphere for
every element of `F u`, all of whose maps are disjoint box maps that refine the
correspondences of `F`. A box map is taken with the labelling of its boxes: the collections of
little boxes belong to the refinement, and they are compatible in the sense of (5.23) of the
source, so that where the diagram composes two maps, the boxes of the composite are labelled
through the structure 2-morphisms of `F`. A sequence with an identity morphism has the
collection of the sequence without it, and the empty sequence has the full boxes.

## Main definitions

* `Burnside.LittleBoxes F k`: the families of collections of little boxes, one family for
  every sequence of composable morphisms.
* `Burnside.SpatialRefinement F k`: a `k`-dimensional spatial refinement of `F`.
-/

universe v₁ u₁ u

open CategoryTheory

namespace Burnside

variable {C : Type u₁} [Category.{v₁} C]

/-- The sequence in which two consecutive morphisms `f` and `g` are composed has the same
composite. -/
theorem composePath_contract {w x y z z' : C} (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z)
    (q : Quiver.Path z z') :
    composePath ((p.cons (f ≫ g)).comp q) = composePath ((p.cons f).comp (g.toPath.comp q)) := by
  simp [composePath_comp]

/-- The composite of a sequence is the composite of the composites of its two parts. -/
theorem composePath_split {w x y z z' : C} (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z)
    (q : Quiver.Path z z') :
    composePath (p.cons f) ≫ composePath (g.toPath.comp q) =
      composePath ((p.cons f).comp (g.toPath.comp q)) :=
  (composePath_comp _ _).symm

/-- A sequence with an identity in first place has the same composite as the sequence without
it. -/
theorem composePath_id_first {x y : C} (q : Quiver.Path x y) :
    composePath q = composePath ((𝟙 x : x ⟶ x).toPath.comp q) := by
  simp [composePath_comp]

/-- A sequence with an identity between two parts has the same composite as the sequence
without it. -/
theorem composePath_id_middle {x y z : C} (p : Quiver.Path x y) (q : Quiver.Path y z) :
    composePath (p.comp q) = composePath (p.comp ((𝟙 y : y ⟶ y).toPath.comp q)) := by
  simp [composePath_comp]

/-- A sequence with an identity in last place has the same composite as the sequence without
it. -/
theorem composePath_id_last {x y : C} (p : Quiver.Path x y) :
    composePath p = composePath (p.cons (𝟙 y)) := by
  simp [composePath]

/-- The families of collections of little boxes for a diagram `F` in the Burnside category:
for every sequence `p` of `n` composable morphisms, a continuous map from the cube
`[0, 1]^(n - 1)` of parameters to the space of collections of `k`-dimensional little boxes
labelled by the correspondence `F` of the composite of `p`. -/
abbrev LittleBoxes (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}) (k : ℕ) :
    Type _ :=
  ∀ ⦃x y : C⦄ (p : Quiver.Path x y),
    C(Fin (p.length - 1) → unitInterval, BoxMap.Config k (F.map (composePath p).toLoc).source)

open HomotopyCoherentDiagram in
/-- A `k`-dimensional spatial refinement of a strictly unitary lax 2-functor `F` from a small
category `C` to the Burnside category: a homotopy coherent diagram on `C` whose space at `u`
is the wedge `⋁_{x ∈ F u} S^k` and whose maps, for every sequence `p` of composable morphisms
`f₁, …, fₙ`, form a family of disjoint box maps that refine the correspondence
`F (fₙ ∘ ⋯ ∘ f₁)`, induced by a continuous family, parametrised by `[0, 1]^(n - 1)`, of
collections of little boxes labelled by that correspondence.

The collections of little boxes belong to the refinement. They are compatible in the sense of
(5.23), which is asked here of all sequences: where the parameter between two consecutive
morphisms is `0`, the collection is the composite of the collections of the two parts of the
sequence, labelled through the structure 2-morphism of `F`; where it is `1`, it is the
collection of the sequence in which the two morphisms are composed. The parameter `tᵢ` sits
between `fᵢ` and `fᵢ₊₁`, as in (5.24). A sequence with an identity morphism has the
collection of the sequence without it, at the parameters at which the diagram takes the map of
that sequence, and the empty sequence has the full boxes, one for every element, labelled
through the unit 2-morphism of `F`.

Convention: in the last item the maps to E 'refining F(fₙ ∘ ⋯ ∘ f₁) ≅ F(fₙ) × ⋯ × F(f₁)' are data, labelled collections (p.44), and refining that isomorphism is read as (5.23), p.45, on all sequences; identities are removed as in Observation 4.12; the empty one has the full boxes.

See more: lawson-lipshitz-sarkar-burnside p.44
See more: lawson-lipshitz-sarkar-burnside p.45 -/
structure SpatialRefinement (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u})
    (k : ℕ) where
  /-- The homotopy coherent diagram of wedges of spheres. -/
  diagram : HomotopyCoherentDiagram (fun c : C => BoxMap.Wedge (F.obj ⟨c⟩).carrier k)
    fun _ => BoxMap.Wedge.base
  /-- The collections of little boxes of the sequences of composable morphisms. -/
  boxes : LittleBoxes F k
  /-- The maps of a sequence of composable morphisms are the disjoint box maps of its
  collections of little boxes. -/
  map_eq : ∀ {x y : C} (p : Quiver.Path x y) (t : Fin (p.length - 1) → unitInterval)
    (a : BoxMap.Wedge (F.obj ⟨x⟩).carrier k), diagram.map p (t, a) =
      BoxMap.induced (F.map (composePath p).toLoc).source (F.map (composePath p).toLoc).target
        (boxes p t) a
  /-- The empty sequence has the collection of the full boxes, one for every element, labelled
  by the identity correspondence through the unit 2-morphism of `F`, which is an equality
  because `F` is strictly unitary. -/
  boxes_nil : ∀ (x : C)
    (t : Fin ((Quiver.Path.nil : Quiver.Path x x).length - 1) → unitInterval),
    boxes (Quiver.Path.nil : Quiver.Path x x) t = relabel (F.mapId ⟨x⟩) (unitBox k (F.obj ⟨x⟩))
  /-- Where the parameter between two consecutive morphisms `f` and `g` of a sequence is `0`,
  the collection is the composite of the collections of the part that ends with `f` and of the
  part that begins with `g`, labelled through the structure 2-morphism of `F`. -/
  boxes_zero : ∀ {w x y z z' : C} (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z)
    (q : Quiver.Path z z') (t : ℕ → unitInterval), t p.length = 0 →
      boxes ((p.cons f).comp (g.toPath.comp q)) (fun j => t j) =
        relabel (compHom F (composePath (p.cons f)) (composePath (g.toPath.comp q))
            (composePath ((p.cons f).comp (g.toPath.comp q))) (composePath_split p f g q))
          (boxComp (boxes (g.toPath.comp q) fun j => t ((p.cons f).length + j))
            (boxes (p.cons f) fun j => t j))
  /-- Where the parameter between two consecutive morphisms `f` and `g` of a sequence is `1`,
  the collection is that of the sequence in which `f` and `g` are composed, without that
  parameter. -/
  boxes_one : ∀ {w x y z z' : C} (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z)
    (q : Quiver.Path z z') (t : ℕ → unitInterval), t p.length = 1 →
      boxes ((p.cons f).comp (g.toPath.comp q)) (fun j => t j) =
        relabel (castHom F (composePath_contract p f g q))
          (boxes ((p.cons (f ≫ g)).comp q) fun j => skip p.length t j)
  /-- The collection of a sequence with an identity in first place is that of the sequence
  without it, without the first parameter. -/
  boxes_id_first : ∀ {x y : C} (q : Quiver.Path x y) (t : ℕ → unitInterval),
    boxes ((𝟙 x : x ⟶ x).toPath.comp q) (fun j => t j) =
      relabel (castHom F (composePath_id_first q)) (boxes q fun j => skip 0 t j)
  /-- The collection of a sequence with an identity between two nonempty parts is that of the
  sequence without it, where the two parameters next to the identity are multiplied. -/
  boxes_id_middle : ∀ {x y z : C} (p : Quiver.Path x y) (q : Quiver.Path y z)
    (t : ℕ → unitInterval), p.length ≠ 0 → q.length ≠ 0 →
      boxes (p.comp ((𝟙 y : y ⟶ y).toPath.comp q)) (fun j => t j) =
        relabel (castHom F (composePath_id_middle p q))
          (boxes (p.comp q) fun j => merge (p.length - 1) t j)
  /-- The collection of a sequence with an identity in last place is that of the sequence
  without it, without the last parameter. -/
  boxes_id_last : ∀ {x y : C} (p : Quiver.Path x y) (t : ℕ → unitInterval),
    boxes (p.cons (𝟙 y)) (fun j => t j) =
      relabel (castHom F (composePath_id_last p)) (boxes p fun j => t j)

end Burnside
