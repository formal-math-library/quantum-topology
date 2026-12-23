/-
Homotopy coherent diagrams of pointed spaces, after Vogt.
-/
import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.UnitInterval

/-!
# Homotopy coherent diagrams

A homotopy coherent diagram on a small category `C` assigns a pointed space to every object
and, to every sequence of `n` composable morphisms, a family of pointed maps parametrised by
the cube `[0, 1]^(n - 1)`. The families are compatible with composition in `C` (where a
parameter is `1`), with composition of maps (where a parameter is `0`) and with the removal
of identity morphisms.

A sequence of composable morphisms from `x` to `y` is a Mathlib `Quiver.Path x y`; the empty
sequence stands for the identity.

## Main definitions

* `HomotopyCoherentDiagram X base`: a homotopy coherent diagram with spaces `X c` and base
  points `base c`.
-/

universe v u w

open CategoryTheory

namespace HomotopyCoherentDiagram

/-- The sequence `t` without its term of index `i`. -/
def skip (i : ℕ) (t : ℕ → unitInterval) (j : ℕ) : unitInterval :=
  if j < i then t j else t (j + 1)

/-- The sequence `t` in which the two terms of indices `i` and `i + 1` are replaced by their
product. -/
def merge (i : ℕ) (t : ℕ → unitInterval) (j : ℕ) : unitInterval :=
  if j < i then t j else if j = i then t i * t (i + 1) else t (j + 1)

end HomotopyCoherentDiagram

open HomotopyCoherentDiagram in
/-- A homotopy coherent diagram of pointed spaces on the category `C`, with the space `X c`
and the base point `base c` at the object `c`.

To a sequence `p` of `n` composable morphisms `f₁, …, fₙ` from `x` to `y` it gives a
continuous map `[0, 1]^(n - 1) × X x → X y` preserving the base point. The laws say what
happens when some `fᵢ` is an identity, when some `tᵢ` is `0` and when some `tᵢ` is `1`. The
identity map of the empty sequence is what the laws for an identity in first or last place
say of the sequence that consists of one identity.

Convention: a sequence of composable morphisms is a `Quiver.Path`; the empty one, absent from the source (where `n ≥ 1`), is sent to the identity map; the parameter `tᵢ` is the term `t (i - 1)` of a sequence `t : ℕ → unitInterval`, whose other terms are not used.

See more: lawson-lipshitz-sarkar-burnside p.29 -/
structure HomotopyCoherentDiagram {C : Type u} [Category.{v} C] (X : C → Type w)
    [∀ c, TopologicalSpace (X c)] (base : ∀ c, X c) where
  /-- The map of a sequence of composable morphisms, continuous in the parameters and the
  point together. -/
  map : ∀ {x y : C} (p : Quiver.Path x y), C((Fin (p.length - 1) → unitInterval) × X x, X y)
  /-- Every map preserves the base point. -/
  map_base : ∀ {x y : C} (p : Quiver.Path x y) (t : Fin (p.length - 1) → unitInterval),
    map p (t, base x) = base y
  /-- The empty sequence gives the identity map. -/
  map_nil : ∀ (x : C) (t : Fin ((Quiver.Path.nil : Quiver.Path x x).length - 1) → unitInterval)
    (a : X x), map Quiver.Path.nil (t, a) = a
  /-- Where the parameter between `p` and `q` is `0`, the map of `p` followed by `q` is the
  composite of the map of `p` and the map of `q`. -/
  map_zero : ∀ {x y z : C} (p : Quiver.Path x y) (q : Quiver.Path y z) (t : ℕ → unitInterval)
    (a : X x), t (p.length - 1) = 0 →
      map (p.comp q) (fun j => t j, a) =
        map q (fun j => t (p.length + j), map p (fun j => t j, a))
  /-- Where the parameter between `f` and `g` is `1`, the two morphisms may be composed, and
  the parameter is forgotten. -/
  map_one : ∀ {w x y z z' : C} (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z)
    (q : Quiver.Path z z') (t : ℕ → unitInterval) (a : X w), t p.length = 1 →
      map ((p.cons f).comp (g.toPath.comp q)) (fun j => t j, a) =
        map ((p.cons (f ≫ g)).comp q) (fun j => skip p.length t j, a)
  /-- An identity in first place may be removed, together with the first parameter. -/
  map_id_first : ∀ {x y : C} (q : Quiver.Path x y) (t : ℕ → unitInterval) (a : X x),
    map ((𝟙 x : x ⟶ x).toPath.comp q) (fun j => t j, a) = map q (fun j => skip 0 t j, a)
  /-- An identity between two nonempty sequences may be removed; the two parameters next to
  it are multiplied. -/
  map_id_middle : ∀ {x y z : C} (p : Quiver.Path x y) (q : Quiver.Path y z)
    (t : ℕ → unitInterval) (a : X x), p.length ≠ 0 → q.length ≠ 0 →
      map (p.comp ((𝟙 y : y ⟶ y).toPath.comp q)) (fun j => t j, a) =
        map (p.comp q) (fun j => merge (p.length - 1) t j, a)
  /-- An identity in last place may be removed, together with the last parameter. -/
  map_id_last : ∀ {x y : C} (p : Quiver.Path x y) (t : ℕ → unitInterval) (a : X x),
    map (p.cons (𝟙 y)) (fun j => t j, a) = map p (fun j => t j, a)
