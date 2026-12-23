/-
The category `2^n_+` is a finite partially ordered set with bounded chains; the spaces of an
extended diagram of compact Hausdorff spaces are compact Hausdorff spaces.
-/
import Canon.Burnside.Realization
import Canon.Lemmas.BoxMap.Continuity
import Canon.Lemmas.Burnside.ChainLength

/-!
# The order of the category `2^n_+` and the spaces of extended diagrams

The category `2^n_+` has at most one morphism between two objects, two objects with morphisms
in both directions are equal, it is finite, and a sequence of composable non-identity
morphisms has at most `n + 1` morphisms. The spaces of the extension to `2^n_+` of a diagram
of compact Hausdorff spaces on the cube are compact Hausdorff spaces; this holds for the
wedges of spheres of a spatial refinement of a cube-shaped diagram in the Burnside category.

## Main results

* `Burnside.CubePlus.eq_of_hom`, `Burnside.CubePlus.chainLengthLE`: the order of `2^n_+`.
* `Burnside.CubePlus.Space.t2Space`, `Burnside.CubePlus.Space.compactSpace`: the spaces of an
  extended diagram are compact Hausdorff spaces when the spaces at the vertices are.
* `Burnside.SpatialRefinement.compactSpace_wedge`: the wedges of spheres of a spatial
  refinement are compact.
-/

universe w u

open CategoryTheory HomotopyCoherentDiagram

namespace Burnside

/-- The cube has finitely many vertices. -/
instance Cube.finite (n : ℕ) : Finite (Cube n) :=
  Finite.of_injective Cube.vertex fun v w h => by
    obtain ⟨v⟩ := v
    obtain ⟨w⟩ := w
    exact congrArg Cube.mk h

namespace CubePlus

variable {n : ℕ}

/-- There is at most one morphism between two objects of `2^n_+`. -/
instance isThin (n : ℕ) : Quiver.IsThin (CubePlus n) := fun _ _ =>
  ⟨fun f g => by
    obtain ⟨⟨f⟩⟩ := f
    obtain ⟨⟨g⟩⟩ := g
    rfl⟩

/-- Two objects of `2^n_+` with morphisms in both directions are equal. -/
theorem eq_of_hom : ∀ ⦃x y : CubePlus n⦄, (x ⟶ y) → (y ⟶ x) → x = y
  | vertex v, vertex w, f, g => by
    obtain ⟨f'⟩ := f.down.down
    obtain ⟨g'⟩ := g.down.down
    obtain ⟨v⟩ := v
    obtain ⟨w⟩ := w
    exact congrArg (fun u => vertex ⟨u⟩)
      (funext fun i => le_antisymm (g'.down.down i) (f'.down.down i))
  | vertex _, star, _, g => g.down.down.elim
  | star, vertex _, f, _ => f.down.down.elim
  | star, star, _, _ => rfl

/-- The category `2^n_+` has finitely many objects. -/
instance finite (n : ℕ) : Finite (CubePlus n) :=
  inferInstanceAs (Finite (Option (Cube n)))

/-- A rank on the objects of `2^n_+` that every non-identity morphism lowers: the number of
coordinates `1` of a vertex plus one, and `0` at the further object. -/
def rank : CubePlus n → ℕ
  | vertex v => v.weight + 1
  | star => 0

/-- A non-identity morphism of `2^n_+` lowers the rank. -/
theorem rank_lt_of_hom : ∀ {x y : CubePlus n} (f : x ⟶ y), (∀ h, f ≠ eqToHom h) →
    rank y < rank x
  | vertex v, vertex w, f, hf => by
    obtain ⟨g⟩ := f.down.down
    exact Nat.succ_lt_succ (Cube.weight_lt_of_hom g fun h _ =>
      hf (congrArg vertex h) (Subsingleton.elim _ _))
  | vertex v, star, _, _ => Nat.succ_pos _
  | star, vertex _, f, _ => f.down.down.elim
  | star, star, _, hf => (hf rfl (Subsingleton.elim _ _)).elim

/-- Along a sequence of composable non-identity morphisms of `2^n_+` the rank drops by at
least the length of the sequence. -/
theorem rank_add_length_le {x y : CubePlus n} (p : Quiver.Path x y) (hp : NoIdentity p) :
    rank y + p.length ≤ rank x := by
  induction p with
  | nil => exact le_rfl
  | cons p f ih =>
    rw [noIdentity_cons] at hp
    have h₁ := ih hp.1
    have h₂ := rank_lt_of_hom f hp.2
    rw [Quiver.Path.length_cons]
    omega

/-- In the category `2^n_+` every sequence of composable non-identity morphisms has length at
most `n + 1`. -/
theorem chainLengthLE (n : ℕ) : ChainLengthLE (CubePlus n) (n + 1) := by
  intro x y p hp
  have h₁ := rank_add_length_le p hp
  have h₂ : rank x ≤ n + 1 := by
    cases x with
    | vertex v => exact Nat.succ_le_succ (Cube.weight_le v)
    | star => exact Nat.zero_le _
  omega

variable (X : Cube n → Type w) [∀ v, TopologicalSpace (X v)]

/-- The spaces of the extended diagram are Hausdorff spaces if the spaces at the vertices
are. -/
instance Space.t2Space [∀ v, T2Space (X v)] : ∀ x : CubePlus n, T2Space (Space X x)
  | vertex v => inferInstanceAs (T2Space (X v))
  | star => inferInstanceAs (T2Space PUnit)

/-- The spaces of the extended diagram are compact if the spaces at the vertices are. -/
instance Space.compactSpace [∀ v, CompactSpace (X v)] : ∀ x : CubePlus n, CompactSpace (Space X x)
  | vertex v => inferInstanceAs (CompactSpace (X v))
  | star => inferInstanceAs (CompactSpace PUnit)

end CubePlus

namespace SpatialRefinement

variable {n : ℕ}

/-- The wedges of spheres of a spatial refinement are compact. -/
theorem compactSpace_wedge (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u})
    (k : ℕ) (v : Cube n) : CompactSpace (BoxMap.Wedge (F.obj ⟨v⟩).carrier k) :=
  haveI := (F.obj ⟨v⟩).finite
  inferInstance

end SpatialRefinement

end Burnside
