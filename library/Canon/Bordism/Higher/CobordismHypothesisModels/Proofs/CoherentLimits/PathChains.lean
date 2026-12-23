import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.Order.Interval.Set.Basic

/-!
# Chains of paths in a finite linear order

A path from `i` to `j` in `Fin (m + 1)` is a set of elements between them that contains both,
and a path to `j` from a new first element is a set of elements below `j` that contains `j`.
Paths compose by union and are carried by monotone maps by taking images.  The chains of paths
ordered by inclusion form simplicial sets, the weights of limits of coherent diagrams.

## Main definitions

* `CobordismGeneral.CoherentLimits.Paths i j`, `CobordismGeneral.CoherentLimits.ConePaths j`.
* `CobordismGeneral.CoherentLimits.chains A`: the simplicial set of monotone maps
  `Fin (q + 1) →o A`.
-/

universe u

open CategoryTheory Opposite Simplicial

namespace CobordismGeneral.CoherentLimits

variable {m m' : ℕ}

/-- The paths from `i` to `j`: the sets of elements between `i` and `j` that contain both. They
form a type in any universe. -/
@[ext]
structure Paths (i j : Fin (m + 1)) : Type u where
  /-- The elements of a path. -/
  val : Set (Fin (m + 1))
  property : i ∈ val ∧ j ∈ val ∧ val ⊆ Set.Icc i j

/-- The paths to `j` from a new first element: the sets of elements up to `j` that contain
`j`. They form a type in any universe. -/
@[ext]
structure ConePaths (j : Fin (m + 1)) : Type u where
  /-- The elements of a path, without the new first element. -/
  val : Set (Fin (m + 1))
  property : j ∈ val ∧ val ⊆ Set.Iic j

instance (i j : Fin (m + 1)) : PartialOrder (Paths.{u} i j) :=
  PartialOrder.lift Paths.val fun _ _ => Paths.ext

instance (j : Fin (m + 1)) : PartialOrder (ConePaths.{u} j) :=
  PartialOrder.lift ConePaths.val fun _ _ => ConePaths.ext

namespace Paths

/-- These are the paths of Mathlib's simplicial thickening of the finite linear order. -/
def equivThickeningPath (i j : Fin (m + 1)) : Paths i j ≃ SimplicialThickening.Path i j where
  toFun p := ⟨p.1, p.2.1, p.2.2.1, fun _ hk => (p.2.2.2 hk).1, fun _ hk => (p.2.2.2 hk).2⟩
  invFun f := ⟨f.I, f.left, f.right, fun k hk => ⟨f.left_le k hk, f.le_right k hk⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A path only exists from an element to a larger one. -/
theorem le {i j : Fin (m + 1)} (p : Paths i j) : i ≤ j :=
  (p.2.2.2 p.2.1).2

/-- The path from an element to itself. -/
def refl (i : Fin (m + 1)) : Paths i i :=
  ⟨{i}, rfl, rfl, by simp⟩

/-- The path with the two ends only. -/
def edge {i j : Fin (m + 1)} (h : i ≤ j) : Paths i j :=
  ⟨{i, j}, by simp, by simp, by
    rintro l (rfl | rfl)
    exacts [⟨le_rfl, h⟩, ⟨h, le_rfl⟩]⟩

/-- Composition of paths. -/
def comp {i j l : Fin (m + 1)} (p : Paths i j) (p' : Paths j l) : Paths i l :=
  ⟨p.1 ∪ p'.1, Or.inl p.2.1, Or.inr p'.2.2.1, Set.union_subset
    (p.2.2.2.trans (Set.Icc_subset_Icc_right p'.le))
    (p'.2.2.2.trans (Set.Icc_subset_Icc_left p.le))⟩

/-- Composition of paths is monotone. -/
theorem comp_le_comp {i j l : Fin (m + 1)} {p q : Paths i j} {p' q' : Paths j l} (h : p ≤ q)
    (h' : p' ≤ q') : p.comp p' ≤ q.comp q' :=
  Set.union_subset_union h h'

/-- The image of a path along a monotone map. -/
def map (θ : Fin (m' + 1) →o Fin (m + 1)) {i j : Fin (m' + 1)} (p : Paths i j) :
    Paths (θ i) (θ j) :=
  ⟨θ '' p.1, ⟨i, p.2.1, rfl⟩, ⟨j, p.2.2.1, rfl⟩, by
    rintro _ ⟨l, hl, rfl⟩
    exact ⟨θ.monotone (p.2.2.2 hl).1, θ.monotone (p.2.2.2 hl).2⟩⟩

end Paths

namespace ConePaths

/-- The path from the new first element straight to `j`. -/
def refl (j : Fin (m + 1)) : ConePaths j :=
  ⟨{j}, rfl, by simp⟩

/-- A path from the new first element followed by a path. -/
def comp {i j : Fin (m + 1)} (x : ConePaths i) (p : Paths i j) : ConePaths j :=
  ⟨x.1 ∪ p.1, Or.inr p.2.2.1,
    Set.union_subset (x.2.2.trans (Set.Iic_subset_Iic.2 p.le))
      (p.2.2.2.trans Set.Icc_subset_Iic_self)⟩

/-- Composition is monotone. -/
theorem comp_le_comp {i j : Fin (m + 1)} {x y : ConePaths i} {p q : Paths i j} (h : x ≤ y)
    (h' : p ≤ q) : x.comp p ≤ y.comp q :=
  Set.union_subset_union h h'

/-- The image of a path along a monotone map. -/
def map (θ : Fin (m' + 1) →o Fin (m + 1)) {j : Fin (m' + 1)} (x : ConePaths j) :
    ConePaths (θ j) :=
  ⟨θ '' x.1, ⟨j, x.2.1, rfl⟩, by
    rintro _ ⟨l, hl, rfl⟩
    exact θ.monotone (x.2.2 hl)⟩

end ConePaths

/-- The chains of a preorder: the simplicial set of monotone maps out of the finite linear
orders. -/
def chains (A : Type u) [Preorder A] : SSet.{u} where
  obj q := Fin (q.unop.len + 1) →o A
  map f := ↾fun x => x.comp f.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

variable {A B C : Type u} [Preorder A] [Preorder B] [Preorder C] {k : ℕ}

/-- A chain of pairs composed with a monotone operation. -/
def chainsMap₂ (f : A → B → C) (hf : ∀ ⦃a a' b b'⦄, a ≤ a' → b ≤ b' → f a b ≤ f a' b')
    (x : (Fin k →o A)) (y : (Fin k →o B)) : (Fin k →o C) :=
  ⟨fun l => f (x l) (y l), fun _ _ h => hf (x.monotone h) (y.monotone h)⟩

/-- The constant chain at an element. -/
def constChain (a : A) : (Fin k →o A) :=
  ⟨fun _ => a, fun _ _ _ => le_rfl⟩

/-- Composition of chains of paths. -/
def compChain {i j l : Fin (m + 1)} (p : (Fin k →o Paths i j))
    (p' : (Fin k →o Paths j l)) : (Fin k →o Paths i l) :=
  chainsMap₂ Paths.comp (fun _ _ _ _ h h' => Paths.comp_le_comp h h') p p'

/-- A chain of paths from the new first element followed by a chain of paths. -/
def coneCompChain {i j : Fin (m + 1)} (x : (Fin k →o ConePaths i))
    (p : (Fin k →o Paths i j)) : (Fin k →o ConePaths j) :=
  chainsMap₂ ConePaths.comp (fun _ _ _ _ h h' => ConePaths.comp_le_comp h h') x p

/-- The image of a chain of paths along a monotone map. -/
def mapChain (θ : Fin (m' + 1) →o Fin (m + 1)) {i j : Fin (m' + 1)}
    (p : (Fin k →o Paths i j)) : (Fin k →o Paths (θ i) (θ j)) :=
  ⟨fun l => (p l).map θ, fun _ _ h => Set.image_mono (p.monotone h)⟩

/-- The image of a chain of paths from the new first element along a monotone map. -/
def coneMapChain (θ : Fin (m' + 1) →o Fin (m + 1)) {j : Fin (m' + 1)}
    (x : (Fin k →o ConePaths j)) : (Fin k →o ConePaths (θ j)) :=
  ⟨fun l => (x l).map θ, fun _ _ h => Set.image_mono (x.monotone h)⟩

end CobordismGeneral.CoherentLimits
