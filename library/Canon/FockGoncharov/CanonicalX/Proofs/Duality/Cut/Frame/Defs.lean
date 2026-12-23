import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Stable.Cut
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Stable.Shear

/-!
# Frames: bands and rooted trees

A frame of a chart is a list of bands and a list of trees with bands as leaves, each with a
chosen root edge. Every edge off the bands lies in exactly one of the trees or in a fixed
component, a band with a loop or two loops. The classes of a frame are those of the nodes and of
the bands.

## Main definitions

* `Tree`, `IsFrame`: a rooted tree and the frame condition.
* `Branch.parts`, `classes`: the parts of a branch and the classes of a frame.
* `face`, `IsPositiveList`: successive top faces and lists with positive successive values.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph Stable

variable {E : Type*}

/-- The nodes and band leaves of a branch at `d`, each with its oriented edge. -/
def Branch.parts : E × Bool → Branch E → List ((E × Bool) × Branch E)
  | _, .loop _ => []
  | d, .band a b h => [(d, .band a b h)]
  | d, .node p₁ p₂ t₁ t₂ => (d, .node p₁ p₂ t₁ t₂) :: (t₁.parts p₁ ++ t₂.parts p₂)

/-- All leaves are bands of the list and all edges between the vertices are off them. -/
def Branch.OnBands (L : List (E × E)) : Branch E → Prop
  | .loop _ => False
  | .band a b _ => (b.1, a.1) ∈ L
  | .node p₁ p₂ t₁ t₂ => (IsOffBands L p₁.1 ∧ IsOffBands L p₂.1) ∧ t₁.OnBands L ∧ t₂.OnBands L

/-- The edges between the vertices of such a branch lie off the bands. -/
theorem Branch.OnBands.isOffBands {L : List (E × E)} {t : Branch E} (ht : t.OnBands L) {e : E}
    (he : e ∈ t.stems) : IsOffBands L e := by
  induction t with
  | loop l => simp [Branch.stems] at he
  | band a b h => simp [Branch.stems] at he
  | node p₁ p₂ t₁ t₂ ih₁ ih₂ =>
    simp only [Branch.stems, List.mem_cons, List.mem_append] at he
    rcases he with rfl | rfl | he | he
    exacts [ht.1.1, ht.1.2, ih₁ ht.2.1 he, ih₂ ht.2.2 he]

/-- A tree with a root edge and the two branches at its ends. -/
structure Tree (E : Type*) where
  /-- The root edge. -/
  root : E × Bool
  /-- The branch beyond the root edge. -/
  left : Branch E
  /-- The branch beyond its other orientation. -/
  right : Branch E

/-- The edges of a tree that lie on no band. -/
def Tree.edges (c : Tree E) : List E :=
  c.root.1 :: (c.left.stems ++ c.right.stems)

/-- The parts of a tree. -/
def Tree.parts (c : Tree E) : List ((E × Bool) × Branch E) :=
  c.left.parts c.root ++ c.right.parts (otherEnd c.root)

/-- The parts of all trees. -/
def parts (T : List (Tree E)) : List ((E × Bool) × Branch E) :=
  T.flatMap Tree.parts

variable [DecidableEq E]

/-- The vector of the outer face of a tree. -/
def Tree.outer (c : Tree E) : E → ℤ :=
  (2 : ℤ) • Pi.single c.root.1 1 + c.left.vec + c.right.vec

/-- The classes of a frame: those of the parts of the trees and of the bands. -/
def classes (L : List (E × E)) (T : List (Tree E)) : List (E → ℤ) :=
  (parts T).map (fun p => p.2.vec) ++ L.map fun p => bandClass p.1 p.2

/-- A component without nodes: a band with a loop, or two loops. The property `Nonneg` holds for
the vectors of the degrees that have to be non-negative. -/
inductive FixedComponent (Γ : TrivalentRibbonGraph E) (L : List (E × E))
    (Nonneg : (E → ℤ) → Prop) : Set E → Prop
  | hole {d y a b h : E × Bool} (hd : IsOffBands L d.1) (hy : IsOffBands L y.1)
      (ht : (Branch.band a b h).Hangs Γ d) (hL : (b.1, a.1) ∈ L)
      (ht' : (Branch.loop y).Hangs Γ (otherEnd d)) (hℓ : Nonneg (Pi.single y.1 1))
      (hD : Nonneg ((2 : ℤ) • Pi.single d.1 1 + bandClass b.1 a.1)) :
      FixedComponent Γ L Nonneg {d.1, y.1}
  | pants {d y y' : E × Bool} (hd : IsOffBands L d.1) (hy : IsOffBands L y.1)
      (hy' : IsOffBands L y'.1) (ht : (Branch.loop y).Hangs Γ d)
      (ht' : (Branch.loop y').Hangs Γ (otherEnd d)) (hℓ : Nonneg (Pi.single y.1 1))
      (hℓ' : Nonneg (Pi.single y'.1 1))
      (hD : Nonneg ((2 : ℤ) • Pi.single d.1 1 + Pi.single y.1 1 + Pi.single y'.1 1)) :
      FixedComponent Γ L Nonneg {d.1, y.1, y'.1}

/-- A frame of a chart. -/
structure IsFrame (Γ : TrivalentRibbonGraph E) (L : List (E × E)) (T : List (Tree E))
    (Nonneg : (E → ℤ) → Prop) : Prop where
  /-- The listed pairs are bands. -/
  bands : IsBands Γ L
  /-- The branches of the trees are in the chart and have listed bands as leaves. -/
  tree : ∀ c ∈ T, IsOffBands L c.root.1 ∧ c.left.Hangs Γ c.root ∧
    c.right.Hangs Γ (otherEnd c.root) ∧ c.left.OnBands L ∧ c.right.OnBands L ∧ Nonneg c.outer
  /-- No edge occurs twice in the trees. -/
  nodup : (T.flatMap Tree.edges).Nodup
  /-- Every edge off the bands is in a tree or in a fixed component. -/
  cover : ∀ e, IsOffBands L e → (∃ c ∈ T, e ∈ c.edges) ∨
    ∃ C, FixedComponent Γ L Nonneg C ∧ e ∈ C
  /-- A fixed component has no edge of a tree. -/
  apart : ∀ C, FixedComponent Γ L Nonneg C → ∀ c ∈ T, ∀ e ∈ c.edges, e ∉ C

/-- The members of a set of exponents of the largest weight at `x`. -/
noncomputable def top [Fintype E] (x : E → ℤ) (S : Finset (E → ℤ)) : Finset (E → ℤ) := by
  classical
  exact S.filter fun m => ∀ n ∈ S, pairing x n ≤ pairing x m

/-- The successive top faces at the vectors of a list. -/
noncomputable def face [Fintype E] (S : Finset (E → ℤ)) : List (E → ℤ) → Finset (E → ℤ)
  | [] => S
  | x :: P => face (top x S) P

/-- Each vector of the list is positive somewhere on the face of the ones before it. -/
def IsPositiveList [Fintype E] : Finset (E → ℤ) → List (E → ℤ) → Prop
  | _, [] => True
  | S, x :: P => (∃ m ∈ S, 0 < pairing x m) ∧ IsPositiveList (top x S) P

end ConjectureProofs.FGDuality.Cut
