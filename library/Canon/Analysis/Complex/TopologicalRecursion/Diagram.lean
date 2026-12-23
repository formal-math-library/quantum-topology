import Canon.Analysis.Complex.TopologicalRecursion.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Tree.Basic

open Complex Filter Topology Manifold
open scoped ContDiff

noncomputable section

namespace BinaryTree

/-- The addresses of the nodes of a binary tree, in preorder (node, left subtree, right subtree).
See more: eynard-orantin-topological-recursion, Definition 4.5.
Catalogue: qt-def-trivalent-graphs-indexing-the-topological-recursion. -/
def nodeAddresses {α : Type*} : BinaryTree α → List (List Bool)
  | nil => []
  | node _ l r => [] :: (l.nodeAddresses.map (false :: ·) ++ r.nodeAddresses.map (true :: ·))

/-- The addresses of the free child slots (the `nil` positions) of a binary tree, left to right.
See more: eynard-orantin-topological-recursion, Definition 4.5.
Catalogue: qt-def-trivalent-graphs-indexing-the-topological-recursion. -/
def slotAddresses {α : Type*} : BinaryTree α → List (List Bool)
  | nil => [[]]
  | node _ l r => l.slotAddresses.map (false :: ·) ++ r.slotAddresses.map (true :: ·)

end BinaryTree

namespace TopologicalRecursion

/-- A graph of `G_{k+1}^{(g)}(p, p₁, …, p_k)` satisfying (1)–(8): a nonempty planar binary skeleton
tree with `2g + k - 1` vertices (the arrowed edges, the first one leaving the root `p`), and a
matching of its `2g + k` free child slots: `inl i` is the leaf edge to `p_{i+1}`, `inr t` an
inner non-arrowed edge to the slot `t`.
See more: eynard-orantin-topological-recursion, Definition 4.5.
Catalogue: qt-def-trivalent-graphs-indexing-the-topological-recursion. -/
structure TrivalentGraph (g k : ℕ) where
  /-- The skeleton tree of arrowed edges. -/ skeleton : BinaryTree Unit
  /-- There is a vertex. -/ skeleton_ne_nil : skeleton ≠ .nil
  /-- `2g + k - 1` vertices. -/ numNodes_add_one : skeleton.numNodes + 1 = 2 * g + k
  /-- The other end of the non-arrowed edge at each free slot. -/
  slot : Fin skeleton.numLeaves → Fin k ⊕ Fin skeleton.numLeaves
  /-- Inner edges join two distinct slots. -/
  slot_inr : ∀ s t, slot s = .inr t → t ≠ s ∧ slot t = .inr s
  /-- Each leaf `p_i` ends exactly one edge. -/ existsUnique_slot : ∀ i, ∃! s, slot s = .inl i

namespace TrivalentGraph

variable {g k : ℕ}

/-- The address of the free slot `s`: its parent vertex followed by the side (`true` = right).
See more: eynard-orantin-topological-recursion, Definition 4.5.
Catalogue: qt-def-trivalent-graphs-indexing-the-topological-recursion. -/
def slotAddress (G : TrivalentGraph g k) (s : Fin G.skeleton.numLeaves) : List Bool :=
  G.skeleton.slotAddresses.getD s []

/-- Conditions (9)–(10): an inner edge joins a vertex `u` to an ancestor or descendant `w`
(a vertex is its own ancestor), and if `w` is a descendant of `u` while the other child of `u` is
an arrowed edge, that arrowed edge is the left child.
See more: eynard-orantin-topological-recursion, Definition 4.5.
Catalogue: qt-def-trivalent-graphs-indexing-the-topological-recursion. -/
def IsAdmissible (G : TrivalentGraph g k) : Prop :=
  ∀ s t, G.slot s = .inr t →
    ((G.slotAddress s).dropLast <+: (G.slotAddress t).dropLast ∨
      (G.slotAddress t).dropLast <+: (G.slotAddress s).dropLast) ∧
    ((G.slotAddress s).dropLast <+: (G.slotAddress t).dropLast →
      (G.slotAddress s).dropLast ++ [!(G.slotAddress s).getLastD false] ∉
        G.skeleton.slotAddresses → (G.slotAddress s).getLastD false = true)

end TrivalentGraph

/-- `G_{k+1}^{(g)}(p, p₁, …, p_k)`: the graphs satisfying (1)–(10); empty when `2g + k < 2`.
See more: eynard-orantin-topological-recursion, Definition 4.5.
Catalogue: qt-def-trivalent-graphs-indexing-the-topological-recursion. -/
def trivalentGraphs (g k : ℕ) : Set (TrivalentGraph g k) := {G | G.IsAdmissible}

/-- `Res_{q₀→a} ⋯ Res_{q_{n-1}→a} F`, each `Res_{q→a} = Σ_i Res_{z→0}` in the chart `z_i`, with
`q₀` outermost; `F` takes the branch points and chart coordinates of `q₀, …, q_{n-1}`.
See more: eynard-orantin-topological-recursion, §4.5, unnumbered (Eq. 4-38 to 4-40).
Catalogue: qt-con-weight-of-a-graph. -/
def iteratedResidue {ι : Type*} [Fintype ι] : (n : ℕ) → ((Fin n → ι) → (Fin n → ℂ) → ℂ) → ℂ
  | 0, F => F Fin.elim0 Fin.elim0
  | n + 1, F => ∑ i, residue (fun z => iteratedResidue n fun σ w =>
      F (Fin.cons i σ : Fin (n + 1) → ι) (Fin.cons z w : Fin (n + 1) → ℂ)) 0

namespace SpectralCurve

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {ι : Type*} [Fintype ι] (S : SpectralCurve X ι)

/-- The vertex `ω(q) = (y(q) - y(q̄)) dx(q)` at `q` near `a_i`, against `dx(q)`.
See more: eynard-orantin-topological-recursion, Definition 4.1, eq. (4-1).
Catalogue: qt-def-diagrammatic-rule-vertex. -/
def vertexAt (i : ι) (q : X) : ℂ := S.y q - S.y ((S.branchChart i).conj q)

/-- The arrow-propagator `dE_q(p) = ½ ∫_{q}^{q̄} B_κ(ξ, p)` at `q` near `a_i`, along the segment
of the chart from `z_i(q)` to `-z_i(q)`, against `dx(p)`. The integral runs from `q` to `q̄`
(footnote 3 to Eq. (4-3)); on the Airy curve it gives `dE_q(p) = q dp/(q² - p²)`, Eq. (10-87).
See more: eynard-orantin-topological-recursion, Definition 4.1, eq. (4-3).
Catalogue: qt-def-diagrammatic-rule-arrow-propagator. -/
def arrowPropagatorAt (κ : Matrix (Fin S.genus) (Fin S.genus) ℂ) (i : ι) (q p : X) : ℂ :=
  S.arrowPropagator κ i ((S.branchChart i).chart q) p

/-- The line-propagator joining `p` and `q`: the kernel `B_κ(p, q)`, against `dx(p) dx(q)`.
See more: eynard-orantin-topological-recursion, Definition 4.1, eq. (4-2).
Catalogue: qt-not-diagrammatic-rule-line-propagator. -/
def linePropagator (κ : Matrix (Fin S.genus) (Fin S.genus) ℂ) (p q : X) : ℂ :=
  S.modifiedBergman κ p q

/-- `Φ` is a root, `Φ(q) = ∫_o^q y dx` for some base point `o`: `dΦ = y dx` near every branch
point (in the chart `z_i`, where `dx = 2 z_i dz_i`).
See more: eynard-orantin-topological-recursion, Definition 4.1, eq. (4-4).
Catalogue: qt-def-diagrammatic-rule-root. -/
def IsRoot (Φ : X → ℂ) : Prop :=
  ∀ i, ∀ᶠ z in 𝓝[≠] (0 : ℂ), HasDerivAt (Φ ∘ (S.branchChart i).chart.symm)
    (S.y ((S.branchChart i).chart.symm z) * (2 * z)) z

/-- The arrowed kernel `dE_q(p) / ω(q)` drawn as an arrow from `p` to a trivalent vertex with legs
`q`, `q̄`, against `dx(p) / dx(q)`; `W_{k+1}^{(g)}` is drawn as a blob (`S.correlator`), `F^{(g)}`
as a blob without legs (`S.freeEnergy`), and `B` as a line (`S.linePropagator`).
See more: eynard-orantin-topological-recursion, §4.5, unnumbered (Eq. 4-31 to 4-33).
Catalogue: qt-not-diagrammatic-graphical-notation-for-correlation-functions-an. -/
def recursionKernel (κ : Matrix (Fin S.genus) (Fin S.genus) ℂ) (i : ι) (q p : X) : ℂ :=
  S.arrowPropagatorAt κ i q p / S.vertexAt i q

/-- The point at the child position `c` of the vertex `c.dropLast` (the `j`-th vertex `vs[j]`, at
branch point `σ j` and coordinate `z j`): `q_j` on the left, `q̄_j` on the right.
See more: eynard-orantin-topological-recursion, §4.5, unnumbered (Eq. 4-38 to 4-40).
Catalogue: qt-con-weight-of-a-graph. -/
def slotPoint (vs : List (List Bool)) (σ : Fin vs.length → ι) (z : Fin vs.length → ℂ) (p : X)
    (c : List Bool) : X :=
  if h : vs.idxOf c.dropLast < vs.length then
    (S.branchChart (σ ⟨_, h⟩)).chart.symm (if c.getLastD false then -z ⟨_, h⟩ else z ⟨_, h⟩)
  else p

/-- The weight `w(G)`, against `dx(p) dx(p₁) ⋯ dx(p_k)`: the arrowed edge from `q''` into the
vertex `q_j` gives `dE_{q_j}(q'') / ω(q_j)`, times `dx(q_j) dx(q̄_j) = (2 z_j)² dz_j²` for its two
child edges, a leaf edge gives `B_κ(q, p_i)`, an inner edge `B_κ(q, q')`; then
`Res_{q_j → a}` for every vertex, following the arrows backwards.
See more: eynard-orantin-topological-recursion, §4.5, unnumbered (Eq. 4-38 to 4-40).
Catalogue: qt-con-weight-of-a-graph. -/
def graphWeight (κ : Matrix (Fin S.genus) (Fin S.genus) ℂ) {g k : ℕ} (G : TrivalentGraph g k)
    (p : X) (ps : Fin k → X) : ℂ :=
  iteratedResidue G.skeleton.nodeAddresses.length fun σ z =>
    (∏ j, (2 * z j) ^ 2 / S.vertex (σ j) (z j) * S.arrowPropagator κ (σ j) (z j)
      (if G.skeleton.nodeAddresses.getD j [] = [] then p
        else S.slotPoint G.skeleton.nodeAddresses σ z p (G.skeleton.nodeAddresses.getD j []))) *
    ∏ s, match G.slot s with
      | .inl l => S.modifiedBergman κ (S.slotPoint G.skeleton.nodeAddresses σ z p
          (G.slotAddress s)) (ps l)
      | .inr t => if s < t then S.modifiedBergman κ
          (S.slotPoint G.skeleton.nodeAddresses σ z p (G.slotAddress s))
          (S.slotPoint G.skeleton.nodeAddresses σ z p (G.slotAddress t)) else 1

/-- The weight extended linearly to formal combinations: `w(Σ c_G G) = Σ c_G w(G)`.
See more: eynard-orantin-topological-recursion, §4.5, unnumbered (Eq. 4-38 to 4-40).
Catalogue: qt-con-weight-of-a-graph. -/
def graphWeightLinear (κ : Matrix (Fin S.genus) (Fin S.genus) ℂ) {g k : ℕ}
    (c : TrivalentGraph g k →₀ ℂ) (p : X) (ps : Fin k → X) : ℂ :=
  c.sum fun G a => a * S.graphWeight κ G p ps

end SpectralCurve

end TopologicalRecursion
