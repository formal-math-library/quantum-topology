import Canon.GukovManolescu.Plumbing
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Blow-ups of plumbing trees

Blowing up a plumbing graph adds a vertex of weight `-1`, either as a new leaf or in the middle of
an edge, and lowers the weights of its neighbours by one.  The plumbed 4-manifold gets a summand
`-ℂP²`, and so the characteristic vectors of the two linking matrices, and the labels of spinᶜ
structures of the boundary, correspond.

## Main definitions

* `Plumbing.Graph.IsBlowUp Γ Γ'`: `Γ'` is a blow-up of `Γ`.
* `Plumbing.Graph.characteristicVector Γ b`: the characteristic vector `b + M (1, …, 1)` of the
  label `b`.
* `Plumbing.Graph.IsBlowUpLabel Γ Γ' b b'`: the labels `b` and `b'` stand for the same spinᶜ
  structure of the common boundary.
* `Plumbing.BlowUpEquivalent Γ b Γ' b'`: a chain of blow-ups and blow-downs through negative
  definite trees carries `(Γ, b)` to `(Γ', b')`.
-/

namespace Plumbing

namespace Graph

variable {s : ℕ}

/-- The graph `Γ` with a new leaf of weight `-1` at the vertex `v`, whose weight drops by one; the
new vertex is the last one. -/
def blowUpVertex (Γ : Graph s) (v : Fin s) : Graph (s + 1) where
  graph := Γ.graph.map Fin.castSuccEmb ⊔ SimpleGraph.edge v.castSucc (Fin.last s)
  weight := Fin.snoc (Function.update Γ.weight v (Γ.weight v - 1)) (-1)

/-- The graph `Γ` with the edge from `u` to `v` subdivided by a new vertex of weight `-1`, the
weights of `u` and `v` dropping by one; the new vertex is the last one. -/
def blowUpEdge (Γ : Graph s) (u v : Fin s) : Graph (s + 1) where
  graph := (Γ.graph.deleteEdges {s(u, v)}).map Fin.castSuccEmb ⊔
    SimpleGraph.edge u.castSucc (Fin.last s) ⊔ SimpleGraph.edge v.castSucc (Fin.last s)
  weight := Fin.snoc (fun w => if w = u ∨ w = v then Γ.weight w - 1 else Γ.weight w) (-1)

/-- The plumbing graph `Γ'` is a **blow-up** of `Γ`: it has one more vertex, of weight `-1`, which
is either a new leaf at a vertex or subdivides an edge, and the weight of each neighbour of the
new vertex is one less than in `Γ`.  The inverse passage is a blow-down.

See more: murakami-proof-conjecture-gukov p.4; gukov-manolescu-two-variable-series p.15
Convention: only the moves with sign `-1`, those that can keep a tree negative definite; the new vertex is numbered last and the others keep their numbers. -/
def IsBlowUp (Γ : Graph s) (Γ' : Graph (s + 1)) : Prop :=
  (∃ v, Γ' = Γ.blowUpVertex v) ∨ ∃ u v, Γ.graph.Adj u v ∧ Γ' = Γ.blowUpEdge u v

/-- The **characteristic vector** `b + M (1, …, 1)` of a label `b`, `M` the linking matrix: its
entries have the parities of the weights, so it is the first Chern class, evaluated on the
spheres, of a spinᶜ structure of the plumbed 4-manifold.

See more: gukov-manolescu-two-variable-series p.17 -/
noncomputable def characteristicVector (Γ : Graph s) (b : Fin s → ℤ) : Fin s → ℤ :=
  b + Γ.linkingMatrix.mulVec 1

/-- For a blow-up `Γ'` of `Γ`, the label `b'` of `Γ'` is the **label of the same spinᶜ structure**
of the boundary as the label `b` of `Γ`.

The blow-up identifies the plumbed 4-manifold of `Γ'` with that of `Γ` plus `-ℂP²`: with `e` the
new sphere, the old sphere of a vertex `w` is the new one plus `c_w e`, where `c_w` is `1` for
the neighbours of the new vertex and `0` otherwise.  So a characteristic vector `k'` of `Γ'`
restricts to `w ↦ k' w + c_w k' e` on `Γ`, and the labels correspond when some `k'` of the class
of `b' + M' (1, …, 1)` restricts into the class of `b + M (1, …, 1)`.

See more: gukov-manolescu-two-variable-series p.17; gukov-manolescu-two-variable-series p.18
Convention: spinᶜ structures of the boundary are classes of characteristic vectors modulo twice the image of the linking matrix, and the diffeomorphism of boundaries is the one induced by that identification of 4-manifolds; labels of a pair which is no blow-up do not correspond. -/
def IsBlowUpLabel (Γ : Graph s) (Γ' : Graph (s + 1)) (b : Fin s → ℤ)
    (b' : Fin (s + 1) → ℤ) : Prop :=
  Γ.IsBlowUp Γ' ∧ Γ.IsSpinCLabel b ∧ Γ'.IsSpinCLabel b' ∧
    ∃ k' : Fin (s + 1) → ℤ, Γ'.SameSpinCLabel (Γ'.characteristicVector b') k' ∧
      Γ.SameSpinCLabel (Γ.characteristicVector b)
        (fun w => k' w.castSucc + Γ'.linkingMatrix w.castSucc (Fin.last s) * k' (Fin.last s))

end Graph

/-- The pairs `(Γ, b)` and `(Γ', b')` of a plumbing tree and a label are joined by a **finite
chain of blow-ups and blow-downs through negative definite trees**, each step carrying the label
to the label of the same spinᶜ structure.  The steps are: renumbering the vertices, changing the
representative of a label, a blow-up between negative definite trees, and the inverses of these.

See more: gukov-manolescu-two-variable-series p.15; gppv-bps-spectra-3 p.42
Convention: graphs that differ by a numbering of the vertices are one graph of the source; labels are given by representatives. -/
inductive BlowUpEquivalent : {s t : ℕ} → Graph s → (Fin s → ℤ) → Graph t → (Fin t → ℤ) → Prop
  | relabel {s t : ℕ} (Γ : Graph s) (b : Fin s → ℤ) (σ : Fin s ≃ Fin t) :
      Γ.graph.IsTree → Γ.IsNegativeDefinite → Γ.IsSpinCLabel b →
      BlowUpEquivalent Γ b ⟨Γ.graph.map σ.toEmbedding, Γ.weight ∘ σ.symm⟩ (b ∘ σ.symm)
  | sameLabel {s : ℕ} (Γ : Graph s) (b b' : Fin s → ℤ) :
      Γ.graph.IsTree → Γ.IsNegativeDefinite → Γ.IsSpinCLabel b → Γ.SameSpinCLabel b b' →
      BlowUpEquivalent Γ b Γ b'
  | blowUp {s : ℕ} (Γ : Graph s) (Γ' : Graph (s + 1)) (b : Fin s → ℤ) (b' : Fin (s + 1) → ℤ) :
      Γ.graph.IsTree → Γ.IsNegativeDefinite → Γ'.graph.IsTree → Γ'.IsNegativeDefinite →
      Γ.IsBlowUpLabel Γ' b b' → BlowUpEquivalent Γ b Γ' b'
  | symm {s t : ℕ} {Γ : Graph s} {b : Fin s → ℤ} {Γ' : Graph t} {b' : Fin t → ℤ} :
      BlowUpEquivalent Γ b Γ' b' → BlowUpEquivalent Γ' b' Γ b
  | trans {s t u : ℕ} {Γ : Graph s} {b : Fin s → ℤ} {Γ' : Graph t} {b' : Fin t → ℤ}
      {Γ'' : Graph u} {b'' : Fin u → ℤ} :
      BlowUpEquivalent Γ b Γ' b' → BlowUpEquivalent Γ' b' Γ'' b'' →
      BlowUpEquivalent Γ b Γ'' b''

end Plumbing
