import Canon.BordismPresentation.StringNet.Graph
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.StarShrink
import Canon.Lemmas.BordismPresentation.StringNet.Value.Invariants

/-!
# The data of a subdivided graph

A point inside an edge of a coloured graph becomes a vertex: the two halves of the edge are edges
of the new graph, the first in the place of the old edge and the second as a further one, and all
colours are chosen afresh.

## Main definitions

* `BordismPresentation.StringNets.subdivHalf`: a half-edge in the subdivided graph.
* `BordismPresentation.StringNets.subdivData`: the data.

## Main results

* `BordismPresentation.StringNets.germ_subdivHalf`: the half-edges at the old vertices.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {n m : ℕ} (e₀ : Fin n) (τ : ℝ)

/-- The old edge of an edge of the subdivided graph. -/
def subdivEdge (j : Fin (n + 1)) : Fin n :=
  Fin.lastCases e₀ id j

/-- The time at which an edge of the subdivided graph begins on the old one. -/
def subdivLo (j : Fin (n + 1)) : ℝ :=
  Fin.lastCases τ (fun _ => 0) j

/-- The time at which it stops. -/
def subdivHi (j : Fin (n + 1)) : ℝ :=
  Fin.lastCases 1 (fun i => if i = e₀ then τ else 1) j

/-- A half-edge at an old vertex in the subdivided graph. -/
def subdivHalf (a : Fin n × Bool) : Fin (n + 1) × Bool :=
  if a = (e₀, false) then (Fin.last n, false) else (a.1.castSucc, a.2)

/-- The half-edges of the subdivided graph. -/
def subdivHalves (L : Fin m → List (Fin n × Bool)) : Fin (m + 1) → List (Fin (n + 1) × Bool) :=
  Fin.lastCases [(e₀.castSucc, false), (Fin.last n, true)] fun v => (L v).map (subdivHalf e₀)

@[simp]
theorem subdivEdge_castSucc (i : Fin n) : subdivEdge e₀ i.castSucc = i := by
  simp [subdivEdge]

@[simp]
theorem subdivEdge_last : subdivEdge e₀ (Fin.last n) = e₀ := by
  simp [subdivEdge]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}

/-- The data of the subdivided graph. -/
def subdivData (G : GraphData C S) (e₀ : Fin G.numEdges) (τ : ℝ)
    (col : Fin (G.numEdges + 1) → C)
    (c : ∀ v, 𝟙_ C ⟶ lineObj ((subdivHalves e₀ G.halfEdges v).map fun a => (col a.1, a.2))) :
    GraphData C S where
  numVertices := G.numVertices + 1
  numEdges := G.numEdges + 1
  vertex := Fin.lastCases (G.edge e₀ τ) G.vertex
  edge j t := G.edge (subdivEdge e₀ j) (subdivLo τ j + (subdivHi e₀ τ j - subdivLo τ j) * t)
  source := Fin.lastCases (Fin.last G.numVertices) fun i => (G.source i).castSucc
  target := Fin.lastCases (G.target e₀).castSucc fun i =>
    if i = e₀ then Fin.last G.numVertices else (G.target i).castSucc
  colour := col
  halfEdges := subdivHalves e₀ G.halfEdges
  vertexColour := c

@[simp]
theorem subdivData_vertex_castSucc (G : GraphData C S) (e₀ : Fin G.numEdges) (τ : ℝ)
    (col : Fin (G.numEdges + 1) → C)
    (c : ∀ v, 𝟙_ C ⟶ lineObj ((subdivHalves e₀ G.halfEdges v).map fun a => (col a.1, a.2)))
    (v : Fin G.numVertices) : (subdivData G e₀ τ col c).vertex v.castSucc = G.vertex v := by
  simp [subdivData]

@[simp]
theorem subdivData_vertex_last (G : GraphData C S) (e₀ : Fin G.numEdges) (τ : ℝ)
    (col : Fin (G.numEdges + 1) → C)
    (c : ∀ v, 𝟙_ C ⟶ lineObj ((subdivHalves e₀ G.halfEdges v).map fun a => (col a.1, a.2))) :
    (subdivData G e₀ τ col c).vertex (Fin.last G.numVertices) = G.edge e₀ τ := by
  simp [subdivData]

theorem subdivData_halfEdges_castSucc (G : GraphData C S) (e₀ : Fin G.numEdges) (τ : ℝ)
    (col : Fin (G.numEdges + 1) → C)
    (c : ∀ v, 𝟙_ C ⟶ lineObj ((subdivHalves e₀ G.halfEdges v).map fun a => (col a.1, a.2)))
    (v : Fin G.numVertices) :
    (subdivData G e₀ τ col c).halfEdges v.castSucc = (G.halfEdges v).map (subdivHalf e₀) := by
  simp [subdivData, subdivHalves]

theorem subdivData_halfEdges_last (G : GraphData C S) (e₀ : Fin G.numEdges) (τ : ℝ)
    (col : Fin (G.numEdges + 1) → C)
    (c : ∀ v, 𝟙_ C ⟶ lineObj ((subdivHalves e₀ G.halfEdges v).map fun a => (col a.1, a.2))) :
    (subdivData G e₀ τ col c).halfEdges (Fin.last G.numVertices) =
      [(e₀.castSucc, false), (Fin.last G.numEdges, true)] := by
  simp [subdivData, subdivHalves]

/-- A half-edge at an old vertex runs along the old one, slowed down. -/
theorem germ_subdivHalf (G : GraphData C S) (e₀ : Fin G.numEdges) (τ : ℝ)
    (col : Fin (G.numEdges + 1) → C)
    (c : ∀ v, 𝟙_ C ⟶ lineObj ((subdivHalves e₀ G.halfEdges v).map fun a => (col a.1, a.2)))
    (y : Fin G.numEdges × Bool) (u : ℝ) :
    (subdivData G e₀ τ col c).germ (subdivHalf e₀ y) u =
      G.germ y ((subdivHi e₀ τ (subdivHalf e₀ y).1 - subdivLo τ (subdivHalf e₀ y).1) * u) := by
  obtain ⟨e, _ | _⟩ := y
  · rcases eq_or_ne e e₀ with rfl | hne
    · simp only [GraphData.germ, subdivData, subdivHalf, if_true, subdivEdge_last, subdivLo,
        subdivHi, Fin.lastCases_last, cond_false]
      congr 1
      ring
    · simp [GraphData.germ, subdivData, subdivHalf, hne, subdivLo, subdivHi]
  · rcases eq_or_ne e e₀ with rfl | hne
    · simp [GraphData.germ, subdivData, subdivHalf, subdivLo, subdivHi]
    · simp [GraphData.germ, subdivData, subdivHalf, hne, subdivLo, subdivHi]

variable {e₀ τ}

/-- The intervals of the new edges lie in the old ones. -/
theorem subdivInterval (hτ : τ ∈ Ioo (0 : ℝ) 1) (j : Fin (n + 1)) :
    0 ≤ subdivLo τ j ∧ subdivLo τ j < subdivHi e₀ τ j ∧ subdivHi e₀ τ j ≤ 1 := by
  induction j using Fin.lastCases with
  | last => simp [subdivLo, subdivHi, hτ.1.le, hτ.2]
  | cast i =>
    simp only [subdivLo, subdivHi, Fin.lastCases_castSucc]
    split_ifs <;> simp [hτ.1, hτ.2.le]

/-- An inner time of a new edge is an inner time of the old one. -/
theorem subdivTime_mem (hτ : τ ∈ Ioo (0 : ℝ) 1) (j : Fin (n + 1)) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    subdivLo τ j + (subdivHi e₀ τ j - subdivLo τ j) * t ∈
      Ioo (subdivLo τ j) (subdivHi e₀ τ j) := by
  obtain ⟨-, h, -⟩ := subdivInterval (e₀ := e₀) hτ j
  constructor <;> nlinarith [ht.1, ht.2]

/-- An inner time is one of one new edge only, and never the time of the new vertex. -/
theorem subdivTime_inj {j j' : Fin (n + 1)} {x : ℝ}
    (hj : subdivEdge e₀ j = subdivEdge e₀ j')
    (hx : x ∈ Ioo (subdivLo τ j) (subdivHi e₀ τ j))
    (hx' : x ∈ Ioo (subdivLo τ j') (subdivHi e₀ τ j')) : j = j' := by
  induction j using Fin.lastCases with
  | last =>
    induction j' using Fin.lastCases with
    | last => rfl
    | cast i =>
      simp only [subdivEdge_last, subdivEdge_castSucc] at hj
      subst hj
      simp [subdivLo, subdivHi] at hx hx'
      linarith
  | cast i =>
    induction j' using Fin.lastCases with
    | last =>
      simp only [subdivEdge_last, subdivEdge_castSucc] at hj
      subst hj
      simp [subdivLo, subdivHi] at hx hx'
      linarith
    | cast i' => simpa using hj

/-- The new vertex is at no inner time. -/
theorem subdivTime_ne (hτ : τ ∈ Ioo (0 : ℝ) 1) {j : Fin (n + 1)} (hj : subdivEdge e₀ j = e₀)
    {x : ℝ} (hx : x ∈ Ioo (subdivLo τ j) (subdivHi e₀ τ j)) : x ≠ τ := by
  rintro rfl
  induction j using Fin.lastCases with
  | last => simp [subdivLo] at hx
  | cast i =>
    simp only [subdivEdge_castSucc] at hj
    simp [subdivHi, hj] at hx

omit τ in
/-- The half-edges of an old vertex stay different. -/
theorem subdivHalf_injective : Function.Injective (subdivHalf e₀) := by
  intro a b h
  unfold subdivHalf at h
  split_ifs at h with ha hb hb
  · rw [ha, hb]
  · exact absurd (Prod.ext_iff.1 h).1.symm (Fin.castSucc_lt_last b.1).ne
  · exact absurd (Prod.ext_iff.1 h).1 (Fin.castSucc_lt_last a.1).ne
  · exact Prod.ext (Fin.castSucc_inj.1 (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2

end BordismPresentation.StringNets
