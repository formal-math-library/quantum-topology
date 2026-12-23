import Canon.BordismPresentation.StringNet.Value
import Canon.Lemmas.BordismPresentation.StringNet.Words.DualLetter

/-!
# Coloured graphs with all edges reversed

The edges of a coloured graph may all be stored in the other direction, with dual colours.

## Main definitions and results

* `BordismPresentation.StringNets.reverseData`: the reversed graph.
* `BordismPresentation.StringNets.isStar_reverse`: its stars.
* `BordismPresentation.StringNets.Relabelled.unique`: there is only one value with the dual letters.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {D : C → C} (θ : ∀ X : C, (Xᘁ : C) ≅ D X) {S : Type s}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- The ends of the half-edges at a vertex, with the edges reversed. -/
theorem map_dualLetter_ends (D : C → C) {n : ℕ} (col : Fin n → C) (H : List (Fin n × Bool)) :
    (H.map fun a => (col a.1, a.2)).map (dualLetter D) =
      (H.map fun a => (a.1, !a.2)).map fun a => (D (col a.1), a.2) := by
  simp [Function.comp_def]

/-- **The graph with all edges reversed**, and with the colours `D X` for the duals of the colours
`X`. -/
def reverseData (G : GraphData C S) : GraphData C S where
  numVertices := G.numVertices
  numEdges := G.numEdges
  vertex := G.vertex
  edge e t := G.edge e (1 - t)
  source := G.target
  target := G.source
  colour e := D (G.colour e)
  halfEdges v := (G.halfEdges v).map fun a => (a.1, !a.2)
  vertexColour v := G.vertexColour v ≫ (relabel (dualLetterIso θ) (G.ends v)).hom ≫
    castLine (map_dualLetter_ends D G.colour (G.halfEdges v))

/-- A leg with the dual letter. -/
def dualLeg (D : C → C) (x : Leg C) : Leg C :=
  ⟨x.point, dualLetter D x.colour⟩

variable {θ}

/-- The half-edges are the same, with the other sign. -/
theorem germ_reverse (G : GraphData C S) (a : Fin G.numEdges × Bool) (t : ℝ) :
    (reverseData θ G).germ (a.1, !a.2) t = G.germ a t := by
  obtain ⟨e, _ | _⟩ := a <;> simp [GraphData.germ, reverseData]

/-- The reversed graph has the same points. -/
theorem support_reverse (G : GraphData C S) : (reverseData θ G).support = G.support := by
  have h : ∀ e, (reverseData θ G).edge e '' Icc (0 : ℝ) 1 = G.edge e '' Icc (0 : ℝ) 1 := by
    intro e
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, congrArg (G.edge e) (by ring)⟩
  exact congrArg (range G.vertex ∪ ·) (iUnion_congr h)

/-- A star stays a star. -/
theorem isStar_reverse {G : GraphData C S} {h : ℂ → S} {Q : Set ℂ} {v : Fin G.numVertices} {m : ℂ}
    {q : List ℂ} (H : G.IsStar h Q v m q) : (reverseData θ G).IsStar h Q v m q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := H
  refine ⟨h1, h2, h3.trans (List.length_map ..).symm, h4, fun i a z ha hz => ?_, h6,
    fun e t ht hm => h7 e (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ hm⟩
  obtain ⟨b, hb, hba⟩ : ∃ b : Fin G.numEdges × Bool, (G.halfEdges v)[i]? = some b ∧
      (b.1, !b.2) = a := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans ha)
  obtain ⟨ψ, hψ⟩ := h5 i b z hb hz
  refine ⟨ψ, hψ.1, hψ.2.1, hψ.2.2.1, hψ.2.2.2.1, fun t ht => ?_⟩
  rw [← hba]
  exact (germ_reverse G b (ψ t)).trans (hψ.2.2.2.2 t ht)

/-- There is only one value with the dual letters. -/
theorem Relabelled.unique {L L' K K' : List (C × Bool)} {h : L.map (dualLetter D) = K}
    {h' : L'.map (dualLetter D) = K'} {f : lineObj L ⟶ lineObj L'} {g g' : lineObj K ⟶ lineObj K'}
    (hg : Relabelled (dualLetterIso θ) h h' f g) (hg' : Relabelled (dualLetterIso θ) h h' f g') :
    g = g' := by
  have := hg.symm.trans hg'
  simpa using this

end BordismPresentation.StringNets
