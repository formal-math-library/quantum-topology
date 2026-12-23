/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.TrivialRT.StateSum
import Canon.Lemmas.DefectTQFT.TrivialRT.Congr

/-!
# The ends seen through their vertices

The state sum does not see the maps of the ends off the vertices of the ends.

## Main results

* `DefectTQFT.GraphChoices.stateSum_congr_ends`: the state sums agree.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex

variable {k : Type u} [Field k] {K : StratifiedComplex (trivialRTLabel k) 0}

namespace GraphChoices

/-- The state sum sees the maps of the ends on the vertices of the ends alone. -/
theorem stateSum_congr_ends (c : GraphChoices K)
    {M N : StratifiedComplex (trivialRTLabel k) 1} {fi fi' fo fo' : ℕ → ℕ}
    (hi : Set.EqOn fi fi' M.vertices) (ho : Set.EqOn fo fo' N.vertices)
    (cin : ObjectColouring M) (cout : ObjectColouring N) :
    c.stateSum fi fo cin cout = c.stateSum fi' fo' cin cout := by
  have key : ∀ {O : StratifiedComplex (trivialRTLabel k) 1} {f f' : ℕ → ℕ},
      Set.EqOn f f' O.vertices → ∀ s ∈ O.faces, s.image f = s.image f' := fun hf s hs =>
    image_congr fun v hv => hf (mem_vertices_of_mem hs hv)
  have hM : (·.image fi) '' M.faces = (·.image fi') '' M.faces := Set.image_congr (key hi)
  have hN : (·.image fo) '' N.faces = (·.image fo') '' N.faces := Set.image_congr (key ho)
  have hw : simplexWeight M N fi fo = simplexWeight M N fi' fo' := by
    funext s
    unfold simplexWeight
    rw [hM, hN]
  have hS : ∀ {O : StratifiedComplex (trivialRTLabel k) 1} {f f' : ℕ → ℕ},
      Set.EqOn f f' O.vertices → ∀ a (p : Prop) [Decidable p] (col : ObjectColouring O),
      surfaceEndWeight (K := K) a f p col = surfaceEndWeight a f' p col := by
    intro O f f' hf a p _ col
    refine finprod_eq_of_bijective _
      (Equiv.subtypeEquivRight fun q : SurfaceCell O × SurfaceCell K => by
        rw [key hf _ (SurfaceCell.mem_faces q.1)]).bijective fun q => ?_
    simp only [key hf _ (SurfaceCell.mem_faces q.1.1)]
    rfl
  have hL : ∀ {O : StratifiedComplex (trivialRTLabel k) 1} {f f' : ℕ → ℕ},
      Set.EqOn f f' O.vertices → ∀ x (col : ObjectColouring O),
      c.lineEndWeight x f col = c.lineEndWeight x f' col := by
    intro O f f' hf x col
    exact finprod_eq_of_bijective _
      (Equiv.subtypeEquivRight fun q : LineCell O × (Σ e : LineCell K, {v : ℕ // v ∈ e.cell}) => by
        rw [key hf _ (LineCell.mem_faces q.1)]).bijective fun q => rfl
  have hV : ∀ x, (∏ᶠ z : LineVertex K M N fi fo, c.lineVertexWeight M N fi fo x z) =
      ∏ᶠ z : LineVertex K M N fi' fo', c.lineVertexWeight M N fi' fo' x z := fun x =>
    finprod_eq_of_bijective _ (Equiv.subtypeEquivRight fun p : ℕ × LineMultimodule k => by
      rw [hM, hN]).bijective fun z => rfl
  simp only [stateSum, regionWeight, triangleWeight, triangleExponent, edgeWeight, hw, hS hi,
    hS ho, hL hi, hL ho, hV]

end GraphChoices

end DefectTQFT

end
