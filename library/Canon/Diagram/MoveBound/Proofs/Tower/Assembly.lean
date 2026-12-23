/-
The tower bound on Reidemeister moves from polygonal pictures and a piecewise linear homeomorphism.
-/
import Canon.Diagram.MoveBound.Proofs.Reduction
import Canon.Diagram.MoveBound.Proofs.Tower.Image
import Canon.Lemmas.LowDimensionalTopology.Moves.BoundedPL
import Canon.Lemmas.LowDimensionalTopology.Moves.RoundedPolygon

/-!
# Assembly of the Coward–Lackenby bound

Two halves give the bound.  The topological half: connected diagrams of equivalent oriented links
with `n` crossings together are joined within `B = exp⁽ᵃ^ⁿ⁾(n)` moves to roundings of two
polygons, one the image of the other under a homeomorphism that is piecewise linear within
`B`.  The elementary half: roundings of such polygons are joined within a tower of height `8` in
the number of vertices and `B`.

## Main results

* `LowDimensionalTopology.reidemeisterMoves_le_iteratedExp_of_pictures`.
-/

open scoped Manifold

namespace LowDimensionalTopology

open Diagram Diagram.PlaneDiagram Reidemeister

variable {k : ℕ} {A B C : PlaneDiagram k} {m m' : ℕ}

/-- Joined within fewer moves is joined within more. -/
theorem JoinedWithin.mono (h : JoinedWithin m A B) (hm : m ≤ m') : JoinedWithin m' A B := by
  obtain ⟨l, hl, hE⟩ := h
  exact ⟨l, hl.trans hm, hE⟩

/-- Two sequences of moves in a row. -/
theorem JoinedWithin.trans (h : JoinedWithin m A B) (h' : JoinedWithin m' B C) :
    JoinedWithin (m + m') A C := by
  obtain ⟨l, hl, E, hE0, hE, hlast⟩ := h
  obtain ⟨l', hl', E', hE0', hE', hlast'⟩ := h'
  obtain ⟨G, hG0, hG, -, hGlast⟩ := exists_steps_trans (P := fun _ => True) E hE (fun _ => trivial)
    E' hE' (fun _ => trivial) (hE0' ▸ hlast)
  exact ⟨l + l', add_le_add hl hl', G, hG0.trans hE0, hG, hGlast.trans hlast'⟩

/-- A sequence of moves can be run backwards. -/
theorem JoinedWithin.symm (h : JoinedWithin m A B) : JoinedWithin m B A := by
  obtain ⟨l, hl, E, hE0, hE, hlast⟩ := h
  obtain ⟨G, hG0, hG, -, hGlast⟩ := exists_steps_symm (P := fun _ => True) E hE (fun _ => trivial)
    trivial hlast
  exact ⟨l, hl, G, hG0, hG, hE0 ▸ hGlast⟩

/-- The final arithmetic: the moves of the two halves fit below `exp⁽ᶜ^ⁿ⁾(n)`. -/
theorem towerBudget_le {a n V V' : ℕ} (ha : a + 12 ≤ 10 ^ 1000000) (hn : 0 < n)
    (hV : V ≤ iteratedExp (a ^ n) n) (hV' : V' ≤ iteratedExp (a ^ n) n) :
    iteratedExp (a ^ n) n + iteratedExp 8 (V + V' + iteratedExp (a ^ n) n) +
        iteratedExp (a ^ n) n ≤ iteratedExp ((10 ^ 1000000) ^ n) n := by
  set H := a ^ n with hH
  have h₁ : V + V' + iteratedExp H n ≤ iteratedExp (H + 2) n := by
    have e₁ := two_mul_iteratedExp_le H hn
    have e₂ : 2 * iteratedExp (H + 1) n ≤ iteratedExp (H + 2) n :=
      two_mul_iteratedExp_le (H + 1) hn
    omega
  have h₂ : iteratedExp 8 (V + V' + iteratedExp H n) ≤ iteratedExp (H + 10) n := by
    refine (iteratedExp_mono_right 8 h₁).trans (le_of_eq ?_)
    rw [← iteratedExp_add, add_comm 8, add_assoc]
  have h₃ : iteratedExp H n ≤ iteratedExp (H + 10) n :=
    iteratedExp_le_iteratedExp (Nat.le_add_right H 10) le_rfl
  have h₄ : 2 * iteratedExp (H + 10) n ≤ iteratedExp (H + 11) n :=
    two_mul_iteratedExp_le (H + 10) hn
  have h₅ : 2 * iteratedExp (H + 11) n ≤ iteratedExp (H + 12) n :=
    two_mul_iteratedExp_le (H + 11) hn
  refine le_trans (by omega) (h₅.trans (iteratedExp_le_iteratedExp ?_ le_rfl))
  calc H + 12 ≤ a ^ n + 12 ^ n := Nat.add_le_add_left (Nat.le_self_pow hn.ne' 12) _
    _ ≤ (a + 12) ^ n := pow_add_pow_le (Nat.zero_le a) (Nat.zero_le 12) hn.ne'
    _ ≤ _ := Nat.pow_le_pow_left ha n

/-- **The tower bound from its two halves.**

`hpictures`: connected diagrams `A`, `A'` of equivalent oriented links with `n > 0` crossings
together are joined within `b = exp⁽ᵃ^ⁿ⁾(n)` moves to roundings of polygons `v` and `w` with at
most `b` vertices, where a homeomorphism that is piecewise linear within `b` takes `v` to `w`,
component by component and with the directions, wherever the vertices are.

`hmoves`: roundings of two such polygons are joined within a tower of height `8` in the numbers of
vertices plus the bound of the homeomorphism. -/
theorem reidemeisterMoves_le_iteratedExp_of_pictures {a : ℕ} (ha : a + 12 ≤ 10 ^ 1000000)
    (hpictures : ∀ (k : ℕ) (A A' : PlaneDiagram k)
      (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k),
      A.IsDiagramOf L → A'.IsDiagramOf L' → A.IsConnected → A'.IsConnected →
      0 < A.crossingNumber + A'.crossingNumber → L.Equivalent L' →
      let b := iteratedExp (a ^ (A.crossingNumber + A'.crossingNumber))
        (A.crossingNumber + A'.crossingNumber)
      ∃ (m m' : ℕ) (_ : NeZero m) (_ : NeZero m')
        (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3))
        (w : Fin k × ZMod m' → EuclideanSpace ℝ (Fin 3))
        (h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (E E' : PlaneDiagram k),
        3 ≤ m ∧ 3 ≤ m' ∧ k * m ≤ b ∧ k * m' ≤ b ∧
        IsEmbedded (cyclicNext (Fin k) m) v ∧ Regular (cyclicNext (Fin k) m) v ∧
        IsEmbedded (cyclicNext (Fin k) m') w ∧ Regular (cyclicNext (Fin k) m') w ∧
        IsPLWithin b h ∧ Tower.IsImage h v w ∧
        IsRoundingOf E v ∧ IsRoundingOf E' w ∧ JoinedWithin b A E ∧ JoinedWithin b A' E')
    (hmoves : ∀ (k m m' N : ℕ) [NeZero m] [NeZero m']
      (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3))
      (w : Fin k × ZMod m' → EuclideanSpace ℝ (Fin 3))
      (h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (E E' : PlaneDiagram k),
      3 ≤ m → 3 ≤ m' → IsEmbedded (cyclicNext (Fin k) m) v → Regular (cyclicNext (Fin k) m) v →
      IsEmbedded (cyclicNext (Fin k) m') w → Regular (cyclicNext (Fin k) m') w →
      IsPLWithin N h → Tower.IsImage h v w → IsRoundingOf E v → IsRoundingOf E' w →
      JoinedWithin (iteratedExp 8 (k * m + k * m' + N)) E E')
    {k : ℕ} (L₁ L₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (D₁ D₂ : PlaneDiagram k) (hD₁ : D₁.IsDiagramOf L₁) (hD₂ : D₂.IsDiagramOf L₂)
    (hc₁ : D₁.IsConnected) (hc₂ : D₂.IsConnected) (n : ℕ)
    (hn : D₁.crossingNumber + D₂.crossingNumber = n) (hpos : 0 < n) :
    (L₁.Equivalent L₂ → ∃ m ≤ iteratedExp ((10 ^ 1000000) ^ n) n,
      ∃ E : Fin (m + 1) → PlaneDiagram k, E 0 = D₁ ∧
        (∀ i : Fin m, (E i.castSucc).ReidemeisterStep (E i.succ)) ∧
        (E (Fin.last m)).PlaneIsotopic D₂) ∧
    (L₁.UnorientedEquivalent L₂ → ∃ m ≤ iteratedExp ((10 ^ 1000000) ^ n) n,
      ∃ E : Fin (m + 1) → PlaneDiagram k, E 0 = D₁ ∧
        (∀ i : Fin m, (E i.castSucc).ReidemeisterStep (E i.succ)) ∧
        (E (Fin.last m)).UnorientedPlaneIsotopic D₂) := by
  refine reidemeisterMoves_le_of_oriented (fun k A A' L L' hA hA' hc hc' hN hL => ?_)
    L₁ L₂ D₁ D₂ hD₁ hD₂ hc₁ hc₂ n hn hpos
  obtain ⟨m, m', hm0, hm0', v, w, h, E, E', hm, hm', hV, hV', hemb, hreg, hemb', hreg', hPL, himg,
    hE, hE', hAE, hAE'⟩ := hpictures k A A' L L' hA hA' hc hc' hN hL
  exact ((hAE.trans (hmoves k m m' _ v w h E E' hm hm' hemb hreg hemb' hreg' hPL himg hE hE')).trans
    hAE'.symm).mono (towerBudget_le ha hN hV hV')

end LowDimensionalTopology
