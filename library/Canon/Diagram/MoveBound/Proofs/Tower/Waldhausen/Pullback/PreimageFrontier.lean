/-
The darts of a piece on its frontier, and numbers on them.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.Producer
import Canon.Lemmas.NormalSurfaces.Crushing.FlatLevels
import Canon.Lemmas.NormalSurfaces.Conjugacy.Interface
import Canon.Lemmas.NormalSurfaces.Knottedness.BoundarySurface

/-!
# Numbers at the frontier

Numbers carry their own pattern.  On the edges of faces without a partner their gaps are read
from the darts of these faces, and midpoints of labels tell which edges these are.

## Main results

* `LowDimensionalTopology.Tower.carriesPattern_numbersPattern`: numbers carry their own pattern.
* `LowDimensionalTopology.Tower.edgeGaps_of_frontier_darts`: the gaps of an edge in a face without a partner.

This file contains auxiliary lemmas only.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex
open NormalSurfaces.Knottedness.Simplicial (far apex EdgeDart)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **Numbers carry their own pattern.** -/
theorem carriesPattern_numbersPattern {n N : ℕ} {v : Fin n → Fin 4 → Fin N} {h : IsStageData v}
    {x : Fin n × Fin 10 → ℕ} (hx : IsLabelledNumbers v x) :
    CarriesPattern x (h.numbersPattern hx) := by
  refine ⟨hx, fun d => (h.edgeGaps_dart x d).symm, fun p => ?_⟩
  obtain ⟨k, j, hj, h₁, h₂⟩ := h.exists_disc_arc hx p
  have hspot : ∀ q, h.pointSpot q = edgePoint (h.dartCoord q.1).2.1 (far (h.dartCoord q.1).2)
      ((q.2.1 + 1 : ℕ) / (h.edgePoints x q.1 + 1 : ℕ)) := fun q => by
    rw [IsStageData.pointSpot, h.edgeGaps_dart x]
    push_cast
    rfl
  rw [hspot] at h₁ h₂
  refine ⟨k, j, hj, fun q hq => ?_⟩
  rcases List.mem_pair.1 hq with rfl | rfl
  exacts [h₁, h₂]

/-- The midpoint of two labels of a tetrahedron. -/
theorem midpoint_mem_tetrahedraSpace {d : ℕ × List (List ℕ)} {a b : Fin (d.1 + 1)} {l : List ℕ}
    (hl : l ∈ d.2) (ha : (a : ℕ) ∈ l) (hb : (b : ℕ) ∈ l) :
    (1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1 ∈ tetrahedraSpace d := by
  refine NormalSurfaces.Conjugacy.mem_tetrahedraSpace.2 ⟨l, hl, convex_stdSimplex ℝ _
    (single_mem_stdSimplex ℝ a) (single_mem_stdSimplex ℝ b) (by norm_num) (by norm_num)
    (by norm_num), fun i hi => ?_⟩
  have h₁ : i ≠ a := fun e => hi (e ▸ ha)
  have h₂ : i ≠ b := fun e => hi (e ▸ hb)
  simp [h₁, h₂]

/-- The labels of a midpoint. -/
theorem midpoint_apply_ne_zero_iff {N : ℕ} {a b i : Fin N} :
    ((1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1 : Fin N → ℝ) i ≠ 0 ↔
      i = a ∨ i = b := by
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  constructor
  · intro h
    by_contra hcon
    rw [not_or] at hcon
    simp [hcon.1, hcon.2] at h
  · rintro (rfl | rfl) <;> split_ifs <;> first | (norm_num; done) | simp_all

/-- **The gaps of an edge in a face without a partner.**  If the darts of such faces have at most
one point, just the ones with `Q` at their ends, an edge in such a face has two gaps just with `Q`
at its ends. -/
theorem edgeGaps_of_frontier_darts {n N : ℕ} {v : Fin n → Fin 4 → Fin N} {h : IsStageData v}
    {x : Fin n × Fin 10 → ℕ} (hx : IsLabelledNumbers v x) {Q : Fin N → Fin N → Prop}
    (hsymm : ∀ a b, Q a b → Q b a) (hirr : ∀ a, ¬ Q a a)
    (hlake : ∀ e, h.simplicialComplex.kind e ≠ .glued → h.edgePoints x e ≤ 1 ∧
      (h.edgePoints x e = 1 ↔ Q (v (h.dartCoord e).1 (h.dartCoord e).2.1)
        (v (h.dartCoord e).1 (far (h.dartCoord e).2))))
    {t : Fin n} {i i' : Fin 4}
    (hface : i ≠ i' → ∃ e, h.simplicialComplex.kind e ≠ .glued ∧
      (∃ c, c ≠ apex (h.dartCoord e).2 ∧ v (h.dartCoord e).1 c = v t i) ∧
      ∃ c, c ≠ apex (h.dartCoord e).2 ∧ v (h.dartCoord e).1 c = v t i') :
    edgeGaps x t i i' ≤ 2 ∧ (edgeGaps x t i i' = 2 ↔ Q (v t i) (v t i')) := by
  by_cases hii : i = i'
  · subst hii
    rw [edgeGaps_self]
    exact ⟨by omega, iff_of_false (by omega) (hirr _)⟩
  obtain ⟨e, he, ⟨c, hc, hci⟩, c', hc', hci'⟩ := hface hii
  have hcc : c ≠ c' := fun e' => hii (hx.label_injective t (hci.symm.trans (e' ▸ hci')))
  -- the dart of the face between the two corners
  obtain ⟨y', hy', hys⟩ := (by decide +kernel : ∀ (z : EdgeDart) (c c' : Fin 4),
    c ≠ apex z → c' ≠ apex z → c ≠ c' → ∃ y, (y = z ∨ y = Simplicial.rot (Simplicial.flip z) ∨
      y = Simplicial.rot (Simplicial.flip (Simplicial.rot (Simplicial.flip z)))) ∧
      ((y.1 = c ∧ far y = c') ∨ (y.1 = c' ∧ far y = c))) (h.dartCoord e).2 c c' hc hc' hcc
  obtain ⟨e', he', hco⟩ : ∃ e', h.simplicialComplex.kind e' ≠ .glued ∧
      h.dartCoord e' = ((h.dartCoord e).1, y') := by
    rcases hy' with rfl | rfl | rfl
    · exact ⟨e, he, rfl⟩
    · exact ⟨_, (kind_next_ne_iff _).2 he, h.dartCoord_next e⟩
    · refine ⟨_, (kind_next_ne_iff _).2 ((kind_next_ne_iff _).2 he),
        (h.dartCoord_next (h.simplicialComplex.next e)).trans ?_⟩
      rw [h.dartCoord_next e]
  obtain ⟨h₁, h₂⟩ := hlake e' he'
  have h₃ := h.edgeGaps_dart x e'
  simp only [hco] at h₂ h₃
  have g := hx.edgeGaps_eq _ t c c' i i' hci hci'
  rcases hys with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · rw [e₁, e₂] at h₂ h₃
    rw [← g, ← hci, ← hci', ← h₂]
    omega
  · rw [e₁, e₂] at h₂ h₃
    rw [edgeGaps_comm] at h₃
    rw [← g, ← hci, ← hci']
    exact ⟨by omega, fun e'' => hsymm _ _ (h₂.1 (by omega)),
      fun e'' => by have := h₂.2 (hsymm _ _ e''); omega⟩

end LowDimensionalTopology.Tower
