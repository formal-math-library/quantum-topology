/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.MarkedSurface.SnakeGraph.CrossingPath
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.CurveOrbits

/-!
# The closed path of the strand of a loop

The colouring of a crossingless loop has no spot on the boundary and its spots are those of one
closed strand: the spots met by walking along it, each with the spot at the other end of its
segment, are all spots, each once. A closed path of triangles is the path of this strand when it
leaves and enters its triangles through the sides of these spots.

## Main definitions

* `Canon.TriangleGluing.IsStrandWalk`: a closed walk along one strand through all spots.
* `Canon.TriangleGluing.IsStrandPath`: a path of triangles follows such a walk.

## Main results

* `Canon.MarkedSurface.ShiftBoxes.HasNormalColour.exists_isStrandWalk`
-/

noncomputable section

open Function
open scoped Manifold

namespace Canon

open Skein TriangleGluing

namespace TriangleGluing

variable {E F : Type*} {G : TriangleGluing E F} {c : F × Fin 3 → ℕ}

/-- A closed walk of `d` steps along a strand that meets every spot of the colouring once, either
as the spot it stands on or as the other end of the segment there. -/
structure IsStrandWalk (hc : G.IsCornerData fun k => (c k : ℤ)) {d : ℕ}
    (q : Fin (d + 1) → Spot c) : Prop where
  /-- The walk has a step. -/
  pos : 0 < d
  /-- The walk closes up. -/
  closed : q (Fin.last d) = q 0
  /-- Each step goes along the segment and across the edge. -/
  step : ∀ j : Fin d, q j.succ = strandStep hc (q j.castSucc)
  /-- Every spot is met once. -/
  bijective : Bijective fun p : Fin d × Bool =>
    bif p.2 then otherEnd c (q p.1.castSucc) else q p.1.castSucc
  /-- No spot is on the boundary. -/
  interior : ∀ r : Spot c, ¬G.IsBoundarySide r.1

variable {F' ι E' : Type*} {side : F' → Fin 3 → ι ⊕ E'}

/-- A path of triangles, its faces sent to those of the gluing by `φ`, is the path of the strand
of a colouring: some walk through all spots leaves and enters by its sides. -/
def IsStrandPath (hc : G.IsCornerData fun k => (c k : ℤ)) (φ : F' → F) {d : ℕ}
    (p : _root_.MarkedSurface.CrossingPath side d) : Prop :=
  ∃ q : Fin (d + 1) → Spot c, IsStrandWalk hc q ∧
    ∀ j : Fin d, (φ (p.face j.castSucc), p.exit j) = (otherEnd c (q j.castSucc)).1 ∧
      (φ (p.face j.succ), p.entry j) = (q j.succ).1

variable {hc : G.IsCornerData fun k => (c k : ℤ)}

/-- Away from the boundary the other end of a spot is never on its walk. -/
theorem otherEnd_ne_iterate_strandStep [Finite F] (hint : ∀ r : Spot c, ¬G.IsBoundarySide r.1) :
    ∀ (n : ℕ) (x : Spot c), otherEnd c x ≠ (strandStep hc)^[n] x
  | 0, x => otherEnd_ne c x
  | 1, x => fun h => by
    have e : (glueSpot hc (otherEnd c x)).1 = (otherEnd c x).1 := congrArg Sigma.fst h.symm
    rw [glueSpot_fst] at e
    exact hint _ (glueSide_eq_self_iff.1 e)
  | n + 2, x => fun h => by
    refine otherEnd_ne_iterate_strandStep hint n (strandStep hc x) ?_
    rw [iterate_succ_apply', iterate_succ_apply] at h
    conv_lhs => rw [strandStep, h, strandStep, involutive_glueSpot hc _, involutive_otherEnd c]

end TriangleGluing

namespace MarkedSurface.ShiftBoxes

variable {S : MarkedSurface} {B : ShiftBoxes S} {T : IdealTriangulation S}
  {D : CurveDiagram S} {c : Fin T.numFaces × Fin 3 → ℕ}

/-- **A loop is one closed strand.** The colouring of a crossingless diagram of one loop has a
closed walk along a strand through all its spots. -/
theorem HasNormalColour.exists_isStrandWalk (hc : B.HasNormalColour T D c)
    (hone : D.numCurves = 1) (hloop : ∀ i, D.isArc i = false) :
    ∃ (d : ℕ) (q : Fin (d + 1) → Spot c), IsStrandWalk hc.isCornerData q := by
  obtain ⟨hD, h, H, α, hi, -, hn⟩ := id hc
  obtain ⟨G, Tp, π, β, htri, hG, hN⟩ := hn.exists_isNormal
  obtain ⟨lab, -, -, htrans, hbd, -, hsurj, -⟩ := hN.exists_strandLabel htri hG hn
  have harc : α.numArcs = 0 := by
    rw [← numArcs_eq hi]
    show Fintype.card (ArcIndex hD.flatLink) = 0
    refine Fintype.card_eq_zero_iff.2 ⟨?_⟩
    rintro ⟨i, hi'⟩
    exact Bool.false_ne_true ((hloop i).symm.trans hi')
  have hint : ∀ r : Spot c, ¬T.gluing.IsBoundarySide r.1 := fun r hb => by
    rcases hl : lab r with i | i
    · simpa [hl] using hbd r hb
    · exact (Fin.cast harc i).elim0
  have hloops : α.numLoops = 1 := by
    rw [← hi.numLoops_eq]
    show Fintype.card (ShiftBoxes.LoopIndex hD.flatLink) = 1
    have h0 : 0 < hD.flatLink.numCurves := one_pos.trans_eq hone.symm
    refine Fintype.card_eq_one_iff.2
      ⟨⟨⟨0, h0⟩, hloop _⟩, fun i => Subtype.ext (Fin.ext ?_)⟩
    have := i.1.2.trans_eq (show hD.flatLink.numCurves = 1 from hone)
    simp only
    omega
  have : Subsingleton (Fin α.numLoops ⊕ Fin α.numArcs) := by
    rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin, harc, hloops]
  obtain ⟨q₀, -⟩ := hsurj (.inl ⟨0, one_pos.trans_eq hloops.symm⟩)
  set hcd := hn.isCornerData
  set f := strandStep hcd with hf
  obtain ⟨P, hP, hper⟩ : ∃ P, 0 < P ∧ P = minimalPeriod f q₀ := by
    obtain ⟨n, hn, hq⟩ := exists_iterate_strandStep_eq hcd q₀
    exact ⟨_, minimalPeriod_pos_of_mem_periodicPts ⟨n, hn, hq⟩, rfl⟩
  have hback : f^[P] q₀ = q₀ := hper ▸ iterate_minimalPeriod
  have hmix : ∀ i j, i < P → otherEnd c (f^[i] q₀) ≠ f^[j] q₀ := fun i j hi e => by
    refine otherEnd_ne_iterate_strandStep (hc := hcd) hint (j + (P - i)) (f^[i] q₀) (e.trans ?_)
    rw [← iterate_add_apply, show j + (P - i) + i = j + P by omega, iterate_add_apply, hback]
  refine ⟨P, fun i => f^[i] q₀, hP, by simpa using hback, fun j => ?_, ⟨?_, ?_⟩, hint⟩
  · simp only [Fin.val_succ, Fin.val_castSucc]
    exact iterate_succ_apply' f _ q₀
  · rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ e <;> simp only [cond_false, cond_true, Fin.val_castSucc] at e
    · exact Prod.ext (Fin.ext (iterate_injOn_Iio_minimalPeriod
        (show (i : ℕ) < _ from hper ▸ i.2) (show (j : ℕ) < _ from hper ▸ j.2) e)) rfl
    · exact absurd e.symm (hmix _ _ j.2)
    · exact absurd e (hmix _ _ i.2)
    · exact Prod.ext (Fin.ext (iterate_injOn_Iio_minimalPeriod
        (show (i : ℕ) < _ from hper ▸ i.2) (show (j : ℕ) < _ from hper ▸ j.2)
        ((involutive_otherEnd c).injective e))) rfl
  · intro r
    have hall : IsAlongStrand hcd q₀ r := htrans _ (fun _ => isAlongStrand_otherEnd_iff hcd)
      (fun _ => isAlongStrand_glueSpot_iff hcd) q₀ r (Subsingleton.elim _ _) ⟨0, .inl rfl⟩
    obtain ⟨i, hi⟩ := hall
    have hmod : f^[i % P] q₀ = f^[i] q₀ := by
      rw [hper]
      exact iterate_mod_minimalPeriod_eq
    rw [← hf, ← hmod] at hi
    rcases hi with hi | hi
    · exact ⟨(⟨i % P, Nat.mod_lt _ hP⟩, false), by simpa using hi⟩
    · refine ⟨(⟨i % P, Nat.mod_lt _ hP⟩, true), ?_⟩
      simp only [cond_true, Fin.val_castSucc, hi]
      exact involutive_otherEnd c r

end MarkedSurface.ShiftBoxes

end Canon

end
