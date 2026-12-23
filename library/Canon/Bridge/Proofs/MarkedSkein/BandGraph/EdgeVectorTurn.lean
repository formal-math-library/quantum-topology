/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.EdgeVectors
import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.Spots

/-!
# The cross ratio of an interior edge

In the exponents of the shifted edges the cross ratio of the quadrilateral of an interior edge,
the two sides after the edge over the two before it, is twice the edge.

## Main results

* `Canon.TriangleGluing.two_smul_single_add_edgeVector`
-/

noncomputable section

open Matrix

namespace Canon.TriangleGluing

variable {E F : Type*} (G : TriangleGluing E F) [Fintype E] [Fintype F]
  (hc : ∀ c, ¬Relation.TransGen G.NextCorner c c)

include hc in
open scoped Classical in
/-- **The cross ratio of an interior edge is twice the edge.** -/
theorem two_smul_single_add_edgeVector {h : F × Fin 3} (hh : ¬G.IsBoundarySide h) :
    2 • (Pi.single (G.side h.1 h.2) 1 : E → ℤ) +
        (G.edgeVector (G.side h.1 (h.2 + 2)) +
          G.edgeVector (G.side (G.glueSide h).1 ((G.glueSide h).2 + 2))) =
      G.edgeVector (G.side h.1 (h.2 + 1)) +
        G.edgeVector (G.side (G.glueSide h).1 ((G.glueSide h).2 + 1)) := by
  set e := G.side h.1 h.2 with he
  set x : E → ℤ := Pi.single e 2
  have hx : G.IsBalanced x := fun f => by
    have : ∀ i, Even (x i) := fun i => by
      rcases eq_or_ne i e with rfl | hi
      · exact ⟨1, by simp [x]⟩
      · exact ⟨0, by simp [x, hi]⟩
    exact ((this _).add (this _)).add (this _)
  have hne : G.glueSide h ≠ h := fun q => hh (glueSide_eq_self_iff.1 q)
  have hS : ∀ a : F × Fin 3, G.side a.1 a.2 = e ↔ a = h ∨ a = G.glueSide h := fun a => by
    refine ⟨fun ha => or_iff_not_imp_left.2 fun hah => (glueSide_eq_of_side_eq hah ha).symm, ?_⟩
    rintro (rfl | rfl)
    exacts [rfl, side_glueSide h]
  -- the coefficients are a column of the skew adjacency matrix
  have hcoord : ∀ i, G.edgeCoordinate x i = ∑ a : F × Fin 3,
      ((if G.side a.1 (a.2 + 1) = i ∧ G.side a.1 a.2 = e then 1 else 0) -
        if G.side a.1 a.2 = i ∧ G.side a.1 (a.2 + 1) = e then (1 : ℤ) else 0) := fun i => by
    have h₁ := dotProduct_mulVec_eq_sum_nextSide (G := G) (Pi.single i (1 : ℤ) : E → ℤ) x
    rw [single_dotProduct, one_mul] at h₁
    have hb : (if G.IsBoundaryEdge i then x i else 0) = 0 := by
      split_ifs with hi
      · exact Pi.single_eq_of_ne (fun q : i = e => hh (q ▸ hi :)) _
      · rfl
    refine mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0) ?_
    rw [G.two_mul_edgeCoordinate hx, h₁, hb, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [x, Pi.single_apply]
    split_ifs <;> simp_all
  have hsum := G.sum_edgeCoordinate_smul_edgeVector hc hx
  simp only [hcoord, Finset.sum_smul, sub_smul, ite_smul, one_smul, zero_smul] at hsum
  rw [Finset.sum_comm] at hsum
  simp only [Finset.sum_sub_distrib, ite_and, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    at hsum
  -- the second sum runs over the sides before
  let r : Equiv.Perm (F × Fin 3) := ⟨nextSide, prevSide, prevSide_nextSide, nextSide_prevSide⟩
  have hprev : ∑ a : F × Fin 3,
      (if G.side a.1 (a.2 + 1) = e then G.edgeVector (G.side a.1 a.2) else 0) =
      ∑ a : F × Fin 3,
        if G.side a.1 a.2 = e then G.edgeVector (G.side a.1 (a.2 + 2)) else 0 := by
    conv_rhs => rw [← Equiv.sum_comp r]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [r, nextSide, add_assoc]
  have hpair : ∀ g : F × Fin 3 → E → ℤ,
      ∑ a, (if G.side a.1 a.2 = e then g a else 0) = g h + g (G.glueSide h) := fun g => by
    rw [← Finset.sum_filter, show Finset.univ.filter (fun a => G.side a.1 a.2 = e) =
      {h, G.glueSide h} from Finset.ext fun a => by simp [hS], Finset.sum_pair hne.symm]
  rw [hprev, hpair, hpair] at hsum
  have h2 : (Pi.single e 2 : E → ℤ) = 2 • Pi.single e 1 := by
    rw [← Pi.single_smul]
    simp
  rw [← h2, show (Pi.single e 2 : E → ℤ) = x from rfl, ← hsum]
  abel

end Canon.TriangleGluing

end
