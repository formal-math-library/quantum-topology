/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Delta.CollarPieces
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.ReplaceOriented
import Canon.Lemmas.Manifold.SphereFundamentalCycle

/-!
# The free faces of a system sign a pattern

If the triangles of a closed pattern are the free faces of a system, the signs with which the
system leaves them direct the pattern: the boundary of the chain of the system has no boundary,
and an edge is a side of two triangles only.

## Main results

* `FieldTheoryResults.RimSystem.eq_of_tri_eq`: a triangle of a closed pattern is known by its map.
* `FieldTheoryResults.RimSystem.isClosedPattern_freeSigns`: the pattern with the signs of the system.
-/

open Function Set AlgebraicTopology SingularSimplex
open DefectTQFT DefectTQFT.TetraSystem
open FieldTheoryResults.DeltaSurface (IsClosedPattern eq_or_eq_mate)
open scoped Simplicial

noncomputable section

namespace FieldTheoryResults.RimSystem

/-- Two sides that cancel are run through in opposite senses. -/
theorem direction_of_cancel : ∀ (k k' : Fin 3) (u u' : Bool),
    ((-1 : ℤ) ^ (k : ℕ) * if u then 1 else -1) + (-1) ^ (k' : ℕ) * (if u' then 1 else -1) = 0 →
      ((!u) == decide (k = 1)) = !((!u') == decide (k' = 1)) := by
  decide

variable {X : Type} [TopologicalSpace X] {n : ℕ} {tri : Fin n → C(stdSimplex ℝ (Fin 3), X)}
  {positive : Fin n → Bool} {mate : Fin n × Fin 3 → Fin n × Fin 3}
  (h : IsClosedPattern tri positive mate)

include h

/-- A triangle of a closed pattern is known by its map. -/
theorem eq_of_tri_eq {i i' : Fin n} (e : tri i = tri i') : i = i' := by
  have hb : ∀ r, (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)) r ≠ 0 := fun _ =>
    inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  rcases eq_or_eq_mate h.mate_mate (x := stdSimplex.barycenter) (Finset.card_le_one.2
    fun r hr => absurd (Finset.mem_filter.1 hr).2 (hb r))
    (h.glued (i, stdSimplex.barycenter) (i', stdSimplex.barycenter) (by rw [e])) with
    ⟨e', -⟩ | ⟨k, hk, -, -⟩
  exacts [e', absurd hk (hb k)]

/-- The sides with one map are a side and its mate. -/
theorem eq_or_eq_mate_of_side_eq {a b : Fin n × Fin 3}
    (e : (tri b.1).comp ⟨stdSimplex.map b.2.succAbove, stdSimplex.continuous_map _⟩ =
      (tri a.1).comp ⟨stdSimplex.map a.2.succAbove, stdSimplex.continuous_map _⟩) :
    b = a ∨ b = mate a := by
  set m : stdSimplex ℝ (Fin 2) := stdSimplex.barycenter
  have hm : ∀ r, m r ≠ 0 := fun _ => inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have only : ∀ {k r : Fin 3}, stdSimplex.map k.succAbove m r = 0 → r = k := fun {k r} hr => by
    by_contra hne
    obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hne
    exact hm s ((stdSimplex.map_succAbove_apply k m s).symm.trans hr)
  rcases eq_or_eq_mate h.mate_mate (x := stdSimplex.map a.2.succAbove m) (Finset.card_le_one.2
    fun r hr r' hr' => (only (Finset.mem_filter.1 hr).2).trans
      (only (Finset.mem_filter.1 hr').2).symm)
    (h.glued (a.1, _) (b.1, stdSimplex.map b.2.succAbove m)
      (DFunLike.congr_fun e m).symm) with ⟨e₁, e₂⟩ | ⟨k, hk, e₁, e₂⟩
  · refine .inl (Prod.ext e₁.symm (only (k := a.2) ?_))
    rw [e₂]
    exact stdSimplex.map_succAbove_apply_self _ _
  · obtain rfl := only hk
    refine .inr (Prod.ext e₁ (only (k := b.2) ?_).symm)
    rw [e₂, DeltaSurface.map_perm_apply,
      (Equiv.symm_apply_eq _).2 (Orbifold.edgeTransfer_self _ _).symm]
    exact stdSimplex.map_succAbove_apply_self _ _

/-- **The pattern with the signs of the system.** -/
theorem isClosedPattern_freeSigns {W : Type} [TopologicalSpace W] {B : Set W}
    (T : TetraSystem W B) {j : C(X, W)} (hj : Injective j) (slot : Fin n → Fin T.card × Fin 4)
    (hfree : ∀ i, T.mate (slot i) = none)
    (hslot : ∀ i, (T.2 (slot i).1).comp
      ⟨stdSimplex.map (slot i).2.succAbove, stdSimplex.continuous_map _⟩ = j.comp (tri i))
    (hall : ∀ a, T.mate a = none → ∃ i, slot i = a) :
    IsClosedPattern tri (fun i => !T.outgoing (slot i)) mate := by
  classical
  refine ⟨h.mate_mate, h.mate_ne, h.tri_edge, fun a => ?_, h.glued, h.surjective⟩
  set side : Fin n × Fin 3 → C(stdSimplex ℝ (Fin 2), W) := fun b =>
    j.comp ((tri b.1).comp ⟨stdSimplex.map b.2.succAbove, stdSimplex.continuous_map _⟩)
  set coeff : Fin n × Fin 3 → ℤ := fun b =>
    (-1) ^ (b.2 : ℕ) * if T.outgoing (slot b.1) then 1 else -1
  have hinj : Injective slot := fun i i' e => by
    have e' : j.comp (tri i) = j.comp (tri i') := by rw [← hslot i, ← hslot i', e]
    exact eq_of_tri_eq h (ContinuousMap.ext fun q => hj (DFunLike.congr_fun e' q))
  have hsum : ∑ b, Finsupp.single (ofMap (side b)) (coeff b) = 0 := by
    have h0 := congrArg (singularChainBoundary W 2) T.boundary_chain
    rw [singularChainBoundary_singularChainBoundary, map_sum,
      show (Finset.univ.filter fun c => T.mate c = none) = Finset.univ.image slot by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hc => hall c hc, fun ⟨i, hi⟩ => hi ▸ hfree i⟩,
      Finset.sum_image fun _ _ _ _ e => hinj e] at h0
    rw [h0, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [singularChainBoundary_single_eq_sum_single]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [SingularSimplex.δ_ofMap]
    refine congrArg₂ Finsupp.single (congrArg ofMap ?_) rfl
    exact (ContinuousMap.comp_assoc j (tri i) _).symm.trans
      (congrArg (fun f : C(stdSimplex ℝ (Fin 3), W) => f.comp
        ⟨stdSimplex.map k.succAbove, stdSimplex.continuous_map _⟩) (hslot i).symm)
  have hmate : side (mate a) = side a := ContinuousMap.ext fun q =>
    congrArg j (h.tri_edge a q).symm
  have h₂ : coeff a + coeff (mate a) = 0 := by
    have h₁ := DFunLike.congr_fun hsum (ofMap (side a))
    rw [Finsupp.finsetSum_apply, Finsupp.coe_zero, Pi.zero_apply,
      ← Finset.sum_subset (Finset.subset_univ {a, mate a}) fun b _ hb => ?_,
      Finset.sum_pair (h.mate_ne a).symm, hmate, Finsupp.single_eq_same,
      Finsupp.single_eq_same] at h₁
    · exact h₁
    · refine Finsupp.single_eq_of_ne fun e => hb ?_
      have e' := congrArg SingularSimplex.toMap e
      rw [SingularSimplex.toMap_ofMap, SingularSimplex.toMap_ofMap] at e'
      rcases eq_or_eq_mate_of_side_eq h (a := a) (b := b)
        (ContinuousMap.ext fun q => hj (DFunLike.congr_fun e'.symm q)) with rfl | rfl <;> simp
  exact direction_of_cancel _ _ _ _ h₂

end FieldTheoryResults.RimSystem

end
