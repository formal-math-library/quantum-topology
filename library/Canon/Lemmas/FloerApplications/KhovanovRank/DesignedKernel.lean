/-
Lemmas only: the relations of a state of the designed grid are the kernel of its circles.
-/
import Canon.Lemmas.FloerApplications.KhovanovRank.CircleRelations
import Canon.Lemmas.FloerApplications.KhovanovRank.DesignedRing

/-!
# The relations of a state of the designed grid

The scalars of the boxes of a state span the forms `y e + y e' + (par e + par e') * T` of two arcs
on one circle (`FarFloer.KhovanovRank.span_boxSum_eq_span_circle`).  So, with one more variable
for the marked circle, the relations of the weighted grid of the state are the preimage of the
relations of the deformed circles (`FarFloer.KhovanovRank.relationIdeal_stateWeight_arcLift`).
-/

open Finset Function MvPolynomial Grid Grid.BraidGrid

namespace FarFloer.KhovanovRank

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))
  (p : (Braid.closureDiagram (flipWord w)).Edge) (s : (Braid.closureDiagram (flipWord w)).State)

section Forms

variable {A : Type} [CommRing A] [Algebra (ZMod 2) A] [CharP A 2]
  (y : (Braid.closureDiagram (flipWord w)).Edge → A) (T : A)
  (hy : HeightRelations w fun k t => y (arcAtHeight w k t))

include hy in
/-- **The scalars of the boxes span the forms of the arcs on one circle.** -/
theorem span_boxSum_eq_span_circle :
    Ideal.span (Set.range (boxSum w (fun k t => y (arcAtHeight w k t)) T (stateBits w s))) =
      Ideal.span {x | ∃ e e', (Braid.closureDiagram (flipWord w)).circleOf s e =
        (Braid.closureDiagram (flipWord w)).circleOf s e' ∧
          x = y e + y e' + (arcParity w p e + arcParity w p e') • T} := by
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro _ ⟨t, rfl⟩
    have h2 := CharTwo.two_eq_zero (R := A)
    have hb := hy.balance t
    have hlohi : ((hi w t).val : ZMod 2) = (lo w t).val + 1 := by simp [lo, hi]
    have hK : ∀ a b : ZMod 2, a + b + (a + b) = 0 ∧ a + b + (a + 1 + b) = 1 := by decide
    have e₀ : t.val ≤ w.length := t.isLt.le
    have e₁ : t.val + 1 ≤ w.length := t.isLt
    have hc := circleOf_arcAtHeight w s t
    refine Ideal.subset_span ?_
    by_cases hbt : stateBits w s t = sgn w t
    · rw [if_pos hbt] at hc
      refine ⟨_, _, hc (!sgn w t), ?_⟩
      simp only [arcParity_arcAtHeight w p e₀, arcParity_arcAtHeight w p e₁, (hK _ _).1, zero_smul,
        add_zero]
      cases hs : sgn w t <;> rw [hs] at hbt <;>
        simp [boxSum, slotLow, boxBase, hs, hbt, boxVar, boxRow, rowVar, side] <;>
        first
          | (ring_nf; done)
          | (ring_nf; simp [h2]; done)
          | linear_combination (norm := (ring_nf; simp [h2])) hb
    · rw [if_neg hbt] at hc
      refine ⟨_, _, hc true, ?_⟩
      simp only [Bool.toNat_true, arcParity_arcAtHeight w p e₁, hlohi, (hK _ _).2, one_smul]
      have hbt' : stateBits w s t = !sgn w t := Bool.eq_not.2 hbt
      cases hs : sgn w t <;> rw [hs] at hbt' <;>
        simp [boxSum, slotLow, boxBase, hs, hbt', boxVar, boxRow, rowVar, side] <;>
        first
          | (ring_nf; done)
          | (ring_nf; simp [h2]; done)
          | linear_combination (norm := (ring_nf; simp [h2])) hb
  · rintro _ ⟨e, e', he, rfl⟩
    exact add_add_mem_span_boxSum w p s y T hy he

omit [CommRing A] [Algebra (ZMod 2) A] [CharP A 2] in
/-- The scalar of a row is that of an arc. -/
theorem exists_rowVar_eq (x : Row w) :
    ∃ e, rowVar w (fun k t => y (arcAtHeight w k t)) x = y e := by
  rcases x with k | ⟨k, t⟩ | ⟨t, u⟩ <;> exact ⟨_, rfl⟩

omit [CommRing A] [Algebra (ZMod 2) A] [CharP A 2] in
/-- The scalar of an arc is that of a row. -/
theorem exists_rowVar_of_arc (e : (Braid.closureDiagram (flipWord w)).Edge) :
    ∃ x : Row w, rowVar w (fun k t => y (arcAtHeight w k t)) x = y e := by
  obtain ⟨k, t, ht, rfl⟩ := Braid.exists_eq_arcAt (flipWord w) e
  rw [length_flipWord] at ht
  exact ⟨.strand k ⟨t, by omega⟩, rfl⟩

include hy in
/-- **The relations of a state in the variables of the arcs.** -/
theorem relationIdeal_stateWeight_arcs :
    relationIdeal (stateWeight w (fun k t => y (arcAtHeight w k t)) T (stateBits w s)) =
      Ideal.span ({x | ∃ e e', (Braid.closureDiagram (flipWord w)).circleOf s e =
          (Braid.closureDiagram (flipWord w)).circleOf s e' ∧
            x = y e + y e' + (arcParity w p e + arcParity w p e') • T} ∪
        Set.range fun e => y e * (y e + T) + y p * (y p + T)) := by
  rw [relationIdeal_stateWeight w T (stateBits w s) hy, span_boxSum_eq_span_circle w p s y T hy,
    Ideal.span_union]
  congr 1
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro _ ⟨⟨x, x'⟩, rfl⟩
    obtain ⟨e, he⟩ := exists_rowVar_eq w y x
    obtain ⟨e', he'⟩ := exists_rowVar_eq w y x'
    simp only [SetLike.mem_coe, he, he']
    have h := add_mem
      (Ideal.subset_span (s := Set.range fun e => y e * (y e + T) + y p * (y p + T)) ⟨e, rfl⟩)
      (Ideal.subset_span (s := Set.range fun e => y e * (y e + T) + y p * (y p + T)) ⟨e', rfl⟩)
    rwa [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero] at h
  · rintro _ ⟨e, rfl⟩
    obtain ⟨x, hx⟩ := exists_rowVar_of_arc w y e
    obtain ⟨x', hx'⟩ := exists_rowVar_of_arc w y p
    exact Ideal.subset_span ⟨(x, x'), by simp only [hx, hx']⟩

end Forms

variable {σ C : Type} (ψ : MvPolynomial σ (ZMod 2) →ₐ[ZMod 2] MvPolynomial (Option C) (ZMod 2))
  (circ : (Braid.closureDiagram (flipWord w)).Edge → Option C)
  (y : (Braid.closureDiagram (flipWord w)).Edge → MvPolynomial σ (ZMod 2))
  (T : MvPolynomial σ (ZMod 2))
  (hy : HeightRelations w fun k t => y (arcAtHeight w k t))
  (hψT : ψ T = X none)
  (hψy : ∀ e, ψ (y e) = (circ e).elim 0 (fun c => X (some c)) + arcParity w p e • X none)
  (hcirc : Function.Surjective circ)
  (hiff : ∀ e e', circ e = circ e' ↔ (Braid.closureDiagram (flipWord w)).circleOf s e =
    (Braid.closureDiagram (flipWord w)).circleOf s e')
  (hp : circ p = none) (hyp : y p = 0)
  (hgen : Algebra.adjoin (ZMod 2) (insert T (Set.range y)) = ⊤)

omit hy in
/-- The relations of the weights of the lifted arcs. -/
theorem heightRelations_arcLift (hy : HeightRelations w fun k t => y (arcAtHeight w k t)) :
    HeightRelations w fun k t => arcLift (y (arcAtHeight w k t)) where
  stay t k h₁ h₂ := congrArg arcLift (hy.stay t k h₁ h₂)
  wrap k := congrArg arcLift (hy.wrap k)
  balance t := by
    have h := congrArg (rename (some : σ → Option σ)) (hy.balance t)
    rw [map_add, map_add, map_add, map_zero] at h
    simp only [arcLift]
    linear_combination h + 2 * (X none : MvPolynomial (Option σ) (ZMod 2)) *
      CharTwo.two_eq_zero (R := MvPolynomial (Option σ) (ZMod 2))

include hy hψT hψy hcirc hiff hp hyp hgen in
/-- **The relations of a state are the kernel of its circles before pinning.** -/
theorem relationIdeal_stateWeight_arcLift :
    relationIdeal (stateWeight w (fun k t => arcLift (y (arcAtHeight w k t))) (rename some T)
        (stateBits w s)) = unpinnedIdeal ψ := by
  have hs : ∀ {A : Type} [CommRing A] [Algebra (ZMod 2) A] (u : A) (z : ZMod 2),
      z • u = if decide (z = 1) then u else 0 := by
    intro A _ _ u z
    rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) z with rfl | rfl <;> simp
  rw [relationIdeal_stateWeight_arcs w p s (fun e => arcLift (y e)) (rename some T)
      (heightRelations_arcLift w y hy),
    unpinnedIdeal_eq_span ψ circ (fun e => decide (arcParity w p e = 1)) y T p hψT
      (fun e => by rw [hψy, hs]) hcirc hp (by simp [arcParity_self]) hyp hgen]
  congr 2
  ext x
  simp only [Set.mem_ofPred_eq, hiff, add_smul]
  simp only [hs (rename some T)]

end FarFloer.KhovanovRank
