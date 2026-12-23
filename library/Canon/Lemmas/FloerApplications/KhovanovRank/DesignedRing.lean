/-
Lemmas only: the ring of the arc weights of a designed grid and its maps to the circles.
-/
import Canon.Lemmas.Dowlin.DesignedModel
import Canon.Lemmas.FloerApplications.KhovanovRank.DesignedStates
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The arc weights of the designed grid

The weights of the arcs of the closure of the changed word are the linear forms on the solutions of
the relations at the crossings that vanish at the marked arc: `Grid.BraidGrid.arcVar` in the ring
`ZMod 2[T, X_i]`, with `T` the variable `none`.  They are universal: every family of values with
the relations is the image of a linear map (`Grid.BraidGrid.exists_linear_values`).  A value on
the circles of a state plus the parity of the position of an arc times `T` is such a family, and
two arcs on one circle of a state agree modulo the scalars of the boxes up to that parity.

## Main declarations

* `Grid.BraidGrid.arcVar`, `Grid.BraidGrid.arcHeight`, `Grid.BraidGrid.heightRelations_arcVar`.
* `Grid.BraidGrid.arcParity`, `Grid.BraidGrid.stateBits`.
* `Grid.BraidGrid.exists_linear_values`, `Grid.BraidGrid.exists_circle_values`,
  `Grid.BraidGrid.add_add_mem_span_boxSum`.
-/

open Finset Function MvPolynomial FarFloer.KhovanovRank

namespace Grid

namespace BraidGrid

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The arc of the changed word at a position and a height. -/
noncomputable def arcAtHeight (k : Fin m) (t : ℕ) : (Braid.closureDiagram (flipWord w)).Edge :=
  Braid.arcAt (flipWord w) k t

/-- A position that a letter does not touch keeps its arc. -/
theorem arcAtHeight_succ (t : Fin w.length) {k : Fin m} (h₁ : k ≠ lo w t) (h₂ : k ≠ hi w t) :
    arcAtHeight w k (t.val + 1) = arcAtHeight w k t.val :=
  (arcAt_succ w (flipWord w) (length_flipWord w) (pos_flipWord w) h₁ h₂).symm

/-- The closing arcs. -/
theorem arcAtHeight_length (k : Fin m) : arcAtHeight w k w.length = arcAtHeight w k 0 := by
  simp only [arcAtHeight]
  rw [← Braid.arcAt_length (flipWord w) k, length_flipWord]

/-- The sum of the four arcs at a letter, as a vector. -/
noncomputable def crossingVector (t : Fin w.length) :
    (Braid.closureDiagram (flipWord w)).Edge →₀ ZMod 2 :=
  Finsupp.single (arcAtHeight w (lo w t) t.val) 1 +
    Finsupp.single (arcAtHeight w (hi w t) t.val) 1 +
    Finsupp.single (arcAtHeight w (lo w t) (t.val + 1)) 1 +
    Finsupp.single (arcAtHeight w (hi w t) (t.val + 1)) 1

variable (p : (Braid.closureDiagram (flipWord w)).Edge)

/-- The relations of the weights: the crossings and the marked arc. -/
noncomputable def arcRelations :
    Submodule (ZMod 2) ((Braid.closureDiagram (flipWord w)).Edge →₀ ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range (crossingVector w) ∪ {Finsupp.single p 1})

/-- The number of variables of the weights. -/
noncomputable def arcRank : ℕ :=
  Module.finrank (ZMod 2) (((Braid.closureDiagram (flipWord w)).Edge →₀ ZMod 2) ⧸ arcRelations w p)

/-- A basis of the weights modulo the relations. -/
noncomputable def arcBasis : Module.Basis (Fin (arcRank w p)) (ZMod 2)
    (((Braid.closureDiagram (flipWord w)).Edge →₀ ZMod 2) ⧸ arcRelations w p) :=
  Module.finBasis _ _

/-- The coordinates of an arc. -/
noncomputable def arcCoord (e : (Braid.closureDiagram (flipWord w)).Edge)
    (i : Fin (arcRank w p)) : ZMod 2 :=
  (arcBasis w p).repr (Submodule.Quotient.mk (Finsupp.single e 1)) i

/-- The weight of an arc. -/
noncomputable def arcVar (e : (Braid.closureDiagram (flipWord w)).Edge) :
    MvPolynomial (Option (Fin (arcRank w p))) (ZMod 2) :=
  ∑ i, arcCoord w p e i • X (some i)

/-- The weights at positions and heights. -/
noncomputable def arcHeight (k : Fin m) (t : ℕ) :
    MvPolynomial (Option (Fin (arcRank w p))) (ZMod 2) :=
  arcVar w p (arcAtHeight w k t)

/-- **The universal property.**  Values with the relations come from a linear map. -/
theorem exists_linear_values {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (u : (Braid.closureDiagram (flipWord w)).Edge → M) (hp : u p = 0)
    (hu : ∀ t : Fin w.length, u (arcAtHeight w (lo w t) t.val) + u (arcAtHeight w (hi w t) t.val) +
      u (arcAtHeight w (lo w t) (t.val + 1)) + u (arcAtHeight w (hi w t) (t.val + 1)) = 0) :
    ∃ g : Fin (arcRank w p) → M, ∀ e, ∑ i, arcCoord w p e i • g i = u e := by
  set L := Finsupp.linearCombination (ZMod 2) u with hL
  have hle : arcRelations w p ≤ LinearMap.ker L := by
    rw [arcRelations, Submodule.span_le]
    rintro _ (⟨t, rfl⟩ | rfl)
    · simp [hL, crossingVector, hu t]
    · simp [hL, hp]
  refine ⟨fun i => Submodule.liftQ _ L hle (arcBasis w p i), fun e => ?_⟩
  simp only [arcCoord, ← map_smul, ← map_sum, (arcBasis w p).sum_repr]
  simp [hL]

/-- Values given by the coordinates, at a vector of arcs. -/
theorem sum_repr_smul {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (g : Fin (arcRank w p) → M) (f : (Braid.closureDiagram (flipWord w)).Edge →₀ ZMod 2) :
    ∑ i, (arcBasis w p).repr (Submodule.Quotient.mk f) i • g i =
      Finsupp.linearCombination (ZMod 2) (fun e => ∑ i, arcCoord w p e i • g i) f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' => simp [add_smul, sum_add_distrib, hf, hf']
  | single e c =>
    rw [← Finsupp.smul_single_one, Submodule.Quotient.mk_smul]
    simp [arcCoord, smul_sum, smul_smul]

/-- The marked arc weighs zero. -/
theorem arcCoord_self : arcCoord w p p = 0 := by
  funext i
  rw [arcCoord, (Submodule.Quotient.mk_eq_zero (arcRelations w p)).2
    (Submodule.subset_span (Or.inr rfl))]
  simp

/-- The marked arc weighs zero. -/
theorem arcVar_self : arcVar w p p = 0 := by
  simp [arcVar, arcCoord_self]

/-- **The weights satisfy the relations of heights.** -/
theorem heightRelations_arcVar : HeightRelations w (arcHeight w p) := by
  refine ⟨fun t k h₁ h₂ => by simp [arcHeight, arcAtHeight_succ w t h₁ h₂],
    fun k => by simp [arcHeight, arcAtHeight_length], fun t => ?_⟩
  have h : (arcBasis w p).repr (Submodule.Quotient.mk (crossingVector w t)) = 0 := by
    rw [(Submodule.Quotient.mk_eq_zero (arcRelations w p)).2
      (Submodule.subset_span (Or.inl ⟨t, rfl⟩)), map_zero]
  simp only [arcHeight, arcVar, ← sum_add_distrib, ← add_smul]
  refine sum_eq_zero fun i _ => ?_
  rw [show arcCoord w p (arcAtHeight w (lo w t) t.val) i +
      arcCoord w p (arcAtHeight w (hi w t) t.val) i +
      arcCoord w p (arcAtHeight w (lo w t) (t.val + 1)) i +
      arcCoord w p (arcAtHeight w (hi w t) (t.val + 1)) i =
      (arcBasis w p).repr (Submodule.Quotient.mk (crossingVector w t)) i by
    simp [arcCoord, crossingVector], h]
  simp

/-- Every variable is a combination of the weights of the arcs. -/
theorem X_mem_span_arcVar (i : Fin (arcRank w p)) :
    (X (some i) : MvPolynomial (Option (Fin (arcRank w p))) (ZMod 2)) ∈
      Submodule.span (ZMod 2) (Set.range (arcVar w p)) := by
  obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective (arcRelations w p) (arcBasis w p i)
  have h := sum_repr_smul w p
    (fun j => (X (some j) : MvPolynomial (Option (Fin (arcRank w p))) (ZMod 2))) f
  simp only [hf, Module.Basis.repr_self] at h
  rw [Fintype.sum_eq_single i fun j hj => by simp [Ne.symm hj]] at h
  rw [Finsupp.single_eq_same, one_smul] at h
  rw [h]
  exact Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨f, rfl⟩

/-- The position of an arc. -/
noncomputable def arcPosition (e : (Braid.closureDiagram (flipWord w)).Edge) : Fin m :=
  (Braid.exists_eq_arcAt (flipWord w) e).choose

/-- The position of the arc at a position. -/
theorem arcPosition_arcAtHeight {k : Fin m} {t : ℕ} (ht : t ≤ w.length) :
    arcPosition w (arcAtHeight w k t) = k := by
  obtain ⟨t', ht', he⟩ := (Braid.exists_eq_arcAt (flipWord w) (arcAtHeight w k t)).choose_spec
  exact Braid.eq_of_arcAt_invariant (flipWord w) (fun k _ => k) (fun _ _ _ => rfl) (fun _ => rfl)
    ht' (by rwa [length_flipWord]) he.symm

/-- The parity of the position of an arc, counted from the marked arc. -/
noncomputable def arcParity (e : (Braid.closureDiagram (flipWord w)).Edge) : ZMod 2 :=
  ((arcPosition w e).val : ZMod 2) + (arcPosition w p).val

/-- The marked arc is even. -/
theorem arcParity_self : arcParity w p p = 0 :=
  CharTwo.add_self_eq_zero _

/-- The parities at a position. -/
theorem arcParity_arcAtHeight {k : Fin m} {t : ℕ} (ht : t ≤ w.length) :
    arcParity w p (arcAtHeight w k t) = (k.val : ZMod 2) + (arcPosition w p).val := by
  rw [arcParity, arcPosition_arcAtHeight w ht]

variable (s : (Braid.closureDiagram (flipWord w)).State)

/-- The bits of the boxes at a state. -/
def stateBits (t : Fin w.length) : Bool :=
  s (t.cast (length_flipWord w).symm)

/-- The smoothing of the changed word at a letter follows the orientation exactly when the bit is
the sign. -/
theorem smoothing_bit (t : Fin w.length) :
    (((flipWord w).get (t.cast (length_flipWord w).symm)).2 !=
      s (t.cast (length_flipWord w).symm)) = decide (stateBits w s t = sgn w t) := by
  have hb : ((flipWord w).get (t.cast (length_flipWord w).symm)).2 = !sgn w t := by simp [sgn]
  rw [hb]
  show ((!sgn w t) != stateBits w s t) = _
  cases sgn w t <;> cases stateBits w s t <;> rfl

/-- The arcs that a state joins at a letter. -/
theorem circleOf_arcAtHeight (t : Fin w.length) :
    if stateBits w s t = sgn w t then
      ∀ u : Bool,
        (Braid.closureDiagram (flipWord w)).circleOf s (arcAtHeight w (side w t u) t.val) =
        (Braid.closureDiagram (flipWord w)).circleOf s (arcAtHeight w (side w t u) (t.val + 1))
    else
      ∀ d : Bool, (Braid.closureDiagram (flipWord w)).circleOf s
          (arcAtHeight w (lo w t) (t.val + d.toNat)) =
        (Braid.closureDiagram (flipWord w)).circleOf s
          (arcAtHeight w (hi w t) (t.val + d.toNat)) := by
  have hs : ∀ i j : ZMod 4, (Braid.closureDiagram (flipWord w)).smooth s
      (t.cast (length_flipWord w).symm, i) = (t.cast (length_flipWord w).symm, j) →
      (Braid.closureDiagram (flipWord w)).circleOf s
          ((Braid.closureDiagram (flipWord w)).edgeOf (t.cast (length_flipWord w).symm, i)) =
        (Braid.closureDiagram (flipWord w)).circleOf s
          ((Braid.closureDiagram (flipWord w)).edgeOf (t.cast (length_flipWord w).symm, j)) :=
    fun i j h => by
      rw [(Braid.closureDiagram (flipWord w)).circleOf_edgeOf,
        (Braid.closureDiagram (flipWord w)).circleOf_edgeOf,
        ← (Braid.closureDiagram (flipWord w)).dartCircle_smooth s
          (t.cast (length_flipWord w).symm, i), h]
      rfl
  have hA := arcAt_side w (flipWord w) (length_flipWord w) (pos_flipWord w) t
  split_ifs with h
  · obtain ⟨h₁, h₂⟩ := smooth_dart (flipWord w) s (t.cast (length_flipWord w).symm)
      ((smoothing_bit w s t).trans (by simp [h]))
    intro u
    rw [arcAtHeight, arcAtHeight, (hA u).1, (hA u).2]
    cases u
    exacts [hs 2 3 h₂, hs 1 0 h₁]
  · obtain ⟨h₁, h₂⟩ := smooth_dart' (flipWord w) s (t.cast (length_flipWord w).symm)
      ((smoothing_bit w s t).trans (by simp [h]))
    intro d
    cases d
    · rw [arcAtHeight, arcAtHeight, Bool.toNat_false, add_zero,
        show lo w t = side w t false from rfl, show hi w t = side w t true from rfl, (hA false).1,
        (hA true).1]
      exact (hs 1 2 h₁).symm
    · rw [arcAtHeight, arcAtHeight, Bool.toNat_true,
        show lo w t = side w t false from rfl, show hi w t = side w t true from rfl, (hA false).2,
        (hA true).2]
      exact hs 3 0 h₂

/-- **The values on the circles.**  A value on every circle, zero on the marked one, plus the
parity times a fixed value comes from a linear map. -/
theorem exists_circle_values {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (f : (Braid.closureDiagram (flipWord w)).Circle s → M)
    (hf : f ((Braid.closureDiagram (flipWord w)).circleOf s p) = 0) (T₀ : M) :
    ∃ g : Fin (arcRank w p) → M, ∀ e, ∑ i, arcCoord w p e i • g i =
      f ((Braid.closureDiagram (flipWord w)).circleOf s e) + arcParity w p e • T₀ := by
  refine exists_linear_values w p _ (by rw [hf, arcParity_self, zero_smul, add_zero]) fun t => ?_
  have hd : ∀ x : M, x + x = 0 := fun x => by
    rw [← one_smul (ZMod 2) x, ← add_smul, show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
  have e₀ : t.val ≤ w.length := t.isLt.le
  have e₁ : t.val + 1 ≤ w.length := t.isLt
  simp only [arcParity_arcAtHeight w p e₀, arcParity_arcAtHeight w p e₁]
  have hcs := circleOf_arcAtHeight w s t
  by_cases hbt : stateBits w s t = sgn w t
  · rw [if_pos hbt] at hcs
    have hlo := hcs false
    have hhi := hcs true
    simp only [side, Bool.false_eq_true, if_false, if_true] at hlo hhi
    rw [hlo, hhi]
    set a := f ((Braid.closureDiagram (flipWord w)).circleOf s (arcAtHeight w (lo w t) (t.val + 1)))
      + ((lo w t).val + (arcPosition w p).val : ZMod 2) • T₀
    set b := f ((Braid.closureDiagram (flipWord w)).circleOf s (arcAtHeight w (hi w t) (t.val + 1)))
      + ((hi w t).val + (arcPosition w p).val : ZMod 2) • T₀
    rw [show a + b + a + b = (a + a) + (b + b) by abel, hd, hd, add_zero]
  · rw [if_neg hbt] at hcs
    have h₀ := hcs false
    have h₁ := hcs true
    simp only [Bool.toNat_false, Bool.toNat_true, add_zero] at h₀ h₁
    rw [h₀, h₁]
    set a := f ((Braid.closureDiagram (flipWord w)).circleOf s (arcAtHeight w (hi w t) t.val))
    set b := f ((Braid.closureDiagram (flipWord w)).circleOf s (arcAtHeight w (hi w t) (t.val + 1)))
    set c := ((lo w t).val + (arcPosition w p).val : ZMod 2) • T₀
    set d := ((hi w t).val + (arcPosition w p).val : ZMod 2) • T₀
    rw [show a + c + (a + d) + (b + c) + (b + d) = (a + a) + (c + c) + (b + b) + (d + d) by abel,
      hd, hd, hd, hd]
    simp only [hd]

/-- **Arcs on one circle** weigh the same modulo the scalars of the boxes, up to the parity. -/
theorem add_add_mem_span_boxSum {A : Type} [CommRing A] [Algebra (ZMod 2) A] [CharP A 2]
    (y : (Braid.closureDiagram (flipWord w)).Edge → A) (T : A)
    (hy : HeightRelations w fun k t => y (arcAtHeight w k t))
    {e e' : (Braid.closureDiagram (flipWord w)).Edge}
    (h : (Braid.closureDiagram (flipWord w)).circleOf s e =
      (Braid.closureDiagram (flipWord w)).circleOf s e') :
    y e + y e' + (arcParity w p e + arcParity w p e') • T ∈
      Ideal.span (Set.range (boxSum w (fun k t => y (arcAtHeight w k t)) T (stateBits w s))) := by
  set I := Ideal.span (Set.range (boxSum w (fun k t => y (arcAtHeight w k t)) T (stateBits w s)))
  let κ : (Braid.closureDiagram (flipWord w)).Edge → A ⧸ I :=
    fun e => Ideal.Quotient.mk I (y e + arcParity w p e • T)
  have h2 := CharTwo.two_eq_zero (R := A)
  have key : ∀ t : Fin w.length, ∀ i : ZMod 4,
      κ ((Braid.closureDiagram (flipWord w)).edgeOf
          ((Braid.closureDiagram (flipWord w)).smooth s (t.cast (length_flipWord w).symm, i))) =
        κ ((Braid.closureDiagram (flipWord w)).edgeOf (t.cast (length_flipWord w).symm, i)) := by
    intro t
    have hA := arcAt_side w (flipWord w) (length_flipWord w) (pos_flipWord w) t
    have e₀ : t.val ≤ w.length := t.isLt.le
    have e₁ : t.val + 1 ≤ w.length := t.isLt
    have hE : boxSum w (fun k t => y (arcAtHeight w k t)) T (stateBits w s) t ∈ I :=
      Ideal.subset_span ⟨t, rfl⟩
    have hbal := hy.balance t
    have h3 : (3 : A) = 1 := by linear_combination h2
    have hlohi : ((hi w t).val : ZMod 2) = (lo w t).val + 1 := by simp [lo, hi]
    have hκ : ∀ k d, d ≤ w.length → κ (arcAtHeight w k d) = Ideal.Quotient.mk I
        (y (arcAtHeight w k d) + ((k.val : ZMod 2) + (arcPosition w p).val) • T) := fun k d hd => by
      simp only [κ, arcParity_arcAtHeight w p hd]
    have hsymm : ∀ a b : (ZMod 4),
        (Braid.closureDiagram (flipWord w)).smooth s (t.cast (length_flipWord w).symm, a) =
          (t.cast (length_flipWord w).symm, b) →
        κ ((Braid.closureDiagram (flipWord w)).edgeOf (t.cast (length_flipWord w).symm, a)) =
          κ ((Braid.closureDiagram (flipWord w)).edgeOf (t.cast (length_flipWord w).symm, b)) →
        ∀ i, i = a ∨ i = b →
          κ ((Braid.closureDiagram (flipWord w)).edgeOf
              ((Braid.closureDiagram (flipWord w)).smooth s (t.cast (length_flipWord w).symm, i))) =
            κ ((Braid.closureDiagram (flipWord w)).edgeOf
              (t.cast (length_flipWord w).symm, i)) := by
      intro a b hab he i hi
      rcases hi with hi | hi
      · rw [hi, hab]
        exact he.symm
      · rw [hi, show (Braid.closureDiagram (flipWord w)).smooth s
            (t.cast (length_flipWord w).symm, b) = (t.cast (length_flipWord w).symm, a) from
          hab ▸ (Braid.closureDiagram (flipWord w)).smooth_involutive s _]
        exact he
    have h4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    by_cases hbt : stateBits w s t = sgn w t
    · obtain ⟨h₁, h₂⟩ := smooth_dart (flipWord w) s (t.cast (length_flipWord w).symm)
        ((smoothing_bit w s t).trans (by simp [hbt]))
      have hh : ∀ u, κ (arcAtHeight w (side w t u) t.val) =
          κ (arcAtHeight w (side w t u) (t.val + 1)) := by
        intro u
        rw [hκ _ _ e₀, hκ _ _ e₁, Ideal.Quotient.eq]
        convert hE using 1
        cases hs : sgn w t <;> rw [hs] at hbt <;> cases u <;>
          simp [boxSum, slotLow, boxBase, hs, hbt, boxVar, boxRow, rowVar, side, hlohi,
            add_smul] <;>
          (ring_nf at hbal ⊢; simp only [CharTwo.sub_eq_add, h2, mul_zero, add_zero] at hbal ⊢) <;>
            linear_combination (norm := (ring_nf; simp [h2])) hbal
      have a₁ := hh true
      have a₂ := hh false
      rw [arcAtHeight, arcAtHeight, (hA _).1, (hA _).2] at a₁ a₂
      intro i
      rcases h4 i with rfl | rfl | rfl | rfl
      exacts [hsymm 1 0 h₁ a₁ _ (.inr rfl), hsymm 1 0 h₁ a₁ _ (.inl rfl),
        hsymm 2 3 h₂ a₂ _ (.inl rfl), hsymm 2 3 h₂ a₂ _ (.inr rfl)]
    · obtain ⟨h₁, h₂⟩ := smooth_dart' (flipWord w) s (t.cast (length_flipWord w).symm)
        ((smoothing_bit w s t).trans (by simp [hbt]))
      have hbt' : stateBits w s t = !sgn w t := by
        revert hbt; cases sgn w t <;> cases stateBits w s t <;> simp
      have hh : ∀ d : Bool, κ (arcAtHeight w (hi w t) (t.val + d.toNat)) =
          κ (arcAtHeight w (lo w t) (t.val + d.toNat)) := by
        intro d
        have ed : t.val + d.toNat ≤ w.length := by cases d <;> simp
        rw [hκ _ _ ed, hκ _ _ ed, Ideal.Quotient.eq]
        convert hE using 1
        cases hs : sgn w t <;> rw [hs] at hbt' <;> cases d <;>
          simp [boxSum, slotLow, boxBase, hs, hbt', boxVar, boxRow, rowVar, side, hlohi,
            add_smul] <;>
          (ring_nf at hbal ⊢; simp only [h3, CharTwo.neg_eq, mul_one] at hbal ⊢) <;>
            linear_combination (norm := (ring_nf; simp [h2])) hbal
      have a₁ := hh false
      have a₂ := hh true
      rw [Bool.toNat_false, add_zero, arcAtHeight, arcAtHeight,
        show lo w t = side w t false from rfl, show hi w t = side w t true from rfl, (hA _).1,
        (hA _).1] at a₁
      rw [Bool.toNat_true, arcAtHeight, arcAtHeight,
        show lo w t = side w t false from rfl, show hi w t = side w t true from rfl, (hA _).2,
        (hA _).2] at a₂
      intro i
      rcases h4 i with rfl | rfl | rfl | rfl
      exacts [hsymm 3 0 h₂ a₂.symm _ (.inr rfl), hsymm 1 2 h₁ a₁ _ (.inl rfl),
        hsymm 1 2 h₁ a₁ _ (.inr rfl), hsymm 3 0 h₂ a₂.symm _ (.inl rfl)]
  have hsm : ∀ d, κ ((Braid.closureDiagram (flipWord w)).edgeOf
        ((Braid.closureDiagram (flipWord w)).smooth s d)) =
      κ ((Braid.closureDiagram (flipWord w)).edgeOf d) := by
    rintro ⟨c, i⟩
    obtain ⟨t, rfl⟩ : ∃ t : Fin w.length, t.cast (length_flipWord w).symm = c :=
      ⟨c.cast (length_flipWord w), Fin.ext rfl⟩
    exact key t i
  suffices hκe : κ e = κ e' by
    have := Ideal.Quotient.eq.1 hκe
    convert this using 1
    rw [add_smul]
    linear_combination (y e' + arcParity w p e' • T) * h2
  rcases e with q | l <;> rcases e' with q' | l'
  · induction q using Quotient.inductionOn with
    | h d =>
    induction q' using Quotient.inductionOn with
    | h d' =>
    have hd := ((Braid.closureDiagram (flipWord w)).dartCircle_eq_iff_circleSetoid s d d').1 h
    change κ ((Braid.closureDiagram (flipWord w)).edgeOf d) =
      κ ((Braid.closureDiagram (flipWord w)).edgeOf d')
    clear h
    induction hd with
    | rel x z hxz =>
      rcases hxz with rfl | rfl
      · exact congrArg κ (congrArg Sum.inl (Quotient.sound'
          (((Braid.closureDiagram (flipWord w)).edgeSetoid_iff _ _).2 (Or.inr rfl))))
      · exact (hsm x).symm
    | refl x => rfl
    | symm x z _ ih => exact ih.symm
    | trans x z z' _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · induction q using Quotient.inductionOn with
    | h d => exact absurd h ((Braid.closureDiagram (flipWord w)).dartCircle_ne_loopCircle s d l')
  · induction q' using Quotient.inductionOn with
    | h d =>
      exact absurd h.symm ((Braid.closureDiagram (flipWord w)).dartCircle_ne_loopCircle s d l)
  · rw [(Braid.closureDiagram (flipWord w)).loopCircle_injective s h]

end BraidGrid

end Grid
