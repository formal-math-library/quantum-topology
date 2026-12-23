/-
The disc system of a fully compressed state system is prime and banded.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.TwoSides
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.Primed
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.PrimedLabels

/-!
# Prime labelled disc systems

A disc system labelled by a primed state system in which no lower face meets a disc twice is
prime.  On the upper side this comes from the clusters: edges of one disc on one upper face end
at one circle.

## Main results

* `SkeinStructure.Guts.DiscSystem.IsLabelled.isPrime`: primeness.
* `SkeinStructure.Guts.DiscSystem.IsLabelled.sameBlock_clusters`: one class is one block.
* `SkeinStructure.Guts.IsUpperNodes.reachable_of_step`: a compression keeps related slots joined.

This file contains auxiliary lemmas only.
-/

open Set Equiv Equiv.Perm Relation

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {S V N : Type*}

/-- A step of a compression joins slots of one node, so related slots stay joined above. -/
theorem IsUpperNodes.reachable_of_step {σ₀ σ τ : Perm S} {lo : S → V} {node parent : S → N}
    {circ : N → V} {nodeSide : N → Bool} (h : IsPrimed σ₀ σ τ lo)
    (hU : IsUpperNodes σ₀ τ lo node parent circ nodeSide) {G : SimpleGraph N} {up : S → S → Prop}
    (hup : ∀ x y, up x y → G.Reachable (node x) (node y)) {p q : S} (hpq : σ.SameCycle p q)
    (hlo : lo p = lo q) (x y : S) (hxy : up x y ∨ x = p ∧ y = q) :
    G.Reachable (node x) (node y) := by
  rcases hxy with hxy | ⟨rfl, rfl⟩
  · exact hup x y hxy
  · exact ((hU.node_eq_iff x y).2 ⟨(h.faces.le hpq).1, hlo⟩) ▸ .rfl

namespace DiscSystem.IsLabelled

variable {D : DiscSystem P m} {slot : (Σ i, Fin (D.sides i)) ≃ S} {down : Fin m → Bool}
  {lo : S → V} {next : Perm S} {across : S → S} {up : S → S → Prop}

/-- The face beside a slot is the face beside its edge. -/
theorem slotFace_slot (b : Fin m → Bool) (i : Fin m) (j : Fin (D.sides i)) :
    D.slotFace slot b (slot ⟨i, j⟩) = D.edgeFace i (b i) j := by
  have key : ∀ s : Σ i, Fin (D.sides i), s = ⟨i, j⟩ →
      D.edgeFace s.1 (b s.1) s.2 = D.edgeFace i (b i) j := by rintro _ rfl; rfl
  exact key _ (slot.symm_apply_apply _)

/-- Slots of one disc lie in one class. -/
theorem sameBlock_of_sameCycle {x y : S} (hxy : next.SameCycle x y) :
    SameBlock next across x y := by
  obtain ⟨n, rfl⟩ := hxy
  induction n using Int.induction_on with
  | zero => exact .refl x
  | succ n ih =>
    refine ih.trans _ _ _ (.rel _ _ (Or.inl ?_))
    rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]
  | pred n ih =>
    refine ih.trans _ _ _ (EqvGen.symm _ _ (.rel _ _ (Or.inl ?_)))
    rw [← Perm.mul_apply next, ← zpow_one_add, add_sub_cancel]

/-- The discs are the cycles of the face walk. -/
theorem sameCycle_iff (h : IsLabelled D slot down lo next across up) (x y : S) :
    next.SameCycle x y ↔ (slot.symm x).1 = (slot.symm y).1 := by
  refine ⟨fun hxy => ?_, fun hxy => ?_⟩
  · obtain ⟨n, rfl⟩ := hxy
    induction n using Int.induction_on with
    | zero => rfl
    | succ n ih =>
      rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, h.fst_slot_symm_next]
      exact ih
    | pred n ih =>
      have := h.fst_slot_symm_next ((next ^ (-(n : ℤ) - 1)) x)
      rw [← Perm.mul_apply next, ← zpow_one_add, add_sub_cancel] at this
      exact ih.trans this
  obtain ⟨⟨i, j⟩, rfl⟩ := slot.surjective x
  obtain ⟨⟨i', j'⟩, rfl⟩ := slot.surjective y
  obtain rfl : i = i' := by simpa using hxy
  have hrot : (finRotate (D.sides i)).SameCycle j j' := by
    rcases Nat.lt_or_ge (D.sides i) 2 with hk | hk
    · obtain rfl : j = j' := Fin.ext (by omega)
      exact SameCycle.rfl
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hk
      refine (isCycle_finRotate_of_le hk).sameCycle ?_ ?_ <;>
        exact Perm.mem_support.1 (by rw [support_finRotate_of_le hk]; exact Finset.mem_univ _)
  obtain ⟨n, rfl⟩ := hrot.exists_nat_pow_eq
  clear hxy hrot
  induction n with
  | zero => exact SameCycle.rfl
  | succ n ih =>
    refine ih.trans ?_
    rw [pow_succ', Perm.mul_apply]
    rcases h.next_slot i with hn | hn
    · exact ⟨1, by rw [zpow_one, hn]⟩
    · exact SameCycle.symm ⟨1, by rw [zpow_one, hn]⟩

/-- When no lower face meets a disc twice, the edges of a disc have different circles. -/
theorem eq_of_sameCycle (h : IsLabelled D slot down lo next across up)
    (hlow : ∀ i, Function.Injective (D.edgeFace i (down i))) {x y : S} (hxy : next.SameCycle x y)
    (hlo : lo x = lo y) : x = y := by
  have hblock : SameBlock next across x y := sameBlock_of_sameCycle hxy
  have hface := (h.lowerFace_eq_iff x y).2 ⟨hlo, hblock⟩
  have hdisc := (h.sameCycle_iff x y).1 hxy
  obtain ⟨⟨i, j⟩, rfl⟩ := slot.surjective x
  obtain ⟨⟨i', j'⟩, rfl⟩ := slot.surjective y
  obtain rfl : i = i' := by simpa using hdisc
  rw [slotFace_slot, slotFace_slot] at hface
  rw [hlow i hface]

section Primed

variable {τ σ₀ σ : Perm S} {node parent : S → N} {circ : N → V} {nodeSide : N → Bool}

/-- The classes of the face walk and the gaps are the pieces. -/
theorem sameBlock_clusters [Finite S] (hS : IsPrimed σ₀ σ τ lo)
    (hU : IsUpperNodes σ₀ τ lo node parent circ nodeSide)
    (hinj : ∀ a b, σ.SameCycle a b → lo a = lo b → a = b) {x y : S}
    (hxy : SameBlock σ τ x y) : (hS.clusters hU hinj).block x = (hS.clusters hU hinj).block y := by
  refine Quotient.sound ?_
  induction hxy with
  | rel u v huv =>
    rcases huv with rfl | rfl
    · exact pieces_apply σ τ u
    · exact (le_sup_right : _ ≤ pieces σ τ) (sameCycle_apply_right.2 SameCycle.rfl)
  | refl u => exact Setoid.refl' _ u
  | symm _ _ _ ih => exact Setoid.symm' _ ih
  | trans _ _ _ _ _ i₁ i₂ => exact Setoid.trans' _ i₁ i₂

/-- **A labelled system that cannot be compressed on the lower sides is prime.** -/
theorem isPrime [Finite S] (h : IsLabelled D slot down lo σ τ up) (hN : D.HasNoMonogon)
    (hlow : ∀ i, Function.Injective (D.edgeFace i (down i))) (hS : IsPrimed σ₀ σ τ lo)
    (hU : IsUpperNodes σ₀ τ lo node parent circ nodeSide)
    (hup : ∀ x y, up x y →
      (SimpleGraph.fromRel fun u v => ∃ a, u = node a ∧ v = parent a).Reachable (node x) (node y)) :
    D.IsPrime := by
  have hinj : ∀ a b, σ.SameCycle a b → lo a = lo b → a = b := fun a b => h.eq_of_sameCycle hlow
  refine ⟨hN.two_le_sides, fun i b z hz z' hz' he => ?_⟩
  have hk : D.sides i ≠ 0 := by have := hN.two_le_sides i; omega
  obtain ⟨j, hj, hcomp, hf⟩ := exists_face_side_eq_edgeFace hz hk
  obtain ⟨j', hj', -, hf'⟩ := exists_face_side_eq_edgeFace hz' hk
  rw [hf b, hf' b] at he
  suffices j = j' by rw [hcomp, this]; exact hj'
  by_cases hb : b = down i
  · exact hlow i (hb ▸ he)
  obtain rfl : b = !down i := by revert hb; cases b <;> cases down i <;> simp
  have hup' := h.upperFace_eq (slot ⟨i, j⟩) (slot ⟨i, j'⟩)
    (by rw [slotFace_slot, slotFace_slot]; exact he)
  have hcyc : σ.SameCycle (slot ⟨i, j⟩) (slot ⟨i, j'⟩) := (h.sameCycle_iff _ _).2 (by simp)
  have hblock : SameBlock σ τ (slot ⟨i, j⟩) (slot ⟨i, j'⟩) := sameBlock_of_sameCycle hcyc
  have hnext := (hS.clusters hU hinj).next_eq_of_upRel (sameBlock_clusters hS hU hinj hblock)
    (hS.upRel_of_eqvGen hU hinj hup hup')
  have := σ.injective (hinj _ _ (sameCycle_apply_left.2 (sameCycle_apply_right.2 hcyc)) hnext)
  simpa using this

end Primed

end DiscSystem.IsLabelled

end SkeinStructure.Guts

end
