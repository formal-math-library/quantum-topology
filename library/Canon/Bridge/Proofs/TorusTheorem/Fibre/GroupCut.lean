/-
An optimal cut of a finitely generated group.
-/
import Canon.Other.Proofs.Lemmas.Combinatorics.OptimalCut
import Mathlib.GroupTheory.Finiteness

/-!
# Optimal cuts of a finitely generated group

A set in a finitely generated group that has infinite sides and is changed by each right
translation at finitely many elements only gives such a set that is nested with its left
translates: an optimally nested cut of a Cayley graph.

## Main results

* `Canon.OptimalCut.exists_isNested_of_jumpGroup`: the optimal cut.
* `Canon.OptimalCut.finite_separating_translates`: finitely many translates separate two
  elements.
-/

namespace Canon.OptimalCut

open Set
open scoped Pointwise

variable {Q : Type*} [Group Q]

/-- The right translations that jump across a set only finitely often form a subgroup. -/
def jumpGroup (S : Set Q) : Subgroup Q where
  carrier := {s | {q | ¬(q ∈ S ↔ q * s ∈ S)}.Finite}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    refine (ha.union (hb.preimage (mul_left_injective a).injOn)).subset fun q hq => ?_
    by_cases h : q ∈ S ↔ q * a ∈ S
    · exact .inr fun e => hq (h.trans (by simpa [mul_assoc] using e))
    · exact .inl h
  inv_mem' {a} ha := by
    refine (ha.preimage (mul_left_injective a⁻¹).injOn).subset fun q hq => ?_
    simpa [iff_comm] using hq

/-- A set with finitely many jumps separates two given elements by finitely many translates. -/
theorem finite_separating_translates {C : Set Q} (hC : jumpGroup C = ⊤) (x y : Q) :
    {q : Q | (x ∈ q • C ∧ y ∉ q • C) ∨ (y ∈ q • C ∧ x ∉ q • C)}.Finite := by
  have hj : x⁻¹ * y ∈ jumpGroup C := hC ▸ Subgroup.mem_top _
  refine (hj.image fun z => x * z⁻¹).subset fun q hq => ⟨q⁻¹ * x, ?_, by simp⟩
  simp only [mem_ofPred_eq, mem_smul_set_iff_inv_smul_mem, smul_eq_mul] at hq
  show ¬(q⁻¹ * x ∈ C ↔ q⁻¹ * x * (x⁻¹ * y) ∈ C)
  rw [mul_assoc, mul_inv_cancel_left]
  tauto

/-- **The optimal cut.**  A finitely generated group with a set that has infinite sides and
finitely many jumps has one that is also nested with its translates. -/
theorem exists_isNested_of_jumpGroup [Group.FG Q] {C₀ : Set Q} (hC₀ : C₀.Infinite)
    (hC₀' : C₀ᶜ.Infinite) (hC₀j : jumpGroup C₀ = ⊤) :
    ∃ C : Set Q, C.Infinite ∧ Cᶜ.Infinite ∧ jumpGroup C = ⊤ ∧
      ∀ g : Q, IsNested C (g • C) := by
  obtain ⟨G, hG, hGfin⟩ := Group.fg_iff.1 ‹Group.FG Q›
  have : Finite G := hGfin.to_subtype
  let ends : Q × G → Sym2 Q := fun p => s(p.1, p.1 * p.2)
  have hcut : ∀ (A : Set Q) (p : Q × G),
      p ∈ cutEdges ends A ↔ ¬(p.1 ∈ A ↔ p.1 * p.2 ∈ A) := fun A p => mem_cutEdges rfl
  have hfinite : ∀ A : Set Q, jumpGroup A = ⊤ → (cutEdges ends A).Finite := fun A hA => by
    refine (finite_univ.biUnion fun s _ => ((?_ : (s : Q) ∈ jumpGroup A).image
      fun q => (q, (s : G))) : (⋃ s ∈ (univ : Set G), _).Finite).subset fun p hp => ?_
    · rw [hA]; exact Subgroup.mem_top _
    · exact mem_biUnion (mem_univ p.2) ⟨p.1, (hcut A p).1 hp, rfl⟩
  have hconn : ∀ A : Set Q, A.Nonempty → A ≠ univ → (cutEdges ends A).Nonempty := fun A hA hA' => by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    let K : Subgroup Q :=
      { carrier := {s | ∀ q, q ∈ A ↔ q * s ∈ A}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb q => (ha q).trans (by simpa [mul_assoc] using hb (q * a))
        inv_mem' := fun {a} ha q => by simpa using (ha (q * a⁻¹)).symm }
    have htop : K = ⊤ := top_le_iff.1 (hG ▸ (Subgroup.closure_le K).2 fun s hs q =>
      not_not.1 fun hn => eq_empty_iff_forall_notMem.1 h (q, ⟨s, hs⟩) ((hcut A _).2 hn))
    obtain ⟨a, ha⟩ := hA
    refine hA' (eq_univ_of_forall fun b => ?_)
    have := (show a⁻¹ * b ∈ K by rw [htop]; exact Subgroup.mem_top _) a
    rw [mul_inv_cancel_left] at this
    exact this.1 ha
  obtain ⟨C, ⟨hC, hC'⟩, hCfin, -, -, -, hnest⟩ := exists_isNested_smul (G := Q) (ends := ends)
    (Small := Set.Finite) hconn (fun g A => by
      rw [← ((Equiv.mulLeft g).prodCongr (Equiv.refl G)).injective.encard_image (cutEdges ends A)]
      refine congrArg Set.encard (ext fun p => ?_)
      rw [Equiv.image_eq_preimage_symm, mem_preimage, hcut, hcut]
      simp [mem_smul_set_iff_inv_smul_mem, mul_assoc])
    (fun A B h hB => hB.subset h) (fun A B hA hB => hA.union hB)
    (fun g A hA => hA.image _) ⟨C₀, ⟨hC₀, hC₀'⟩, hfinite C₀ hC₀j⟩
  refine ⟨C, hC, hC', ?_, hnest⟩
  refine top_le_iff.1 (hG ▸ (Subgroup.closure_le (jumpGroup C)).2 fun t ht => ?_)
  exact (hCfin.image Prod.fst).subset fun q hq => ⟨(q, ⟨t, ht⟩), (hcut C _).2 hq, rfl⟩

end Canon.OptimalCut
