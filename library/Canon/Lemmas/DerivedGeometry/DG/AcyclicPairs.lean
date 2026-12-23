import Canon.Lemmas.DerivedGeometry.DG.ZeroDifferential

/-!
# An acyclic dg module with large cycles

Over a ground ring `P`, copies of a module `V` in all degrees, joined in pairs by the identity
from each odd degree to the degree below.  Its cycles in an even degree are a copy of `V` and its
homology vanishes.

## Main definitions

* `DerivedGeometry.DGModule.AcyclicPairs.acyclicPairs P V`: the dg module.
-/

noncomputable section

namespace DerivedGeometry.DGModule.AcyclicPairs

open CategoryTheory DirectSum ZeroDifferential

variable (P : Type) [CommRing P] (V : Type) [AddCommGroup V] [Module P V]

/-- The differential: the identity from each odd degree to the degree below. -/
def pairD : (⨁ _ : ℤ, V) →ₗ[P] ⨁ _ : ℤ, V :=
  DirectSum.toModule P ℤ _ fun n =>
    if Odd n then DirectSum.lof P ℤ (fun _ => V) (n - 1) else 0

variable {P V}

/-- The differential on a copy of odd degree. -/
theorem pairD_of_odd {n : ℤ} (hn : Odd n) (v : V) :
    pairD P V (DirectSum.of (fun _ => V) n v) = DirectSum.of (fun _ => V) (n - 1) v := by
  refine (DirectSum.toModule_lof (M := fun _ : ℤ => V) P n v).trans ?_
  rw [if_pos hn]
  rfl

/-- The differential on a copy of even degree. -/
theorem pairD_of_not_odd {n : ℤ} (hn : ¬ Odd n) (v : V) :
    pairD P V (DirectSum.of (fun _ => V) n v) = 0 := by
  refine (DirectSum.toModule_lof (M := fun _ : ℤ => V) P n v).trans ?_
  rw [if_neg hn]
  rfl

theorem pairD_pairD (x : ⨁ _ : ℤ, V) : pairD P V (pairD P V x) = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of n v =>
    by_cases hn : Odd n
    · rw [pairD_of_odd hn, pairD_of_not_odd]
      intro h
      obtain ⟨a, rfl⟩ := hn
      obtain ⟨b, hb⟩ := h
      omega
    · rw [pairD_of_not_odd hn, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

variable (P V)

/-- The acyclic module of pairs. -/
abbrev acyclicPairs : DGModule (groundDGAlgCat P) :=
  { zeroDiff P (fun _ => V) with
    d := (pairD P V).toAddMonoidHom
    d_mem := by
      rintro n _ ⟨v, rfl⟩
      by_cases hn : Odd n
      · exact ⟨v, (pairD_of_odd hn v).symm⟩
      · exact ⟨0, (map_zero _).trans (pairD_of_not_odd hn v).symm⟩
    d_d := pairD_pairD
    d_smul := by
      intro m a x ha
      by_cases hm : m = 0
      · subst hm
        have h0 : (groundDGAlgCat P).d a = 0 := rfl
        rw [h0, zero_smul, zero_add, Int.negOnePow_zero, Units.val_one, one_smul]
        exact (pairD P V).map_smul a x
      · obtain rfl : a = 0 := eq_zero_of_mem_groundDeg P hm ha
        simp }

variable {P V}

/-- A cycle is a copy in an even degree, so a boundary: the homology vanishes. -/
theorem cycles_le_boundaries (n : ℤ) :
    (acyclicPairs P V).cycles n ≤ (acyclicPairs P V).boundaries n := by
  rintro _ ⟨⟨v, rfl⟩, hd⟩
  by_cases hn : Odd n
  · obtain rfl : v = 0 := DirectSum.of_injective (β := fun _ : ℤ => V) (n - 1)
      (((pairD_of_odd (P := P) hn v).symm.trans hd).trans (map_zero _).symm)
    rw [map_zero]
    exact zero_mem _
  · refine ⟨DirectSum.of (fun _ => V) (n + 1) v, ⟨v, rfl⟩, ?_⟩
    refine (pairD_of_odd ((Int.not_odd_iff_even.1 hn).add_one) v).trans ?_
    rw [add_sub_cancel_right]

/-- The copy in degree zero consists of cycles. -/
theorem of_zero_mem_cycles (v : V) :
    DirectSum.of (fun _ => V) 0 v ∈ (acyclicPairs P V).cycles 0 :=
  ⟨⟨v, rfl⟩, pairD_of_not_odd (by simp) v⟩

end DerivedGeometry.DGModule.AcyclicPairs

end
