import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.BorromeanBox
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.GammaTransitive
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SplitWeight

/-!
# Conjugated blocks are boxes modulo weight two

A conjugate of the Borromean braid on three strands, or of its inverse, is the box at `0, 1, 2` or
its inverse modulo weight two. Read on the first three of more strands and conjugated it is the box
at the positions to which the conjugating braid takes these three.

## Main results

* `Canon.BraidGroup.exists_sign_conj_borromeanBraid_mem`: the sign of a conjugate.
* `Canon.BraidGroup.conj_shift_mul_inv_mem`: congruences pass to conjugated blocks.
-/

noncomputable section

namespace Canon.BraidGroup

open scoped commutatorElement

variable {m N : ℕ}

/-- The inverses of congruent braids are congruent. -/
theorem inv_mul_mem_pureSeries {r : ℕ} {x y : BraidGroup m} (h : x * y⁻¹ ∈ pureSeries m r) :
    x⁻¹ * y ∈ pureSeries m r :=
  (normal_pureSeries m r).mem_comm (by simpa using inv_mem h)

/-- A band with straight strands added is a band at the same positions. -/
theorem _root_.Canon.IsBand.inclusion {a b : Fin m} {g : pureBraidGroup m} (hg : IsBand a b g)
    (h : m ≤ N) :
    IsBand (Fin.castLE h a) (Fin.castLE h b)
      (⟨BraidGroup.inclusion h g, inclusion_mem_pure h g.2⟩ : pureBraidGroup N) := by
  obtain ⟨u, i, rfl, hp⟩ := hg
  have h₁ := (toPerm_inclusion_apply h u).1
  refine ⟨BraidGroup.inclusion h u, ⟨i, by omega⟩, Subtype.ext ?_, ?_⟩
  · simp [bandElement]
  · rw [show left (n := N) ⟨i, by omega⟩ = Fin.castLE h (left i) from rfl,
      show right (n := N) ⟨i, by omega⟩ = Fin.castLE h (right i) from rfl, h₁, h₁]
    exact congrArg (Sym2.map (Fin.castLE h)) hp

/-- A box with straight strands added is the box at the same positions modulo weight two. -/
theorem inclusion_tripleBox_castLE_mem (h : m ≤ N) {a b c : Fin m} (hab : a ≠ b) (hbc : b ≠ c) :
    inclusion h (tripleBox a b c) *
        (tripleBox (Fin.castLE h a) (Fin.castLE h b) (Fin.castLE h c))⁻¹ ∈ pureSeries N 2 := by
  have := commutatorElement_mul_tripleBox_inv_mem ((isBand_chosenBand hab).inclusion h)
    ((isBand_chosenBand hbc).inclusion h)
  simpa [tripleBox, commutatorElement_def] using this

/-- A congruence to a box passes to conjugated blocks. -/
theorem conj_shift_mul_inv_mem (h : 0 + m ≤ N) {x : BraidGroup m} {a b c : Fin m} (hab : a ≠ b)
    (hbc : b ≠ c) (hx : x * (tripleBox a b c)⁻¹ ∈ pureSeries m 2) (u : BraidGroup N) :
    u * shift 0 h x * u⁻¹ *
        (tripleBox (toPerm u (Fin.castLE (by omega) a)) (toPerm u (Fin.castLE (by omega) b))
          (toPerm u (Fin.castLE (by omega) c)))⁻¹ ∈ pureSeries N 2 := by
  have hm : m ≤ N := by omega
  have h₁ : inclusion hm (x * (tripleBox a b c)⁻¹) ∈ pureSeries N 2 :=
    inclusion_mem_pureSeries hm hx
  have h₂ : inclusion hm x *
      (tripleBox (Fin.castLE hm a) (Fin.castLE hm b) (Fin.castLE hm c))⁻¹ ∈ pureSeries N 2 := by
    simpa [mul_assoc] using mul_mem h₁ (inclusion_tripleBox_castLE_mem hm hab hbc)
  have := mul_mem ((normal_pureSeries N 2).conj_mem _ h₂ u)
    (conj_tripleBox_mul_inv_mem ((Fin.castLE_injective hm).ne hab)
      ((Fin.castLE_injective hm).ne hbc) u)
  rw [shift_zero]
  simpa [mul_assoc] using this

/-- A conjugate of the Borromean braid on three strands is the box or its inverse modulo weight
two. -/
theorem exists_sign_conj_borromeanBraid_mem {J : BraidGroup 3}
    (hJ : ∃ g : BraidGroup 3,
      J = g * borromeanBraid 3 * g⁻¹ ∨ J = g * (borromeanBraid 3)⁻¹ * g⁻¹) :
    J ∈ pureSeries 3 1 ∧ ∃ b : Bool,
      J * (cond b (tripleBox (m := 3) 0 1 2) (tripleBox (m := 3) 0 1 2)⁻¹)⁻¹ ∈ pureSeries 3 2 := by
  obtain ⟨g, hg⟩ := hJ
  obtain ⟨u, hu, hub⟩ := isBand_conj_sq (1 : BraidGroup 3) (0 : Fin (3 - 1))
  obtain ⟨v, hv, hvb⟩ := isBand_conj_sq (1 : BraidGroup 3) (1 : Fin (3 - 1))
  simp only [map_one, Equiv.Perm.one_apply, one_mul, inv_one, mul_one] at hu hv hub hvb
  rw [show left (0 : Fin (3 - 1)) = (0 : Fin 3) from rfl,
    show right (0 : Fin (3 - 1)) = (1 : Fin 3) from rfl] at hub
  rw [show left (1 : Fin (3 - 1)) = (1 : Fin 3) from rfl,
    show right (1 : Fin (3 - 1)) = (2 : Fin 3) from rfl] at hvb
  have hB : borromeanBraid 3 = ((⁅u, v⁆ : pureBraidGroup 3) : BraidGroup 3) := by
    simp [borromeanBraid, natGen_of_lt (show 0 < 3 - 1 by omega),
      natGen_of_lt (show 1 < 3 - 1 by omega), commutatorElement_def, hu, hv]
  have hN := normal_pureSeries 3 2
  have h₁ := mul_mem (hN.conj_mem _ (commutatorElement_mul_tripleBox_inv_mem hub hvb) g)
    (conj_tripleBox_mul_inv_mem (a := (0 : Fin 3)) (b := 1) (c := 2) (by decide) (by decide) g)
  rw [← hB] at h₁
  obtain ⟨b, hb⟩ := exists_sign_tripleBox_perm_mem (t := id) Function.injective_id (toPerm g)
  simp only [id] at hb
  have h₂ : g * borromeanBraid 3 * g⁻¹ *
      (cond b (tripleBox (m := 3) 0 1 2) (tripleBox (m := 3) 0 1 2)⁻¹)⁻¹ ∈ pureSeries 3 2 := by
    simpa [mul_assoc] using mul_mem h₁ hb
  suffices H : ∀ b : Bool, ∀ K : BraidGroup 3,
      K * (cond b (tripleBox (m := 3) 0 1 2) (tripleBox (m := 3) 0 1 2)⁻¹)⁻¹ ∈ pureSeries 3 2 →
      K ∈ pureSeries 3 1 ∧ K⁻¹ * (cond (!b) (tripleBox (m := 3) 0 1 2)
        (tripleBox (m := 3) 0 1 2)⁻¹)⁻¹ ∈ pureSeries 3 2 by
    rcases hg with rfl | rfl
    · exact ⟨(H b _ h₂).1, b, h₂⟩
    · rw [← conj_inv]
      exact ⟨inv_mem (H b _ h₂).1, !b, (H b _ h₂).2⟩
  intro b K hK
  constructor
  · have h := mul_mem (pureSeries_antitone 3 one_le_two hK)
      (show cond b (tripleBox (m := 3) 0 1 2) (tripleBox (m := 3) 0 1 2)⁻¹ ∈ pureSeries 3 1 by
        cases b <;> simp [tripleBox_mem])
    simpa using h
  · cases b <;> simpa using inv_mul_mem_pureSeries hK

end Canon.BraidGroup

end
