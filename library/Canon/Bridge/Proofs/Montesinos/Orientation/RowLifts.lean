/-
The representations of a row group by lifts of reflections of the line.
-/
import Canon.Bridge.Proofs.Montesinos.Orientation.Shadow
import Canon.Bridge.Proofs.Montesinos.UniversalColouring
import Canon.Lemmas.Montesinos.Orientation.Relation
import Canon.Lemmas.Montesinos.Turning.Euler

/-!
# Lifts of a chain of reflections to a representation of a row group

Let the tops of the group of a row with the values `pⱼ/qⱼ` go to permutations of the fibred
boundary over the reflections of a chain and the twist to the translation by `η`.  Then
`η ∑ pⱼ/qⱼ = -κ e`, where `e` is the total turning of the chain.  Conversely such a representation
with the twist at the unit translation exists when `κ e = -∑ pⱼ/qⱼ`.

## Main results

* `FibredBoundary.euler_eq_of_hom`: the relation.
* `FibredBoundary.exists_hom_of_euler`: the representation.
-/

noncomputable section

open Diagram.RowGroup (top twist)

namespace FibredBoundary

variable (κ : ℝ) (ξ : Line)

/-- Integer powers of a translation of the fibres. -/
theorem shift_zpow (s : ℝ) (n : ℤ) : shift κ ξ s ^ n = shift κ ξ (n * s) := by
  have h0 : shift κ ξ 0 = 1 := Subtype.ext (Equiv.ext fun z => Prod.ext rfl (add_zero z.2))
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, Int.cast_zero, zero_mul, h0]
  | succ n ih => rw [zpow_add_one, ih, shift_mul]; congr 1; push_cast; ring
  | pred n ih => rw [zpow_sub_one, ih, shift_inv, shift_mul]; congr 1; push_cast; ring

variable {κ ξ} {c : List (ℤ × ℤ)} {L : ℕ → (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ} {P : ℕ → Line × Line} {q : ℕ → ℕ}

/-- **The relation of the Euler numbers**: when the tops go over the reflections of a chain and
the twist to the translation by `η`, then `η ∑ pⱼ/qⱼ = -κ e`. -/
theorem euler_eq_of_hom (h : IsReflectionChain c.length L P q)
    (hq : ∀ j : Fin c.length, (q j : ℤ) = c[j].2) (ρ : Diagram.RowGroup c →* group κ ξ)
    (hρ : ∀ j : Fin c.length, IsOver κ ξ (ρ (top j)) (L j)) {η : ℝ}
    (hη : ρ (twist c) = shift κ ξ η) :
    η * ∑ j : Fin c.length, (c[j].1 : ℝ) / (c[j].2 : ℝ) =
      -κ * turningSum c.length L P q ξ := by
  have hL : Function.Periodic L c.length := fun j => (h.periodic j).1
  have hP : Function.Periodic P c.length := fun j => (h.periodic j).2.1
  set m : Fin c.length → ℝ := fun j => meanHeight (ρ (top j) : Equiv.Perm (Line × ℝ)) (P j)
  have hsucc : ∀ j : Fin c.length,
      L (Diagram.rowSucc c j : ℕ) = L ((j : ℕ) + 1) ∧
        P (Diagram.rowSucc c j : ℕ) = P ((j : ℕ) + 1) :=
    fun j => ⟨hL.map_mod_nat _, hP.map_mod_nat _⟩
  have key : ∀ j : Fin c.length, η * ((c[j].1 : ℝ) / (c[j].2 : ℝ)) =
      2 * (m j - m (Diagram.rowSucc c j)) -
        κ * stepValue (L j) (L ((j : ℕ) + 1)) (q j) ξ (P j) (P ((j : ℕ) + 1)) := by
    intro j
    have e : ((ρ (top j) : group κ ξ) * ρ (top (Diagram.rowSucc c j))) ^ q j =
        shift κ ξ (c[j].1 * η) := by
      rw [← map_mul, ← zpow_natCast, hq, ← map_zpow, Diagram.RowGroup.top_mul_top_zpow,
        map_zpow, hη, shift_zpow]
    have hs := congrArg Subtype.val e
    simp only [SubmonoidClass.coe_pow, Subgroup.coe_mul] at hs
    have hover := hρ (Diagram.rowSucc c j)
    rw [(hsucc j).1] at hover
    have f := shift_div_eq (hρ j) hover (h.reflection j) (h.reflection ((j : ℕ) + 1))
      (h.one_le j) hs (h.orientation_add_eq_zero j)
    have hc : (c[j].2 : ℝ) = (q j : ℝ) := by rw [← hq j]; norm_cast
    simp only [m, (hsucc j).2]
    rw [hc, ← f]
    ring
  have htel : ∑ j : Fin c.length, m (Diagram.rowSucc c j) = ∑ j, m j := by
    refine Fintype.sum_bijective _ (Finite.injective_iff_bijective.1 fun a b hab => ?_) _ _
      fun _ => rfl
    have := congrArg Fin.val hab
    simp only [Diagram.rowSucc] at this
    exact Fin.ext ((Nat.ModEq.add_right_cancel' 1 this).eq_of_lt_of_lt a.2 b.2)
  rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ => key j, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_sub_distrib, htel, sub_self, mul_zero, zero_sub, ← Finset.mul_sum,
    turningSum, Finset.sum_range]
  ring

/-- **The representation**: when `κ e = -∑ pⱼ/qⱼ` the tops lift to involutions over the
reflections and the twist goes to the unit translation. -/
theorem exists_hom_of_euler (h : IsReflectionChain c.length L P q)
    (hq : ∀ j : Fin c.length, (q j : ℤ) = c[j].2)
    (he : κ * turningSum c.length L P q ξ = -∑ j : Fin c.length, (c[j].1 : ℝ) / (c[j].2 : ℝ)) :
    ∃ ρ : Diagram.RowGroup c →* group κ ξ,
      (∀ j : Fin c.length, ρ (top j) ∈ (involutions κ ξ).carrier ∧
        IsOver κ ξ (ρ (top j)) (L j)) ∧ ρ (twist c) = fibre κ ξ := by
  set g : ℕ → ℝ := fun i => if hi : i < c.length then (c[i].1 : ℝ) / (c[i].2 : ℝ) else 0 with hg
  set e : ℕ → ℝ := fun i => stepValue (L i) (L (i + 1)) (q i) ξ (P i) (P (i + 1))
  set m : ℕ → ℝ := fun k => -(∑ i ∈ Finset.range k, (g i + κ * e i)) / 2 with hm
  have hsum : ∑ i ∈ Finset.range c.length, g i =
      ∑ j : Fin c.length, (c[j].1 : ℝ) / (c[j].2 : ℝ) := by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun j _ => by simp [hg]
  have hmn : m c.length = m 0 := by
    simp only [hm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, Finset.range_zero,
      Finset.sum_empty]
    rw [show ∑ i ∈ Finset.range c.length, e i = turningSum c.length L P q ξ from rfl, he]
    simp
  choose a ha using fun j : Fin c.length =>
    exists_lift_meanHeight (κ := κ) (ξ := ξ) (h.reflection j) (m j)
  have hmem : ∀ j : Fin c.length, liftInvolution κ ξ (L j) (a j) ∈ (involutions κ ξ).carrier :=
    fun j => liftInvolution_mem κ ξ _ (h.reflection j).involutive (h.reflection j).reversing _
  have hrel : ∀ j : Fin c.length, (liftInvolution κ ξ (L j) (a j) *
      liftInvolution κ ξ (L (Diagram.rowSucc c j : ℕ)) (a (Diagram.rowSucc c j))) ^ c[j].2 =
      fibre κ ξ ^ c[j].1 := by
    intro j
    have hL : Function.Periodic L c.length := fun j => (h.periodic j).1
    have hP : Function.Periodic P c.length := fun j => (h.periodic j).2.1
    set k := Diagram.rowSucc c j with hk
    have hLk : L (k : ℕ) = L ((j : ℕ) + 1) := hL.map_mod_nat _
    have hPk : P (k : ℕ) = P ((j : ℕ) + 1) := hP.map_mod_nat _
    have hmk : m k = m ((j : ℕ) + 1) := by
      rcases Nat.lt_or_ge ((j : ℕ) + 1) c.length with hj | hj
      · rw [show (k : ℕ) = (j : ℕ) + 1 from Nat.mod_eq_of_lt hj]
      · have hj' : (j : ℕ) + 1 = c.length := le_antisymm j.2 hj
        rw [show (k : ℕ) = 0 by simp [hk, Diagram.rowSucc, hj'], hj', hmn]
    have hover : IsOver κ ξ (lift κ ξ (L (k : ℕ)) (a k)) (L ((j : ℕ) + 1)) :=
      hLk ▸ isOver_lift κ ξ _ _
    obtain ⟨s, hs⟩ := exists_eq_translation (isOver_lift κ ξ (L j) (a j)) hover
      (h.reflection j).reversing (h.reflection _).reversing (h.rotate_iterate j)
    have f := shift_div_eq (isOver_lift κ ξ (L j) (a j)) hover (h.reflection j) (h.reflection _)
      (h.one_le j) hs (h.orientation_add_eq_zero j)
    rw [ha j, ← hPk, ha k, hmk, hPk] at f
    have hd : 2 * (m j - m ((j : ℕ) + 1)) = g j + κ * e j := by
      simp only [hm, Finset.sum_range_succ]; ring
    rw [hd, add_sub_cancel_right, show g j = (c[j].1 : ℝ) / (c[j].2 : ℝ) by simp [hg]] at f
    have hc : (c[j].2 : ℝ) = (q j : ℝ) := by rw [← hq j]; norm_cast
    rw [hc, div_eq_div_iff (Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 (h.one_le j)))
      (Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 (h.one_le j)))] at f
    have hs' : s = c[j].1 := mul_right_cancel₀
      (Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 (h.one_le j))) f
    rw [← hq, zpow_natCast, fibre, shift_zpow, mul_one, ← hs']
    exact Subtype.ext hs
  obtain ⟨ρ, hρt, hρh⟩ := Diagram.RowGroup.exists_hom
    (fun j : Fin c.length => liftInvolution κ ξ (L j) (a j)) (fibre κ ξ)
    (fun j => (hmem j).1)
    (fun j => by rw [← mul_assoc, mul_translation_mul κ ξ (hmem j), inv_mul_cancel]) hrel
  exact ⟨ρ, fun j => by rw [hρt]; exact ⟨hmem j, isOver_lift κ ξ _ _⟩, hρh⟩

end FibredBoundary

end
