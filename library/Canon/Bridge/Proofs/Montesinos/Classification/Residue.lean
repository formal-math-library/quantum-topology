/-
Residues of numerators from conjugated lifts.
-/
import Canon.Bridge.Proofs.Montesinos.UniversalColouring

/-!
# Residues of numerators

If an isomorphism of row groups sends twist to a power of twist and two neighbouring tops to the
conjugates of two neighbouring tops by one element, up to twists, then the numerator of the one
step determines that of the other modulo the denominator.

## Main results

* `Montesinos.modEq_of_conj`, `Montesinos.modEq_of_conj_swap`
-/

noncomputable section

open Diagram (RowGroup)
open Diagram.RowGroup (top twist parity)

namespace Montesinos

variable {c c' : List (ℤ × ℤ)}

/-- An element conjugates the twist to its power by the sign of the parity. -/
theorem conj_twist (x : RowGroup c) :
    x * twist c * x⁻¹ = twist c ^ (if parity c x = 1 then (1 : ℤ) else -1) := by
  set σ : Multiplicative (ZMod 2) → ℤ := fun u => if u = 1 then 1 else -1 with hσ
  have hmul : ∀ u v, σ (u * v) = σ u * σ v := by rw [hσ]; decide
  have hinv : ∀ u, σ u⁻¹ = σ u ∧ σ u * σ u = 1 := by rw [hσ]; decide
  let S : Subgroup (RowGroup c) :=
    { carrier := {x | x * twist c * x⁻¹ = twist c ^ σ (parity c x)}
      one_mem' := by simp [hσ]
      mul_mem' := fun {x y} (hx : _ = _) (hy : _ = _) => by
        show x * y * twist c * (x * y)⁻¹ = _
        rw [map_mul, hmul, zpow_mul, ← hx, conj_zpow, ← hy]
        group
      inv_mem' := fun {x} (hx : _ = _) => by
        show x⁻¹ * twist c * x⁻¹⁻¹ = _
        have e := congrArg (· ^ σ (parity c x)) hx
        simp only [conj_zpow, ← zpow_mul, (hinv _).2, zpow_one] at e
        rw [map_inv, (hinv _).1, inv_inv]
        conv_lhs => rw [← e]
        group }
  have hS : S = ⊤ := Diagram.RowGroup.eq_top_of_mem (fun j => by
    show top j * twist c * (top j)⁻¹ = _
    rw [Diagram.RowGroup.parity_top, show σ (Multiplicative.ofAdd 1) = -1 by rw [hσ]; decide,
      zpow_neg_one, inv_eq_of_mul_eq_one_right (Diagram.RowGroup.top_mul_self j)]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [mul_assoc]
    exact Diagram.RowGroup.top_mul_twist_mul_self j) (by
    show twist c * twist c * (twist c)⁻¹ = _
    rw [Diagram.RowGroup.parity_twist]
    simp [hσ])
  exact (hS ▸ Subgroup.mem_top x : x ∈ S)

/-- The residue from two lifts and the power of the product of their tops. -/
theorem modEq_of_lifts (f : RowGroup c' ≃* RowGroup c) {a : ℤ}
    (ha : f (twist c') = twist c ^ a) (hinj : Function.Injective fun n : ℤ => twist c ^ n)
    {X : RowGroup c} {i : Fin c'.length} {t u : Fin c.length} {p q : ℤ} (hq : c'[i].2 = q)
    (hp : (top t * top u) ^ q = twist c ^ p)
    (h1 : ∃ m : ℤ, f (top i) = X * top t * X⁻¹ * twist c ^ m)
    (h2 : ∃ m : ℤ, f (top (Diagram.rowSucc c' i)) = X * top u * X⁻¹ * twist c ^ m) :
    a * c'[i].1 ≡ (if parity c X = 1 then 1 else -1) * p [ZMOD q] := by
  obtain ⟨m, hm⟩ := h1
  obtain ⟨n, hn⟩ := h2
  have hconj : ∀ (y : RowGroup c) (k : ℤ),
      y * twist c ^ k =
        twist c ^ ((if parity c y = 1 then (1 : ℤ) else -1) * k) * y := fun y k => by
    rw [zpow_mul, ← conj_twist, conj_zpow]
    group
  have hodd : parity c (X * top u * X⁻¹) = Multiplicative.ofAdd 1 := by
    rw [map_mul, map_mul, map_inv, Diagram.RowGroup.parity_top, mul_comm (parity c X),
      mul_inv_cancel_right]
  have heven : parity c (X * (top t * top u) * X⁻¹) = 1 := by
    rw [map_mul, map_mul, map_inv, map_mul, Diagram.RowGroup.parity_top,
      Diagram.RowGroup.parity_top,
      show Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1
        by decide, mul_one, mul_inv_cancel]
  have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  have hswap : twist c ^ m * (X * top u * X⁻¹) = X * top u * X⁻¹ * twist c ^ (-m) := by
    have e := hconj (X * top u * X⁻¹) (-m)
    rw [hodd, if_neg hne, neg_one_mul, neg_neg] at e
    exact e.symm
  have hprod : f (top i * top (Diagram.rowSucc c' i)) =
      X * (top t * top u) * X⁻¹ * twist c ^ (n - m) := by
    rw [map_mul, hm, hn]
    calc X * top t * X⁻¹ * twist c ^ m * (X * top u * X⁻¹ * twist c ^ n)
        = X * top t * X⁻¹ * (twist c ^ m * (X * top u * X⁻¹)) * twist c ^ n := by group
      _ = _ := by rw [hswap]; group
  have hcomm : Commute (X * (top t * top u) * X⁻¹) (twist c ^ (n - m)) := by
    have e := hconj (X * (top t * top u) * X⁻¹) (n - m)
    rwa [heven, if_pos rfl, one_mul] at e
  have key := congrArg f (Diagram.RowGroup.top_mul_top_zpow (c := c') i)
  rw [map_zpow, hprod, hcomm.mul_zpow, conj_zpow, map_zpow, ha, ← zpow_mul, ← zpow_mul, hq, hp,
    hconj X p, mul_inv_cancel_right, ← zpow_add] at key
  have e := hinj key
  rw [Int.modEq_iff_dvd, ← e]
  exact ⟨-(n - m), by ring⟩

/-- **Neighbours in the same order.** -/
theorem modEq_of_conj (f : RowGroup c' ≃* RowGroup c) {a : ℤ}
    (ha : f (twist c') = twist c ^ a) (hinj : Function.Injective fun n : ℤ => twist c ^ n)
    {X : RowGroup c} {i : Fin c'.length} {j : Fin c.length} (hq : c'[i].2 = c[j].2)
    (h1 : ∃ m : ℤ, f (top i) = X * top j * X⁻¹ * twist c ^ m)
    (h2 : ∃ m : ℤ, f (top (Diagram.rowSucc c' i)) =
      X * top (Diagram.rowSucc c j) * X⁻¹ * twist c ^ m) :
    a * c'[i].1 ≡ (if parity c X = 1 then 1 else -1) * c[j].1 [ZMOD c[j].2] :=
  modEq_of_lifts f ha hinj hq (Diagram.RowGroup.top_mul_top_zpow j) h1 h2

/-- **Neighbours in the opposite order.** -/
theorem modEq_of_conj_swap (f : RowGroup c' ≃* RowGroup c) {a : ℤ}
    (ha : f (twist c') = twist c ^ a) (hinj : Function.Injective fun n : ℤ => twist c ^ n)
    {X : RowGroup c} {i : Fin c'.length} {j : Fin c.length} (hq : c'[i].2 = c[j].2)
    (h1 : ∃ m : ℤ, f (top i) = X * top (Diagram.rowSucc c j) * X⁻¹ * twist c ^ m)
    (h2 : ∃ m : ℤ, f (top (Diagram.rowSucc c' i)) = X * top j * X⁻¹ * twist c ^ m) :
    a * c'[i].1 ≡ -((if parity c X = 1 then 1 else -1) * c[j].1) [ZMOD c[j].2] := by
  rw [← mul_neg]
  refine modEq_of_lifts f ha hinj hq ?_ h1 h2
  have e : top (Diagram.rowSucc c j) * top j = (top j * top (Diagram.rowSucc c j))⁻¹ := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_right (Diagram.RowGroup.top_mul_self _),
      inv_eq_of_mul_eq_one_right (Diagram.RowGroup.top_mul_self _)]
  rw [e, inv_zpow, Diagram.RowGroup.top_mul_top_zpow, zpow_neg]

end Montesinos

end
