/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.Steenrod.Decomposable
import Canon.Lemmas.ComplementaryLemmas.Steenrod.RankOne

/-!
# The Adams elements of a minimal resolution

In a minimal resolution of the Steenrod algebra at the prime two, the Adams element `h_j` is given
by the values of `ξ₁ ^ 2 ^ j` on the coefficients of the boundary. The products `h_{i+1} h_i` and
`h_i h_{i+2}²` vanish, so that the Massey product `⟨h_{i+1}, h_i, h_{i+2}²⟩` has a defining system.

## Main results

* `ComplementaryLemmas.Steenrod.adamsH_apply`: the Adams elements.
* `ComplementaryLemmas.Steenrod.adamsH_succ_comp_lift`: the relation `h_{i+1} h_i = 0`.
* `ComplementaryLemmas.Steenrod.adamsH_comp_lift_sq`: the relation `h_i h_{i+2}² = 0`.
* `ComplementaryLemmas.Steenrod.nonempty_masseyTriple`: the defining system.
-/

open Finsupp SteenrodAlgebra ComplementaryLemmas.MasseyProduct ComplementaryLemmas.Resolution

noncomputable section

namespace ComplementaryLemmas.Steenrod

variable (P : MinimalResolution)

/-- The derivation `ξ₁ ^ 2 ^ j` on the Steenrod algebra. -/
def derivation (j : ℕ) : SteenrodAlgebra 2 →ₗ[ZMod 2] ZMod 2 :=
  pairing.flip (DualTwo.xi 1 ^ 2 ^ j)

theorem derivation_mul (j : ℕ) (a b : SteenrodAlgebra 2) : derivation j (a * b) =
    derivation j a * augmentation 2 b + augmentation 2 a * derivation j b :=
  pairing_mul_xi_one j a b

/-- **The Adams elements of a minimal resolution.** -/
theorem adamsH_apply (j : ℕ) (u : Chain P 1) : P.adamsH j u =
    derivation j (coefficient P (P.d 0 u)) • residue (augmentation 2) 1 := by
  refine degreeClass_one_apply (derivation_mul j) (fun n a ha ha' => ?_) u
  obtain ⟨r, hr⟩ := exists_sub_smul_power_mem ha
  have hr₁ : r = 1 := Fin.eq_one_of_ne_zero r fun (h : r = (0 : ZMod 2)) => by
    rw [h, zero_smul, sub_zero] at hr
    exact ha' hr
  have h := pairing_xi_one_eq_zero j hr
  rw [hr₁, one_smul, map_sub, LinearMap.sub_apply, sub_eq_zero, pairing_power_xi_one] at h
  exact h

/-- **The relation `h_{i+1} h_i = 0`.** -/
theorem adamsH_succ_comp_lift (i : ℕ) (l : P.CocycleLift 1 (P.adamsH i)) :
    P.adamsH (i + 1) ∘ₗ l.f 1 = 0 :=
  comp_lift_eq_zero (derivation_mul (i + 1)) (adamsH_apply P (i + 1)) (adamsH_apply P i)
    (Φ := pairing.flip (DualTwo.xi 2 ^ 2 ^ i))
    (fun _ _ ha hb => (pairing_mul_xi_two i ha hb).symm) l

/-- **The relation `h_i h_{i+2}² = 0`.** -/
theorem adamsH_comp_lift_sq (i : ℕ) (l : P.CocycleLift 1 (P.adamsH (i + 2)))
    (zl : P.CocycleLift (1 + 1) (P.yonedaProduct (P.adamsH (i + 2)) l)) :
    P.adamsH i ∘ₗ zl.f 1 = 0 := by
  let x : DualTwo := DualTwo.xi 1 ^ 2 ^ i
  let y : DualTwo := DualTwo.xi 2 ^ 2 ^ i
  let z : DualTwo := DualTwo.xi 3 ^ 2 ^ i
  let B (f g : DualTwo) : SteenrodAlgebra 2 →ₗ[ZMod 2] SteenrodAlgebra 2 →ₗ[ZMod 2] ZMod 2 :=
    (LinearMap.mul (ZMod 2) (ZMod 2)).compl₁₂ (pairing.flip f) (pairing.flip g)
  refine comp_lift_comp_lift_eq_zero (derivation_mul i) (derivation_mul (i + 2)) (adamsH_apply P i)
    (adamsH_apply P (i + 2)) (adamsH_apply P (i + 2))
    (F := B (z + x * y ^ 2 + x ^ 4 * y + x ^ 7) (x ^ 2) + B (y + x ^ 3) (y ^ 2))
    (G := B x (x ^ 2 * y ^ 2) + B (y + x ^ 3) (y ^ 2)) (fun a b c ha hb hc => ?_) l zl
  have h := pairing_cobar i ha hb hc (x := x) (y := y) (z := z) rfl rfl rfl
  have hx : DualTwo.xi 1 ^ 2 ^ (i + 2) = x ^ 4 := by rw [pow_add, pow_mul]; rfl
  simp only [derivation, LinearMap.flip_apply, hx]
  rw [h]
  simp only [B, LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.flip_apply,
    LinearMap.mul_apply']
  ring

/-- **The Massey product `⟨h_{i+1}, h_i, h_{i+2}²⟩` has a defining system.** -/
theorem nonempty_masseyTriple (i : ℕ) (yl : P.CocycleLift 1 (P.adamsH i))
    (l : P.CocycleLift 1 (P.adamsH (i + 2)))
    (zl : P.CocycleLift (1 + 1) (P.yonedaProduct (P.adamsH (i + 2)) l)) :
    Nonempty (P.MasseyTriple (P.adamsH (i + 1)) yl zl) :=
  nonempty_masseyTriple_of_eq_zero (adamsH_succ_comp_lift P i yl) (adamsH_comp_lift_sq P i l zl)

end ComplementaryLemmas.Steenrod
