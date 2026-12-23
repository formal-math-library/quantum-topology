/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Farey.Circuit

/-!
# Identities at a puncture on a Farey set

For the element `g` that turns once around a cusp `b` over a puncture, seen from a cusp `u`, the
loop `{u, g u}` has as variable the product of the two variables of `{b, u}` with the tags at
`b`, and its coefficient is governed by those at `b`.

## Main results

* `Cluster.Farey.CuspModel.clusterVar_mul_clusterVar_notched`: the variable of a loop.
* `Cluster.Farey.CuspModel.coefficient_loop_tag`: the change of the tag at the puncture.
* `Cluster.Farey.CuspModel.coefficient_loop_enclosed`: the coefficient at the enclosed arc.
-/

namespace Cluster.Farey

open ClusterAlgebra FareySet FareySet.IdealTriangulation

namespace CuspModel

variable {D L : Type*} [Field L] {H : Chart D L} {G C κ : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {label : Sym2 C → Option κ} {π : C × C × C → D} (M : CuspModel H G label π)
  {P F : Type*} [CoefficientSemifield P] [Field F] (E : H.Evaluation P F)

/-- Reflecting a quadrilateral in its diagonal inverts the coefficient. -/
theorem coefficient_reflect (p q r s : C × Bool) :
    M.coefficient E p s r q = (M.coefficient E p q r s)⁻¹ := by
  simp only [coefficient, Chart.Evaluation.coefficient]
  rw [H.length_comm M.base (M.tagged q) (M.tagged r), H.length_comm M.base (M.tagged r)
    (M.tagged s), inv_div]

/-- The coefficients at one diagonal multiply along its other cusps. -/
theorem coefficient_mul_coefficient (p a r c d : C × Bool) :
    M.coefficient E p a r c * M.coefficient E p c r d = M.coefficient E p a r d := by
  simp only [coefficient, Chart.Evaluation.coefficient]
  rw [H.length_comm M.base (M.tagged r) (M.tagged c), div_mul_div_comm,
    div_eq_div_iff_mul_eq_mul]
  ac_rfl

/-- The coefficients at two sides of a triangle multiply to one at the third. -/
theorem coefficient_mul_coefficient_triangle (b t v u : C × Bool) :
    M.coefficient E b t v u * M.coefficient E b v u t = M.coefficient E u t v b := by
  simp only [coefficient, Chart.Evaluation.coefficient]
  rw [H.length_comm M.base (M.tagged b) (M.tagged v), H.length_comm M.base (M.tagged b) (M.tagged u),
    div_mul_div_comm, div_eq_div_iff_mul_eq_mul]
  ac_rfl

variable [IsFareyAction G C] [Finite D] {g : G} {b u : C}

/-- An element turning once around a cusp fixes no other cusp. -/
private theorem smul_ne_self (ht : TurnsOnce g b u) {c : C} (hc : c ≠ b) : g • c ≠ c := by
  intro e
  have h := ht.sbtw
  rw [IsFareyAction.eq_one_of_smul_eq g c b hc e ht.smul_eq, one_smul] at h
  exact sbtw_irrefl_right h

/-- The product along an arc and the change of tags, for the turn seen from one of its cusps. -/
private theorem loop_identities (hT : IsLabelling G label)
    (hπ : ∀ v x y v' x' y', IsCorner label v x y → IsCorner label v' x' y' →
      (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y')))
    (ht : TurnsOnce g b u) :
    (∀ a : C × Bool, a.1 ≠ b → M.clusterVar E a (b, false) * M.clusterVar E a (b, true) =
      M.clusterVar E a (g • a.1, a.2)) ∧
    ∀ (s : Bool) (a z : C × Bool), a.1 ≠ b → a.1 ≠ z.1 → g • a.1 ≠ z.1 →
      M.coefficient E a z (g • a.1, a.2) (b, !s) = M.coefficient E a z (g • a.1, a.2) (b, s) *
        M.coefficient E (b, s) (g⁻¹ • a.1, a.2) a (g • a.1, a.2) := by
  obtain ⟨v, x, y, hvxy, e⟩ := exists_isCorner_of_cusp hT.not_crosses hT.finite_crosses
    hT.exists_crosses hT.exists_three b
  obtain ⟨v', y', hc⟩ : ∃ v' y', IsCorner label v' b y' := by
    rcases e with rfl | rfl | rfl
    exacts [⟨_, _, hvxy.rotate.rotate⟩, ⟨_, _, hvxy⟩, ⟨_, _, hvxy.rotate⟩]
  obtain ⟨h, hhb, hgen, hvar, hco⟩ := M.exists_circuit_loop E hT hπ hc ht.isPunctureCusp
  -- the circuit is the turn or its inverse
  have hor : h = g ∨ h = g⁻¹ := by
    obtain ⟨q, hq⟩ := hgen g ht.smul_eq
    obtain ⟨m, hm⟩ := ht.eq_zpow h hhb
    obtain ⟨L', hbot, hL⟩ := exists_linearOrder_sbtw b
    have hmq : m * q = 1 := (ht.strictMono hbot hL).injective (by
      simp only [zpow_mul, ← hm, ← hq, zpow_one])
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hmq with rfl | rfl
    · exact Or.inl (by rw [hm, zpow_one])
    · exact Or.inr (by rw [hm, zpow_neg, zpow_one])
  have hgb := ht.smul_eq
  have hne : ∀ a, a ≠ b → g • a ≠ b := fun a ha e => ha (smul_left_cancel g (e.trans hgb.symm))
  rcases hor with rfl | rfl
  · refine ⟨hvar, fun s a z ha haz hgz => ?_⟩
    rw [← M.coefficient_half_turn E a z, ← M.coefficient_half_turn E a z]
    exact (hco s a z ha haz hgz).symm
  · refine ⟨fun a ha => ?_, fun s a z ha haz hgz => ?_⟩
    · rw [hvar a ha, ← M.clusterVar_smul E g (p := a) (q := (g⁻¹ • a.1, a.2))
        fun e => smul_ne_self ht ha (eq_inv_smul_iff.1 e), smul_inv_smul]
      exact M.clusterVar_comm E _ _
    · have hsm := M.coefficient_smul E g (p := (b, s)) (q := (g⁻¹ • a.1, a.2)) (r := a)
        (s := (g • a.1, a.2))
        (fun e => ha (by rw [eq_inv_smul_iff, hgb] at e; exact e.symm))
        (smul_ne_self ht ha).symm (hne _ ha).symm
        (fun e => smul_ne_self ht ha (inv_smul_eq_iff.1 e).symm)
      simp only [hgb, smul_inv_smul] at hsm
      have := hco s (g • a.1, a.2) z (hne _ ha) hgz (by simpa using haz)
      simp only [inv_smul_smul, inv_inv] at this
      rw [M.coefficient_reflect E a (b, !s), M.coefficient_reflect E a (b, s), ← hsm,
        M.coefficient_reflect E (b, s) (g • g • a.1, a.2), ← mul_inv, ← this]

/-- **The variable of a loop** is the product of the variables of the arc it encloses, plain and
notched at the puncture. -/
theorem clusterVar_mul_clusterVar_notched (hT : IsLabelling G label)
    (hπ : ∀ v x y v' x' y', IsCorner label v x y → IsCorner label v' x' y' →
      (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y')))
    (ht : TurnsOnce g b u) (i : Bool) :
    M.clusterVar E (b, false) (u, i) * M.clusterVar E (b, true) (u, i) =
      M.clusterVar E (u, i) (g • u, i) := by
  rw [M.clusterVar_comm E (u, i) (b, false), M.clusterVar_comm E (u, i) (b, true)]
  exact (M.loop_identities E hT hπ ht).1 (u, i) ht.ne.symm

/-- **The change of the tag at a puncture** multiplies the coefficient at a loop by that at the
enclosed arc in the square made of two neighbouring translates of it. -/
theorem coefficient_loop_tag (hT : IsLabelling G label)
    (hπ : ∀ v x y v' x' y', IsCorner label v x y → IsCorner label v' x' y' →
      (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y')))
    (ht : TurnsOnce g b u) (i s : Bool) {z : C × Bool} (huz : u ≠ z.1) (hgz : g • u ≠ z.1) :
    M.coefficient E (u, i) z (g • u, i) (b, !s) =
      M.coefficient E (u, i) z (g • u, i) (b, s) *
        M.coefficient E (b, s) (g⁻¹ • u, i) (u, i) (g • u, i) :=
  (M.loop_identities E hT hπ ht).2 s (u, i) z ht.ne.symm huz hgz

/-- **The coefficient at the enclosed arc.**  With the loop exchanged, the arc has in the tag
`s` at the puncture the coefficient of the loop with the other tag. -/
theorem coefficient_loop_enclosed (hT : IsLabelling G label)
    (hπ : ∀ v x y v' x' y', IsCorner label v x y → IsCorner label v' x' y' →
      (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y')))
    (ht : TurnsOnce g b u) (i s : Bool) {z : C × Bool} (hzb : z.1 ≠ b) (huz : u ≠ z.1)
    (hgz : g • u ≠ z.1) :
    M.coefficient E (u, i) z (g • u, i) (b, !s) =
      M.coefficient E (b, s) (g⁻¹ • z.1, z.2) (u, i) z := by
  have hub := ht.ne.symm
  have hgb := ht.smul_eq
  have hsm := M.coefficient_smul E g (p := (b, s)) (q := (g⁻¹ • z.1, z.2)) (r := (u, i))
    (s := (g⁻¹ • u, i))
    (fun e => hzb (by rw [eq_inv_smul_iff, hgb] at e; exact e.symm))
    (fun e => smul_ne_self ht hub (eq_inv_smul_iff.1 e))
    (fun e => hub (by rw [eq_inv_smul_iff, hgb] at e; exact e.symm))
    (fun e => hgz (inv_smul_eq_iff.1 e).symm)
  simp only [hgb, smul_inv_smul] at hsm
  rw [M.coefficient_loop_tag E hT hπ ht i s huz hgz,
    ← M.coefficient_mul_coefficient E (b, s) (g⁻¹ • z.1, z.2) (u, i) (g⁻¹ • u, i) z,
    ← M.coefficient_mul_coefficient E (b, s) (g⁻¹ • u, i) (u, i) (g • u, i) z, ← hsm,
    ← M.coefficient_mul_coefficient_triangle E (b, s) z (g • u, i) (u, i)]
  ac_rfl

end CuspModel

end Cluster.Farey
