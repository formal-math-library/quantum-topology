/-
Tables of glued triangles in which every side is glued.
-/
import Canon.Lemmas.FareySet.Development.Lift
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# Tables of glued triangles in which every side is glued

When every side of a table of glued triangles is glued to another one, the unfolding covers the
whole Farey triangulation: every matrix of the modular group is the matrix of a walk from a given
corner, every cusp is reached, and the matrices of the closed walks form a subgroup whose index is
the number of corners and whose matrices other than `±1` are hyperbolic or parabolic.

## Main statements

* `FareySet.Development.exists_walk_of_forall_glued`, `isCusp_of_forall_glued`.
* `FareySet.Development.index_loopGroup`: the index of the group of the closed walks.
* `FareySet.Development.two_le_abs_trace_of_walk`: closed walks are not elliptic.
-/

open scoped MatrixGroups

namespace FareySet

namespace Development

open Modular

variable {F ι : Type*} {side : F → Fin 3 → ι} {a₀ : F × Fin 3}

/-- **Every matrix is the matrix of a walk**, when every side is glued. -/
theorem exists_walk_of_forall_glued (hall : ∀ b, ∃ c, Glued side b c) (g : SL(2, ℤ))
    (a : F × Fin 3) : ∃ b, Walk side a b g := by
  suffices h : ∀ g : SL(2, ℤ), (∀ a, ∃ b, Walk side a b g) ∧ ∀ a, ∃ b, Walk side a b g⁻¹ from
    (h g).1 a
  intro g
  have hg : g ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]
    exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    have hS : ∀ a, ∃ b, Walk side a b cross := fun a => by
      obtain ⟨c, hc⟩ := hall a
      exact ⟨c, (Walk.refl.flip hc).congr (one_mul _)⟩
    rcases hx with rfl | rfl
    · rw [show ModularGroup.S = cross from by decide]
      refine ⟨hS, fun a => (hS a).imp fun b h => ?_⟩
      rw [cross_inv]
      exact h.neg
    · constructor <;> intro a
      · obtain ⟨c, hc⟩ := hall (next (next a))
        exact ⟨c, (Walk.refl.rot.rot.flip hc).congr (by decide)⟩
      · obtain ⟨c, hc⟩ := hall a
        exact ⟨next c, (Walk.refl.flip hc).rot.congr (by decide)⟩
  | one => exact ⟨fun a => ⟨a, .refl⟩, fun a => ⟨a, Walk.refl.congr inv_one.symm⟩⟩
  | mul x y _ _ hx hy =>
    refine ⟨fun a => ?_, fun a => ?_⟩
    · obtain ⟨b, hb⟩ := hx.1 a
      obtain ⟨c, hc⟩ := hy.1 b
      exact ⟨c, hb.trans hc⟩
    · obtain ⟨b, hb⟩ := hy.2 a
      obtain ⟨c, hc⟩ := hx.2 b
      exact ⟨c, (hb.trans hc).congr (mul_inv_rev x y).symm⟩
  | inv x _ hx => exact ⟨hx.2, fun a => by rw [inv_inv]; exact hx.1 a⟩

/-- **Every cusp is reached**, when every side is glued. -/
theorem isCusp_of_forall_glued (hall : ∀ b, ∃ c, Glued side b c) (a₀ : F × Fin 3) (x : Cusp) :
    IsCusp side a₀ x := by
  obtain ⟨s, t, h⟩ := isCoprime_vec x
  obtain ⟨b, hb⟩ := exists_walk_of_forall_glued hall
    (Modular.mk (vec x).1 (-t) (vec x).2 s (by linear_combination h)) a₀
  refine ⟨b, _, hb, ?_⟩
  rw [smul_infty]
  exact ofVec_vec x

/-- Two walks from one corner with equal matrices have the same end. -/
theorem Walk.end_unique (hs : Surface.SideLeTwo side) {b b' : F × Fin 3} {g : SL(2, ℤ)}
    (h : Walk side a₀ b g) (h' : Walk side a₀ b' g) : b = b' :=
  ((h.symm.trans h').eq_of_eqSign_one hs (.of_eq (inv_mul_cancel g))).symm

/-- **The index of the group of the closed walks is the number of the corners**, when every side
is glued and every corner is reached. -/
theorem index_loopGroup (hs : Surface.SideLeTwo side) (hall : ∀ b, ∃ c, Glued side b c)
    (hconn : ∀ b, ∃ g, Walk side a₀ b g) :
    (loopGroup side a₀).index = Nat.card (F × Fin 3) := by
  choose f hf using fun g : SL(2, ℤ) => exists_walk_of_forall_glued hall g⁻¹ a₀
  have key : ∀ g g', f g = f g' ↔ g⁻¹ * g' ∈ loopGroup side a₀ := by
    intro g g'
    refine ⟨fun e => ?_, fun h => ?_⟩
    · exact ((hf g).trans ((e ▸ hf g').symm)).congr (by rw [inv_inv])
    · have h1 := Walk.trans (show Walk side a₀ a₀ (g⁻¹ * g') from h) (hf g')
      exact (hf g).end_unique hs (h1.congr (mul_inv_cancel_right g⁻¹ g'))
  let Φ : SL(2, ℤ) ⧸ loopGroup side a₀ → F × Fin 3 :=
    Quotient.lift f fun g g' h => (key g g').2 (QuotientGroup.leftRel_apply.1 h)
  refine Nat.card_congr (Equiv.ofBijective Φ ⟨?_, fun b => ?_⟩)
  · rintro ⟨g⟩ ⟨g'⟩ h
    exact QuotientGroup.eq.2 ((key g g').1 h)
  · obtain ⟨g, hg⟩ := hconn b
    exact ⟨(g⁻¹ : SL(2, ℤ)), (hf g⁻¹).end_unique hs (hg.congr (inv_inv g).symm)⟩

/-- **Closed walks are not elliptic.** -/
theorem two_le_abs_trace_of_walk (hs : Surface.SideLeTwo side) {γ : SL(2, ℤ)}
    (hw : Walk side a₀ a₀ γ) : 2 ≤ |γ 0 0 + γ 1 1| := by
  by_contra h
  rw [not_le, abs_lt] at h
  have hd := det_apply γ
  have ht : IsTorsion γ := by
    obtain h0 | h1 | h1 : γ 0 0 + γ 1 1 = 0 ∨ γ 0 0 + γ 1 1 = 1 ∨ γ 0 0 + γ 1 1 = -1 := by omega
    all_goals
      have h11 : γ 1 1 = (γ 0 0 + γ 1 1) - γ 0 0 := by ring
    · refine ⟨2, two_ne_zero, Or.inr ?_⟩
      rw [h0] at h11
      rw [h11] at hd
      apply ext_apply <;>
        simp [sq, mul_apply_zero_zero, mul_apply_zero_one, mul_apply_one_zero, mul_apply_one_one,
          neg_apply, h11] <;> linarith
    · refine ⟨3, three_ne_zero, Or.inr ?_⟩
      rw [h1] at h11
      rw [h11] at hd
      apply ext_apply <;>
        simp [pow_three, mul_apply_zero_zero, mul_apply_zero_one, mul_apply_one_zero,
          mul_apply_one_one, neg_apply, h11]
      all_goals first
        | linear_combination -(γ 0 0 + 1) * hd | linear_combination (γ 0 0 - 2) * hd
        | linear_combination -γ 0 1 * hd | linear_combination -γ 1 0 * hd
    · refine ⟨3, three_ne_zero, Or.inl ?_⟩
      rw [h1] at h11
      rw [h11] at hd
      apply ext_apply <;>
        simp [pow_three, mul_apply_zero_zero, mul_apply_zero_one, mul_apply_one_zero,
          mul_apply_one_one, h11]
      all_goals first
        | linear_combination -(γ 0 0 - 1) * hd | linear_combination (γ 0 0 + 2) * hd
        | linear_combination -γ 0 1 * hd | linear_combination -γ 1 0 * hd
  rcases hw.eqSign_one_of_isTorsion hs ht with e | e <;> rw [e] at h <;> simp at h

end Development

end FareySet
