/-
Unit basis vectors with trivial F-moves on vacuum legs.
-/
import Canon.Lemmas.Anyon.VacuumExchange

/-!
# Normalising the vacuum legs

For unitary F-symbols that satisfy the pentagon equation and the duality axiom, the F-moves on
trees with a vacuum leg are products of phases of the single labels: the pentagon equations with
two adjacent vacuum legs give

* `F x 1 w u x w = F x 1 1 x x 1 * F 1 1 w w 1 w`,
* `F 1 x w u x u * F 1 1 x x 1 x = F 1 1 u u 1 u`,
* `F x w 1 u u w * F w 1 1 w w 1 = F u 1 1 u u 1`.

So a change of the basis vectors of the spaces of `a 1 → a` and `1 a → a` by phases makes all of
these moves trivial: every such theory satisfies the triangle equations in suitable unit bases
(Kitaev's Lemma E.2, read backwards).
-/

namespace Anyon

variable {M : Type*} [Fintype M] {N : M → M → M → Prop} [∀ a b c, Decidable (N a b c)]
  {F : M → M → M → M → M → M → ℂ} {one : M} {dual : M → M}

/-- The F-move with the vacuum in the middle is the product of the moves of each outer label with
two vacuum lines. -/
theorem vacuum_middle_eq (hP : Pentagon N F) (hU : Unitary N F) (hD : Duality N F one dual)
    {x w u : M} (h : N x w u) :
    F x one w u x w = F x one one x x one * F one one w w one w := by
  have hx := (hD.2 x).2.2.1
  have hw := (hD.2 w).2.2.2.1
  have h11 := (hD.2 one).2.2.1
  have hn := norm_eq_one_of_unitary_of_unique hU hx h h hw fun f' _ hf => hD.1 w f' hf
  have h0 : F x one w u x w ≠ 0 := fun e => by
    rw [e, norm_zero] at hn
    exact zero_ne_one hn
  have key := hP x one one w u x x w w hx hx h h hw hw
  rw [if_pos h, Finset.sum_eq_single one (fun r _ hr => if_neg fun e => hr (hD.1 one r e.1))
    (fun e => absurd (Finset.mem_univ _) e), if_pos ⟨h11, hx, hw⟩] at key
  exact mul_left_cancel₀ h0 (key.trans (by ring))

/-- The F-move with the vacuum on the left is a quotient of the moves of single labels with two
vacuum lines. -/
theorem vacuum_left_mul (hP : Pentagon N F) (hU : Unitary N F) (hD : Duality N F one dual)
    {x w u : M} (h : N x w u) :
    F one x w u x u * F one one x x one x = F one one u u one u := by
  have hx := (hD.2 x).2.2.2.1
  have hu := (hD.2 u).2.2.2.1
  have h11 := (hD.2 one).2.2.1
  have hn := norm_eq_one_of_unitary_of_unique hU hx h hu h fun f' hf _ => (hD.1 f' u hf).symm
  have h0 : F one x w u x u ≠ 0 := fun e => by
    rw [e, norm_zero] at hn
    exact zero_ne_one hn
  have key := hP one one x w u one x u u h11 hx h hu hu h
  rw [if_pos hu, Finset.sum_eq_single x (fun r _ hr => if_neg fun e => hr (hD.1 x r e.1))
    (fun e => absurd (Finset.mem_univ _) e), if_pos ⟨hx, hx, h⟩] at key
  exact mul_left_cancel₀ h0 (by linear_combination -key)

/-- The F-move with the vacuum on the right is a quotient of the moves of single labels with two
vacuum lines. -/
theorem vacuum_right_mul (hP : Pentagon N F) (hU : Unitary N F) (hD : Duality N F one dual)
    {x w u : M} (h : N x w u) :
    F x w one u u w * F w one one w w one = F u one one u u one := by
  have hw := (hD.2 w).2.2.1
  have hu := (hD.2 u).2.2.1
  have h11 := (hD.2 one).2.2.1
  have hn := norm_eq_one_of_unitary_of_unique hU h hu h hw fun f' _ hf =>
    eq_of_fusion_vacuum_right hU hD hf
  have h0 : F x w one u u w ≠ 0 := fun e => by
    rw [e, norm_zero] at hn
    exact zero_ne_one hn
  have key := hP x w one one u u u w one h hu hu h hw h11
  rw [if_pos hu, Finset.sum_eq_single w
    (fun r _ hr => if_neg fun e => hr (eq_of_fusion_vacuum_right hU hD e.1))
    (fun e => absurd (Finset.mem_univ _) e), if_pos ⟨hw, h, hw⟩] at key
  exact mul_left_cancel₀ h0 (by linear_combination -key)

/-- Every theory of unitary F-symbols that satisfy the pentagon equation and the duality axiom
satisfies the triangle equations after a change of the unit basis vectors of the fusion spaces by
phases, and the axioms still hold. -/
theorem exists_gauge_triangle (hP : Pentagon N F) (hU : Unitary N F) (hD : Duality N F one dual) :
    ∃ g : M → M → M → ℂ, (∀ a b c, ‖g a b c‖ = 1) ∧
      Triangle N (fun a b c u e f =>
        g a b e * g e c u * (g b c f)⁻¹ * (g a f u)⁻¹ * F a b c u e f) one := by
  classical
  have h111 : F one one one one one one = 1 :=
    associator_vacuum hP hU hD.1 (hD.2 one).2.2.1
  have hl : ∀ w, ‖F one one w w one w‖ = 1 := fun w =>
    norm_eq_one_of_unitary_of_unique hU (hD.2 one).2.2.1 (hD.2 w).2.2.2.1 (hD.2 w).2.2.2.1
      (hD.2 w).2.2.2.1 fun f' _ hf => hD.1 w f' hf
  have hr : ∀ x, ‖F x one one x x one‖ = 1 := fun x =>
    norm_eq_one_of_unitary_of_unique hU (hD.2 x).2.2.1 (hD.2 x).2.2.1 (hD.2 x).2.2.1
      (hD.2 one).2.2.1 fun f' _ hf => hD.1 one f' hf
  refine ⟨fun a b c => if b = one ∧ c = a then (F a one one a a one)⁻¹
    else if a = one ∧ c = b then F one one b b one b else 1, fun a b c => ?_, fun x w u h => ?_⟩
  · dsimp only
    split_ifs
    · rw [norm_inv, hr, inv_one]
    · exact hl b
    · exact norm_one
  · -- the new basis vectors of `a 1 → a` and `1 a → a`
    have gr : ∀ a : M, (if one = one ∧ a = a then (F a one one a a one)⁻¹
        else if a = one ∧ a = one then F one one one one one one else 1) =
        (F a one one a a one)⁻¹ := fun a => if_pos ⟨rfl, rfl⟩
    have gl : ∀ b : M, (if b = one ∧ b = one then (F one one one one one one)⁻¹
        else if one = one ∧ b = b then F one one b b one b else 1) = F one one b b one b := by
      intro b
      by_cases hb : b = one
      · rw [if_pos ⟨hb, hb⟩, hb, h111, inv_one]
      · rw [if_neg fun e => hb e.1, if_pos ⟨rfl, rfl⟩]
    have hl0 : ∀ w, F one one w w one w ≠ 0 := fun w e => by
      simpa [e] using hl w
    have hr0 : ∀ x, F x one one x x one ≠ 0 := fun x e => by
      simpa [e] using hr x
    set G : ℂ := if w = one ∧ u = x then (F x one one x x one)⁻¹
      else if x = one ∧ u = w then F one one w w one w else 1 with hG
    have hG0 : G ≠ 0 := by
      rw [hG]
      split_ifs
      exacts [inv_ne_zero (hr0 x), hl0 w, one_ne_zero]
    refine ⟨?_, ?_, ?_⟩
    · beta_reduce
      rw [gr, gl, ← hG, vacuum_middle_eq hP hU hD h]
      have := hr0 x
      have := hl0 w
      field_simp
    · beta_reduce
      rw [gl, gl, ← hG]
      have := hl0 u
      field_simp
      linear_combination vacuum_left_mul hP hU hD h
    · beta_reduce
      rw [gr, gr, ← hG]
      have := hr0 w
      have := hr0 u
      field_simp
      linear_combination vacuum_right_mul hP hU hD h

end Anyon
