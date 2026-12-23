/-
The quantum dimension, the Frobenius–Schur indicator and the topological spin, unfolded.
-/
import Canon.Anyon.Invariants
import Mathlib.Analysis.Complex.Basic

/-!
# The invariants of a fusion theory, unfolded

When the F-symbols are unitary and satisfy the pentagon equation and the duality axiom,
`Anyon.quantumDim` is the inverse absolute value of the amplitude `u = F a (dual a) a a one one`,
and, when they also satisfy the triangle equations, `Anyon.frobeniusSchur` of a label that is its
own antiparticle is the phase `u / |u|`. When moreover the R-symbols are unitary and satisfy the
hexagon equations, `Anyon.topologicalSpin` is the sum `d_a⁻¹ ∑_c d_c R^{aa}_c`. Otherwise these
invariants are `0`: the quantum dimension where unitarity, the pentagon equation or the duality
axiom fails, the other two also where the triangle equations fail.
-/

namespace Anyon

variable {M : Type*} [Fintype M] {N : M → M → M → Prop} [∀ a b c, Decidable (N a b c)]
  {F : M → M → M → M → M → M → ℂ} {one : M} {dual : M → M}

/-- The squared absolute values of the entries of a row of a unitary F-move add up to `1`. -/
theorem sum_norm_sq_row_of_unitary (hU : Unitary N F) {a b c u e : M} (h1 : N a b e)
    (h2 : N e c u) :
    (∑ f, if N a f u ∧ N b c f then ‖F a b c u e f‖ ^ 2 else 0) = 1 := by
  have h := hU.1 a b c u e h1 h2
  have key : ∀ f, (if N a f u ∧ N b c f then F a b c u e f * star (F a b c u e f) else 0) =
      ((if N a f u ∧ N b c f then ‖F a b c u e f‖ ^ 2 else 0 : ℝ) : ℂ) := by
    intro f
    split_ifs
    · rw [Complex.star_def, Complex.mul_conj']
      push_cast
      rfl
    · rw [Complex.ofReal_zero]
  rw [Finset.sum_congr rfl fun f _ => key f, ← Complex.ofReal_sum] at h
  exact_mod_cast h

/-- An entry of a row of a unitary F-move with a single column has absolute value `1`. -/
theorem norm_eq_one_of_unitary_of_unique (hU : Unitary N F) {a b c u e f : M} (h1 : N a b e)
    (h2 : N e c u) (h3 : N a f u) (h4 : N b c f) (hf : ∀ f', N a f' u → N b c f' → f' = f) :
    ‖F a b c u e f‖ = 1 := by
  have h := sum_norm_sq_row_of_unitary hU h1 h2
  rw [Finset.sum_eq_single f (fun f' _ hne => if_neg fun hh => hne (hf f' hh.1 hh.2))
    (fun h => absurd (Finset.mem_univ _) h), if_pos ⟨h3, h4⟩] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- For unitary F-symbols satisfying the duality axiom, a label `x` fuses with the vacuum, on
the right, to `x` only. -/
theorem eq_of_fusion_vacuum_right (hU : Unitary N F) (hD : Duality N F one dual) {x s : M}
    (h : N x one s) : s = x := by
  by_contra hne
  have hsc : N s (dual s) one := (hD.2 s).1
  have hx1 : N x one x := (hD.2 x).2.2.1
  have h1c : N one (dual s) (dual s) := (hD.2 (dual s)).2.2.2.1
  have huniq : ∀ f', N x f' one → N one (dual s) f' → f' = dual s := fun f' _ hf => hD.1 _ _ hf
  by_cases hxc : N x (dual s) one
  · have n1 := norm_eq_one_of_unitary_of_unique hU hx1 hxc hxc h1c huniq
    have n2 := norm_eq_one_of_unitary_of_unique hU h hsc hxc h1c huniq
    have ho := hU.2.1 x one (dual s) one x s (Ne.symm hne) hx1 hxc h hsc
    rw [Finset.sum_eq_single (dual s) (fun f' _ hf => if_neg fun hh => hf (huniq f' hh.1 hh.2))
      (fun h => absurd (Finset.mem_univ _) h), if_pos ⟨hxc, h1c⟩] at ho
    have hn := congrArg norm ho
    rw [norm_mul, norm_star, n1, n2, norm_zero, mul_one] at hn
    exact one_ne_zero hn
  · have h0 : ∀ f', ¬(N x f' one ∧ N one (dual s) f') := fun f' hh =>
      hxc (huniq f' hh.1 hh.2 ▸ hh.1)
    have hs := sum_norm_sq_row_of_unitary hU h hsc
    rw [Finset.sum_eq_zero fun f' _ => if_neg (h0 f')] at hs
    exact zero_ne_one hs

/-- For unitary F-symbols satisfying the pentagon equation and the duality axiom, the quantum
dimension of `a` is `|u|⁻¹` for the amplitude `u = F a (dual a) a a one one`. -/
theorem quantumDim_eq (hP : Pentagon N F) (hU : Unitary N F) (hD : Duality N F one dual) (a : M) :
    quantumDim N F one dual a = ‖F a (dual a) a a one one‖⁻¹ := by
  rw [quantumDim, if_pos ⟨hP, hU, hD, fun _ _ => eq_of_fusion_vacuum_right hU hD⟩]

/-- The quantum dimension is `0` when the pentagon equation fails. -/
theorem quantumDim_of_not_pentagon (hP : ¬ Pentagon N F) (one : M) (dual : M → M) (a : M) :
    quantumDim N F one dual a = 0 := by
  rw [quantumDim, if_neg (fun h => hP h.1)]

/-- The quantum dimension is `0` when the F-symbols are not unitary. -/
theorem quantumDim_of_not_unitary (hU : ¬ Unitary N F) (one : M) (dual : M → M) (a : M) :
    quantumDim N F one dual a = 0 := by
  rw [quantumDim, if_neg (fun h => hU h.2.1)]

/-- The quantum dimension is `0` when the duality axiom fails. -/
theorem quantumDim_of_not_duality (hD : ¬ Duality N F one dual) (a : M) :
    quantumDim N F one dual a = 0 := by
  rw [quantumDim, if_neg (fun h => hD h.2.2.1)]

/-- Where the quantum dimension of some label is not `0`, the F-symbols are unitary and satisfy
the pentagon equation and the duality axiom. -/
theorem guard_of_quantumDim_ne_zero {a : M} (h : quantumDim N F one dual a ≠ 0) :
    Pentagon N F ∧ Unitary N F ∧ Duality N F one dual := by
  by_contra hc
  exact h (by rw [quantumDim, if_neg (fun h' => hc ⟨h'.1, h'.2.1, h'.2.2.1⟩)])

/-- For unitary F-symbols satisfying the pentagon equation, the triangle equations and the
duality axiom, the Frobenius–Schur indicator of a label equal to its antiparticle is the phase
`u / |u|` of the amplitude `u = F a a a a one one`. -/
theorem frobeniusSchur_eq (hP : Pentagon N F) (hU : Unitary N F) (hT : Triangle N F one)
    (hD : Duality N F one dual) {a : M} (h : dual a = a) :
    frobeniusSchur N F one dual a = F a a a a one one / ‖F a a a a one one‖ := by
  rw [frobeniusSchur, if_pos ⟨hP, hU, hT, hD, fun _ _ => eq_of_fusion_vacuum_right hU hD, h⟩, quantumDim_eq hP hU hD, h, Complex.ofReal_inv,
    div_eq_inv_mul]

/-- The Frobenius–Schur indicator of a label different from its antiparticle is `0`. -/
theorem frobeniusSchur_of_dual_ne (N : M → M → M → Prop) [∀ a b c, Decidable (N a b c)]
    (F : M → M → M → M → M → M → ℂ) (one : M) {dual : M → M} {a : M} (h : dual a ≠ a) :
    frobeniusSchur N F one dual a = 0 := by
  rw [frobeniusSchur, if_neg (fun h' => h h'.2.2.2.2.2)]

/-- The Frobenius–Schur indicator is `0` when the triangle equations fail. -/
theorem frobeniusSchur_of_not_triangle (hT : ¬ Triangle N F one) (dual : M → M) (a : M) :
    frobeniusSchur N F one dual a = 0 := by
  rw [frobeniusSchur, if_neg (fun h => hT h.2.2.1)]

/-- The Frobenius–Schur indicator is `0` when the pentagon equation fails. -/
theorem frobeniusSchur_of_not_pentagon (hP : ¬ Pentagon N F) (one : M) (dual : M → M) (a : M) :
    frobeniusSchur N F one dual a = 0 := by
  rw [frobeniusSchur, if_neg (fun h => hP h.1)]

omit [Fintype M] [∀ a b c, Decidable (N a b c)] in
/-- For unitary R-symbols, under which fusion is commutative, a label fuses with the vacuum on
the right as it does on the left: to itself only. -/
theorem right_unit_of_exchange {R : M → M → M → ℂ} (hD : Duality N F one dual)
    (hR : ∀ a b c, N a b c → N b a c ∧ ‖R a b c‖ = 1) (x s : M) (h : N x one s) : s = x :=
  hD.1 x s (hR x one s h).1

/-- For unitary F-symbols and unitary R-symbols satisfying the pentagon equation, the triangle
equations, the duality axiom and the hexagon equations, the topological spin of `a` is
`d_a⁻¹ ∑_c d_c R^{aa}_c` with `d_b = |u_b|⁻¹`. -/
theorem topologicalSpin_eq {R : M → M → M → ℂ} (hP : Pentagon N F) (hU : Unitary N F)
    (hT : Triangle N F one) (hD : Duality N F one dual)
    (hR : ∀ a b c, N a b c → N b a c ∧ ‖R a b c‖ = 1) (hH : Hexagon N F R) (a : M) :
    topologicalSpin N F one dual R a =
      ((‖F a (dual a) a a one one‖⁻¹ : ℝ) : ℂ)⁻¹ *
        ∑ c : M, if N a a c then ((‖F c (dual c) c c one one‖⁻¹ : ℝ) : ℂ) * R a a c else 0 := by
  rw [topologicalSpin, if_pos ⟨hP, hU, hT, hD, right_unit_of_exchange hD hR, hR, hH⟩]
  simp only [quantumDim_eq hP hU hD]

/-- The topological spin is `0` when the hexagon equations fail. -/
theorem topologicalSpin_of_not_hexagon {R : M → M → M → ℂ} (hH : ¬ Hexagon N F R) (one : M)
    (dual : M → M) (a : M) : topologicalSpin N F one dual R a = 0 := by
  rw [topologicalSpin, if_neg (fun h => hH h.2.2.2.2.2.2)]

/-- The topological spin is `0` when the R-symbols are not unitary. -/
theorem topologicalSpin_of_not_unitary {R : M → M → M → ℂ}
    (hR : ¬ ∀ a b c, N a b c → N b a c ∧ ‖R a b c‖ = 1) (F : M → M → M → M → M → M → ℂ)
    (one : M) (dual : M → M) (a : M) : topologicalSpin N F one dual R a = 0 := by
  rw [topologicalSpin, if_neg (fun h => hR h.2.2.2.2.2.1)]

/-- The topological spin is `0` when the triangle equations fail. -/
theorem topologicalSpin_of_not_triangle (hT : ¬ Triangle N F one) (dual : M → M)
    (R : M → M → M → ℂ) (a : M) : topologicalSpin N F one dual R a = 0 := by
  rw [topologicalSpin, if_neg (fun h => hT h.2.2.1)]

/-- Where the topological spin of some label is not `0`, the data form a braided fusion theory
with duality: the F-symbols are unitary and satisfy the pentagon equation, the triangle equations
and the duality axiom, a label fuses with the vacuum to itself only, and the R-symbols are
unitary and satisfy the hexagon equations. -/
theorem guard_of_topologicalSpin_ne_zero {R : M → M → M → ℂ} {a : M}
    (h : topologicalSpin N F one dual R a ≠ 0) :
    Pentagon N F ∧ Unitary N F ∧ Triangle N F one ∧ Duality N F one dual ∧
      (∀ x s, N x one s → s = x) ∧ (∀ a b c, N a b c → N b a c ∧ ‖R a b c‖ = 1) ∧
      Hexagon N F R := by
  by_contra hc
  exact h (by rw [topologicalSpin, if_neg hc])

end Anyon
