import Canon.Lemmas.ComplementaryLemmas.Plumbing.Expansion
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Conformal blocks have at most power growth

The function `|e ^ x| ^ 2` of the cross ratio is the absolute square of a holomorphic function, but
it does not satisfy duality: at `x = ∞` the blocks of a diagram grow at most as a power of `x`.
-/

open CFT CFT.Phi3Diagram Set Filter
open scoped Manifold Topology

noncomputable section

namespace ComplementaryLemmas.Plumbing

/-- The diagram of four points whose propagator becomes long when the second point approaches the
fourth. -/
def crossedDiagram : Phi3Diagram 0 4 where
  vertices := 2
  vertices_pos := two_pos
  vertices_add_two := rfl
  pair := Equiv.swap (0, 2) (1, 2)
  pair_pair := by decide
  leg := .ofBijective (fun k => ⟨![(1, 0), (0, 1), (1, 1), (0, 0)] k, by revert k; decide⟩)
    (by decide)
  connected := by
    have h : ∀ v w : Fin 2, v ≠ w → ∃ s t, Equiv.swap ((0, 2) : Fin 2 × Fin 3) (1, 2) (v, s) =
      (w, t) := by decide
    refine ⟨fun v w => ?_⟩
    rcases eq_or_ne v w with rfl | hvw
    · exact .refl v
    · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hvw, .inl (h v w hvw)⟩)

/-- The cross ratio of a sphere plumbed from this diagram. -/
theorem isChannel_crossedDiagram :
    IsChannel crossedDiagram ((0, 2) : Fin 2 × Fin 3) 2 0 := by
  refine ⟨(by decide : (Equiv.swap ((0, 2) : Fin 2 × Fin 3) (1, 2) (0, 2)).1 ≠ 0 ∧
    ∀ h, Equiv.swap ((0, 2) : Fin 2 × Fin 3) (1, 2) h ≠ h →
      h = (0, 2) ∨ h = Equiv.swap (0, 2) (1, 2) (0, 2)), fun x h0 _ => ?_⟩
  have h := congruent_swap_one_two h0
  have h1 (j : Fin 4) : place (Γ := crossedDiagram) ((0, 2) : Fin 2 × Fin 3)
      (crossedDiagram.leg j).1 = Equiv.swap 1 2 j := by
    revert j
    decide
  simp_rw [h1]
  exact h

/-- The modulus with which the surfaces of the family are plumbed from this diagram. -/
abbrev crossedModulus : fourPoints.base → ℂ :=
  modulus (Γ := crossedDiagram) ((0, 2) : Fin 2 × Fin 3) 2 0

/-- A path of parameters that go to infinity. -/
def farPoint (s : ℝ) : fourPoints.base :=
  ⟨fun _ => (Real.exp s : ℝ) * (1 + Complex.I), by
    show 0 < ((Real.exp s : ℝ) * (1 + Complex.I)).im
    rw [Complex.im_ofReal_mul]
    simp [Real.exp_pos]⟩

/-- The modulus along the path. -/
theorem modulus_farPoint (s : ℝ) :
    crossedModulus (farPoint s) = (Real.exp (-s) : ℝ) * (9 / (1 + Complex.I)) := by
  show (3 * 3 : ℂ) * ((Real.exp s : ℝ) * (1 + Complex.I))⁻¹ = _
  rw [Real.exp_neg, mul_inv, Complex.ofReal_inv]
  ring

/-- The logarithm of the modulus along the path. -/
theorem log_modulus_farPoint (s : ℝ) :
    Complex.log (crossedModulus (farPoint s)) = -s + Complex.log (9 / (1 + Complex.I)) := by
  have h : (9 / (1 + Complex.I) : ℂ) ≠ 0 := div_ne_zero (by norm_num) fun h => by
    simpa using congrArg Complex.re h
  rw [modulus_farPoint, Complex.log_ofReal_mul (Real.exp_pos _) h, Real.log_exp, Complex.ofReal_neg]

/-- The modulus becomes small along the path. -/
theorem tendsto_modulus_farPoint :
    Tendsto (fun s => crossedModulus (farPoint s)) atTop (𝓝 0) := by
  simp_rw [modulus_farPoint]
  have h := (Complex.continuous_ofReal.tendsto _).comp
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  simpa using h.mul_const (9 / (1 + Complex.I) : ℂ)

/-- **The blocks of a diagram have at most power growth.** -/
theorem tendsto_mul_exp_neg_exp {ι I : Type*} {N : ι → ι → ι → ℕ} {c : ι → ι} {ext : Fin 4 → ι}
    {h : ι → ℂ} {e : I → crossedDiagram.Labelling N c ext} {F : I → fourPoints.base → ℂ}
    (hF : crossedDiagram.HasExpansion h e (region 2 0)
      (fun b => onPropagator crossedDiagram (Complex.log (crossedModulus b))) F) (i : I) :
    Tendsto (fun s => F i (farPoint s) * (Real.exp (-Real.exp s) : ℝ)) atTop (𝓝 0) := by
  obtain ⟨α, g, r, hr, hF⟩ := isChannel_crossedDiagram.1.exists_eq_exp_mul hF
  obtain ⟨hg, hF⟩ := hF i
  generalize α + _ / 2 = A at hF
  have hm := tendsto_modulus_farPoint
  have h0 : Tendsto (fun s : ℝ => Complex.exp (A * -s) * (Real.exp (-Real.exp s) : ℝ)) atTop
      (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-A.re) 1 one_pos).comp
      Real.tendsto_exp_atTop).congr fun s => ?_
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Function.comp_apply, ← Real.exp_mul, neg_one_mul]
    simp [mul_comm]
  have h1 := ((hg.continuousAt.tendsto.comp hm).const_mul
    (Complex.exp (A * Complex.log (9 / (1 + Complex.I))))).mul h0
  rw [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [hm.norm.eventually_lt_const (norm_zero.trans_lt hr)] with s hs
  rw [hF _ hs, log_modulus_farPoint, mul_add, Complex.exp_add, Function.comp_apply]
  ring

/-- **The function `|e ^ x| ^ 2` does not satisfy duality**, whatever the labels, the couplings, the
weights and the space of blocks are. -/
theorem not_satisfiesDuality_norm_exp {ι : Type*} (N : ι → ι → ι → ℕ) (c : ι → ι) (h h' : ι → ℂ)
    (ext : Fin 4 → ι) (V : Submodule ℂ (fourPoints.base → ℂ)) :
    ¬ SatisfiesDuality N c h h' ext fourPoints (fun b => ‖Complex.exp (b.1 0)‖ ^ 2) V := by
  intro H
  obtain ⟨I, _, e, F, F', -, -, hA, -, -, hF, hF'⟩ :=
    (H crossedDiagram).2 _ _ isChannel_crossedDiagram.isPlumbedOver
  have h0 := tendsto_finsetSum Finset.univ fun i _ => (tendsto_mul_exp_neg_exp hF i).mul
    ((Complex.continuous_conj.tendsto _).comp (tendsto_mul_exp_neg_exp hF' i))
  simp only [zero_mul, Finset.sum_const_zero] at h0
  refine one_ne_zero (α := ℂ) (tendsto_nhds_unique (tendsto_const_nhds.congr fun s => ?_) h0)
  have h1 : (‖Complex.exp ((farPoint s).1 0)‖ : ℂ) ^ 2 = _ := hA (farPoint s)
  have h2 : ‖Complex.exp ((farPoint s).1 0)‖ = Real.exp (Real.exp s) := by
    rw [Complex.norm_exp]
    show Real.exp ((Real.exp s : ℝ) * (1 + Complex.I)).re = _
    rw [Complex.re_ofReal_mul]
    simp
  rw [h2] at h1
  have h3 : (Real.exp (Real.exp s) : ℂ) * (Real.exp (-Real.exp s) : ℝ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  rw [← one_pow 2, ← h3, mul_pow, h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, map_mul, Complex.conj_ofReal]
  ring

end ComplementaryLemmas.Plumbing
