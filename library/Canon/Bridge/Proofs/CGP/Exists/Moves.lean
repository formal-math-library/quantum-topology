import Canon.Lemmas.RibbonGraph.DiagramMap
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Moves of space with two parameters

A move is a smooth family of injective immersions of space in two parameters, a stage and a time,
that starts at every time with the identity. Every map of a move keeps the orientation of space,
and two moves are done one after the other.

## Main definitions

* `RibbonGraphB.Exists.IsMove`: moves of space.
* `RibbonGraphB.Exists.thenMove`: one move after another.

## Main results

* `RibbonGraphB.Exists.IsMove.det3_pos`, `RibbonGraphB.Exists.IsMove.then_isMove`.
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace RibbonGraphB.Exists

/-- A smooth family of injective immersions of space in a stage `τ` and a time `s`, which is the
identity at the stages up to `0`. -/
structure IsMove (G : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ fun p : ℝ × ℝ × (ℝ × ℝ × ℝ) => G p.1 p.2.1 p.2.2
  eq_id : ∀ τ ≤ 0, ∀ s x, G τ s x = x
  injective : ∀ τ s, Injective (G τ s)
  immersion : ∀ τ s x, Injective (fderiv ℝ (G τ s) x)

/-- The move that does nothing. -/
theorem isMove_id : IsMove fun _ _ x => x where
  contDiff := contDiff_snd.comp contDiff_snd
  eq_id _ _ _ _ := rfl
  injective _ _ := injective_id
  immersion _ _ x := by
    rw [fderiv_fun_id]
    exact injective_id

variable {G H : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

namespace IsMove

/-- Every map of a move is smooth. -/
theorem contDiff_apply (hG : IsMove G) (τ s : ℝ) : ContDiff ℝ ∞ (G τ s) :=
  hG.contDiff.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

/-- The maps of a move are smooth in the time and the point. -/
theorem contDiff_time (hG : IsMove G) (τ : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ × ℝ) => G τ p.1 p.2 :=
  hG.contDiff.comp (contDiff_const.prodMk contDiff_id)

/-- The maps of a move at one time are smooth in the stage and the point. -/
theorem contDiff_stage (hG : IsMove G) (s : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ × ℝ) => G p.1 s p.2 :=
  hG.contDiff.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))

/-- Every map of a move keeps the orientation of space. -/
theorem det3_pos (hG : IsMove G) (τ s : ℝ) (x : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (G τ s) x (1, 0, 0)) (fderiv ℝ (G τ s) x (0, 1, 0))
      (fderiv ℝ (G τ s) x (0, 0, 1)) := by
  set d : ℝ → ℝ := fun τ => det3 (fderiv ℝ (G τ s) x (1, 0, 0)) (fderiv ℝ (G τ s) x (0, 1, 0))
      (fderiv ℝ (G τ s) x (0, 0, 1)) with hd
  have hc : ∀ v, Continuous fun τ => fderiv ℝ (G τ s) x v := fun v => by
    have h : ContDiff ℝ ∞ (uncurry fun τ => G τ s) := hG.contDiff_stage s
    exact (ContDiff.fderiv (m := 1) (n := 0) (h.of_le (by simp)) (contDiff_const (c := x))
      (by simp)).continuous.clm_apply
      continuous_const
  have hdc : Continuous d := by
    simp only [hd, det3]
    have a := hc (1, 0, 0)
    have b := hc (0, 1, 0)
    have c := hc (0, 0, 1)
    fun_prop
  have h0 : ∀ τ ≤ 0, d τ = 1 := fun τ hτ => by
    have e : G τ s = id := funext fun y => hG.eq_id τ hτ s y
    simp [hd, e, det3]
  have hne : ∀ τ, d τ ≠ 0 := fun τ h => by
    have hsurj := LinearMap.injective_iff_surjective.1 (hG.immersion τ s x)
    obtain ⟨u, hu⟩ := hsurj (1, 0, 0)
    obtain ⟨v, hv⟩ := hsurj (0, 1, 0)
    obtain ⟨w, hw⟩ := hsurj (0, 0, 1)
    have key := det3_map (fderiv ℝ (G τ s) x) u v w
    simp only [ContinuousLinearMap.coe_coe] at hu hv hw
    rw [hu, hv, hw, show det3 (fderiv ℝ (G τ s) x (1, 0, 0)) (fderiv ℝ (G τ s) x (0, 1, 0))
      (fderiv ℝ (G τ s) x (0, 0, 1)) = 0 from h, zero_mul] at key
    simp [det3] at key
  by_contra hle
  obtain ⟨z, hz⟩ := mem_range_of_exists_le_of_exists_ge hdc (c := 0)
    ⟨τ, not_lt.1 hle⟩ ⟨0, by rw [h0 0 le_rfl]; exact zero_le_one⟩
  exact hne z hz

/-- A map of a move is differentiable. -/
theorem differentiableAt (hG : IsMove G) (τ s : ℝ) (x : ℝ × ℝ × ℝ) :
    DifferentiableAt ℝ (G τ s) x :=
  (hG.contDiff_apply τ s).differentiable (by simp) x

end IsMove

/-- The move `G` run on the stages up to `1 / 2` and then, on the moved points, the move `H`. -/
def thenMove (G H : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (τ s : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  H (Real.smoothTransition (2 * τ - 1)) s (G (Real.smoothTransition (2 * τ)) s x)

theorem thenMove_one (s : ℝ) (x : ℝ × ℝ × ℝ) : thenMove G H 1 s x = H 1 s (G 1 s x) := by
  have e1 : Real.smoothTransition (2 * 1 - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  have e2 : Real.smoothTransition (2 * 1) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  simp only [thenMove, e1, e2]

/-- Either the first move is running and the second has not begun or the first is finished. -/
theorem thenMove_cases (hH : IsMove H) (τ s : ℝ) :
    (∃ σ ∈ Icc (0 : ℝ) 1, thenMove G H τ s = G σ s) ∨
      ∃ σ ∈ Icc (0 : ℝ) 1, thenMove G H τ s = fun x => H σ s (G 1 s x) := by
  rcases le_total (2 * τ) 1 with h | h
  · refine .inl ⟨Real.smoothTransition (2 * τ), ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
      funext fun x => ?_⟩
    exact hH.eq_id _ (Real.smoothTransition.zero_of_nonpos (by linarith)).le _ _
  · refine .inr ⟨Real.smoothTransition (2 * τ - 1), ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
      funext fun x => ?_⟩
    show H _ s (G (Real.smoothTransition (2 * τ)) s x) = _
    rw [Real.smoothTransition.one_of_one_le h]

/-- One move after another is a move. -/
theorem IsMove.then_isMove (hG : IsMove G) (hH : IsMove H) : IsMove (thenMove G H) where
  contDiff := by
    have hS := (Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition)
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × (ℝ × ℝ × ℝ) =>
        G (Real.smoothTransition (2 * p.1)) p.2.1 p.2.2 :=
      hG.contDiff.comp ((hS.comp (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd)
    exact hH.contDiff.comp ((hS.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk
      ((contDiff_fst.comp contDiff_snd).prodMk h1))
  eq_id τ hτ s x := by
    show H _ s (G _ s x) = x
    rw [hH.eq_id _ (Real.smoothTransition.zero_of_nonpos (by linarith)).le,
      hG.eq_id _ (Real.smoothTransition.zero_of_nonpos (by linarith)).le]
  injective τ s := (hH.injective _ _).comp (hG.injective _ _)
  immersion τ s x := by
    have e : thenMove G H τ s = fun y => H (Real.smoothTransition (2 * τ - 1)) s
        (G (Real.smoothTransition (2 * τ)) s y) := rfl
    rw [e, fderiv_fun_comp x (hH.differentiableAt _ _ _) (hG.differentiableAt _ _ _),
      ContinuousLinearMap.coe_comp]
    exact (hH.immersion _ _ _).comp (hG.immersion _ _ _)

end RibbonGraphB.Exists

end
