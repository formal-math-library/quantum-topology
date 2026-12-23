/-
Every plane diagram has a rotational Gauss code from any base points.
-/
import Canon.Bridge.Proofs.Hennings.CodeReading
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Rotational Gauss codes exist

An angle of the tangent is a lift of the unit tangent through the covering of the circle by the
line. The parameters over the finitely many crossings form a finite set in every period, and the
code reads them in increasing order.

## Main results

* `Hennings.exists_isTangentAngle`: the angle, with a prescribed period.
* `Hennings.exists_isRotationalGaussCode`: the code.
-/

noncomputable section

open Real Set

namespace Hennings

open Diagram

variable {n : ℕ} (D : PlaneDiagram n)

/-- Every component has a continuous angle of its tangent that starts in the first turn and
winds a whole number of times. -/
theorem exists_isTangentAngle (i : Fin n) (b : ℝ) :
    ∃ (θ : ℝ → ℝ) (W : ℤ), IsTangentAngle (D i) θ ∧ 0 ≤ θ b ∧ θ b < 2 * π ∧
      θ (b + 2 * π) - θ b = 2 * π * W := by
  have hd : Continuous (deriv (D i)) :=
    (contDiff_infty_iff_deriv.mp (D.contDiff i)).2.continuous
  let z : ℝ → ℂ := fun t => Complex.equivRealProdCLM.symm (deriv (D i) t 0, deriv (D i) t 1)
  have hz : ∀ t, ‖z t‖ = ‖deriv (D i) t‖ := fun t => by
    rw [Complex.norm_eq_sqrt_sq_add_sq, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [z, sq_abs]
  have hn : ∀ t, ‖deriv (D i) t‖ ≠ 0 := fun t => norm_ne_zero_iff.2 (D.deriv_ne_zero i t)
  let f : C(ℝ, Circle) := ⟨fun t => ⟨z t / (‖deriv (D i) t‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, hz, Complex.norm_real, norm_norm, div_self (hn t)])⟩, by
    refine Continuous.subtype_mk ?_ _
    exact (Complex.equivRealProdCLM.symm.continuous.comp
      (((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
        hd).prodMk ((EuclideanSpace.proj (1 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp hd))).div
      (Complex.continuous_ofReal.comp hd.norm) fun t => Complex.ofReal_ne_zero.2 (hn t)⟩
  set e₀ := toIcoMod two_pi_pos 0 (Complex.arg (f b : ℂ)) with he₀
  have he : Circle.exp e₀ = f b := by
    rw [he₀, toIcoMod, Circle.periodic_exp.sub_zsmul_eq, Circle.exp_arg]
  obtain ⟨F, ⟨hF₀, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f b e₀ he
  have hcs : ∀ t, deriv (D i) t = ‖deriv (D i) t‖ • !₂[cos (F t), sin (F t)] := by
    intro t
    have h : z t / (‖deriv (D i) t‖ : ℂ) = Complex.exp (F t * Complex.I) := by
      have := congrArg Subtype.val (congrFun hF t)
      rw [Function.comp_apply, Circle.coe_exp] at this
      exact this.symm
    rw [div_eq_iff (Complex.ofReal_ne_zero.2 (hn t))] at h
    have h0 := congrArg Complex.re h
    have h1 := congrArg Complex.im h
    simp only [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im] at h0 h1
    simp only [z, mul_zero, sub_zero, zero_add] at h0 h1
    ext l
    fin_cases l
    · simpa [mul_comm] using h0
    · simpa [mul_comm] using h1
  have hper : deriv (D i) (b + 2 * π) = deriv (D i) b := by
    rw [← deriv_comp_add_const]
    exact congrArg (fun g => deriv g b) (funext (D.periodic i))
  obtain ⟨hc, hs⟩ := cos_sin_eq_of_smul_eq (hn b)
    ((((hper) ▸ hcs (b + 2 * π) :) : deriv (D i) b = _).symm.trans (hcs b))
  obtain ⟨W, hW⟩ := Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq hc hs
  refine ⟨F, W, ⟨F.continuous, hcs⟩, ?_, ?_, by rw [hW]; ring⟩
  · rw [hF₀]
    exact (toIcoMod_mem_Ico two_pi_pos _ _).1
  · rw [hF₀]
    exact (toIcoMod_mem_Ico two_pi_pos _ _).2.trans_le (zero_add _).le

/-- In one period a component passes finitely often through crossings. -/
theorem finite_window_crossings (i : Fin n) (b : ℝ) :
    {u | b ≤ u ∧ u < b + 2 * π ∧ D i u ∈ D.crossings}.Finite := by
  classical
  refine Set.Finite.of_finite_image (f := fun u => (D i u, decide (D.IsOver i u)))
    ((D.finite_crossings.prod (Set.finite_univ (α := Bool))).subset ?_) ?_
  · rintro _ ⟨u, ⟨-, -, hu⟩, rfl⟩
    exact ⟨hu, trivial⟩
  · rintro u ⟨hu, hu', -⟩ u' ⟨hu₁, hu₂, -⟩ h
    simp only [Prod.mk.injEq, decide_eq_decide] at h
    by_cases hs : SameParam i i u u'
    · exact congrArg Prod.snd (eq_of_sameParam_of_window (b := fun _ => b) hs ⟨hu, hu'⟩ ⟨hu₁, hu₂⟩)
    · have := D.isOver_xor h.1 hs
      rw [h.2] at this
      exact absurd this iff_not_self

/-- Every plane diagram has a rotational Gauss code from any base points. -/
theorem exists_isRotationalGaussCode (b : Fin n → ℝ) :
    ∃ (m : ℕ) (pos : Fin m → Bool) (W : Fin n → ℤ) (code : Fin n → List (Fin m × Bool × ℤ)),
      IsRotationalGaussCode D b pos W code := by
  classical
  choose θ W hθ using fun i => exists_isTangentAngle D i (b i)
  let e := D.finite_crossings.toFinset.equivFin
  let pt : Fin D.finite_crossings.toFinset.card → EuclideanSpace ℝ (Fin 2) := fun c => e.symm c
  let par : Fin n → List ℝ := fun i => (finite_window_crossings D i (b i)).toFinset.sort
  have hmem : ∀ i u, u ∈ par i ↔ b i ≤ u ∧ u < b i + 2 * π ∧ D i u ∈ D.crossings := by
    simp [par]
  let code : Fin n → List (Fin D.finite_crossings.toFinset.card × Bool × ℤ) := fun i =>
    (par i).attach.map fun u : {u // u ∈ par i} =>
      (e ⟨D i u, D.finite_crossings.mem_toFinset.2 ((hmem i u).1 u.2).2.2⟩,
        decide (D.IsOver i u), ⌊θ i u / π⌋)
  refine ⟨_, fun c => decide (D.localWrithe (pt c) = 1 ↔
    Even (∑ i, (((code i).filter fun p => p.1 = c).map fun p => p.2.2).sum)), W, code, θ, pt, par,
    hθ, Subtype.val_injective.comp e.symm.injective, ?_, fun i => ⟨?_, hmem i, ?_⟩,
    fun c => by simp⟩
  · ext p
    exact ⟨fun ⟨c, hc⟩ => hc ▸ D.finite_crossings.mem_toFinset.1 (e.symm c).2,
      fun hp => ⟨e ⟨p, D.finite_crossings.mem_toFinset.2 hp⟩, by simp [pt]⟩⟩
  · exact (Finset.sortedLT_sort _).pairwise
  · conv_lhs => rw [← (par i).attach_map_subtype_val]
    simp only [code, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun u _ => ⟨by simp [pt], decide_eq_true_iff, trivial⟩

end Hennings

end
