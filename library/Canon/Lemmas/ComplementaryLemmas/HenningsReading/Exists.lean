import Canon.Hennings.Reading
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.TangentAngle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Every plane diagram can be read from every choice of base points

The direction of a closed plane curve is a path in the circle of directions; it lifts to a
continuous angle, which turns a whole number of times in a period. As a component of a diagram
passes through crossings only finitely often in a period, its passages can be listed in order.

## Main results

* `ComplementaryLemmas.HenningsReading.exists_angle`: the angle, with its value at the base point in the
  first turn, and its number of turns.
* `ComplementaryLemmas.HenningsReading.exists_reading`: every plane diagram has a rotational Gauss code
  from all base points.
-/

open Real Diagram Hennings

namespace ComplementaryLemmas.HenningsReading

variable {n : ℕ} (D : PlaneDiagram n)

/-- Every component of a plane diagram has a continuous angle of its tangent that lies in the
first turn at the parameter `b`, and this angle turns a whole number of times in a period. -/
theorem exists_angle (i : Fin n) (b : ℝ) : ∃ (θ : ℝ → ℝ) (W : ℤ),
    IsTangentAngle (D i) θ ∧ 0 ≤ θ b ∧ θ b < 2 * π ∧ θ (b + 2 * π) - θ b = 2 * π * W := by
  have hn : ∀ t, ‖deriv (D i) t‖ ≠ 0 := fun t => norm_ne_zero_iff.2 (D.deriv_ne_zero i t)
  have hd : Continuous (deriv (D i)) :=
    (contDiff_infty_iff_deriv.mp (D.contDiff i)).2.continuous
  -- the direction as a complex number of modulus one
  let z : ℝ → ℂ := fun t => Complex.equivRealProdCLM.symm
    (‖deriv (D i) t‖⁻¹ * deriv (D i) t 0, ‖deriv (D i) t‖⁻¹ * deriv (D i) t 1)
  have hz : ∀ t, z t ∈ Submonoid.unitSphere ℂ := fun t => by
    have h : ‖deriv (D i) t‖ ^ 2 = deriv (D i) t 0 ^ 2 + deriv (D i) t 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, norm_eq_abs, norm_eq_abs, sq_abs, sq_abs]
    refine mem_sphere_zero_iff_norm.2 ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_)
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [z, Complex.equivRealProdCLM_symm_apply_re, Complex.equivRealProdCLM_symm_apply_im]
    have := hn t
    field_simp
    linarith
  have hzc : Continuous z := Complex.equivRealProdCLM.symm.continuous.comp <|
    ((hd.norm.inv₀ hn).mul (by fun_prop)).prodMk ((hd.norm.inv₀ hn).mul (by fun_prop))
  let f : C(ℝ, Circle) := ⟨fun t => ⟨z t, hz t⟩, hzc.subtype_mk _⟩
  have he : Circle.exp (toIcoMod two_pi_pos 0 (Complex.arg (f b : ℂ))) = f b := by
    rw [toIcoMod, Circle.periodic_exp.sub_zsmul_eq, Circle.exp_arg]
  obtain ⟨θ, ⟨hθb, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f b _ he
  have hcs : ∀ t, deriv (D i) t = ‖deriv (D i) t‖ • !₂[cos (θ t), sin (θ t)] := fun t => by
    have h : Complex.exp (θ t * Complex.I) = z t := by
      rw [← Circle.coe_exp]
      exact congrArg Subtype.val (congrFun hθ t)
    have h0 := congrArg Complex.re h
    have h1 := congrArg Complex.im h
    simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, z,
      Complex.equivRealProdCLM_symm_apply_re, Complex.equivRealProdCLM_symm_apply_im] at h0 h1
    ext l
    fin_cases l
    · simp [h0, mul_inv_cancel_left₀ (hn t)]
    · simp [h1, mul_inv_cancel_left₀ (hn t)]
  have hper : deriv (D i) (b + 2 * π) = deriv (D i) b := by
    rw [← deriv_comp_add_const]
    exact congrArg (fun g => deriv g b) (funext (D.periodic i))
  obtain ⟨hc, hs⟩ := cos_sin_eq_of_smul_eq (hn b)
    ((hper ▸ hcs (b + 2 * π) : deriv (D i) b = _).symm.trans (hcs b))
  obtain ⟨W, hW⟩ := Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq hc hs
  have hb := toIcoMod_mem_Ico two_pi_pos 0 (Complex.arg (f b : ℂ))
  rw [← hθb, zero_add] at hb
  exact ⟨θ, W, ⟨θ.continuous, hcs⟩, hb.1, hb.2, by rw [hW, mul_comm]⟩

/-- In a period a component of a plane diagram passes through crossings only finitely often. -/
theorem finite_passages (i : Fin n) (b : ℝ) :
    {u | b ≤ u ∧ u < b + 2 * π ∧ D i u ∈ D.crossings}.Finite := by
  refine Set.Finite.of_finite_image (f := fun u => (D i u, D.IsOver i u))
    ((D.finite_crossings.prod Set.finite_univ).subset ?_) ?_
  · rintro _ ⟨u, ⟨-, -, hu⟩, rfl⟩
    exact ⟨hu, trivial⟩
  · rintro u ⟨hu, hu', -⟩ v ⟨hv, hv', -⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ h
    by_contra hne
    have hs : ¬ SameParam i i u v := by
      rintro ⟨-, k, hk⟩
      have hpi := two_pi_pos
      have h3 : (k : ℝ) < 1 := lt_of_mul_lt_mul_right (by linarith) hpi.le
      have h4 : (-1 : ℝ) < k := lt_of_mul_lt_mul_right (by linarith) hpi.le
      have h5 : k < 1 := by exact_mod_cast h3
      have h6 : -1 < k := by exact_mod_cast h4
      obtain rfl : k = 0 := by omega
      exact hne (by simpa [sub_eq_zero] using hk)
    have := D.isOver_xor h1 hs
    rw [h2] at this
    exact iff_not_self this

/-- **Every plane diagram has a rotational Gauss code, whatever the base points.** -/
theorem exists_reading (b : Fin n → ℝ) : ∃ (m : ℕ) (pos : Fin m → Bool) (W : Fin n → ℤ)
    (code : Fin n → List (Fin m × Bool × ℤ)), IsRotationalGaussCode D b pos W code := by
  classical
  choose θ W hθ using fun i => exists_angle D i (b i)
  have := D.finite_crossings.to_subtype
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin D.crossings
  let par : Fin n → List ℝ := fun i => (finite_passages D i (b i)).toFinset.sort
  have hpar : ∀ i u, u ∈ par i ↔ b i ≤ u ∧ u < b i + 2 * π ∧ D i u ∈ D.crossings := by
    simp [par]
  let code : Fin n → List (Fin m × Bool × ℤ) := fun i => (par i).attach.map fun u : {u // u ∈ par i} =>
    (e ⟨D i u, ((hpar i u).1 u.2).2.2⟩, decide (D.IsOver i u), ⌊θ i u / π⌋)
  refine ⟨m, fun c => decide (D.localWrithe (e.symm c) = 1 ↔
    Even (∑ i, (((code i).filter fun p => p.1 = c).map fun p => p.2.2).sum)), W, code, θ,
    fun c => e.symm c, par, hθ, Subtype.val_injective.comp e.symm.injective, ?_,
    fun i => ⟨(Finset.sortedLT_sort _).pairwise, hpar i, ?_⟩, fun c => by simp⟩
  · exact (e.symm.surjective.range_comp Subtype.val).trans Subtype.range_val
  · rw [← (par i).attach_map_subtype_val, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
      List.forall₂_same]
    exact fun u _ => ⟨by simp, decide_eq_true_iff, rfl⟩

end ComplementaryLemmas.HenningsReading
