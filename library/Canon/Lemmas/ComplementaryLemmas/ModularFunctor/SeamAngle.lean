import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Model
import Canon.Lemmas.ComplementaryLemmas.LogChange

/-!
# Two systems of seams of a standard surface

Seams of a standard surface with different angles are homotopic if their ends may move along the
boundary circles. So the change of the logarithm of a function along a seam depends on the values on
the boundary circles only.

## Main results

* `ComplementaryLemmas.logChange_seam_sub_seam`: the difference of the changes along a seam of one system
  and of another.
-/

open Set Topology ExtendedSurface ModularFunctor unitInterval
open scoped Real

noncomputable section

namespace ComplementaryLemmas

variable {n : ℕ}

/-- The model of a circle is continuous. -/
theorem continuous_modelParam (j : Fin n) : Continuous (modelParam n j) := by
  unfold modelParam
  split_ifs
  exacts [continuous_id, by fun_prop]

/-- The model of a seam depends continuously on the angle and on the point. -/
theorem continuous_modelSeam (j : Fin n) : Continuous fun p : ℝ × ℝ => modelSeam n p.1 j p.2 := by
  have h1 := continuous_modelParam j
  have h2 := continuous_modelParam (finRotate n j)
  have h3 : Continuous fun x : ℝ => (Circle.exp x : ℂ) :=
    continuous_subtype_val.comp Circle.exp.continuous
  unfold modelSeam
  refine Continuous.if_le (h1.comp (h3.comp (by fun_prop)))
    (Continuous.if_le (by fun_prop) (h2.comp (h3.comp (by fun_prop))) (by fun_prop) (by fun_prop)
      fun p hp => ?_) (by fun_prop) (by fun_prop) fun p hp => ?_
  · rw [hp, show 3 * (2 / 3 : ℝ) - 1 = 1 by norm_num, show 3 * (2 / 3 : ℝ) - 2 = 0 by norm_num,
      zero_mul, add_zero, Complex.ofReal_one, one_mul, add_sub_cancel]
  · rw [hp, if_pos (show (1 / 3 : ℝ) ≤ 2 / 3 by norm_num), show 3 * (1 / 3 : ℝ) - 1 = 0 by norm_num,
      show 3 * (1 / 3 : ℝ) = 1 by norm_num, one_mul, add_sub_cancel, Complex.ofReal_zero, zero_mul,
      add_zero]

variable {Q : StandardSurface n} (S S' : Q.Seams)

include S in
/-- The model of a seam lies in the plane model, whatever the angle. -/
theorem modelSeam_mem (ε : ℝ) (j : Fin n) (u : I) : modelSeam n ε j u ∈ modelSurface n := by
  have hp : ∀ (k : Fin n) (x : ℝ), modelParam n k (Circle.exp x) ∈ modelSurface n := fun k x => by
    rw [← Q.circle.apply_symm_apply (Circle.exp x), ← Q.chart_param]
    exact (Q.chart _).2
  obtain ⟨γ, hγ, -⟩ := S.homotopic_modelSeam j
  have h := hγ u ▸ (γ u).2
  unfold modelSeam at h ⊢
  by_cases h1 : (u : ℝ) ≤ 1 / 3
  · rw [if_pos h1]
    exact hp _ _
  · rw [if_neg h1] at h ⊢
    by_cases h2 : (u : ℝ) ≤ 2 / 3
    · rwa [if_pos h2] at h ⊢
    · rw [if_neg h2]
      exact hp _ _

/-- The model of a seam starts at the angle `ε`. -/
theorem modelSeam_zero (ε : ℝ) (j : Fin n) :
    modelSeam n ε j (0 : I) = modelParam n j (Circle.exp ε) := by
  simp [modelSeam]

/-- The model of a seam ends at the angle `-ε`. -/
theorem modelSeam_one (ε : ℝ) (j : Fin n) :
    modelSeam n ε j (1 : I) = modelParam n (finRotate n j) (Circle.exp (-ε)) := by
  simp only [modelSeam, Icc.coe_one]
  rw [if_neg (show ¬(1 : ℝ) ≤ 1 / 3 by norm_num), if_neg (show ¬(1 : ℝ) ≤ 2 / 3 by norm_num),
    show (3 * 1 - 2 : ℝ) = 1 by norm_num, one_mul, add_sub_cancel]

/-- The change of the logarithm of a function along a seam, in the model. -/
theorem logChange_seam_eq {f : Q.carrier → ℂ} (hf : Continuous f) (hf0 : ∀ x, f x ≠ 0) (j : Fin n) :
    logChange (fun u => f (S.seam j u)) =
      logChange fun u => f (Q.chart.symm ⟨_, modelSeam_mem S S.angle j u⟩) := by
  obtain ⟨γ, hγ, ⟨H⟩⟩ := S.homotopic_modelSeam j
  have key := logChange_square (F := fun p : I × I => f (Q.chart.symm (H p))) (by fun_prop)
    fun p => hf0 _
  have c0 : (fun s => f (Q.chart.symm (H (s, 0)))) = fun _ => f (Q.chart.symm (H (0, 0))) :=
    funext fun s => by rw [H.source, H.source]
  have c1 : (fun s => f (Q.chart.symm (H (s, 1)))) = fun _ => f (Q.chart.symm (H (0, 1))) :=
    funext fun s => by rw [H.target, H.target]
  simp only [c0, c1, logChange_const _ (hf0 _), sub_self] at key
  have e0 : (fun u => f (Q.chart.symm (H (0, u)))) = fun u => f (S.seam j u) := funext fun u => by
    rw [H.apply_zero]
    exact congrArg f (Q.chart.symm_apply_apply _)
  have e1 : (fun u => f (Q.chart.symm (H (1, u)))) =
      fun u => f (Q.chart.symm ⟨_, modelSeam_mem S S.angle j u⟩) := funext fun u => by
    rw [H.apply_one]
    exact congrArg (fun z => f (Q.chart.symm z)) (Subtype.ext (hγ u))
  rw [e0, e1] at key
  exact (sub_eq_zero.1 key).symm

/-- **The change along a seam of another system** differs by the changes along the boundary
circles. -/
theorem logChange_seam_sub_seam {f : Q.carrier → ℂ} (hf : Continuous f) (hf0 : ∀ x, f x ≠ 0)
    (j : Fin n) : logChange (fun u => f (S'.seam j u)) - logChange (fun u => f (S.seam j u)) =
      logChange (fun s => f (Q.param (Q.numbering (finRotate n j)) (Q.circle.symm
        (Circle.exp (-(S.angle + s * (S'.angle - S.angle))))))) -
      logChange fun s => f (Q.param (Q.numbering j) (Q.circle.symm
        (Circle.exp (S.angle + s * (S'.angle - S.angle))))) := by
  rw [logChange_seam_eq S hf hf0, logChange_seam_eq S' hf hf0]
  have hpar : ∀ (k : Fin n) (x : ℝ) (z : modelSurface n), (z : ℂ) = modelParam n k (Circle.exp x) →
      Q.chart.symm z = Q.param (Q.numbering k) (Q.circle.symm (Circle.exp x)) := fun k x z hz => by
    refine (Homeomorph.symm_apply_eq _).2 (Subtype.ext ?_)
    rw [Q.chart_param, Equiv.apply_symm_apply, hz]
  have key := logChange_square (F := fun p : I × I => f (Q.chart.symm
    ⟨_, modelSeam_mem S (S.angle + p.1 * (S'.angle - S.angle)) j p.2⟩)) ?_ fun p => hf0 _
  · simp only [Icc.coe_one, Icc.coe_zero, one_mul, zero_mul, add_zero, add_sub_cancel] at key
    refine key.trans (congrArg₂ (fun a b => logChange a - logChange b) (funext fun s => ?_)
      (funext fun s => ?_))
    · exact congrArg f (hpar _ _ _ (modelSeam_one _ j))
    · exact congrArg f (hpar _ _ _ (modelSeam_zero _ j))
  · exact hf.comp (Q.chart.symm.continuous.comp (((continuous_modelSeam j).comp
      (f := fun p : I × I => ((S.angle + p.1 * (S'.angle - S.angle) : ℝ), (p.2 : ℝ)))
        (by fun_prop)).subtype_mk _))

end ComplementaryLemmas
