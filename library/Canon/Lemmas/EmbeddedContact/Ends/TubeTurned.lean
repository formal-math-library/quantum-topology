/-
Coordinates near a closed orbit for negative ends.
-/
import Canon.Lemmas.EmbeddedContact.Ends.TubeCover

/-!
# Coordinates near a closed orbit run backwards

Negative ends of holomorphic curves become positive ones when the line is turned about and the orbit
is run backwards.

## Main results

* `EmbeddedContact.Ends.IsTube.turned`: coordinates near the orbit run backwards.
* `EmbeddedContact.Ends.injective_loopOperator_turned`: the orbit run backwards is nondegenerate.
-/

open Complex Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}

theorem unit_mul_unit_mul (σ : ℤˣ) (t : ℝ) : (σ : ℤ) * ((σ : ℤ) * t) = t := by
  rw [← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul]

/-- The loops in the kernel of the operator of an orbit, run backwards, are those in the kernel of
the operator of the orbit run backwards. -/
theorem injective_loopOperator_turned {S S' : ℝ → ℂ →L[ℝ] ℂ} (σ : ℤˣ)
    (h : ∀ θ, S' θ = (σ : ℝ) • S (σ * θ)) (hS : IsSymmetricLoop S) (hS' : IsSymmetricLoop S')
    (hi : Function.Injective (loopOperator hS)) : Function.Injective (loopOperator hS') := by
  refine (injective_iff_map_eq_zero _).mpr fun f hf => ?_
  have hg : (fun t : ℝ => (f : ℝ → ℂ) ((σ : ℤ) * t)) ∈ loops :=
    ⟨(contDiff_loop f).comp (contDiff_const.mul contDiff_id), fun t => by
      simpa only [mul_add, mul_one] using (periodic_loop f).int_mul σ ((σ : ℤ) * t)⟩
  have h₀ : loopOperator hS ⟨_, hg⟩ = 0 := Subtype.ext <| funext fun t => by
    have h₁ : (loopOperator hS' f : ℝ → ℂ) ((σ : ℤ) * t) = 0 := by rw [hf]; rfl
    rw [loopOperator_apply, h, unit_mul_unit_mul, sub_eq_zero] at h₁
    rw [loopOperator_apply, deriv_comp_mul_left, mul_smul_comm, h₁, smul_apply, smul_smul,
      ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_smul]
    exact sub_self _
  have h₁ := congrArg (fun g : loops => (g : ℝ → ℂ)) ((injective_iff_map_eq_zero _).mp hi _ h₀)
  refine Subtype.ext <| funext fun t => ?_
  have h₂ : (f : ℝ → ℂ) ((σ : ℤ) * ((σ : ℤ) * t)) = 0 := congrFun h₁ ((σ : ℤ) * t)
  rwa [unit_mul_unit_mul] at h₂

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {X : M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)} {γ : ℝ → M}
  {T : ℝ} {Ψ : ℝ × ℂ → M}

/-- Coordinates near a closed orbit give coordinates near the orbit run backwards, for the structure
after the line has been turned about. -/
theorem IsTube.turned (h : IsTube X γ T Ψ K) (σ : ℤˣ) :
    IsTube (turned σ X) (fun t => γ ((σ : ℤ) * t)) T (fun p => Ψ ((σ : ℤ) * p.1, p.2))
      (pulledBack σ K) := by
  have hσ : (((σ : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast σ.ne_zero
  let F : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
    (((σ : ℤ) : ℝ) • ContinuousLinearMap.id ℝ ℝ).prodMap (.id ℝ (EuclideanSpace ℝ (Fin 3)))
  have hF (v) : F (F v) = v := Prod.ext (unit_mul_unit_mul σ v.1) rfl
  have hd (p : ℝ × ℂ) : tubeDeriv T (fun p => Ψ ((σ : ℤ) * p.1, p.2)) p =
      F.comp ((tubeDeriv T Ψ ((σ : ℤ) * p.1, p.2)).comp (stretch (σ : ℤ))) :=
    ContinuousLinearMap.ext fun v => Prod.ext
      (show T * v.1 = (σ : ℤ) * (T * ((σ : ℤ) * v.1)) by
        rw [mul_left_comm T, unit_mul_unit_mul])
      (mfderiv_comp_stretch h.contMDiff (σ : ℤ) p v.2)
  refine ⟨isTubeStructure_pulledBack h.isTubeStructure σ.ne_zero, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.contMDiff.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contMDiff
  · intro θ w
    have hp : Function.Periodic (fun θ : ℝ => Ψ (θ, w)) 1 := fun θ => h.map_add_one θ w
    simpa only [mul_add, mul_one] using hp.int_mul σ ((σ : ℤ) * θ)
  · intro θ
    rw [h.map_zero, mul_left_comm]
  · intro θ
    rw [hd]
    exact (Function.LeftInverse.injective hF).comp ((h.injective_tubeDeriv ((σ : ℤ) * θ)).comp
      (Function.LeftInverse.injective (stretch_inv_stretch hσ)))
  · filter_upwards [h.eventually_comp] with w hw θ
    rw [hd]
    refine ContinuousLinearMap.ext fun v => ?_
    have e := congrArg (fun A => F (A (stretch (σ : ℤ) v))) (hw ((σ : ℤ) * θ))
    simp only [ContinuousLinearMap.comp_apply] at e ⊢
    rw [pulledBack_apply, stretch_stretch_inv hσ, e]
    exact congrArg F (congrArg (X _) (hF _).symm)

end EmbeddedContact.Ends
