/-
Moving ends along the neck, and operators that are local at an end.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.Linear

/-!
# Ends

An end can be moved along the neck by an isometry that carries cut-offs to cut-offs.  An operator
that, at the end, is an operator of the neck with coefficients within `ε₁` of those of `T`, and
commutes with the cut-offs up to `ε₂`, agrees at the end with `T` in the sense of gluing.  A neck
with several strips has the product action.

## Main definitions

* `BorderedFloer.Strips.Gluing.piMul`: cut-offs on finitely many strips at once.
* `BorderedFloer.Strips.Gluing.End.moved`: an end moved along the neck.

## Main results

* `BorderedFloer.Strips.Gluing.isEndOperator_of_local`: local operators agree with the limit.
-/

noncomputable section

namespace BorderedFloer.Strips.Gluing

open ContinuousLinearMap

variable {A : Type*} [CommRing A] [Algebra ℝ A]
  {W V X Z γ : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {ρ : A →ₐ[ℝ] W →L[ℝ] W} {σ : A →ₐ[ℝ] V →L[ℝ] V} {U U' : Ideal A}

/-- The same cut-offs on each of the strips of a neck. -/
def piMul (γ : Type*) (ρ : A →ₐ[ℝ] W →L[ℝ] W) : A →ₐ[ℝ] (γ → W) →L[ℝ] (γ → W) where
  toFun a := ContinuousLinearMap.pi fun m => (ρ a).comp (proj m)
  map_one' := ContinuousLinearMap.ext fun w => funext fun m => by simp
  map_mul' a b := ContinuousLinearMap.ext fun w => funext fun m => by simp
  map_zero' := ContinuousLinearMap.ext fun w => funext fun m => by simp
  map_add' a b := ContinuousLinearMap.ext fun w => funext fun m => by simp
  commutes' r := ContinuousLinearMap.ext fun w => funext fun m => by
    simp [Algebra.algebraMap_eq_smul_one]

@[simp]
theorem piMul_apply (a : A) (w : γ → W) (m : γ) : piMul γ ρ a w m = ρ a (w m) :=
  rfl

/-- A bound on the cut-off of one strip bounds that of the neck. -/
theorem norm_piMul_le [Fintype γ] {a : A} {C : ℝ} (hC : ‖ρ a‖ ≤ C) : ‖piMul γ ρ a‖ ≤ C := by
  have h₀ : 0 ≤ C := (norm_nonneg _).trans hC
  exact opNorm_le_bound _ h₀ fun w => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun m =>
    le_of_opNorm_le_of_le _ hC (norm_le_pi_norm w m)

/-- An end moved along the neck by `S`, which carries the cut-off `θ a` to `a`. -/
def End.moved (e : End ρ U X) (θ : A →ₐ[ℝ] A) (S : W ≃ₗᵢ[ℝ] W)
    (hS : ∀ a w, ρ a (S w) = S (ρ (θ a) w)) (hU : ∀ a ∈ U', θ a ∈ U) : End ρ U' X where
  out := (S.toContinuousLinearEquiv : W →L[ℝ] W).comp e.out
  inn := e.inn.comp (S.symm.toContinuousLinearEquiv : W →L[ℝ] W)
  cut_out_inn a ha b hb w := by
    have hb' : S.symm (ρ b w) = ρ (θ b) (S.symm w) := S.injective (by
      rw [S.apply_symm_apply, ← hS, S.apply_symm_apply])
    simp only [comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rw [hb', hS, e.cut_out_inn _ (hU a ha) _ (hU b hb), ← map_mul θ, ← hS, S.apply_symm_apply]

/-- Moving keeps the bounds. -/
theorem End.IsBoundedOn.moved {e : End ρ U X} {θ : A →ₐ[ℝ] A} {S : W ≃ₗᵢ[ℝ] W}
    {hS : ∀ a w, ρ a (S w) = S (ρ (θ a) w)} {hU : ∀ a ∈ U', θ a ∈ U} {s : Set A} {c : ℝ}
    (ho : ‖e.out‖ ≤ c) (hi : ‖e.inn‖ ≤ c) (hs : ∀ a ∈ s, ‖ρ a‖ ≤ c) :
    (e.moved θ S hS hU).IsBoundedOn s c := by
  have hc : 0 ≤ c := (norm_nonneg _).trans ho
  refine ⟨opNorm_le_bound _ hc fun x => ?_, opNorm_le_bound _ hc fun w => ?_, hs⟩
  · exact (S.norm_map _).trans_le (le_of_opNorm_le _ ho x)
  · exact (le_of_opNorm_le _ hi _).trans_eq (by simp)

/-- **Local operators.**  At an end an operator is read and inserted through an operator `T'` of
the neck, whose difference from `T` after cutting off and whose commutator with the cut-offs are
small. -/
theorem isEndOperator_of_local {e : End ρ U X} {f : End σ U Z} {T T' : W →L[ℝ] V}
    {d : X →L[ℝ] Z} {s : Set A} {c ε₁ ε₂ : ℝ} (ho : ‖e.out‖ ≤ c) (hi : ‖f.inn‖ ≤ c)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hout : ∀ a ∈ s, ∀ x, σ a (f.out (d x)) = σ a (T' (e.out x)))
    (hinn : ∀ a ∈ s, ∀ w, d (e.inn (ρ a w)) = f.inn (T' (ρ a w)))
    (hclose : ∀ a ∈ s, ∀ w, ‖σ a (T' w) - σ a (T w)‖ ≤ ε₁ * ‖w‖)
    (hcomm : ∀ a ∈ s, ∀ w, ‖T' (ρ a w) - σ a (T' w)‖ ≤ ε₂ * ‖w‖) :
    IsEndOperator e f T d s (c * (ε₁ + ε₂)) := by
  have hc : 0 ≤ c := (norm_nonneg _).trans ho
  refine ⟨fun a ha x => ?_, fun a ha w => ?_⟩
  · rw [hout a ha]
    refine (hclose a ha _).trans ((mul_le_mul_of_nonneg_left (le_of_opNorm_le _ ho x) hε₁).trans ?_)
    nlinarith [norm_nonneg x, mul_nonneg (mul_nonneg hc hε₂) (norm_nonneg x)]
  · rw [hinn a ha, ← map_sub, mul_assoc]
    refine le_of_opNorm_le_of_le _ hi ?_
    refine (norm_sub_le_norm_sub_add_norm_sub _ (σ a (T' w)) _).trans ?_
    rw [add_mul, add_comm]
    exact add_le_add (hclose a ha w) (hcomm a ha w)

end BorderedFloer.Strips.Gluing
