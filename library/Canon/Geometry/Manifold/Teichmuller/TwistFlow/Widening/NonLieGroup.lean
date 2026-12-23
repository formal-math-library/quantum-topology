import Canon.Geometry.Manifold.Teichmuller.TwistFlow

open scoped Manifold ContDiff

noncomputable section

attribute [local instance] CharacterVariety.homTopology

universe u

namespace TwistFlowWidening.NonLieGroup

/-- The indiscrete topology on the group `Perm ℝ` of all bijections of `ℝ`. -/
local instance indiscretePerm : TopologicalSpace (Equiv.Perm ℝ) := ⊤

/-- The topology `indiscretePerm` is indiscrete. -/
theorem indiscreteTopology_perm : IndiscreteTopology (Equiv.Perm ℝ) := ⟨rfl⟩

attribute [local instance] indiscreteTopology_perm

/-- The translation `r ↦ r + t` of `ℝ`, a permutation. -/
def shift (t : ℝ) : Equiv.Perm ℝ := Equiv.addRight t

/-- The translations form a one-parameter subgroup: `h_{s+t} = h_s h_t`. -/
theorem shift_add (s t : ℝ) : shift (s + t) = shift s * shift t :=
  Equiv.ext fun r => by
    simp only [shift, Equiv.coe_addRight, Equiv.Perm.coe_mul, Function.comp_apply]
    ring

/-- `h_0 = 1`. -/
theorem shift_zero : shift 0 = 1 :=
  Equiv.ext fun r => by simp [shift]

variable {S : Type u} [TopologicalSpace S] {α : Set S}

/-- The conjugation flow `Ξ_tφ = h_t φ h_t⁻¹` on `Hom(π, Perm ℝ)`, with the translations
`h_t = (· + t)` and the indiscrete topology on `Perm ℝ`, is a generalized twist flow about `α`
(with `g_t = h_t` on every component), for every split surface `σ` and base point `x`. The
surface is arbitrary; where `π₁(S)` is trivial the flow is the identity. -/
def shiftConjFlow (σ : SplitSurface S α) (x : S) : σ.GeneralizedTwistFlow x (Equiv.Perm ℝ) where
  toFlow :=
    { toFun := fun t φ => (MulAut.conj (shift t)).toMonoidHom.comp φ
      cont' := continuous_induced_rng.2 (continuous_pi fun _ => continuous_of_indiscreteTopology)
      map_add' := fun s t φ => MonoidHom.ext fun y => by
        simp [shift_add, mul_assoc]
      map_zero' := fun φ => MonoidHom.ext fun y => by
        simp [shift_zero] }
  isTrivialOn _ _ _ := ⟨⟨shift, continuous_of_indiscreteTopology⟩, fun _ _ => rfl⟩

/-- The flow at the instance: `Ξ_tφ(y) = h_t φ(y) h_t⁻¹`. -/
theorem shiftConjFlow_apply (σ : SplitSurface S α) (x : S) (t : ℝ)
    (φ : FundamentalGroup.Concat S x →* Equiv.Perm ℝ) (y : FundamentalGroup.Concat S x) :
    (shiftConjFlow σ x).toFlow t φ y = shift t * φ y * (shift t)⁻¹ :=
  rfl

/-- The conjugating path is not central: `h_1` does not commute with `r ↦ -r`. -/
theorem not_commute_shift_neg : ¬ Commute (shift 1) (Equiv.neg ℝ) := by
  intro h
  have h0 := congrArg (fun e : Equiv.Perm ℝ => e 0) h.eq
  norm_num [shift] at h0

/-- `Perm ℝ` with the indiscrete topology is not T1: `h_1 ≠ 1` cannot be separated. -/
theorem not_t1Space_perm : ¬ T1Space (Equiv.Perm ℝ) := by
  intro _
  have h0 := congrArg (fun e : Equiv.Perm ℝ => e 0) (Inseparable.all (shift 1) 1).eq
  norm_num [shift] at h0

/-- The assumption that the source makes and the definition drops, negated at the instance:
`Perm ℝ` with the indiscrete topology carries no Lie group structure, for any model with corners
`I` and any charted space structure (a manifold over a model with corners is T1). -/
theorem not_lieGroup_perm {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H (Equiv.Perm ℝ)] :
    ¬ LieGroup I ∞ (Equiv.Perm ℝ) :=
  fun _ => not_t1Space_perm (I.t1Space (Equiv.Perm ℝ))

end TwistFlowWidening.NonLieGroup
