/-
Forms on a complex manifold that change by a sign under a finite group.
-/
import Canon.Lemmas.DeligneWeight.Forms.Open
import Canon.Lemmas.Manifold.DifferentialForm.PullbackComp
import Canon.Lemmas.FurtherNotions.WeightFiltration.Kaehler.Component

/-!
# Forms that change by a sign

Let a group `G` act on a complex manifold `N` by holomorphic maps, with a sign `χ g` for each `g`
in `G`.  The forms `α` with `g^* α = χ g α` for all `g` are a direct summand of the complex of
forms, if `G` is finite: the projection is a mean of pull-backs.

## Main definitions

* `FurtherNotions.DeligneWeight.IsHolomorphicAction d G N`: the group `G` acts by holomorphic maps.
* `FurtherNotions.DeligneWeight.signForms d χ`: the forms that change by the signs `χ`.
* `FurtherNotions.DeligneWeight.signAverage d χ`: the projection onto them.

## Main results

* `FurtherNotions.DeligneWeight.signAverage_mem` and `FurtherNotions.DeligneWeight.signAverage_of_mem`: it
  is a projection.
* `FurtherNotions.DeligneWeight.deriv_signAverage`: the projection commutes with the derivative.
-/

open Filter Set Topology TopologicalSpace
open scoped ContDiff Manifold
open FurtherNotions.WeightFiltration (complexStructure)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.DeligneWeight

variable (d : ℕ) (G N : Type*) [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * d))) N] [Group G] [MulAction G N]

/-- The group `G` acts on the complex manifold `N` of dimension `d` by **holomorphic maps**, smooth
maps with complex linear derivatives.  The complex structure of `N` is the one of its charts.  That
the changes of charts are holomorphic is no part of this class: the theorems that need it assume
`FurtherNotions.WeightFiltration.CommutesWithCharts`. -/
class IsHolomorphicAction : Prop where
  contMDiff_smul (g : G) :
    ContMDiff (𝓡 (2 * d)) (𝓡 (2 * d)) ∞ fun p : N => g • p
  mfderiv_smul_complexStructure (g : G) (p : N) (v : EuclideanSpace ℝ (Fin (2 * d))) :
    mfderiv (𝓡 (2 * d)) (𝓡 (2 * d)) (fun p : N => g • p) p (complexStructure d v) =
      (complexStructure d (mfderiv (𝓡 (2 * d)) (𝓡 (2 * d)) (fun p : N => g • p) p v) :
        EuclideanSpace ℝ (Fin (2 * d)))

variable {G N} [IsManifold (𝓡 (2 * d)) ∞ N] [IsHolomorphicAction d G N]

/-- The pull-back of forms along the element `g` of the group. -/
def smulForm (g : G) :
    openForms (𝓡 (2 * d)) (⊤ : Opens N) →ₗ[ℂ] openForms (𝓡 (2 * d)) (⊤ : Opens N) :=
  openForms.pullback (IsHolomorphicAction.contMDiff_smul g) fun _ => iff_of_true trivial trivial

theorem smulForm_smulForm (g h : G) (α : openForms (𝓡 (2 * d)) (⊤ : Opens N)) :
    smulForm d h (smulForm d g α) = smulForm d (g * h) α := by
  refine Subtype.ext <| funext fun k => funext fun p => ?_
  refine (Manifold.pullback_pullback_apply
    ((IsHolomorphicAction.contMDiff_smul h).mdifferentiable (by simp) p)
    ((IsHolomorphicAction.contMDiff_smul g).mdifferentiable (by simp) _) (α.1 k)).trans ?_
  refine Manifold.pullback_congr (Eventually.of_forall fun q => ?_) _
  exact (mul_smul g h q).symm

theorem deriv_smulForm (g : G) (α : openForms (𝓡 (2 * d)) (⊤ : Opens N)) :
    openForms.deriv ⊤ (smulForm d g α) = smulForm d g (openForms.deriv ⊤ α) :=
  openForms.deriv_pullback _ _ α

/-- The forms `α` with `g^* α = χ g α` for all `g` in the group. -/
def signForms (χ : G →* ℤˣ) : Submodule ℂ (openForms (𝓡 (2 * d)) (⊤ : Opens N)) where
  carrier := {α | ∀ g, smulForm d g α = ((χ g : ℤ) : ℂ) • α}
  zero_mem' g := by simp
  add_mem' h h' g := by rw [map_add, h g, h' g, smul_add]
  smul_mem' c α h g := by rw [map_smul, h g, smul_comm]

variable {d} {χ : G →* ℤˣ} {α : openForms (𝓡 (2 * d)) (⊤ : Opens N)}

theorem deriv_mem_signForms (h : α ∈ signForms d χ) : openForms.deriv ⊤ α ∈ signForms d χ :=
  fun g => by rw [← deriv_smulForm, h g, map_smul]

section Average

variable [Fintype G]

variable (d χ) in
/-- The **projection onto the forms that change by the signs** `χ`. -/
def signAverage : openForms (𝓡 (2 * d)) (⊤ : Opens N) →ₗ[ℂ] openForms (𝓡 (2 * d)) (⊤ : Opens N) :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g, ((χ g : ℤ) : ℂ) • smulForm (N := N) d g

theorem signAverage_apply : signAverage d χ α =
    (Fintype.card G : ℂ)⁻¹ • ∑ g, ((χ g : ℤ) : ℂ) • smulForm d g α := by
  simp [signAverage]

theorem sign_mul_self (u : ℤˣ) : ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- The mean changes by the signs. -/
theorem signAverage_mem (α : openForms (𝓡 (2 * d)) (⊤ : Opens N)) :
    signAverage d χ α ∈ signForms d χ := fun h => by
  rw [signAverage_apply, map_smul, map_sum, smul_comm]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight h)
    (fun g => smulForm d h (((χ g : ℤ) : ℂ) • smulForm d g α)) _ fun g => ?_
  have h1 : ((χ g : ℤ) : ℂ) = ((χ h : ℤ) : ℂ) * ((χ (g * h) : ℤ) : ℂ) := by
    rw [map_mul, Units.val_mul, Int.cast_mul, mul_left_comm, sign_mul_self, mul_one]
  rw [map_smul, smulForm_smulForm, h1, mul_smul]
  rfl

/-- The mean of a form that changes by the signs is the form. -/
theorem signAverage_of_mem (h : α ∈ signForms d χ) : signAverage d χ α = α := by
  have h1 (g : G) : ((χ g : ℤ) : ℂ) • smulForm d g α = α := by
    rw [h g, smul_smul, sign_mul_self, one_smul]
  rw [signAverage_apply, Finset.sum_congr rfl fun g _ => h1 g, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (by simp)]

/-- The projection keeps the degrees. -/
theorem signAverage_mem_ofDegree {n : ℤ} (h : α ∈ openForms.ofDegree (𝓡 (2 * d)) ⊤ n) :
    signAverage d χ α ∈ openForms.ofDegree (𝓡 (2 * d)) ⊤ n := by
  rw [signAverage_apply]
  exact Submodule.smul_mem _ _ (sum_mem fun g _ => Submodule.smul_mem _ _ fun k hk =>
    openForms.pullback_apply_eq_zero _ _ (h k hk))

/-- **The projection commutes with the derivative.** -/
theorem deriv_signAverage (α : openForms (𝓡 (2 * d)) (⊤ : Opens N)) :
    openForms.deriv ⊤ (signAverage d χ α) = signAverage d χ (openForms.deriv ⊤ α) := by
  simp only [signAverage_apply, map_smul, map_sum, deriv_smulForm]

end Average

end FurtherNotions.DeligneWeight
