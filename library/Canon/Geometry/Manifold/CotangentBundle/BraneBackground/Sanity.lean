/-
Tests and examples for the background of the branes in a cotangent bundle.
-/
import Canon.Geometry.Manifold.CotangentBundle.BraneBackground
import Canon.Lemmas.ComplementaryLemmas.StandardLagrangian.Background

namespace BraneBackgroundSanity

noncomputable section

open Manifold ComplementaryLemmas ComplementaryLemmas.LineBrane
open scoped Manifold ContDiff

/-- **Example**: the square of the form `dx - i dξ` on the cotangent bundle of the line. -/
def lineBackground : BraneBackground 𝓘(ℝ, ℝ) ℝ 1 :=
  background

/-- In this example the cotangent fibres have the squared phase `-1`. -/
theorem squaredPhase_fibre (p : CotangentBundle 𝓘(ℝ, ℝ) ℝ) :
    (squaredPhase (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) lineBackground.η p
      fun _ => ((0, ContinuousLinearMap.id ℝ ℝ) : ℝ × (ℝ →L[ℝ] ℝ)) : ℂ) = -1 := by
  have h : complexEquiv (0, ContinuousLinearMap.id ℝ ℝ) ^ 2 = -1 := by
    rw [complexEquiv_apply]
    simp
  unfold squaredPhase
  refine (congrArg (fun z => (Circle.exp (Complex.arg z) : ℂ)) h).trans ?_
  simp

/-- The conjugate form `dx + i dξ` belongs to no background: its complex structure is not compatible
with the symplectic form. -/
theorem eta_ne_conjEtaSq (b : BraneBackground 𝓘(ℝ, ℝ) ℝ 1) : b.η ≠ conjEtaSq := by
  intro h
  have h1 := (b.compatible ⟨0, 0⟩ ((1, 0) : ℝ × (ℝ →L[ℝ] ℝ)) 0).2
    fun h => one_ne_zero (congrArg Prod.fst h)
  rw [h] at h1
  refine h1.not_ge ((cotangentSymplecticForm_line _ (1, 0) (-mulI (1, 0))).trans_le ?_)
  simp [mulI_apply]

/-- The trivialization `-(dx - i dξ)²` is negative on the zero section. -/
theorem eta_ne_neg (b : BraneBackground 𝓘(ℝ, ℝ) ℝ 1) :
    b.η.toFun ≠ fun _ v => -complexEquiv (v 0) ^ 2 := by
  intro h
  have h1 := b.squaredPhase_zeroSection 0
  unfold squaredPhaseFunction squaredPhase at h1
  rw [h, (hasMFDerivAt_transContinuousLinearEquiv b.coordinates
    (hasMFDerivAt_zeroSection (0 : ℝ))).mfderiv] at h1
  set a : ℝ := b.coordinates.symm (EuclideanSpace.single 0 1)
  have ha : a ≠ 0 := (map_ne_zero_iff _ b.coordinates.symm.injective).2 (by simp)
  have h2 : -complexEquiv (a, 0) ^ 2 = ((-a ^ 2 : ℝ) : ℂ) := by
    rw [complexEquiv_apply]
    simp
  have h3 : Circle.exp Real.pi = 1 := by
    rw [← Complex.arg_ofReal_of_neg (neg_lt_zero.2 (sq_pos_of_ne_zero ha)), ← h2]
    exact h1
  exact absurd (congrArg Subtype.val h3) (by norm_num)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} (b : BraneBackground I M n)

/-- The symplectic form and the complex structure define a metric: `ω(u, J v)` is symmetric. -/
theorem compatible_symm (p : CotangentBundle I M)
    (u v : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p) :
    (cotangentSymplecticForm I M).toFun p ![u, b.η.complexStructure p v] =
      (cotangentSymplecticForm I M).toFun p ![v, b.η.complexStructure p u] := by
  have h := (b.compatible p u (b.η.complexStructure p v)).1
  rw [b.η.complexStructure_sq] at h
  have h1 (w z : E × (E →L[ℝ] ℝ)) : w.2 (-z.1) - (-z.2) w.1 = z.2 w.1 - w.2 z.1 := by
    rw [map_neg, neg_apply]
    ring
  exact h.symm.trans ((cotangentSymplecticForm_apply p _ _).trans
    ((h1 _ v).trans (cotangentSymplecticForm_apply p _ _).symm))

/-- The zero section is totally real. -/
theorem complexStructure_zeroSection (x : M) {u : E} (hu : u ≠ 0) :
    (b.η.complexStructure ⟨x, 0⟩ ((u, 0) : E × (E →L[ℝ] ℝ)) : E × (E →L[ℝ] ℝ)).2 ≠ 0 := by
  intro h
  have h1 := (b.compatible ⟨x, 0⟩ ((u, 0) : E × (E →L[ℝ] ℝ)) 0).2 fun h => hu (congrArg Prod.fst h)
  exact h1.ne' ((cotangentSymplecticForm_apply _ (u, 0) _).trans
    ((congrArg (fun ξ : E →L[ℝ] ℝ => (0 : ℝ) - ξ u) h).trans (sub_self 0)))

/-- On the zero section the background class is `w₂(M)`. -/
theorem cocycle_zeroSection (x y z t : M) :
    b.cocycle.toFun ⟨x, 0⟩ ⟨y, 0⟩ ⟨z, 0⟩ ⟨t, 0⟩ = b.w.toFun x y z t :=
  rfl

end

end BraneBackgroundSanity
