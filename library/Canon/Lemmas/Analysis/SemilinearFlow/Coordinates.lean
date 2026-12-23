/-
Coordinates near a bounded path which do not see rotations.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.InvariantFunctions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Invariant coordinates

The circle acts on a Hilbert space by isometries.  Near a bounded path in this space, functions of
its values at finitely many times, which do not see rotations, are coordinates in the directions of
a given space of finite dimension, unless this contains directions along the circles.

## Main result

* `SemilinearFlow.IsCircleAction.exists_coordinates`
-/

open Metric Set
open scoped BoundedContinuousFunction ContDiff

noncomputable section

namespace SemilinearFlow

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ} {J : H →L[ℝ] H}

/-- **Invariant coordinates**: a map `κ` of paths, which sees their values up to rotations only, and
whose derivative at `y` is the identity on the given space `K`. -/
theorem IsCircleAction.exists_coordinates (hJ : IsCircleAction b lam J) {y : ℝ →ᵇ H}
    (hy : ∀ t, J (y t) ≠ 0) (K : Submodule ℝ (ℝ →ᵇ H)) [FiniteDimensional ℝ K]
    (hK : ∀ w ∈ K, (∀ t, ∃ r : ℝ, w t = r • J (y t)) → w = 0) :
    ∃ (κ : (ℝ →ᵇ H) → K) (ℓ : (ℝ →ᵇ H) →L[ℝ] K), HasStrictFDerivAt κ ℓ y ∧ (∀ w : K, ℓ w = w) ∧
      ∀ z : ℝ →ᵇ H, ∀ r > 0, ∃ s > 0, ∀ w : ℝ →ᵇ H,
        (∀ t, ∃ α, ‖rotate J α (w t) - z t‖ ≤ s) → ‖κ w - κ z‖ ≤ r := by
  let Λ := {p : ℝ × (H → ℝ) // ContDiff ℝ ∞ p.2 ∧ ∀ θ z, p.2 (rotate J θ z) = p.2 z}
  let φ (p : Λ) : (ℝ →ᵇ H) →L[ℝ] ℝ :=
    fderiv ℝ p.1.2 (y p.1.1) ∘L BoundedContinuousFunction.evalCLM ℝ p.1.1
  -- finitely many functions separate the vectors
  have h1 (w : K) (hw : w ≠ 0) : ∃ p, φ p w ≠ 0 := by
    have h1 : ¬ ∀ t, ∃ r : ℝ, (w : ℝ →ᵇ H) t = r • J (y t) := fun h => hw (Subtype.ext (hK w w.2 h))
    push Not at h1
    obtain ⟨t, ht⟩ := h1
    obtain ⟨f, hf, hfJ, hf0⟩ := hJ.exists_invariant (hy t) ht
    exact ⟨⟨(t, f), hf, hfJ⟩, hf0⟩
  obtain ⟨F, hF⟩ := (isCompact_sphere (0 : K) 1).elim_finite_subcover (fun p => {w : K | φ p w ≠ 0})
    (fun p => isOpen_ne_fun ((φ p).continuous.comp continuous_subtype_val) continuous_const)
    fun w hw => mem_iUnion.2 (h1 w (ne_zero_of_mem_unit_sphere ⟨w, hw⟩))
  let Φ : (ℝ →ᵇ H) →L[ℝ] (F → ℝ) := .pi fun p => φ p
  have h2 : LinearMap.ker ((Φ : (ℝ →ᵇ H) →ₗ[ℝ] (F → ℝ)) ∘ₗ K.subtype) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun w hw => by_contra fun h0 => ?_
    have h2 : ‖w‖⁻¹ • w ∈ sphere (0 : K) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
    obtain ⟨p, hp, h3⟩ := mem_iUnion₂.1 (hF h2)
    refine h3 ?_
    have h4 : φ p w = 0 := congrFun hw ⟨p, hp⟩
    rw [Submodule.coe_smul, map_smul, h4, smul_zero]
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ h2
  let G : (F → ℝ) →L[ℝ] K := g.toContinuousLinearMap
  refine ⟨fun z => G fun p => p.1.1.2 (z p.1.1.1), G ∘L Φ, ?_, fun w => LinearMap.congr_fun hg w,
    fun z r hr => ?_⟩
  · refine G.hasStrictFDerivAt.comp y (hasStrictFDerivAt_pi.2 fun p => ?_)
    exact HasStrictFDerivAt.comp (f := BoundedContinuousFunction.evalCLM ℝ p.1.1.1) y
      (p.1.2.1.contDiffAt.hasStrictFDerivAt (by simp)) (ContinuousLinearMap.hasStrictFDerivAt _)
  · have h3 : Continuous fun x : F → H => G fun p => p.1.1.2 (x p) :=
      G.continuous.comp (continuous_pi fun p => p.1.2.1.continuous.comp (continuous_apply p))
    obtain ⟨s, hs, h4⟩ := Metric.continuous_iff.1 h3 (fun p => z p.1.1.1) r hr
    refine ⟨s / 2, half_pos hs, fun w hw => ?_⟩
    choose α hα using hw
    have h5 := h4 (fun p => rotate J (α p.1.1.1) (w p.1.1.1))
      (((dist_pi_le_iff (half_pos hs).le).2 fun p => (dist_eq_norm _ _).trans_le (hα _)).trans_lt
        (half_lt_self hs))
    have h6 (p : F) (θ : ℝ) (z : H) : p.1.1.2 (rotate J θ z) = p.1.1.2 z := p.1.2.2 θ z
    simp only [h6, dist_eq_norm] at h5
    exact h5.le

/-- **Invariant coordinates which determine a given function** `f` of paths, unless its derivative
at `y` is zero on `K`. -/
theorem IsCircleAction.exists_coordinates_of_function (hJ : IsCircleAction b lam J) {y : ℝ →ᵇ H}
    (hy : ∀ t, J (y t) ≠ 0) (K : Submodule ℝ (ℝ →ᵇ H)) [FiniteDimensional ℝ K]
    (hK : ∀ w ∈ K, (∀ t, ∃ r : ℝ, w t = r • J (y t)) → w = 0) {f : (ℝ →ᵇ H) → ℝ}
    {f' : (ℝ →ᵇ H) →L[ℝ] ℝ} (hf : HasStrictFDerivAt f f' y)
    (hfJ : ∀ z : ℝ →ᵇ H, ∀ r > 0, ∃ s > 0, ∀ w : ℝ →ᵇ H,
      (∀ t, ∃ α, ‖rotate J α (w t) - z t‖ ≤ s) → ‖f w - f z‖ ≤ r) :
    ∃ (κ : (ℝ →ᵇ H) → K) (ℓ : (ℝ →ᵇ H) →L[ℝ] K), HasStrictFDerivAt κ ℓ y ∧ (∀ w : K, ℓ w = w) ∧
      (∀ z : ℝ →ᵇ H, ∀ r > 0, ∃ s > 0, ∀ w : ℝ →ᵇ H,
        (∀ t, ∃ α, ‖rotate J α (w t) - z t‖ ≤ s) → ‖κ w - κ z‖ ≤ r) ∧
      ((∃ w : K, f' w ≠ 0) → ∀ z, f' (κ z) = f z) := by
  obtain ⟨κ, ℓ, hκ, hℓ, hκJ⟩ := hJ.exists_coordinates hy K hK
  by_cases h0 : ∃ w : K, f' w ≠ 0
  · obtain ⟨w, hw⟩ := h0
    set w₀ := (f' w)⁻¹ • w
    have hw₀ : f' w₀ = 1 := by
      rw [Submodule.coe_smul, map_smul, smul_eq_mul, inv_mul_cancel₀ hw]
    let g : K →L[ℝ] ℝ := f' ∘L K.subtypeL
    have hg (w : K) : g w = f' w := rfl
    refine ⟨fun z => κ z + (f z - g (κ z)) • w₀, ℓ + (f' - g ∘L ℓ).smulRight w₀,
      hκ.add ((hf.sub (g.hasStrictFDerivAt.comp y hκ)).smul_const w₀), fun w => ?_,
      fun z r hr => ?_, fun _ z => ?_⟩
    · simp [hℓ, hg]
    · have h1 : Continuous fun p : K × ℝ => p.1 + (p.2 - g p.1) • w₀ := by fun_prop
      obtain ⟨δ, hδ, h2⟩ := Metric.continuous_iff.1 h1 (κ z, f z) r hr
      obtain ⟨s, hs, h3⟩ := hκJ z (δ / 2) (half_pos hδ)
      obtain ⟨s', hs', h4⟩ := hfJ z (δ / 2) (half_pos hδ)
      refine ⟨min s s', lt_min hs hs', fun w hw => (dist_eq_norm _ _).symm.trans_le
        (h2 (κ w, f w) ?_).le⟩
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
      exact (max_le (h3 w fun t => (hw t).imp fun α hα => hα.trans (min_le_left _ _))
        (h4 w fun t => (hw t).imp fun α hα => hα.trans (min_le_right _ _))).trans_lt
          (half_lt_self hδ)
    · rw [Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, hw₀, hg, smul_eq_mul, mul_one,
        add_sub_cancel]
  · exact ⟨κ, ℓ, hκ, hℓ, hκJ, fun h => absurd h h0⟩

end SemilinearFlow
