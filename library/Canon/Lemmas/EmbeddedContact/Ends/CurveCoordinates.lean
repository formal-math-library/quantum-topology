/-
Maps to a three-manifold that span two vector fields along a closed curve.
-/
import Canon.Lemmas.Manifold.SmoothFlow
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Maps that span two fields along a closed curve

For two vector fields along a closed curve in a three-manifold there is a smooth map of the product
of the line with the plane, periodic in the direction of the line, that runs along the curve and has
the two fields as its derivatives in the directions of the plane: one follows the flows of the two
fields one after the other.

## Main result

* `EmbeddedContact.Ends.exists_curveCoordinates`.
-/

open Complex Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Ends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A smooth function with compact support that is positive on a compact set. -/
theorem exists_pos_cutoff [T2Space M] {C : Set M} (hC : IsCompact C) :
    ∃ χ : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ ∧ HasCompactSupport χ ∧ (∀ x, 0 ≤ χ x) ∧
      ∀ x ∈ C, 0 < χ x := by
  refine hC.induction_on ⟨0, contMDiff_const, .zero, fun _ => le_rfl, fun _ h => h.elim⟩
    (fun s t hst ⟨χ, h1, h2, h3, h4⟩ => ⟨χ, h1, h2, h3, fun x hx => h4 x (hst hx)⟩)
    (fun s t ⟨χ, h1, h2, h3, h4⟩ ⟨χ', h1', h2', h3', h4'⟩ => ⟨χ + χ', h1.add h1', h2.add h2',
      fun x => add_nonneg (h3 x) (h3' x), fun x hx => ?_⟩) fun x _ => ?_
  · rcases hx with hx | hx
    · exact add_pos_of_pos_of_nonneg (h4 x hx) (h3' x)
    · exact add_pos_of_nonneg_of_pos (h3 x) (h4' x hx)
  · let f : SmoothBumpFunction (𝓡 3) x := Classical.arbitrary _
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (f.eventuallyEq_one), f, f.contMDiff, f.hasCompactSupport,
      fun _ => f.nonneg, fun y hy => (zero_lt_one.trans_eq (Eq.symm hy) : 0 < f y)⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The derivative of a map in the direction of a line that it takes to an integral curve. -/
theorem mfderiv_apply_of_isMIntegralCurve {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ψ : F → M} {p u : F} (hΨ : MDifferentiableAt 𝓘(ℝ, F) (𝓡 3) Ψ p)
    {v : (x : M) → TangentSpace (𝓡 3) x} (h : IsMIntegralCurve (fun r : ℝ => Ψ (p + r • u)) v) :
    mfderiv 𝓘(ℝ, F) (𝓡 3) Ψ p u = v (Ψ p) := by
  have h0 : p + (0 : ℝ) • u = p := by rw [zero_smul, add_zero]
  have h1 : HasFDerivAt (fun r : ℝ => p + r • u) ((1 : ℝ →L[ℝ] ℝ).smulRight u) 0 :=
    ((1 : ℝ →L[ℝ] ℝ).smulRight u).hasFDerivAt.const_add p
  rw [← h0] at hΨ
  have h2 := hasMFDerivAt_unique (hΨ.hasMFDerivAt.comp 0 h1.hasMFDerivAt) (h 0)
  rw [← h0]
  exact (congrArg _ (one_smul ℝ u)).symm.trans
    ((DFunLike.congr_fun h2 (1 : ℝ)).trans (one_smul ℝ (v (Ψ (p + (0 : ℝ) • u)))))

/-- **Coordinates along a closed curve** with given directions. -/
theorem exists_curveCoordinates [T2Space M] {γ : ℝ → M} {T : ℝ}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (hp : Function.Periodic γ T)
    {e₁ e₂ : (x : M) → TangentSpace (𝓡 3) x} {C : Set M} (hC : IsCompact C)
    (h₁ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, e₁ x⟩ : TangentBundle (𝓡 3) M))
    (h₂ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, e₂ x⟩ : TangentBundle (𝓡 3) M))
    (h₁' : ∀ x ∉ C, e₁ x = 0) (h₂' : ∀ x ∉ C, e₂ x = 0) {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s)
    (hs' : Function.Periodic s 1) :
    ∃ Ψ : ℝ × ℂ → M, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ ∧ (∀ θ w, Ψ (θ + 1, w) = Ψ (θ, w)) ∧
      (∀ θ, Ψ (θ, 0) = γ (T * θ)) ∧
      ∀ θ h, mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (θ, 0) (0, h) =
        h.re • s θ • e₁ (Ψ (θ, 0)) + h.im • s θ • e₂ (Ψ (θ, 0)) := by
  obtain ⟨Φ₁, hΦ₁, h01, hI₁, -⟩ := Manifold.exists_contMDiff_flow h₁ hC
    (fun x _ => BoundarylessManifold.isInteriorPoint) h₁'
  obtain ⟨Φ₂, hΦ₂, h02, hI₂, -⟩ := Manifold.exists_contMDiff_flow h₂ hC
    (fun x _ => BoundarylessManifold.isInteriorPoint) h₂'
  let Ψ (p : ℝ × ℂ) : M := Φ₂ (s p.1 * p.2.im) (Φ₁ (s p.1 * p.2.re) (γ (T * p.1)))
  have hs1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => s p.1 := hs.comp contDiff_fst
  have hΨ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ :=
    hΦ₂.comp ((hs1.mul (imCLM.contDiff.comp contDiff_snd)).contMDiff.prodMk
      (hΦ₁.comp ((hs1.mul (reCLM.contDiff.comp contDiff_snd)).contMDiff.prodMk
        (hγ.comp (contDiff_const.mul contDiff_fst).contMDiff))))
  refine ⟨Ψ, hΨ, fun θ w => ?_, fun θ => ?_, fun θ h => ?_⟩
  · dsimp only [Ψ]
    rw [hs' θ, mul_add, mul_one, hp]
  · simp [Ψ, h01, h02]
  · have hd := hΨ.mdifferentiable (by simp) (θ, (0 : ℂ))
    have h1 : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (θ, 0) (0, 1) = (s θ • e₁) (Ψ (θ, 0)) := by
      refine mfderiv_apply_of_isMIntegralCurve hd ?_
      convert (hI₁ (γ (T * θ))).comp_mul (s θ) using 1
      ext r
      simp [Ψ, h02, mul_comm]
    have h2 : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (θ, 0) (0, I) = (s θ • e₂) (Ψ (θ, 0)) := by
      refine mfderiv_apply_of_isMIntegralCurve hd ?_
      convert (hI₂ (γ (T * θ))).comp_mul (s θ) using 1
      ext r
      simp [Ψ, h01, mul_comm]
    have h3 : ((0, h) : ℝ × ℂ) = h.re • (0, 1) + h.im • (0, I) := by ext <;> simp
    rw [h3]
    exact (map_add _ _ _).trans (congrArg₂ _ ((map_smul _ _ _).trans (congrArg (h.re • ·) h1))
      ((map_smul _ _ _).trans (congrArg (h.im • ·) h2)))

end EmbeddedContact.Ends
