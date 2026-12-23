import Canon.Bridge.Proofs.Hyperbolic.Completion
import Canon.Bridge.Proofs.Hyperbolic.DeformedEnds
import Canon.Hyperbolic.DeformationSpace
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CompletedFamily
import Canon.Other.Proofs.Manifold.Hyperbolic.Cusped
import Mathlib.Topology.Path

/-!
# Generalized Dehn surgery coefficients near infinity

For a horoball truncation of the orbit space of a complete structure, whose translations are given
meridians and longitudes, every tuple of coefficients near `(∞, …, ∞)` is that of a structure at
the end of a path of deformations, and where the coefficients are primitive the structure is
completed by the fillings of the truncation with these coefficients.

## Main results

* `Hyperbolic.exists_nhds_deformed_of_truncation`
-/

noncomputable section

open Set Topology Metric
open scoped MatrixGroups unitInterval OnePoint

namespace Hyperbolic

open DevelopingPair Canon.DeformedEnd Canon.CoefficientMap

variable {X : Type*} [TopologicalSpace X]

/-- A structure completed by a filling has the filled interior as its metric completion. -/
theorem exists_isMetricCompletion_of_isCompletedBy {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] {W : Set M} (S : CompleteStructure X)
    {φ : W ≃ₜ MulAction.orbitRel.Quotient (otherGroup S.Γ) Canon.UpperHalfSpace3}
    {D : Canon.HyperbolicDevelopingPair (otherGroup S.Γ)} {κ : C(W, N)}
    (hκ : Canon.IsCompletedBy φ D κ) {Z : Type*} [TopologicalSpace Z]
    (e : Z ≃ₜ Canon.manifoldInterior 3 N) :
    ∃ (S' : CompleteStructure Z) (f : X → Z),
      IsMetricCompletion (ofOther S D).hyperbolicEDist S'.developingPair.hyperbolicEDist f := by
  obtain ⟨Γ', φ', hΓ', -, hdense, hdist⟩ := hκ
  obtain ⟨S', rfl⟩ :=
    CompleteStructure.exists_otherGroup_eq (hΓ'.congr e.symm)
  obtain ⟨f, hf, -⟩ := exists_isMetricCompletion_ofOther S S' D hdense hdist
  exact ⟨S', f, hf⟩

/-- The coefficient of a parameter satisfies the equation of the lengths. -/
theorem coefficient_eq_iff_exists {T u : ℂ} (hT : T.im ≠ 0) :
    (u = 0 ∧ coefficient T u = ∞) ∨ ∃ x : ℝ × ℝ, coefficient T u = (x : OnePoint (ℝ × ℝ)) ∧
      (x.1 : ℂ) * u + (x.2 : ℂ) * (u * T) = 2 * Real.pi * Complex.I := by
  by_cases hu : u = 0
  · exact Or.inl ⟨hu, by rw [hu, coefficient_zero]⟩
  · exact Or.inr ⟨_, coefficient_of_ne_zero _ hu, (realCoords_eq_iff hT hu _ _).2 rfl⟩

variable {ι : Type} [Finite ι] {M : Type} [TopologicalSpace M]

/-- For a truncation of the orbit space, the coefficients near `(∞, …, ∞)` are those of
deformations of the complete structure, completed by the fillings with these coefficients. The ends
with the coefficient `∞` are cusps of the deformed structure. -/
theorem exists_nhds_deformed_of_truncation (S : CompleteStructure X) {g : ι → SL(2, ℂ)}
    {h : ι → ℝ} {a b : ι → ℂ}
    {j : M → MulAction.orbitRel.Quotient (otherGroup S.Γ) Canon.UpperHalfSpace3}
    {e : ι → Canon.Torus → M} (H : Canon.IsHoroballTruncationBy (otherGroup S.Γ) g h a b j e)
    (m l : ι → S.Γ) (hm : ∀ i, otherGroupEquiv S.Γ (m i) = H.translation i 0 1)
    (hl : ∀ i, otherGroupEquiv S.Γ (l i) = H.translation i 1 0) :
    ∃ U ∈ 𝓝 (fun _ : ι => (∞ : OnePoint (ℝ × ℝ))),
      ∀ d ∈ U, ∃ (P : DevelopingPair S.universalCovering.homeomorph)
        (φ : Path S.developingPair P) (u v : I → ι → ℂ),
        Continuous u ∧ Continuous v ∧ u 0 = 0 ∧ v 0 = 0 ∧
        (∀ s i, ∃ (g : SL(2, ℂ)) (L : ℝ × ℝ →ₗ[ℝ] ℂ),
          (φ s).IsComplexLength (m i) (l i) g L ∧ L (1, 0) = u s i ∧ L (0, 1) = v s i) ∧
        (∀ i, (d i = ∞ → P.IsCuspEnd (m i) (l i)) ∧
          P.HasDehnSurgeryCoefficient (m i) (l i) (d i) ∧
          ∀ x y : ℝ, d i = ((x, y) : ℝ × ℝ) →
            x * u 1 i + y * v 1 i = 2 * Real.pi * Complex.I) ∧
        ∀ d' : ι → Canon.PrimitiveSurgeryCoefficient, (∀ i, d i = (d' i).toReal) →
          ∀ (N : Type) [TopologicalSpace N],
            Canon.IsDehnFillingWithPrimitiveCoefficients e d' N →
            ∀ (Z : Type*) [TopologicalSpace Z] (_ : Z ≃ₜ Canon.manifoldInterior 3 N),
              ∃ (S' : CompleteStructure Z) (f : X → Z),
                IsMetricCompletion P.hyperbolicEDist S'.developingPair.hyperbolicEDist f := by
  have := Fintype.ofFinite ι
  obtain ⟨φ₀, hφ₀⟩ := H.exists_interior_homeomorph
  have hD := H.isCuspData (h' := fun i => h i / ‖b i‖)
    fun i => (mul_div_cancel₀ _ (norm_ne_zero_iff.2 (H.meridian_ne_zero i))).ge
  obtain ⟨K, ρ, U₀, ε₁, F, k, T, -, -, hε₁, -, -, -, -, hF, -, hT, -, -, -, -⟩ :=
    hD.exists_deformedStructures H.isUniformizingGroup (𝕜 := ℝ) Canon.CoreCover.actsLinearly_real
  obtain ⟨ε₂, hε₂, hchart⟩ := exists_coefficientChart (τ := fun i u => T u i)
    (fun i => hT i 0 (mem_ball_self hε₁))
    (fun i => hF.modulus_im_ne_zero 0 (mem_ball_self hε₁) i)
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  obtain ⟨-, hemb, -⟩ := hchart ε hε (min_le_right _ _)
  refine ⟨_, hemb.isOpen_range.mem_nhds ⟨⟨0, mem_ball_self hε⟩, funext fun i => coefficient_zero _⟩,
    ?_⟩
  rintro _ ⟨⟨w, hw⟩, rfl⟩
  have hw₁ : w ∈ ball (0 : ι → ℂ) ε₁ := ball_subset_ball (min_le_left _ _) hw
  have hray : ∀ t : I, (t : ℝ) • w ∈ ball (0 : ι → ℂ) ε₁ := fun t =>
    mem_ball_zero_iff.2 (lt_of_le_of_lt
      (by
        rw [norm_smul, Real.norm_of_nonneg t.2.1]
        exact mul_le_of_le_one_left (norm_nonneg _) t.2.2)
      (mem_ball_zero_iff.1 hw₁))
  have hc : Continuous fun t : I => (t : ℝ) • w := continuous_subtype_val.smul continuous_const
  have hdev : ∀ (u : ι → ℂ) p, UpperHalfSpace.toOther ((ofOther S (F u)).dev p) =
      (F u).developingMap (UpperHalfSpace.toOther p) := fun u p => by
    rw [ofOther_dev, IsometryEquiv.apply_symm_apply]
  refine ⟨ofOther S (F w),
    { toFun := fun t => ofOther S (F ((t : ℝ) • w))
      continuous_toFun := (continuousOn_ofOther S hF.continuousOn).comp_continuous hc hray
      source' := by
        simp only [Set.Icc.coe_zero, zero_smul]
        exact ofOther_eq_developingPair S hF.developingMap_zero
      target' := by simp },
    fun s => (s : ℝ) • w, fun s i => ((s : ℝ) • w) i * T ((s : ℝ) • w) i, hc, ?_, by simp,
    funext fun i => by simp, fun s i => ?_, fun i => ⟨fun hi => ?_, ?_, fun x y hxy => ?_⟩,
    fun d' hd' N _ hN Z _ eZ => ?_⟩
  · exact continuous_pi fun i => ((continuous_apply i).comp hc).mul
      ((continuous_apply i).comp (hF.continuousOn_modulus.comp_continuous hc hray))
  · refine ⟨_, _, isComplexLength_of_isDeformationFamily (P := ofOther S (F ((s : ℝ) • w)))
      hD hF (hray s) (hdev _) (hm i) (hl i), ?_, ?_⟩ <;> simp [endLength_apply]
  · rcases coefficient_eq_iff_exists (u := w i) (hF.modulus_im_ne_zero w hw₁ i) with
      ⟨h0, -⟩ | ⟨z, hz, -⟩
    · exact isCuspEnd_of_isDeformationFamily (P := ofOther S (F w)) hD hF hw₁ (hdev _) (hm i) (hl i)
        h0
    · exact absurd (hz.symm.trans hi) (OnePoint.coe_ne_infty _)
  · exact hasDehnSurgeryCoefficient_of_isDeformationFamily (P := ofOther S (F w))
      hD hF hw₁ (hdev _) (hm i) (hl i)
      (coefficient_eq_iff_exists (hF.modulus_im_ne_zero w hw₁ i))
  · rcases coefficient_eq_iff_exists (u := w i) (hF.modulus_im_ne_zero w hw₁ i) with
      ⟨-, h0⟩ | ⟨z, hz, heq⟩
    · exact absurd (hxy.symm.trans h0) (OnePoint.coe_ne_infty _)
    · obtain rfl : z = (x, y) := OnePoint.coe_eq_coe.1 (hz.symm.trans hxy)
      simpa using heq
  · obtain ⟨jN, tori, hfill⟩ := hN
    have hjN : Continuous jN := hfill.isClosedEmbedding.continuous
    obtain ⟨κ, hκ, -⟩ := hF.exists_isCompletedBy H φ₀ hφ₀ hw₁ hd' ⟨jN, hjN⟩ hfill
    exact exists_isMetricCompletion_of_isCompletedBy S hκ eZ

end Hyperbolic

end
