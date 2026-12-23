/-
Generic linear shears of an immersion into `E × ℝ` have a nondegenerate height.
-/
import Canon.Lemmas.Reidemeister.ParametricTransversality
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Generic linear shears

Let `F` be a smooth map from an open subset `U` of a finite-dimensional space `V` to `E × ℝ`,
with `E` finite-dimensional, and call the second coordinate of `E × ℝ` the height.  The linear
shear `(x, s) ↦ (x, s + ℓ x)` of `E × ℝ` by a linear functional `ℓ` on `E` replaces the height
`p ↦ (F p).2` of `F` by `p ↦ (F p).2 + ℓ (F p).1`.

* `GenericShear.ae_forall_injective_fderiv_shear`: for almost every `ℓ`, every critical point of
  the sheared height at which `F` is an immersion is nondegenerate.

The proof is parametric transversality (`ParamTransversality.ae_injective_fderiv_inr`) for the
family of the differentials of the sheared heights, with the functional `ℓ` as the parameter: at
a critical point the differential of the first coordinate of `F` is injective, because the
differential of `F` is, so the family is a submersion in the direction of the parameter.
-/

open MeasureTheory Set
open scoped ContDiff Topology

namespace GenericShear

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The differential of a height function sheared by a linear functional. -/
theorem hasFDerivAt_shear {F : V → E × ℝ} {p : V} (hF : DifferentiableAt ℝ F p)
    (ℓ : E →L[ℝ] ℝ) :
    HasFDerivAt (fun q => (F q).2 + ℓ (F q).1)
      (fderiv ℝ (fun q => (F q).2) p + ℓ.comp (fderiv ℝ (fun q => (F q).1) p)) p := by
  have h1 : DifferentiableAt ℝ (fun q => (F q).1) p := differentiableAt_fst.comp p hF
  have h2 : DifferentiableAt ℝ (fun q => (F q).2) p := differentiableAt_snd.comp p hF
  exact h2.hasFDerivAt.add (ℓ.hasFDerivAt.comp p h1.hasFDerivAt)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

/-- The dual of a finite-dimensional space has the dimension of the space. -/
theorem finrank_dual : Module.finrank ℝ (V →L[ℝ] ℝ) = Module.finrank ℝ V := by
  rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := V) (F' := ℝ)).finrank_eq,
    Module.finrank_linearMap, Module.finrank_self, mul_one]

/-- **Generic linear shears make the height nondegenerate.**  Let `F` be a smooth map from an
open subset `U` of `V` to `E × ℝ`.  For almost every linear functional `ℓ` on `E`, every critical
point in `U` of the sheared height `p ↦ (F p).2 + ℓ (F p).1` at which the differential of `F` is
injective is nondegenerate: the second derivative of the sheared height is injective there. -/
theorem ae_forall_injective_fderiv_shear [MeasurableSpace (E →L[ℝ] ℝ)]
    [BorelSpace (E →L[ℝ] ℝ)] (μ : Measure (E →L[ℝ] ℝ)) [μ.IsAddHaarMeasure] {F : V → E × ℝ}
    {U : Set V} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) :
    ∀ᵐ ℓ ∂μ, ∀ p ∈ U, Function.Injective (fderiv ℝ F p) →
      fderiv ℝ (fun q => (F q).2 + ℓ (F q).1) p = 0 →
        Function.Injective (fderiv ℝ (fderiv ℝ fun q => (F q).2 + ℓ (F q).1) p) := by
  have hFd : ∀ p ∈ U, DifferentiableAt ℝ F p := fun p hp =>
    (hF.differentiableOn (by simp) p hp).differentiableAt (hU.mem_nhds hp)
  have hG : ContDiffOn ℝ ∞ (fun q => (F q).1) U := contDiff_fst.comp_contDiffOn hF
  have hh : ContDiffOn ℝ ∞ (fun q => (F q).2) U := contDiff_snd.comp_contDiffOn hF
  have h2 : (1 : WithTop ℕ∞) + 1 ≤ ∞ := by
    norm_num
    exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have a1 : ContDiffOn ℝ 1 (fderiv ℝ fun q => (F q).2) U := hh.fderiv_of_isOpen hU h2
  have a2 : ContDiffOn ℝ 1 (fderiv ℝ fun q => (F q).1) U := hG.fderiv_of_isOpen hU h2
  -- the open set of the points at which `F` is an immersion
  have hdF : ContinuousOn (fderiv ℝ F) U := (hF.fderiv_of_isOpen hU h2).continuousOn
  set W : Set V := U ∩ fderiv ℝ F ⁻¹' {L | Function.Injective L} with hW
  have hWo : IsOpen W := hdF.isOpen_inter_preimage hU ContinuousLinearMap.isOpen_injective
  set Ω : Set ((E →L[ℝ] ℝ) × V) := univ ×ˢ W with hΩdef
  have hΩ : IsOpen Ω := isOpen_univ.prod hWo
  have hmaps : MapsTo (Prod.snd : (E →L[ℝ] ℝ) × V → V) Ω U := fun z hz => hz.2.1
  -- the family of differentials
  set g : (E →L[ℝ] ℝ) × V → (V →L[ℝ] ℝ) := fun z =>
    fderiv ℝ (fun q => (F q).2) z.2 + z.1.comp (fderiv ℝ (fun q => (F q).1) z.2) with hg
  have hgs : ContDiffOn ℝ 1 g Ω :=
    (a1.comp contDiffOn_snd hmaps).add (contDiffOn_fst.clm_comp (a2.comp contDiffOn_snd hmaps))
  have hgd : ∀ z ∈ Ω, DifferentiableAt ℝ g z := fun z hz =>
    (hgs.differentiableOn one_ne_zero z hz).differentiableAt (hΩ.mem_nhds hz)
  have hgeq : ∀ ℓ, ∀ p ∈ U, g (ℓ, p) = fderiv ℝ (fun q => (F q).2 + ℓ (F q).1) p :=
    fun ℓ p hp => (hasFDerivAt_shear (hFd p hp) ℓ).fderiv.symm
  -- the partial derivative in the parameter
  have hpar : ∀ (ℓ : E →L[ℝ] ℝ) (p : V), (ℓ, p) ∈ Ω → ∀ ℓ' : E →L[ℝ] ℝ,
      (fderiv ℝ g (ℓ, p) ∘L ContinuousLinearMap.inl ℝ (E →L[ℝ] ℝ) V) ℓ' =
        ℓ'.comp (fderiv ℝ (fun q => (F q).1) p) := by
    intro ℓ p hz ℓ'
    have h1 : HasFDerivAt (g ∘ fun ℓ₁ : E →L[ℝ] ℝ => (ℓ₁, p))
        (fderiv ℝ g (ℓ, p) ∘L ContinuousLinearMap.inl ℝ (E →L[ℝ] ℝ) V) ℓ :=
      HasFDerivAt.comp ℓ (hgd (ℓ, p) hz).hasFDerivAt (hasFDerivAt_prodMk_left ℓ p)
    have h2 : HasFDerivAt (fun ℓ₁ : E →L[ℝ] ℝ => g (ℓ₁, p))
        ((ContinuousLinearMap.compL ℝ V E ℝ).flip (fderiv ℝ (fun q => (F q).1) p)) ℓ := by
      have h3 : HasFDerivAt (fun ℓ₁ : E →L[ℝ] ℝ =>
          (ContinuousLinearMap.compL ℝ V E ℝ).flip (fderiv ℝ (fun q => (F q).1) p) ℓ₁)
          ((ContinuousLinearMap.compL ℝ V E ℝ).flip (fderiv ℝ (fun q => (F q).1) p)) ℓ :=
        ContinuousLinearMap.hasFDerivAt _
      exact (h3.const_add (fderiv ℝ (fun q => (F q).2) p))
    rw [h1.unique h2]
    rfl
  -- the partial derivative in the point
  have hpt : ∀ (ℓ : E →L[ℝ] ℝ) (p : V), (ℓ, p) ∈ Ω →
      fderiv ℝ g (ℓ, p) ∘L ContinuousLinearMap.inr ℝ (E →L[ℝ] ℝ) V =
        fderiv ℝ (fderiv ℝ fun q => (F q).2 + ℓ (F q).1) p := by
    intro ℓ p hz
    have h1 : HasFDerivAt (g ∘ fun p₁ : V => (ℓ, p₁))
        (fderiv ℝ g (ℓ, p) ∘L ContinuousLinearMap.inr ℝ (E →L[ℝ] ℝ) V) p :=
      HasFDerivAt.comp p (hgd (ℓ, p) hz).hasFDerivAt (hasFDerivAt_prodMk_right ℓ p)
    have h3 : (g ∘ fun p₁ : V => (ℓ, p₁)) =ᶠ[𝓝 p] fderiv ℝ fun q => (F q).2 + ℓ (F q).1 := by
      filter_upwards [hU.mem_nhds hz.2.1] with p₁ hp₁ using hgeq ℓ p₁ hp₁
    rw [← h3.fderiv_eq]
    exact h1.fderiv.symm
  have hsurj : ∀ z ∈ Ω, g z = 0 →
      Function.Surjective (fderiv ℝ g z ∘L ContinuousLinearMap.inl ℝ (E →L[ℝ] ℝ) V) := by
    rintro ⟨ℓ, p⟩ hzΩ hz
    have hpU : p ∈ U := hzΩ.2.1
    have himm : Function.Injective (fderiv ℝ F p) := hzΩ.2.2
    -- the differential of the first component is injective at a zero
    have hinj : Function.Injective (fderiv ℝ (fun q => (F q).1) p) := by
      intro v w hvw
      refine himm ?_
      have e1 : fderiv ℝ (fun q => (F q).1) p =
          (ContinuousLinearMap.fst ℝ E ℝ).comp (fderiv ℝ F p) :=
        ((ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp p (hFd p hpU).hasFDerivAt).fderiv
      have e2 : fderiv ℝ (fun q => (F q).2) p =
          (ContinuousLinearMap.snd ℝ E ℝ).comp (fderiv ℝ F p) :=
        ((ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp p (hFd p hpU).hasFDerivAt).fderiv
      have hz' : ∀ x : V, fderiv ℝ (fun q => (F q).2) p x +
          ℓ (fderiv ℝ (fun q => (F q).1) p x) = 0 := fun x => by
        have := congrArg (fun A : V →L[ℝ] ℝ => A x) hz
        simpa [hg] using this
      have h2 : fderiv ℝ (fun q => (F q).2) p v = fderiv ℝ (fun q => (F q).2) p w := by
        have hv := hz' v
        have hw := hz' w
        rw [hvw] at hv
        linarith
      rw [e1] at hvw
      rw [e2] at h2
      exact Prod.ext hvw h2
    intro μ'
    obtain ⟨B, hB⟩ := LinearMap.exists_leftInverse_of_injective
      (fderiv ℝ (fun q => (F q).1) p : V →ₗ[ℝ] E) (LinearMap.ker_eq_bot.2 hinj)
    refine ⟨μ'.comp (LinearMap.toContinuousLinearMap B), ?_⟩
    rw [hpar ℓ p hzΩ]
    refine ContinuousLinearMap.ext fun x => ?_
    have hx : B (fderiv ℝ (fun q => (F q).1) p x) = x :=
      congrArg (fun A : V →ₗ[ℝ] V => A x) hB
    change μ' (B (fderiv ℝ (fun q => (F q).1) p x)) = μ' x
    rw [hx]
  have hae := ParamTransversality.ae_injective_fderiv_inr μ hΩ hgs finrank_dual.symm hsurj
  filter_upwards [hae] with ℓ hℓ p hp himm hcrit
  have hz : (ℓ, p) ∈ Ω := ⟨mem_univ _, hp, himm⟩
  rw [← hpt ℓ p hz]
  exact hℓ p hz ((hgeq ℓ p hp).trans hcrit)

end GenericShear
