/-
The product of the line with a neighbourhood of a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Flat.Gluing
import Canon.Lemmas.EmbeddedContact.WeightedCurve.DiscIntegrals
import Canon.Lemmas.EmbeddedContact.WeightedCurve.SliceVolume
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.WeightedCurve.SlabEnergy

/-!
# Tubes about closed orbits in the symplectisation

Coordinates near a closed orbit of a contact form give coordinates of its product with the line. The
discs across the orbit are a family in these. So the integral of `dt ∧ τ` over the tube is the
period times the number of intersections with one disc.

## Main definitions

* `EmbeddedContact.tubeBox`: the coordinates.

## Main results

* `EmbeddedContact.Flat.IsContactTube.boxDeriv_tubeBox`: their differential.
* `EmbeddedContact.Flat.IsContactTube.setIntegral_image_tubeBox`: the integral over the tube.
-/

open Complex Manifold Manifold3 MeasureTheory Metric Module Set FarFloer.Taubes
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The product of the line with coordinates near a closed orbit, of radius `r`. -/
def tubeBox (Ψ : ℝ × ℂ → M) (r : ℝ) (p : ℂ × ℂ) : ℝ × M := (p.1.re, Ψ (p.1.im, r • p.2))

variable {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {T ρ r : ℝ}
  {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ}

namespace Flat.IsContactTube

variable (h : IsContactTube α T ρ Ψ H)
include h

/-- The coordinates are smooth. -/
theorem contMDiffOn_tubeBox (r : ℝ) : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (tubeBox Ψ r)
    {p | ‖r • p.2‖ < ρ} := by
  have h1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.re := reCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℂ × ℂ => (p.1.im, r • p.2) :=
    (imCLM.contDiff.comp contDiff_fst).prodMk (contDiff_snd.const_smul r)
  exact h1.contMDiff.contMDiffOn.prodMk
    (h.contMDiffOn.comp h2.contMDiff.contMDiffOn fun p hp => hp)

/-- **The differential** of the coordinates. -/
theorem boxDeriv_tubeBox {p : ℂ × ℂ} (hp : ‖r • p.2‖ < ρ) (u : ℂ × ℂ) :
    boxDeriv (tubeBox Ψ r) p u = (u.1.re, (show ℝ × ℂ →L[ℝ] Space from
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (p.1.im, r • p.2)) (u.1.im, r • u.2)) := by
  refine Prod.ext ?_ ?_
  · have h1 : HasFDerivAt (fun p : ℂ × ℂ => p.1.re) (reCLM.comp (.fst ℝ ℂ ℂ)) p :=
      (reCLM.comp (.fst ℝ ℂ ℂ)).hasFDerivAt
    exact congrArg (fun L : ℂ × ℂ →L[ℝ] ℝ => L u) h1.fderiv
  · let L : ℂ × ℂ →L[ℝ] ℝ × ℂ := (imCLM.comp (.fst ℝ ℂ ℂ)).prod (r • .snd ℝ ℂ ℂ)
    have h1 : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ × ℂ) L p L := L.hasFDerivAt.hasMFDerivAt
    have h2 := HasMFDerivAt.comp p ((h.contMDiffOn.contMDiffAt
      ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (x := L p) hp)).mdifferentiableAt
        (by simp)).hasMFDerivAt h1
    exact congrArg (fun L : ℂ × ℂ →L[ℝ] Space => L u) h2.mfderiv

/-- The differential along the line. -/
theorem boxDeriv_tubeBox_one {p : ℂ × ℂ} (hp : ‖r • p.2‖ < ρ) :
    boxDeriv (tubeBox Ψ r) p (1, 0) = (1, 0) := by
  rw [h.boxDeriv_tubeBox hp, smul_zero]
  exact Prod.ext one_re (map_zero (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (p.1.im, r • p.2)))

/-- The coordinates are injective over one period. -/
theorem injOn_tubeBox (hr : 0 < r) (hT : 0 < T) (hrρ : r ≤ ρ) :
    InjOn (tubeBox Ψ r) ((Ioc 0 1 ×ℂ Ioc 0 T) ×ˢ ball 0 1) := by
  intro p hp q hq hpq
  have h0 {z : ℂ} (hz : z ∈ ball 0 1) : ‖r • z‖ < ρ := by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact (mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 hz)).trans_le hrρ
  obtain ⟨h1, k, hk⟩ := (h.eq_iff _ _ (h0 hp.2) (h0 hq.2)).1 (congrArg Prod.snd hpq)
  have h2 : k = 0 := by
    have h3 := hp.1.2
    have h4 := hq.1.2
    simp only at hk
    rw [mem_preimage, hk] at h4
    have h5 : -1 < (k : ℝ) := by nlinarith [h3.2, h4.1]
    have h6 : (k : ℝ) < 1 := by nlinarith [h3.1, h4.2]
    have h7 : -1 < k := by exact_mod_cast h5
    have h8 : k < 1 := by exact_mod_cast h6
    omega
  refine Prod.ext (Complex.ext (congrArg Prod.fst hpq) ?_) (smul_right_injective ℂ hr.ne' h1)
  simpa [h2] using hk.symm

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (hα : IsContactForm o α)
  (hpos : ∀ p : ℝ × ℂ, ‖p.2‖ < ρ → 0 < 1 - H p + ⟪p.2, gradient (fun w => H (p.1, w)) p.2⟫ / 2)
  (hr : 0 < r)
include hα hpos hr

/-- The coordinates are immersed. -/
theorem injective_boxDeriv_tubeBox {p : ℂ × ℂ} (hp : ‖r • p.2‖ < ρ) :
    Function.Injective (boxDeriv (tubeBox Ψ r) p) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  rw [h.boxDeriv_tubeBox hp] at hu
  have h1 := (h.bijective_mfderiv (p := (p.1.im, r • p.2)) hp (hα.1.differentiableWithinAt _)
    (hpos _ hp).ne').1 ((congrArg Prod.snd hu).trans (map_zero _).symm)
  refine Prod.ext (Complex.ext (congrArg Prod.fst hu) (congrArg Prod.fst h1)) ?_
  exact (smul_eq_zero.1 (congrArg Prod.snd h1)).resolve_left hr.ne'

variable {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) Space ∞ e univ} (ho : ∀ y, ((he.toBasisAt (mem_univ y)).reindex
    (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun y)
include ho

/-- The coordinates preserve the orientation. -/
theorem det_boxMatrix_tubeBox_pos {p : ℂ × ℂ} (hp : ‖r • p.2‖ < ρ) :
    0 < (boxMatrix he (tubeBox Ψ r) p).det := by
  have h1 := det_boxMatrix_mul_sum he (h.boxDeriv_tubeBox_one hp) (α (tubeBox Ψ r p).2)
    (Manifold.extDeriv (𝓡 3) α (tubeBox Ψ r p).2)
    (congrArg Prod.snd (h.boxDeriv_tubeBox hp _)) (congrArg Prod.snd (h.boxDeriv_tubeBox hp _))
    (congrArg Prod.snd (h.boxDeriv_tubeBox hp _))
  have h2 := h.wedgeOne_apply hα.1 (p := (p.1.im, r • p.2)) hp (I.im, r • 0) (Complex.im 0, r • 1)
    (Complex.im 0, r • I)
  rw [Manifold.wedgeOne_apply_two] at h2
  refine pos_of_mul_pos_left ?_ (sum_mul_extDeriv_pos he ho hα (tubeBox Ψ r p).2).le
  refine (mul_pos (hpos _ hp) (pow_pos hr 2)).trans_eq ((congrArg _ ?_).trans (h1.trans h2).symm)
  simp [Complex.inner, pow_two]

variable {σ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The product with the one-form `dt` of the tube, in coordinates. -/
theorem abs_det_mul_sliceProduct {p : ℂ × ℂ} (hp : ‖r • p.2‖ < ρ) (hσ : ∀ v : ℝ × ℂ,
      σ (Ψ (p.1.im, r • p.2)) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (p.1.im, r • p.2) v] = v.1)
    (τ : ℝ × M → (ℝ × Space) [⋀^Fin 2]→L[ℝ] ℝ) :
    |(boxMatrix he (tubeBox Ψ r) p).det| * sliceProduct e σ τ (tubeBox Ψ r p) =
      boxForm (tubeBox Ψ r) τ p ![(0, 1), (0, I)] := by
  let L : ℝ × ℂ →L[ℝ] Space := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (p.1.im, r • p.2)
  let s : Space [⋀^Fin 1]→L[ℝ] ℝ := σ (tubeBox Ψ r p).2
  let η : Space [⋀^Fin 2]→L[ℝ] ℝ :=
    (τ (tubeBox Ψ r p)).compContinuousLinearMap (.inr ℝ ℝ Space)
  have hη (u v : Space) : η ![u, v] = τ (tubeBox Ψ r p) ![(0, u), (0, v)] :=
    congrArg (τ (tubeBox Ψ r p)) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  have hL (u : ℂ × ℂ) : boxDeriv (tubeBox Ψ r) p u = (u.1.re, L (u.1.im, r • u.2)) :=
    h.boxDeriv_tubeBox hp u
  have h1 := det_boxMatrix_mul_sum he (h.boxDeriv_tubeBox_one hp) s η (congrArg Prod.snd (hL _))
    (congrArg Prod.snd (hL _)) (congrArg Prod.snd (hL _))
  have h2 (v : ℝ × ℂ) : s ![L v] = v.1 := hσ v
  rw [abs_of_pos (h.det_boxMatrix_tubeBox_pos hα hpos hr ho hp), boxForm_apply, hL, hL]
  refine (congrArg (_ * ·) (Finset.sum_congr rfl fun k _ =>
    congrArg (_ * ·) (hη (e (k + 1) _) (e (k + 2) _)).symm)).trans (h1.trans ?_)
  simp [h2, hη]

/-- **The integral over a tube** of the product with `dt` is the period times the number of
intersections with a disc across the orbit. -/
theorem setIntegral_image_tubeBox [MeasurableSpace M] [BorelSpace M] [T2Space M]
    [SigmaCompactSpace M] (hT : 0 < T) (hrρ : r < ρ) (hσ : IsSmoothForm (𝓡 3) σ)
    (hσt : ∀ p v : ℝ × ℂ, ‖p.2‖ ≤ r → σ (Ψ p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ p v] = v.1)
    {Z : Set (ℝ × M)} {c : (ℂ → ℝ × M) → ℤ} {τ : ℝ × M → (ℝ × Space) [⋀^Fin 2]→L[ℝ] ℝ}
    (hτ : IsCountingForm Z c τ)
    (hZ : ∀ w ∈ Icc 0 1 ×ℂ Icc 0 T, ∀ z : ℂ, ‖z‖ = 1 → tubeBox Ψ r (w, z) ∉ Z) {D : ℂ → ℝ × M}
    (hD : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D) {w₀ : ℂ}
    (hw₀ : w₀ ∈ Ioc 0 1 ×ℂ Ioc 0 T)
    (hDΨ : EqOn D (fun z => tubeBox Ψ r (w₀, z)) (closedBall 0 1)) :
    ∫ q in tubeBox Ψ r '' ((Ioc 0 1 ×ℂ Ioc 0 T) ×ˢ ball 0 1), sliceProduct e σ τ q
      ∂(MeasureTheory.volume.prod (frameVolume e)) = T * c D := by
  have hr1 {z : ℂ} (hz : z ∈ closedBall 0 1) : ‖r • z‖ ≤ r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hz)
  have hW : IsOpen {p : ℂ × ℂ | ‖r • p.2‖ < ρ} := isOpen_lt (by fun_prop) continuous_const
  have hA : MeasurableSet (Ioc (0 : ℝ) 1 ×ℂ Ioc 0 T) :=
    (measurable_re measurableSet_Ioc).inter (measurable_im measurableSet_Ioc)
  rw [setIntegral_image_eq he hW (h.contMDiffOn_tubeBox r) (hA.prod measurableSet_ball)
    (fun p hp => (hr1 (ball_subset_closedBall hp.2)).trans_lt hrρ) (h.injOn_tubeBox hr hT hrρ.le)
    (fun p hp => h.injective_boxDeriv_tubeBox hα hpos hr
      ((hr1 (ball_subset_closedBall hp.2)).trans_lt hrρ))
    (continuous_sliceProduct he hσ hτ).aestronglyMeasurable.restrict]
  have hAc : IsPreconnected (Ioc (0 : ℝ) 1 ×ℂ Ioc 0 T) :=
    (((convex_Ioc 0 1).is_linear_preimage reLm.isLinear).inter
      ((convex_Ioc 0 T).is_linear_preimage imLm.isLinear)).isPreconnected
  have hAK : Ioc (0 : ℝ) 1 ×ℂ Ioc 0 T ⊆ Icc 0 1 ×ℂ Icc 0 T :=
    inter_subset_inter (preimage_mono Ioc_subset_Icc_self) (preimage_mono Ioc_subset_Icc_self)
  have hvol : MeasureTheory.volume.real (Ioc (0 : ℝ) 1 ×ℂ Ioc 0 T) = T := by
    have h1 := volume_preserving_equiv_real_prod.measure_preimage_equiv
      (Ioc (0 : ℝ) 1 ×ˢ Ioc 0 T)
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc] at h1
    refine (congrArg ENNReal.toReal h1).trans ?_
    simp [hT.le]
  have h1 := (hτ.setIntegral_prod_boxForm_eq hW (h.contMDiffOn_tubeBox r)
    (fun p hp => (hr1 hp.2).trans_lt hrρ) (fun w hw => hZ w (hAK hw)) hAc hA
    (isCompact_Icc.reProdIm isCompact_Icc) hAK (fun p hp => (hr1 hp.2).trans_lt hrρ) hD hw₀ hDΨ).2
  rw [hvol] at h1
  refine Eq.trans (setIntegral_congr_fun (hA.prod measurableSet_ball) fun p hp => ?_) h1
  have hp1 := hr1 (ball_subset_closedBall hp.2)
  exact h.abs_det_mul_sliceProduct hα hpos hr ho (hp1.trans_lt hrρ) (fun v => hσt _ v hp1) τ

end Flat.IsContactTube

end EmbeddedContact
