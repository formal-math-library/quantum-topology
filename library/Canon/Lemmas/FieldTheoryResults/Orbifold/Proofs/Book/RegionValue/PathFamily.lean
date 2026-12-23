/-
Paths of the plane from families of embeddings.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FiniteDimensional
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.PlanePath

/-!
# Paths from families of embeddings

A smooth family of embeddings of an open set of the plane in the square, read back on the image of
its first member, is a path of the plane; in particular a path run backwards is one, and so is a
path restricted to an open part of where it is defined.

## Main results

* `FieldTheoryResults.Orbifold.exists_pathOfFamily`: the path of a family.
* `FieldTheoryResults.Orbifold.IsPlanePath.exists_reverse`: the path run backwards.
* `FieldTheoryResults.Orbifold.IsPlanePath.mono`: the restriction.
-/

open Set Filter Function Topology RibbonGraphB
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- **The path of a family of embeddings**, read back on the image of its first member. -/
theorem exists_pathOfFamily {D : Set (ℝ × ℝ)} (hD : IsOpen D) {F : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => F z.1 z.2) (univ ×ˢ D))
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (F t) D openSquare)
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (F t) D)
    (hdet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ D, 0 < (fderiv ℝ (F t) q).det) :
    ∃ P, IsPlanePath (F 0 '' D) P ∧ ∀ t, ∀ q ∈ D, P t (F 0 q) = F t q ∧
      ∀ v, fderiv ℝ (P t) (F 0 q) (fderiv ℝ (F 0) q v) = fderiv ℝ (F t) q v := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hFt : ∀ t, ContDiffOn ℝ ∞ (F t) D := fun t =>
    hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x hx => ⟨mem_univ t, hx⟩
  have hFd : ∀ t, ∀ q ∈ D, DifferentiableAt ℝ (F t) q := fun t q hq =>
    ((hFt t).contDiffAt (hD.mem_nhds hq)).differentiableAt (by simp)
  have hloc : ∀ q ∈ D, F 0 '' D ∈ 𝓝 (F 0 q) ∧
      ContDiffAt ℝ ∞ (invFunOn (F 0) D) (F 0 q) := fun q hq => by
    obtain ⟨e, he⟩ : ∃ e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
        (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = fderiv ℝ (F 0) q :=
      ⟨_, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ (hdet 0 h0 q hq).ne'⟩
    have hc : ContDiffAt ℝ ∞ (F 0) q := (hFt 0).contDiffAt (hD.mem_nhds hq)
    have hf' : HasFDerivAt (F 0) (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) q := by
      rw [he]
      exact (hFd 0 q hq).hasFDerivAt
    have hs : HasStrictFDerivAt (F 0) (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) q :=
      hc.hasStrictFDerivAt' hf' (by simp)
    have hL' := hc.to_localInverse hf' (by simp)
    obtain ⟨L, hL, hLq, hr⟩ : ∃ L : ℝ × ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ L (F 0 q) ∧
        L (F 0 q) = q ∧ ∀ᶠ y in 𝓝 (F 0 q), F 0 (L y) = y :=
      ⟨_, hL', hs.localInverse_apply_image, hs.eventually_right_inverse⟩
    have hLD : ∀ᶠ y in 𝓝 (F 0 q), L y ∈ D :=
      hL.continuousAt.eventually_mem (by rw [hLq]; exact hD.mem_nhds hq)
    refine ⟨?_, hL.congr_of_eventuallyEq ?_⟩
    · filter_upwards [hLD, hr] with y hy hy'
      exact ⟨L y, hy, hy'⟩
    · filter_upwards [hLD, hr] with y hy hy'
      have h : invFunOn (F 0) D (F 0 (L y)) = L y := (hinj 0 h0).leftInvOn_invFunOn hy
      rwa [hy'] at h
  have hR : IsOpen (F 0 '' D) := isOpen_iff_mem_nhds.2 fun y hy => by
    obtain ⟨q, hq, rfl⟩ := hy
    exact (hloc q hq).1
  have hG : ContDiffOn ℝ ∞ (invFunOn (F 0) D) (F 0 '' D) := fun y hy => by
    obtain ⟨q, hq, rfl⟩ := hy
    exact (hloc q hq).2.contDiffWithinAt
  set G := invFunOn (F 0) D
  have hGF : ∀ q ∈ D, G (F 0 q) = q := fun q hq => (hinj 0 h0).leftInvOn_invFunOn hq
  have hGd : ∀ q ∈ D, DifferentiableAt ℝ G (F 0 q) := fun q hq =>
    (hG.contDiffAt (hR.mem_nhds (mem_image_of_mem _ hq))).differentiableAt (by simp)
  have hd : ∀ t, ∀ q ∈ D,
      (fderiv ℝ (F t ∘ G) (F 0 q)).comp (fderiv ℝ (F 0) q) = fderiv ℝ (F t) q := fun t q hq => by
    have h₁ : DifferentiableAt ℝ (F t ∘ G) (F 0 q) :=
      DifferentiableAt.comp (F 0 q) (by rw [hGF q hq]; exact hFd t q hq) (hGd q hq)
    rw [← fderiv_comp q h₁ (hFd 0 q hq)]
    refine EventuallyEq.fderiv_eq ?_
    filter_upwards [hD.mem_nhds hq] with x hx
    simp only [Function.comp_apply, hGF x hx]
  refine ⟨fun t => F t ∘ G,
    ⟨hR, hF.comp (contDiff_fst.contDiffOn.prodMk
      (hG.comp contDiff_snd.contDiffOn fun z hz => hz.2)) fun z hz =>
        ⟨mem_univ _, invFunOn_mem hz.2⟩, ?_, ?_, ?_, ?_⟩,
    fun t q hq => ⟨by simp only [Function.comp_apply, hGF q hq],
      fun v => DFunLike.congr_fun (hd t q hq) v⟩⟩
  · rintro _ ⟨q, hq, rfl⟩
    simp only [Function.comp_apply, hGF q hq]
  · rintro t ht _ ⟨q, hq, rfl⟩
    simp only [Function.comp_apply, hGF q hq]
    exact hmem t ht hq
  · rintro t ht _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ e
    simp only [Function.comp_apply, hGF q hq, hGF q' hq'] at e
    rw [hinj t ht hq hq' e]
  · rintro t ht _ ⟨q, hq, rfl⟩
    have h := hdet t ht q hq
    rw [← hd t q hq] at h
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp] at h
    exact (pos_iff_pos_of_mul_pos h).2 (hdet 0 h0 q hq)

/-- **A path run backwards** is a path of the image of its end. -/
theorem IsPlanePath.exists_reverse {U : Set (ℝ × ℝ)} {P : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hP : IsPlanePath U P) :
    ∃ Q, IsPlanePath (P 1 '' U) Q ∧ ∀ t, ∀ q ∈ U, Q t (P 1 q) = P (1 - t) q ∧
      ∀ v, fderiv ℝ (Q t) (P 1 q) (fderiv ℝ (P 1) q v) = fderiv ℝ (P (1 - t)) q v := by
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  simpa only [sub_zero] using exists_pathOfFamily hP.isOpen (F := fun t => P (1 - t))
    (hP.smooth.comp (f := fun z : ℝ × (ℝ × ℝ) => (1 - z.1, z.2))
      ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun z hz => ⟨mem_univ _, hz.2⟩)
    (fun t ht => hP.mem _ (hI t ht)) (fun t ht => hP.injOn _ (hI t ht))
    fun t ht => hP.det_pos _ (hI t ht)

/-- **A path restricted** to a smaller open set is a path. -/
theorem IsPlanePath.mono {U V : Set (ℝ × ℝ)} {P : ℝ → ℝ × ℝ → ℝ × ℝ} (hP : IsPlanePath U P)
    (hV : IsOpen V) (h : V ⊆ U) : IsPlanePath V P where
  isOpen := hV
  smooth := hP.smooth.mono (prod_mono subset_rfl h)
  zero q hq := hP.zero q (h hq)
  mem t ht q hq := hP.mem t ht q (h hq)
  injOn t ht := (hP.injOn t ht).mono h
  det_pos t ht q hq := hP.det_pos t ht q (h hq)

end FieldTheoryResults.Orbifold

end
