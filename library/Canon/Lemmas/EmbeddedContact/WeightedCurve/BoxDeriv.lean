/-
The differential of maps to the product of the line with a three-manifold.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Thick
import Canon.Lemmas.Manifold.FrameCoeff
import Canon.Manifold.FrameCalculus

/-!
# Differentials of coordinates

Coordinates on the product of the line with a three-manifold `M` are maps of `ℂ × ℂ`. Their
differential obeys the chain rule, and its components in a frame of `M` are smooth.

## Main results

* `EmbeddedContact.boxDeriv_comp`: the chain rule.
* `EmbeddedContact.contDiffOn_frame_coeff`: the components.
* `EmbeddedContact.fderiv_comp_snd`: the derivative of a function on `M` in coordinates.
* `EmbeddedContact.exists_surjective_boxDeriv`: there are coordinates near each point.
-/

open scoped ContDiff Manifold
open Set

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {Φ : ℂ × ℂ → ℝ × M} {p : ℂ × ℂ}

/-- **The chain rule.** -/
theorem boxDeriv_comp {Ψ : ℂ × ℂ → ℂ × ℂ}
    (hΦ : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) 1 Φ (Ψ p)) (hΨ : DifferentiableAt ℝ Ψ p) :
    boxDeriv (fun q => Φ (Ψ q)) p = (boxDeriv Φ (Ψ p)).comp (fderiv ℝ Ψ p) := by
  have h1 : DifferentiableAt ℝ (fun q => (Φ q).1) (Ψ p) :=
    (hΦ.fst.mdifferentiableAt one_ne_zero).differentiableAt
  have h2 := (hΦ.snd.mdifferentiableAt one_ne_zero)
  have h3 := mfderiv_comp p h2 hΨ.mdifferentiableAt
  rw [mfderiv_eq_fderiv] at h3
  exact ContinuousLinearMap.ext fun x => Prod.ext (congrArg (fun L => L x) (fderiv_comp p h1 hΨ))
    (congrArg (fun L => L x) h3)

variable [IsManifold (𝓡 3) ∞ M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The components of the differential in a frame are smooth. -/
theorem contDiffOn_frame_coeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → M}
    {W : Set E} (hW : IsOpen W) (hG : ContMDiffOn 𝓘(ℝ, E) (𝓡 3) ∞ G W) (x : E) :
    ContDiffOn ℝ ∞ (fun p => (he.toBasisAt (mem_univ (G p))).equivFun
      (mfderiv 𝓘(ℝ, E) (𝓡 3) G p x)) W := by
  have h1 := hG.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hW.uniqueMDiffOn
  have h2 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun p => (⟨p, x⟩ : TangentBundle 𝓘(ℝ, E) E)) W :=
    contMDiffOn_vectorSpace_iff_contDiffOn.2 contDiffOn_const
  have h3 := (Manifold.contMDiff_frame_coeff_totalSpace he).comp_contMDiffOn
    (h1.comp h2 fun p hp => hp)
  refine (contMDiffOn_iff_contDiffOn.1 h3).congr fun p hp => ?_
  funext j
  change _ = he.coeff j (G p) (mfderivWithin 𝓘(ℝ, E) (𝓡 3) G W p x)
  rw [mfderivWithin_of_isOpen hW hp]
  exact (he.coeff_apply_of_mem (mem_univ _) (fun _ => mfderiv 𝓘(ℝ, E) (𝓡 3) G p x) j).symm

/-- The derivative of a function on `M` in coordinates. -/
theorem fderiv_comp_snd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M → V}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) f (Φ p).2)
    (hΦ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡 3) (fun q => (Φ q).2) p) (x : ℂ × ℂ) :
    fderiv ℝ (fun q => f (Φ q).2) p x =
      ∑ k, (he.toBasisAt (mem_univ (Φ p).2)).equivFun (boxDeriv Φ p x).2 k •
        Manifold.frameDeriv e k f (Φ p).2 := by
  have h1 := (he.toBasisAt (mem_univ (Φ p).2)).sum_equivFun (boxDeriv Φ p x).2
  have h2 := mfderiv_comp p hf hΦ
  rw [mfderiv_eq_fderiv] at h2
  refine (congrArg (fun L => L x) h2).trans ?_
  refine (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, V) f (Φ p).2) h1.symm).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, he.toBasisAt_coe]
  rfl

/-- There are coordinates near each point. -/
theorem exists_surjective_boxDeriv (r : ℝ × M) : ∃ (Φ : ℂ × ℂ → ℝ × M) (U : Set (ℂ × ℂ)),
    IsOpen U ∧ ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ U ∧
      ∃ p ∈ U, Φ p = r ∧ Function.Surjective (boxDeriv Φ p) := by
  let L : (ℂ × ℂ) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) := .ofFinrankEq (by simp)
  have h1 : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓡 3) ∞ (fun x => (extChartAt (𝓡 3) r.2).symm (L x).2)
      (L ⁻¹' (univ ×ˢ (extChartAt (𝓡 3) r.2).target)) := (contMDiffOn_extChartAt_symm r.2).comp
    (contDiff_snd.comp L.contDiff).contMDiff.contMDiffOn fun x hx => hx.2
  have h2 : IsOpen (L ⁻¹' (univ ×ˢ (extChartAt (𝓡 3) r.2).target)) :=
    (isOpen_univ.prod (isOpen_extChartAt_target r.2)).preimage L.continuous
  refine ⟨fun x => ((L x).1, (extChartAt (𝓡 3) r.2).symm (L x).2), _, h2,
    (contDiff_fst.comp L.contDiff).contMDiff.contMDiffOn.prodMk h1,
    L.symm (r.1, extChartAt (𝓡 3) r.2 r.2), ?_, ?_, ?_⟩
  · simp
  · simp
  · intro w
    set p := L.symm (r.1, extChartAt (𝓡 3) r.2 r.2)
    have h3 : (L p).2 ∈ (extChartAt (𝓡 3) r.2).target := by simp [p]
    have h4 := isInvertible_mfderivWithin_extChartAt_symm h3
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h4
    have h5 := (((contMDiffOn_extChartAt_symm (n := 1) r.2).contMDiffAt
      ((isOpen_extChartAt_target r.2).mem_nhds h3)).mdifferentiableAt one_ne_zero).hasMFDerivAt
    have h6 : HasFDerivAt (fun x => (L x).2) ((ContinuousLinearMap.snd ℝ ℝ _).comp
      (L : ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3))) p := hasFDerivAt_snd.comp p L.hasFDerivAt
    have h7 := (h5.comp p h6.hasMFDerivAt).mfderiv
    obtain ⟨a, ha⟩ := h4.bijective.surjective w.2
    refine ⟨L.symm (w.1, a), Prod.ext ?_ ?_⟩
    · have h8 : HasFDerivAt (fun x => (L x).1) _ p := hasFDerivAt_fst.comp p L.hasFDerivAt
      change fderiv ℝ (fun x => (L x).1) p (L.symm (w.1, a)) = w.1
      rw [h8.fderiv]
      simp
    · refine (congrArg (fun T => T (L.symm (w.1, a))) h7).trans (Eq.trans ?_ ha)
      exact congrArg (fun b => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3)
        (extChartAt (𝓡 3) r.2).symm (L p).2 b.2) (L.apply_symm_apply (w.1, a))

end EmbeddedContact
