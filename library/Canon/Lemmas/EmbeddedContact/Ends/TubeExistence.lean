/-
Coordinates near a closed orbit of a stable Hamiltonian structure.
-/
import Canon.Lemmas.EmbeddedContact.Ends.CurveCoordinates
import Canon.Lemmas.EmbeddedContact.Ends.NormalSymmetry
import Canon.Lemmas.EmbeddedContact.Ends.PulledStructure
import Canon.Lemmas.Manifold.DifferentialForm.ApplyFields
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Coordinates near a closed orbit

Every closed orbit of a stable Hamiltonian structure on a three-manifold has coordinates in which
the cylinder over the orbit is the standard one.  A frame of the planes `ker α` along the orbit
that is complex and of area one gives them.

## Main results

* `EmbeddedContact.Ends.exists_isTube_of_frame`: coordinates that give such a frame.
* `EmbeddedContact.Ends.exists_isTube`: the coordinates that come from a section of `ker α` without
  zeros on the orbit.
-/

open Complex Filter Manifold Set Topology
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ} {R : (x : M) → TangentSpace (𝓡 3) x}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}

namespace Ends

theorem contDiff_normalTerm {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} (hK : ContDiff ℝ ∞ K) :
    ContDiff ℝ ∞ (normalTerm K) := by
  have h1 : ContDiff ℝ ∞ fun θ : ℝ => fderiv ℝ K (θ, 0) :=
    (hK.fderiv_right le_rfl).comp (contDiff_id.prodMk contDiff_const)
  have h2 : ContDiff ℝ ∞ fun θ : ℝ => (fderiv ℝ K (θ, 0)).flip (0, 1, 0) :=
    (contDiff_const (c := ContinuousLinearMap.apply ℝ (ℝ × ℝ × ℂ)
      ((0, 1, 0) : ℝ × ℝ × ℂ))).clm_comp h1
  exact contDiff_const.clm_comp (h2.clm_comp contDiff_const)

theorem periodic_normalTerm {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}
    (hK : ∀ θ w, K (θ + 1, w) = K (θ, w)) : Function.Periodic (normalTerm K) 1 := fun θ => by
  have h1 : fderiv ℝ K (θ + 1, 0) = fderiv ℝ K (θ, 0) := by
    have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := K) (x := (θ, 0)) ((1, 0) : ℝ × ℂ)
    have h3 : (fun p : ℝ × ℂ => K (p + (1, 0))) = K := funext fun p => by
      rw [Prod.add_def, add_zero, hK]
    rw [h3, Prod.mk_add_mk, add_zero] at h2
    exact h2.symm
  rw [normalTerm, h1, normalTerm]

/-- Coordinates near a closed orbit whose derivatives across the orbit are a complex frame of
`ker α` of area one. -/
theorem exists_isTube_of_frame (hJ : IsStableStructure α η R J) {γ : ℝ → M} {T : ℝ} (hT : 0 < T)
    (hγ : IsMIntegralCurve γ R) {Ψ : ℝ × ℂ → M} (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ)
    (hΨ1 : ∀ θ w, Ψ (θ + 1, w) = Ψ (θ, w)) (hΨ0 : ∀ θ, Ψ (θ, 0) = γ (T * θ))
    {u : (θ : ℝ) → TangentSpace (𝓡 3) (Ψ (θ, 0))} (hu : ∀ θ, α _ (fun _ => u θ) = 0)
    (hA : ∀ θ, η _ ![u θ, J _ (u θ)] = 1)
    (hd : ∀ θ h, mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (θ, 0) (0, h) = h.re • u θ + h.im • J _ (u θ)) :
    ∃ K, IsTube (invariantStructure α R J) γ T Ψ K := by
  let D (p : ℝ × ℂ) : ℝ × ℂ →L[ℝ] TangentSpace (𝓡 3) (Ψ p) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ p
  replace hd (θ : ℝ) (h : ℂ) : D (θ, 0) (0, h) = h.re • u θ + h.im • J _ (u θ) := hd θ h
  have hdθ (θ : ℝ) : D (θ, 0) (1, 0) = T • R (Ψ (θ, 0)) := by
    refine mfderiv_apply_of_isMIntegralCurve (v := T • R) (hΨ.mdifferentiable (by simp) _) ?_
    convert (hγ.comp_add (T * θ)).comp_mul T using 1
    ext r
    have h1 : (θ, (0 : ℂ)) + r • (1, (0 : ℂ)) = (θ + r, 0) := by simp
    rw [h1, hΨ0]
    dsimp only [Function.comp_apply]
    ring_nf
  -- the structure on the normal planes
  let a (θ : ℝ) : TangentSpace (𝓡 3) (Ψ (θ, 0)) →L[ℝ] ℝ := (ContinuousAlternatingMap.ofSubsingleton
    ℝ (TangentSpace (𝓡 3) (Ψ (θ, 0))) ℝ (0 : Fin 1)).symm (α (Ψ (θ, 0)))
  have hN1 (θ : ℝ) (h : ℂ) : J _ (D (θ, 0) (0, h)) = D (θ, 0) (0, I * h) := by
    rw [hd, hd, map_add, map_smul, map_smul, hJ.complex_complex _ _ (hu θ), I_mul_re, I_mul_im]
    module
  have hN2 (θ : ℝ) (h : ℂ) : a θ (D (θ, 0) (0, h)) = 0 := by
    have h1 : a θ (u θ) = 0 := hu θ
    have h2 : a θ (J _ (u θ)) = 0 := hJ.form_complex _ _
    rw [hd, map_add, map_smul, map_smul, h1, h2]
    simp
  have hN3 (θ : ℝ) (h : ℂ) (hh : D (θ, 0) (0, h) = 0) : h = 0 := by
    have h1 : normSq h • u θ = h.re • D (θ, 0) (0, h) - h.im • D (θ, 0) (0, I * h) := by
      rw [hd, hd, normSq_apply, I_mul_re, I_mul_im]
      module
    rw [← hN1, hh, map_zero, smul_zero, smul_zero, sub_zero] at h1
    refine normSq_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right fun h => ?_)
    exact zero_ne_one (((η _).map_coord_zero 0 h).symm.trans (hA θ))
  have hi (θ : ℝ) : Function.Injective (tubeDeriv T Ψ (θ, 0)) := by
    refine (injective_iff_map_eq_zero _).2 fun ⟨r, b, h⟩ hv => ?_
    have h1 : D (θ, 0) (b, h) = 0 := (Prod.ext_iff.1 hv).2
    have h2 : D (θ, 0) (b, h) = b • T • R (Ψ (θ, 0)) + D (θ, 0) (0, h) := by
      rw [← hdθ, ← map_smul, ← map_add]
      exact congrArg (D (θ, 0)) (by simp)
    have h3 : b = 0 := by
      have h3 := congrArg (a θ) (h2.symm.trans h1)
      have h4 : a θ (R (Ψ (θ, 0))) = 1 := hJ.form_field _
      rw [map_add, map_smul, map_smul, map_zero, hN2, h4] at h3
      simpa [hT.ne'] using h3
    have h4 : r = 0 := (mul_eq_zero.1 (Prod.ext_iff.1 hv).1).resolve_left hT.ne'
    have h5 := h2.symm.trans h1
    rw [h3, zero_smul, zero_add] at h5
    rw [h3, h4, hN3 θ h h5]
    rfl
  obtain ⟨K, hK, hKp, hKK, hKX⟩ := exists_pulledStructure hJ.contDiffOn_chartStructure
    hJ.invariantStructure_apply_apply hΨ hΨ1 hi
  have hK0 (θ : ℝ) (v : ℝ × ℝ × ℂ) : tubeDeriv T Ψ (θ, 0) (K (θ, 0) v) =
      invariantStructure α R J (Ψ (θ, 0)) (tubeDeriv T Ψ (θ, 0) v) :=
    DFunLike.congr_fun (hKX.self_of_nhds θ) v
  have hX (p : ℝ × ℂ) : invariantStructure α R J (Ψ p) (tubeDeriv T Ψ p (1, 0, 0)) =
      (0, T • R (Ψ p)) := by
    have h1 : tubeDeriv T Ψ p (1, 0, 0) = (T, 0) := Prod.ext (mul_one T) (map_zero (D p))
    rw [h1, invariantStructure_height]
  have hK1 (θ : ℝ) : K (θ, 0) (1, 0, 0) = (0, 1, 0) := by
    refine hi θ ?_
    rw [hK0, hX]
    exact (Prod.ext (mul_zero T) (hdθ θ)).symm
  have hK2 (θ : ℝ) (h : ℂ) : K (θ, 0) (0, 0, h) = (0, 0, I * h) := by
    refine hi θ ?_
    have h1 (h : ℂ) : tubeDeriv T Ψ (θ, 0) (0, 0, h) = (0, D (θ, 0) (0, h)) :=
      Prod.ext (mul_zero T) rfl
    rw [hK0, h1, h1, ← hN1]
    refine (invariantStructure_apply _ 0 (D (θ, 0) (0, h))).trans (Prod.ext ?_ ?_)
    · exact (congrArg Neg.neg (hN2 θ h)).trans neg_zero
    · exact (congrArg (· + _) (zero_smul ℝ _)).trans (zero_add _)
  -- the area form in these coordinates
  let β (p : ℝ × ℂ) : (ℝ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ := Manifold.pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ η p
  have hβ : ContDiff ℝ ∞ β := (isSmoothForm_self_iff β).1 (hJ.isSmoothForm_area.pullback hΨ)
  have hβd : _root_.extDeriv β = 0 := by
    refine (extDeriv_self β).symm.trans ((extDeriv_pullback hJ.isSmoothForm_area hΨ).trans ?_)
    exact funext fun p => ContinuousAlternatingMap.ext fun v =>
      (pullback_apply ..).trans (DFunLike.congr_fun (hJ.extDeriv_area (Ψ p)) _)
  have hβD (p u v : ℝ × ℂ) : β p ![u, v] = η (Ψ p) ![D p u, D p v] :=
    (pullback_apply ..).trans (congrArg (η (Ψ p)) (funext fun i => by fin_cases i <;> rfl))
  have hβK (θ : ℝ) : ∀ᶠ p in 𝓝 (θ, (0 : ℂ)), ∀ v, β p ![(K p (1, 0, 0)).2, v] = 0 := by
    filter_upwards [continuous_snd.tendsto (θ, (0 : ℂ)) |>.eventually hKX] with p hp v
    have h1 : D p (K p (1, 0, 0)).2 = T • R (Ψ p) :=
      (Prod.ext_iff.1 ((DFunLike.congr_fun (hp p.1) (1, 0, 0)).trans (hX p))).2
    rw [hβD, h1, ContinuousAlternatingMap.vecCons_smul, hJ.area_field, smul_zero]
  have hβ1 (θ : ℝ) : β (θ, 0) ![(0, 1), (0, I)] = 1 := by
    rw [hβD, hd, hd, ← hA θ]
    simp
  exact ⟨K, ⟨hK, hKp, hKK, hK1, hK2, contDiff_normalTerm hK, periodic_normalTerm hKp, fun θ =>
    inner_normalTerm (hK.differentiable (by simp) _) (.of_forall hKK) (hK1 θ) (hK2 θ)
      (hβ.differentiable (by simp) _) (by rw [hβd]; rfl) (hβK θ) (.of_forall hβ1)⟩,
    hΨ, hΨ1, hΨ0, hi, hKX⟩

/-- **Coordinates near a closed orbit** that come from a section of `ker α` without zeros on the
orbit. -/
theorem exists_isTube [T2Space M] (hJ : IsStableStructure α η R J) {γ : ℝ → M} {T : ℝ} (hT : 0 < T)
    (hγ : IsMIntegralCurve γ R) (hp : Function.Periodic γ T) {ψ : (x : M) → TangentSpace (𝓡 3) x}
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hα : ∀ x, α x (fun _ => ψ x) = 0) (h0 : ∀ t, ψ (γ t) ≠ 0) :
    ∃ Ψ K, IsTube (invariantStructure α R J) γ T Ψ K ∧ ∀ θ, ∃ c : ℝ, 0 < c ∧
      (tubeDeriv T Ψ (θ, 0) (0, 0, 1)).2 = c • ψ (γ (T * θ)) := by
  have hγs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ := contMDiff_of_isMIntegralCurve hγ hJ.contMDiff
  obtain ⟨χ, hχ, hχc, -, hχ1⟩ :=
    exists_pos_cutoff ((isCompact_Icc (a := (0 : ℝ)) (b := T)).image hγs.continuous)
  have hχγ (t : ℝ) : 0 < χ (γ t) := by
    obtain ⟨t', ht', h⟩ := hp.exists_mem_Ico₀ hT t
    exact h ▸ hχ1 _ (mem_image_of_mem γ (Ico_subset_Icc_self ht'))
  let e (x : M) : TangentSpace (𝓡 3) x := χ x • ψ x
  have he : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, e x⟩ : TangentBundle (𝓡 3) M) :=
    hχ.smul_section hψ
  have heα (c : ℝ) (x : M) : α x (fun _ => c • ψ x) = 0 :=
    (map_smul ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) x) ℝ (0 : Fin 1)).symm
      (α x)) c (ψ x)).trans ((congrArg (c • ·) (hα x)).trans (smul_zero _))
  have heC (x : M) (hx : x ∉ tsupport χ) : e x = 0 :=
    (congrArg (· • ψ x) (image_eq_zero_of_notMem_tsupport hx)).trans (zero_smul ℝ _)
  -- the length that makes the frame one of area one
  let A (x : M) : ℝ := η x ![e x, J x (e x)]
  have hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ A :=
    hJ.isSmoothForm_area.contMDiff_apply_vectorFields he (hJ.contMDiff_complex he)
  have hA0 (t : ℝ) : 0 < A (γ t) :=
    hJ.area_pos _ _ (heα _ _) (smul_ne_zero (hχγ t).ne' (h0 t))
  let s (θ : ℝ) : ℝ := (√(A (γ (T * θ))))⁻¹
  have hs0 (θ : ℝ) : 0 < s θ := inv_pos.2 (Real.sqrt_pos.2 (hA0 _))
  have hs : ContDiff ℝ ∞ s :=
    ((hA.comp (hγs.comp (contDiff_const.mul contDiff_id).contMDiff)).contDiff.sqrt
      fun θ => (hA0 _).ne').inv fun θ => (Real.sqrt_pos.2 (hA0 _)).ne'
  obtain ⟨Ψ, hΨ, hΨ1, hΨ0, hd⟩ := exists_curveCoordinates (M := M) (T := T) hγs hp hχc.isCompact he
    (hJ.contMDiff_complex he) heC (fun x hx => by rw [heC x hx, map_zero]) hs fun θ => by
      dsimp only [s]
      rw [mul_add, mul_one, hp]
  have hu (θ : ℝ) : α (Ψ (θ, 0)) (fun _ => s θ • e (Ψ (θ, 0))) = 0 := by
    simp only [e, smul_smul, heα]
  have hJs (θ : ℝ) : J (Ψ (θ, 0)) (s θ • e (Ψ (θ, 0))) = s θ • J (Ψ (θ, 0)) (e (Ψ (θ, 0))) :=
    map_smul _ _ _
  have hA1 (θ : ℝ) : η (Ψ (θ, 0)) ![s θ • e (Ψ (θ, 0)), J _ (s θ • e (Ψ (θ, 0)))] = 1 := by
    have h1 : ![s θ • e (Ψ (θ, 0)), s θ • J _ (e (Ψ (θ, 0)))] =
        fun i => (fun _ => s θ) i • ![e (Ψ (θ, 0)), J _ (e (Ψ (θ, 0)))] i :=
      funext fun i => by fin_cases i <;> rfl
    rw [hJs, h1, ContinuousAlternatingMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hΨ0, inv_pow, Real.sq_sqrt (hA0 _).le]
    exact inv_mul_cancel₀ (hA0 _).ne'
  obtain ⟨K, hK⟩ := exists_isTube_of_frame hJ hT hγ hΨ hΨ1 hΨ0 hu hA1 fun θ h => by rw [hd, hJs]
  refine ⟨Ψ, K, hK, fun θ => ⟨s θ * χ (γ (T * θ)), mul_pos (hs0 θ) (hχγ _), ?_⟩⟩
  rw [← hΨ0]
  refine (hd θ 1).trans ?_
  simp [e, smul_smul]

end Ends

end EmbeddedContact
