/-
Coordinates near a closed orbit for structures that are tamed by a contact form.
-/
import Canon.Lemmas.EmbeddedContact.Ends.LinearisedFlow
import Canon.Lemmas.EmbeddedContact.Ends.TubeExistence
import Canon.Lemmas.EmbeddedContact.Index.GenericSection
import Canon.Lemmas.EmbeddedContact.Index.GenericZeros
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Structure

/-!
# Tubes for tamed structures

A tamed structure on the product of the line with a contact manifold gives at each point a complex
plane transverse to the Reeb field, the tangent vectors whose image is tangent to the manifold. It
need not be the kernel of the contact form. A complex frame of these planes along a closed orbit
gives coordinates near the orbit.

## Main definition

* `EmbeddedContact.manifoldPart X`: the part of the structure along the manifold.

## Main result

* `EmbeddedContact.IsTamedStructure.exists_isTube`: the coordinates.
-/

open Complex Filter Manifold Set Topology FarFloer.Taubes Manifold3
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace EmbeddedContact

open Ends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {X : M → ℝ × Space →L[ℝ] ℝ × Space}

/-- The part of the structure `X` along the manifold. -/
def manifoldPart (X : M → ℝ × Space →L[ℝ] ℝ × Space) (x : M) : Space →L[ℝ] Space :=
  (ContinuousLinearMap.snd ℝ ℝ Space).comp ((X x).comp (ContinuousLinearMap.inr ℝ ℝ Space))

theorem IsInvariantStructure.isSmoothEndomorphism (hX : IsInvariantStructure X) :
    IsSmoothEndomorphism (manifoldPart X) := fun x₀ =>
  (contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℝ Space)).clm_comp
    ((hX.contDiffOn x₀).clm_comp (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ Space)))
      |>.congr fun z _ => by
        ext v : 1
        simp [manifoldPart, chartStructure, lineChange]

private theorem map_smul_smul (η : Space [⋀^Fin 2]→L[ℝ] ℝ) (c : ℝ) (v w : Space) :
    η ![c • v, c • w] = c ^ 2 * η ![v, w] := by
  have h1 : ![c • v, c • w] = fun i => (fun _ => c) i • ![v, w] i :=
    funext fun i => by fin_cases i <;> rfl
  rw [h1, ContinuousAlternatingMap.map_smul_univ]
  simp

namespace IsTamedStructure

variable (hX : IsTamedStructure α X)
include hX

theorem apply_manifoldPart (x : M) (v : Space) :
    X x (0, manifoldPart X x v) = (0, -v - (X x (0, v)).1 • (X x (1, 0)).2) := by
  have h1 : ((0, manifoldPart X x v) : ℝ × Space) = X x (0, v) - (X x (0, v)).1 • (1, 0) :=
    Prod.ext (by simp) (by simp [manifoldPart])
  rw [h1, map_sub, map_smul, hX.apply_apply]
  exact Prod.ext (by simp [(hX.apply_height x).1]) rfl

theorem manifoldPart_ne {x : M} {v : Space} (hv : contactCovector α x v = 0) (h0 : v ≠ 0) (c : ℝ) :
    manifoldPart X x v ≠ c • (X x (1, 0)).2 := fun hc => by
  have h1 : ((0, manifoldPart X x v) : ℝ × Space) = c • X x (1, 0) :=
    Prod.ext (by simp [(hX.apply_height x).1]) hc
  have h2 := hX.apply_manifoldPart x v
  rw [h1, map_smul, hX.apply_apply] at h2
  have h3 : -v - (X x (0, v)).1 • (X x (1, 0)).2 = 0 := by simpa using (Prod.ext_iff.1 h2).2.symm
  have h4 := congrArg (contactCovector α x) h3
  have h5 : contactCovector α x (X x (1, 0)).2 = 1 :=
    (contactCovector_apply _ _).trans (hX.apply_height x).2.1
  rw [map_sub, map_neg, map_smul, hv, h5, map_zero] at h4
  rw [show (X x (0, v)).1 = 0 by simpa using h4, zero_smul, sub_zero] at h3
  exact h0 (neg_eq_zero.1 h3)

/-- Coordinates near a closed orbit whose derivatives across the orbit are a complex frame of
area one. -/
theorem exists_isTube_of_frame (hα : IsContactForm o α) {γ : ℝ → M} {T : ℝ} (hT : 0 < T)
    (hγ : IsMIntegralCurve (I := 𝓡 3) γ fun x => (X x (1, 0)).2) {Ψ : ℝ × ℂ → M}
    (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ) (hΨ1 : ∀ θ w, Ψ (θ + 1, w) = Ψ (θ, w))
    (hΨ0 : ∀ θ, Ψ (θ, 0) = γ (T * θ)) {u : ℝ → Space} (hu : ∀ θ, (X (Ψ (θ, 0)) (0, u θ)).1 = 0)
    (hA : ∀ θ, Manifold.extDeriv (𝓡 3) α (Ψ (θ, 0)) ![u θ, manifoldPart X (Ψ (θ, 0)) (u θ)] = 1)
    (hd : ∀ θ h, mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (θ, 0) (0, h) =
      h.re • u θ + h.im • manifoldPart X (Ψ (θ, 0)) (u θ)) :
    ∃ K, IsTube X γ T Ψ K := by
  let D (p : ℝ × ℂ) : ℝ × ℂ →L[ℝ] Space := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ p
  let A (θ : ℝ) : Space := manifoldPart X (Ψ (θ, 0)) (u θ)
  let R (x : M) : Space := (X x (1, 0)).2
  have hR (x : M) : X x (1, 0) = (0, R x) := Prod.ext (hX.apply_height x).1 rfl
  have hXR (x : M) : X x (0, R x) = (-1, 0) := by
    rw [← hR, hX.apply_apply]
    simp
  have hXu (θ : ℝ) : X (Ψ (θ, 0)) (0, u θ) = (0, A θ) := Prod.ext (hu θ) rfl
  have hXA (θ : ℝ) : X (Ψ (θ, 0)) (0, A θ) = (0, -u θ) := by
    rw [← hXu, hX.apply_apply]
    simp
  replace hd (θ : ℝ) (h : ℂ) : D (θ, 0) (0, h) = h.re • u θ + h.im • A θ := hd θ h
  have hdθ (θ : ℝ) : D (θ, 0) (1, 0) = T • R (Ψ (θ, 0)) := by
    refine mfderiv_apply_of_isMIntegralCurve (v := T • (show (x : M) → TangentSpace (𝓡 3) x from R))
      (hΨ.mdifferentiable (by simp) _) ?_
    convert (hγ.comp_add (T * θ)).comp_mul T using 2 with r
    have h1 : (θ, (0 : ℂ)) + r • (1, (0 : ℂ)) = (θ + r, 0) := by simp
    rw [h1, hΨ0]
    dsimp only [Function.comp_apply]
    ring_nf
  -- the structure on the normal planes
  have hN1 (θ : ℝ) (h : ℂ) : X (Ψ (θ, 0)) (0, D (θ, 0) (0, h)) = (0, D (θ, 0) (0, I * h)) := by
    have h1 : ((0, h.re • u θ + h.im • A θ) : ℝ × Space) = h.re • (0, u θ) + h.im • (0, A θ) := by
      simp
    rw [hd, hd, h1, map_add, map_smul, map_smul, hXu, hXA]
    simp
    abel
  have hN3 (θ : ℝ) (h : ℂ) (hh : D (θ, 0) (0, h) = 0) : h = 0 := by
    have h1 : D (θ, 0) (0, I * h) = 0 := by
      have h2 := hN1 θ h
      rw [hh] at h2
      exact (Prod.ext_iff.1 h2).2.symm.trans (congrArg Prod.snd (map_zero (X (Ψ (θ, 0)))))
    have h3 : normSq h • u θ = h.re • D (θ, 0) (0, h) - h.im • D (θ, 0) (0, I * h) := by
      rw [hd, hd, normSq_apply, I_mul_re, I_mul_im]
      module
    rw [h1, hh, smul_zero, smul_zero, sub_zero] at h3
    refine normSq_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right fun h => ?_)
    exact zero_ne_one (((Manifold.extDeriv (𝓡 3) α _).map_coord_zero 0 h).symm.trans (hA θ))
  have hi (θ : ℝ) : Function.Injective (tubeDeriv T Ψ (θ, 0)) := by
    refine (injective_iff_map_eq_zero _).2 fun ⟨r, b, h⟩ hv => ?_
    have h1 : D (θ, 0) (b, h) = 0 := (Prod.ext_iff.1 hv).2
    have h2 : D (θ, 0) (b, h) = b • T • R (Ψ (θ, 0)) + D (θ, 0) (0, h) := by
      rw [← hdθ, ← map_smul, ← map_add]
      exact congrArg (D (θ, 0)) (by simp)
    have h3 : b = 0 := by
      have h3 : ((0, D (θ, 0) (b, h)) : ℝ × Space) =
          (b * T) • (0, R (Ψ (θ, 0))) + (0, D (θ, 0) (0, h)) := by
        rw [h2]
        simp [mul_smul]
      have h4 := congrArg (fun v => (X (Ψ (θ, 0)) v).1) h3
      simp only [map_add, map_smul, hXR, hN1] at h4
      rw [h1, Prod.mk_zero_zero, map_zero] at h4
      simpa [hT.ne'] using h4.symm
    have h4 : r = 0 := (mul_eq_zero.1 (Prod.ext_iff.1 hv).1).resolve_left hT.ne'
    have h5 := h2.symm.trans h1
    rw [h3, zero_smul, zero_add] at h5
    rw [h3, h4, hN3 θ h h5]
    rfl
  obtain ⟨K, hK, hKp, hKK, hKX⟩ := exists_pulledStructure hX.contDiffOn hX.apply_apply hΨ hΨ1 hi
  have hK0 (θ : ℝ) (v : ℝ × ℝ × ℂ) : tubeDeriv T Ψ (θ, 0) (K (θ, 0) v) =
      X (Ψ (θ, 0)) (tubeDeriv T Ψ (θ, 0) v) :=
    DFunLike.congr_fun (hKX.self_of_nhds θ) v
  have hXT (p : ℝ × ℂ) : X (Ψ p) (tubeDeriv T Ψ p (1, 0, 0)) = (0, T • R (Ψ p)) := by
    have h1 : tubeDeriv T Ψ p (1, 0, 0) = (T, 0) := Prod.ext (mul_one T) (map_zero (D p))
    have h2 : ((T, 0) : ℝ × Space) = T • (1, 0) := by simp
    rw [h1, h2, map_smul, hR, Prod.smul_mk, smul_zero]
  have hK1 (θ : ℝ) : K (θ, 0) (1, 0, 0) = (0, 1, 0) := by
    refine hi θ ?_
    rw [hK0, hXT]
    exact (Prod.ext (mul_zero T) (hdθ θ)).symm
  have hK2 (θ : ℝ) (h : ℂ) : K (θ, 0) (0, 0, h) = (0, 0, I * h) := by
    refine hi θ ?_
    have h1 (h : ℂ) : tubeDeriv T Ψ (θ, 0) (0, 0, h) = (0, D (θ, 0) (0, h)) :=
      Prod.ext (mul_zero T) rfl
    rw [hK0, h1, h1, hN1]
  -- the area form in these coordinates
  let β (p : ℝ × ℂ) : (ℝ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
    Manifold.pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (Manifold.extDeriv (𝓡 3) α) p
  have hβ : ContDiff ℝ ∞ β := (isSmoothForm_self_iff β).1 (hα.1.extDeriv.pullback hΨ)
  have hβd : _root_.extDeriv β = 0 := by
    refine (extDeriv_self β).symm.trans ((extDeriv_pullback hα.1.extDeriv hΨ).trans ?_)
    exact funext fun p => ContinuousAlternatingMap.ext fun v =>
      (pullback_apply ..).trans (DFunLike.congr_fun (congrFun (extDeriv_extDeriv hα.1) (Ψ p)) _)
  have hβD (p u v : ℝ × ℂ) : β p ![u, v] = Manifold.extDeriv (𝓡 3) α (Ψ p) ![D p u, D p v] :=
    (pullback_apply ..).trans (congrArg (Manifold.extDeriv (𝓡 3) α (Ψ p))
      (funext fun i => by fin_cases i <;> rfl))
  have hβK (θ : ℝ) : ∀ᶠ p in 𝓝 (θ, (0 : ℂ)), ∀ v, β p ![(K p (1, 0, 0)).2, v] = 0 := by
    filter_upwards [continuous_snd.tendsto (θ, (0 : ℂ)) |>.eventually hKX] with p hp v
    have h1 : D p (K p (1, 0, 0)).2 = T • R (Ψ p) :=
      (Prod.ext_iff.1 ((DFunLike.congr_fun (hp p.1) (1, 0, 0)).trans (hXT p))).2
    rw [hβD, h1]
    exact (ContinuousAlternatingMap.vecCons_smul ..).trans
      ((congrArg (T • ·) ((hX.apply_height (Ψ p)).2.2 (D p v))).trans (smul_zero T))
  have hβ1 (θ : ℝ) : β (θ, 0) ![(0, 1), (0, I)] = 1 := by
    rw [hβD, hd, hd, ← hA θ]
    simp [A]
  exact ⟨K, ⟨hK, hKp, hKK, hK1, hK2, contDiff_normalTerm hK, periodic_normalTerm hKp, fun θ =>
    inner_normalTerm (hK.differentiable (by simp) _) (.of_forall hKK) (hK1 θ) (hK2 θ)
      (hβ.differentiable (by simp) _) (by rw [hβd]; rfl) (hβK θ) (.of_forall hβ1)⟩,
    hΨ, hΨ1, hΨ0, hi, hKX⟩

/-- **Tubes about closed orbits** for tamed structures. -/
theorem exists_isTube [T2Space M] [CompactSpace M] (hα : IsContactForm o α) {γ : ℝ → M} {T : ℝ}
    (hγ : IsReebOrbit α γ T) : ∃ Ψ K, IsTube X γ T Ψ K := by
  obtain ⟨ψ, hψ, hψα, hψ0⟩ := exists_section_ne_zero hα (countable_singleton (range γ))
    (singleton_subset_iff.2 ⟨γ, T, hγ, rfl⟩)
  let R (x : M) : TangentSpace (𝓡 3) x := (X x (1, 0)).2
  have hR : R = Reeb.field hα := funext fun x => Reeb.eq_field hα (hX.apply_height x).2
  have hγR : IsMIntegralCurve (I := 𝓡 3) γ R := hR ▸ Reeb.isMIntegralCurve_field hα hγ.2.1
  have hγs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ :=
    contMDiff_of_isMIntegralCurve hγR (hR ▸ Reeb.contMDiff_reebField hα)
  -- the projection of the structure to the manifold
  let A (x : M) : Space →L[ℝ] Space := manifoldPart X x
  let e (x : M) : TangentSpace (𝓡 3) x := A x (ψ x)
  have hAs {ψ : (x : M) → TangentSpace (𝓡 3) x}
      (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M)) :
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, A x (ψ x)⟩ : TangentBundle (𝓡 3) M) :=
    fun x => IsSmoothEndomorphism.contMDiffAt_along hX.isSmoothEndomorphism (hψ x)
  -- the length that makes the frame one of area one
  let a (x : M) : ℝ := Manifold.extDeriv (𝓡 3) α x ![e x, A x (e x)]
  have ha : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ a :=
    hα.1.extDeriv.contMDiff_apply_vectorFields (hAs hψ) (hAs (hAs hψ))
  have ha0 (t : ℝ) : 0 < a (γ t) := by
    refine hX.extDeriv_pos (γ t) (0, e (γ t)) fun c hc => ?_
    exact hX.manifoldPart_ne ((contactCovector_apply _ _).trans (hψα (γ t)))
      (hψ0 _ rfl _ (mem_range_self t)) c hc
  let s (θ : ℝ) : ℝ := (√(a (γ (T * θ))))⁻¹
  have hs : ContDiff ℝ ∞ s :=
    ((ha.comp (hγs.comp (contDiff_const.mul contDiff_id).contMDiff)).contDiff.sqrt
      fun θ => (ha0 _).ne').inv fun θ => (Real.sqrt_pos.2 (ha0 _)).ne'
  obtain ⟨Ψ, hΨ, hΨ1, hΨ0, hd⟩ := exists_curveCoordinates (M := M) (T := T) hγs hγ.2.2.1
    isCompact_univ (hAs hψ) (hAs (hAs hψ)) (fun x hx => absurd (mem_univ x) hx)
    (fun x hx => absurd (mem_univ x) hx) hs fun θ => by
      dsimp only [s]
      rw [mul_add, mul_one, hγ.2.2.1]
  have hn (θ : ℝ) : manifoldPart X (Ψ (θ, 0)) (s θ • e (Ψ (θ, 0))) = s θ • A _ (e (Ψ (θ, 0))) :=
    map_smul _ _ _
  refine ⟨Ψ, hX.exists_isTube_of_frame hα hγ.1 hγR hΨ hΨ1 hΨ0 (u := fun θ => s θ • e (Ψ (θ, 0)))
    (fun θ => ?_) (fun θ => ?_) fun θ h => ?_⟩
  · have h1 : ((0, s θ • e (Ψ (θ, 0))) : ℝ × Space) = s θ • (0, A _ (ψ (Ψ (θ, 0)))) :=
      Prod.ext (by simp) rfl
    rw [h1, map_smul]
    exact (congrArg (fun v => (s θ • v).1) (hX.apply_manifoldPart _ _)).trans (smul_zero _)
  · refine ((congrArg (fun w => Manifold.extDeriv (𝓡 3) α (Ψ (θ, 0)) ![s θ • e (Ψ (θ, 0)), w])
      (hn θ)).trans (map_smul_smul _ _ _ _)).trans ?_
    change s θ ^ 2 * a (Ψ (θ, 0)) = 1
    rw [hΨ0, inv_pow, Real.sq_sqrt (ha0 _).le]
    exact inv_mul_cancel₀ (ha0 _).ne'
  · rw [hd, hn]
    rfl

end IsTamedStructure

end EmbeddedContact
