import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.Manifold.AngularForm.Algebra
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.TangentCone.Basic

/-!
# Displacements normal to a level set

The tangent space of a regular level set is the kernel of the derivative, and its orthogonal
complement the range of the adjoint.  Points near the level set are points of it displaced in
normal direction, in a unique way which depends smoothly on them.

## Main results

* `FurtherTheorems.TopologicalCobordism.span_tangentConeAt_eq_ker`: the tangent space.
* `FurtherTheorems.TopologicalCobordism.exists_foot`: feet of perpendiculars.
-/

open Set Filter Function
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FurtherTheorems.TopologicalCobordism

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- The tangent space of a regular level set is the kernel of the derivative. -/
theorem span_tangentConeAt_eq_ker {A : Set E} {x : E} {g : E → G} (hg : ContDiffAt ℝ 1 g x)
    (hs : Surjective (fderiv ℝ g x)) (hx : g x = 0) (hA : ∀ᶠ y in 𝓝 x, (y ∈ A ↔ g y = 0)) :
    Submodule.span ℝ (tangentConeAt ℝ A x) = (fderiv ℝ g x).ker := by
  have hd : HasStrictFDerivAt g (fderiv ℝ g x) x := hg.hasStrictFDerivAt one_ne_zero
  refine le_antisymm (Submodule.span_le.2 fun v hv ↦ ?_) fun v hv ↦ Submodule.subset_span ?_
  · rw [← tangentConeAt_inter_nhds hA] at hv
    have h := hd.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone hv
    have h₀ : g '' (A ∩ {y | y ∈ A ↔ g y = 0}) ⊆ {0} := by
      rintro _ ⟨y, hy, rfl⟩
      exact hy.2.1 hy.1
    rw [hx] at h
    exact tangentConeAt_subset_zero (fun hacc ↦ (hacc.mono (principal_mono.2 h₀)).ne (by
      rw [nhdsWithin, inf_assoc, inf_principal, compl_inter_self, principal_empty, inf_bot_eq])) h
  · have hr : (fderiv ℝ g x).range = ⊤ := LinearMap.range_eq_top.2 hs
    let φ := hd.implicitFunction g (fderiv ℝ g x) hr (g x)
    have hφ : HasFDerivAt φ (fderiv ℝ g x).ker.subtypeL 0 := (hd.to_implicitFunction hr).hasFDerivAt
    have hφ₀ : φ 0 = x := hd.implicitFunction_apply_image hr
    have h₁ : ∀ᶠ u in 𝓝 (0 : (fderiv ℝ g x).ker), g (φ u) = g x :=
      (Continuous.prodMk_right (g x)).continuousAt.eventually (hd.map_implicitFunction_eq hr)
    have h₂ : ∀ᶠ u in 𝓝 (0 : (fderiv ℝ g x).ker), φ u ∈ A := by
      filter_upwards [h₁, hφ.continuousAt.eventually (hφ₀.symm ▸ hA)] with u hu hu'
      exact hu'.2 (hu.trans hx)
    have hv' : (⟨v, hv⟩ : (fderiv ℝ g x).ker) ∈ tangentConeAt ℝ {u | φ u ∈ A} 0 := by
      rw [tangentConeAt_of_mem_nhds h₂]
      trivial
    have h := hφ.hasFDerivWithinAt.mapsTo_tangent_cone hv'
    rw [hφ₀] at h
    exact tangentConeAt_mono (image_subset_iff.2 fun u hu ↦ hu) h

section Normal

open AngularForm ContinuousLinearMap

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {A : V →L[ℝ] W}

/-- The adjoint of a surjective map is injective. -/
theorem adjointCLM_mem_immersive (hA : Surjective A) : adjointCLM A ∈ immersive :=
  mem_immersive_of_injective ((injective_iff_map_eq_zero _).2 fun c hc ↦ by
    obtain ⟨v, rfl⟩ := hA c
    have h : ⟪adjoint A (A v), v⟫ = 0 := by
      rw [← adjointCLM_apply, hc, inner_zero_left]
    rw [adjoint_inner_left] at h
    exact inner_self_eq_zero.1 h)

/-- The values of the adjoint are orthogonal to the kernel. -/
theorem adjointCLM_mem_orthogonal (c : W) : adjointCLM A c ∈ A.kerᗮ := fun v hv ↦ by
  rw [adjointCLM_apply, adjoint_inner_right, show A v = 0 from hv, inner_zero_left]

/-- The vectors orthogonal to the kernel of a surjective map are values of the adjoint. -/
theorem adjointCLM_leftInv (hA : Surjective A) {v : V} (hv : v ∈ A.kerᗮ) :
    adjointCLM A (leftInv (adjointCLM A) v) = v := by
  have h := inner_sub_rangeProj (adjointCLM_mem_immersive hA) v
  have hk : v - rangeProj (adjointCLM A) v ∈ A.ker := by
    have h₁ := h (A (v - rangeProj (adjointCLM A) v))
    rw [adjointCLM_apply, adjoint_inner_right] at h₁
    exact inner_self_eq_zero.1 h₁
  have h' : v - rangeProj (adjointCLM A) v ∈ A.kerᗮ :=
    A.kerᗮ.sub_mem hv (adjointCLM_mem_orthogonal _)
  exact (sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 (h' _ hk))).symm

variable {g : V → W} {O : Set V}

/-- A point displaced by a combination of the gradients of the components of `g` there. -/
def shift (g : V → W) (q : W × V) : V := q.2 + adjointCLM (fderiv ℝ g q.2) q.1

/-- The displaced points depend smoothly on the point and the displacement. -/
theorem contDiffOn_shift (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O) :
    ContDiffOn ℝ ∞ (shift g) (Prod.snd ⁻¹' O) :=
  contDiffOn_snd.add ((adjointCLM.contDiff.comp_contDiffOn
    ((hg.fderiv_of_isOpen hO (by simp)).comp contDiffOn_snd fun _ h ↦ h)).clm_apply contDiffOn_fst)

/-- The coefficients of the part of `e - w` normal to the level set of `g` through `w`. -/
def coeff (g : V → W) (w e : V) : W := leftInv (adjointCLM (fderiv ℝ g w)) (e - w)

/-- A point in normal direction is displaced by its coefficients. -/
theorem shift_coeff {w e : V} (hs : Surjective (fderiv ℝ g w))
    (h : e - w ∈ (fderiv ℝ g w).kerᗮ) : shift g (coeff g w e, w) = e := by
  rw [shift, coeff, adjointCLM_leftInv hs h, add_sub_cancel]

/-- The coefficients are continuous at a pair of equal points, and vanish there. -/
theorem tendsto_coeff (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O) {w : V} (hw : w ∈ O)
    (hs : Surjective (fderiv ℝ g w)) :
    Tendsto (fun q : V × V ↦ (coeff g q.1 q.2, q.1)) (𝓝 (w, w)) (𝓝 (0, w)) := by
  have h₁ : ContinuousAt (fderiv ℝ g) w :=
    (hg.continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt (hO.mem_nhds hw)
  have h₂ : ContinuousAt (fun w ↦ adjointCLM (fderiv ℝ g w)) w :=
    adjointCLM.continuous.continuousAt.comp h₁
  have h₃ : ContinuousAt (leftInv (E := W) (V := V)) (adjointCLM (fderiv ℝ g w)) :=
    contDiffOn_leftInv.continuousOn.continuousAt
      (isOpen_immersive.mem_nhds (adjointCLM_mem_immersive hs))
  have h₄ : ContinuousAt (fun w ↦ leftInv (adjointCLM (fderiv ℝ g w))) w :=
    ContinuousAt.comp (f := fun w ↦ adjointCLM (fderiv ℝ g w)) h₃ h₂
  have h₅ : ContinuousAt (fun q : V × V ↦ leftInv (adjointCLM (fderiv ℝ g q.1))) (w, w) :=
    ContinuousAt.comp (f := Prod.fst) (g := fun w ↦ leftInv (adjointCLM (fderiv ℝ g w))) h₄
      continuousAt_fst
  have h₆ : ContinuousAt (fun q : V × V ↦ (coeff g q.1 q.2, q.1)) (w, w) :=
    (h₅.clm_apply (continuousAt_snd.sub continuousAt_fst)).prodMk continuousAt_fst
  have h := h₆.tendsto
  rwa [show coeff g w w = 0 by rw [coeff, sub_self, map_zero]] at h

/-- At a point of a regular level set the value of the function and the displaced point are
coordinates for the displacement and the point. -/
theorem exists_hasFDerivAt_shift (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O) {w : V} (hw : w ∈ O)
    (hs : Surjective (fderiv ℝ g w)) : ∃ D : (W × V) ≃L[ℝ] W × V,
      HasFDerivAt (fun q : W × V ↦ (g q.2, shift g q)) (D : W × V →L[ℝ] W × V) (0, w) := by
  set A := fderiv ℝ g w
  let D : W × V →L[ℝ] W × V :=
    (A.comp (snd ℝ W V)).prod (snd ℝ W V + (adjointCLM A).comp (fst ℝ W V))
  have hD : Injective D := (injective_iff_map_eq_zero _).2 fun q hq ↦ by
    have h₁ : q.2 ∈ A.ker := congrArg Prod.fst hq
    have h₂ : q.2 + adjointCLM A q.1 = 0 := congrArg Prod.snd hq
    have h₃ : q.2 = 0 := by
      have h : ⟪q.2, q.2 + adjointCLM A q.1⟫ = 0 := by rw [h₂, inner_zero_right]
      rw [inner_add_right, adjointCLM_mem_orthogonal _ _ h₁, add_zero] at h
      exact inner_self_eq_zero.1 h
    rw [h₃, zero_add] at h₂
    exact Prod.ext (injective_of_mem_immersive (adjointCLM_mem_immersive hs)
      (h₂.trans (map_zero _).symm)) h₃
  have hgd : HasFDerivAt g A w := ((hg.contDiffAt (hO.mem_nhds hw)).differentiableAt
    (by simp)).hasFDerivAt
  have hc : DifferentiableAt ℝ (fun q : W × V ↦ adjointCLM (fderiv ℝ g q.2)) (0, w) :=
    adjointCLM.differentiableAt.comp (0, w) (DifferentiableAt.comp (g := fderiv ℝ g) (0, w)
      (((hg.fderiv_of_isOpen (m := ∞) hO (by simp)).contDiffAt (hO.mem_nhds hw)).differentiableAt
        (by simp)) differentiableAt_snd)
  refine ⟨(LinearEquiv.ofInjectiveEndo D.toLinearMap hD).toContinuousLinearEquiv, ?_⟩
  refine ((hgd.comp (0, w) hasFDerivAt_snd).prodMk
    (hasFDerivAt_snd.add (hc.hasFDerivAt.clm_apply hasFDerivAt_fst))).congr_fderiv ?_
  ext q <;> simp [D, A]

/-- **Feet of perpendiculars.** Near a point of a regular level set every point lies in normal
direction from exactly one near point of the level set, which depends smoothly on it. -/
theorem exists_foot (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O)
    (hs : ∀ w ∈ O, Surjective (fderiv ℝ g w)) {w₀ : V} (hw₀ : w₀ ∈ O) (h₀ : g w₀ = 0) :
    ∃ (B : Set V) (ζ : V → V), IsOpen B ∧ w₀ ∈ B ∧ B ⊆ O ∧ ContDiffOn ℝ ∞ ζ B ∧
      (∀ e ∈ B, ζ e ∈ O ∧ g (ζ e) = 0 ∧ e - ζ e ∈ (fderiv ℝ g (ζ e)).kerᗮ) ∧
      ∀ w ∈ B, g w = 0 → ∀ e ∈ B, e - w ∈ (fderiv ℝ g w).kerᗮ → w = ζ e := by
  let Θ : W × V → W × V := fun q ↦ (g q.2, shift g q)
  have hΘ : ContDiffOn ℝ ∞ Θ (Prod.snd ⁻¹' O) :=
    (hg.comp contDiffOn_snd fun _ h ↦ h).prodMk (contDiffOn_shift hO hg)
  obtain ⟨D, hD⟩ := exists_hasFDerivAt_shift hO hg hw₀ (hs _ hw₀)
  obtain ⟨Γ, hΓ, hΓO, hΓΘ, -, hΓs⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn
    (hO.preimage continuous_snd) (a := (0, w₀)) hw₀ hΘ hD
  have h₁ : (0, w₀) ∈ Γ.target := by
    have h := Γ.map_source hΓ
    rwa [hΓΘ, show Θ (0, w₀) = (0, w₀) by simp [Θ, shift, h₀]] at h
  have hi : Continuous fun e : V ↦ ((0 : W), e) := by fun_prop
  obtain ⟨u, v, hu, hwu, hv, hwv, huv⟩ := mem_nhds_prod_iff'.1
    ((tendsto_coeff hO hg hw₀ (hs _ hw₀)).eventually (Γ.open_source.mem_nhds hΓ))
  refine ⟨(fun e ↦ ((0 : W), e)) ⁻¹' Γ.target ∩ O ∩ (u ∩ v), fun e ↦ (Γ.symm (0, e)).2,
    ((Γ.open_target.preimage hi).inter hO).inter (hu.inter hv), ⟨⟨h₁, hw₀⟩, hwu, hwv⟩,
    fun e he ↦ he.1.2, ?_, fun e he ↦ ?_, fun w hw hgw e he hn ↦ ?_⟩
  · exact contDiff_snd.comp_contDiffOn
      (hΓs.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun e he ↦ he.1.1)
  · have h : Θ (Γ.symm (0, e)) = (0, e) := by rw [← hΓΘ, Γ.right_inv he.1.1]
    refine ⟨hΓO (Γ.map_target he.1.1), congrArg Prod.fst h, ?_⟩
    have h₂ : e - (Γ.symm (0, e)).2 = _ := sub_eq_of_eq_add' (congrArg Prod.snd h).symm
    exact h₂ ▸ adjointCLM_mem_orthogonal _
  · have h : Γ (coeff g w e, w) = (0, e) := by
      rw [hΓΘ]
      exact Prod.ext hgw (shift_coeff (hs w hw.1.2) hn)
    show w = (Γ.symm (0, e)).2
    have hm : (w, e) ∈ u ×ˢ v := ⟨hw.2.1, he.2.2⟩
    rw [← h, Γ.left_inv (huv hm)]

end Normal

end FurtherTheorems.TopologicalCobordism
