/-
The contact planes near a closed orbit in coordinates.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Basic
import Canon.Lemmas.EmbeddedContact.Ends.LinearisedFlow
import Canon.Lemmas.EmbeddedContact.Ends.PulledStructure
import Canon.Lemmas.EmbeddedContact.Ends.TubeLift
import Canon.Lemmas.EmbeddedContact.Index.FrameCoord
import Canon.Lemmas.EmbeddedContact.Stable.Contact
import Canon.Lemmas.Manifold.TangentExtension

/-!
# The contact planes near a closed orbit

In coordinates near a closed orbit the contact part of a vector, read in a frame that extends the
first normal direction, is a complex linear function of the vector.  On the orbit it is the normal
component, up to a positive factor.

## Main definitions

* `EmbeddedContact.tubeCoord α J ψ Ψ q`: the contact part of vectors at `q`.
* `EmbeddedContact.IsNormalPart K N`: near the orbit `N` reads the part of vectors across it.

## Main results

* `EmbeddedContact.isNormalPart_tubeCoord`: the contact part is the part across the orbit.
* `EmbeddedContact.IsFramedTube.isNormalPart`: the same in the coordinates of a framed tube.
-/

open Complex Filter Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x} {γ : ℝ → M} {T : ℝ}
  {Ψ : ℝ × ℂ → M} {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}

variable (α J ψ Ψ) in
/-- The contact part of a vector at the point with the coordinates `q`, in the frame `ψ`. -/
def tubeCoord (q : ℝ × ℂ) : ℝ × ℂ →L[ℝ] ℂ :=
  (planeCoord (E := EuclideanSpace ℝ (Fin 3)) (Manifold.extDeriv (𝓡 3) α (Ψ q)) (J (Ψ q))
    (ψ (Ψ q))).comp (Ends.modelDeriv Ψ q)

theorem tubeCoord_apply (q v : ℝ × ℂ) :
    tubeCoord α J ψ Ψ q v = frameCoord α J ψ (Ψ q) (Ends.modelDeriv Ψ q v) :=
  (frameCoord_eq ..).symm

/-- Near a closed orbit the maps `N` read the part of vectors across the orbit: they are complex
linear for the structure `K`, and on the orbit they are the normal component up to positive
factors. -/
structure IsNormalPart (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (N : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℂ) :
    Prop where
  add_one (θ : ℝ) (w : ℂ) : N (θ + 1, w) = N (θ, w)
  eventually : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ θ : ℝ, ContinuousAt N (θ, w) ∧
    ∀ X, N (θ, w) (K (θ, w) X).2 = I * N (θ, w) X.2
  exists_eq (θ : ℝ) : ∃ κ : ℝ, 0 < κ ∧ ∀ v : ℝ × ℂ, N (θ, 0) v = κ * v.2

section Plane

variable (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
include hα hJ

/-- The contact plane at a point, with the Reeb vector across it. -/
theorem isComplexPlane_reebVector (y : M) : IsComplexPlane (E := EuclideanSpace ℝ (Fin 3))
    (FarFloer.Taubes.contactCovector α y) (Manifold.extDeriv (𝓡 3) α y) (J y)
    (FarFloer.Taubes.reebVector α y) := by
  have hS := isStableStructure_of_isContactForm hα hJ
  have hA := Ends.contactCovector_apply (α := α) y
  exact ⟨finrank_euclideanSpace_fin, (hA _).trans (hS.form_field y), hS.extDeriv_field y,
    fun v => (hA _).trans (hS.form_complex y v),
    fun v hv => hS.complex_complex y v ((hA _).symm.trans hv),
    fun v hv => hS.area_pos y v ((hA _).symm.trans hv)⟩

/-- The coordinates of `a R + J v` in a frame are those of `v`, times the imaginary unit. -/
theorem frameCoord_smul_reebVector_add {y : M} (hψ : α y (fun _ => ψ y) = 0 ∧ ψ y ≠ 0) (a : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    frameCoord α J ψ y (a • FarFloer.Taubes.reebVector α y +
      (show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from J y) v) =
        I * frameCoord α J ψ y v := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := J y
  let w : EuclideanSpace ℝ (Fin 3) := ψ y
  have h := isComplexPlane_reebVector hα hJ y
  have hw := (Ends.contactCovector_apply y w).trans hψ.1
  obtain ⟨p, q, hv⟩ := h.exists_eq_add hw hψ.2 v
  have h1 : a • FarFloer.Taubes.reebVector α y + L v =
      (-q) • w + p • L w + a • FarFloer.Taubes.reebVector α y := by
    have h2 : L (FarFloer.Taubes.reebVector α y) = 0 :=
      (isStableStructure_of_isContactForm hα hJ).complex_field y
    rw [hv, map_add, map_add, map_smul, map_smul, map_smul, h2, h.structure_structure w hw]
    module
  rw [frameCoord_eq, frameCoord_eq]
  refine ((congrArg (planeCoord _ L w) h1).trans (h.planeCoord_add hw hψ.2 _ _ _)).trans ?_
  refine Eq.trans ?_ (congrArg (I * ·) ((congrArg (planeCoord _ L w) hv).trans
    (h.planeCoord_add hw hψ.2 _ _ _)).symm)
  apply Complex.ext <;> simp

/-- The coordinate of a multiple of the frame and the Reeb vector. -/
theorem frameCoord_smul_add_smul {y : M} (hψ : α y (fun _ => ψ y) = 0 ∧ ψ y ≠ 0) (κ a : ℝ) :
    frameCoord α J ψ y (κ • (show EuclideanSpace ℝ (Fin 3) from ψ y) +
      a • FarFloer.Taubes.reebVector α y) = κ := by
  have h := (isComplexPlane_reebVector hα hJ y).planeCoord_add
    ((Ends.contactCovector_apply y (ψ y)).trans hψ.1) hψ.2 κ 0 a
  rw [zero_smul, add_zero] at h
  exact (frameCoord_eq ..).trans h

end Plane

/-- **The contact part** of vectors in coordinates near a closed orbit is the part across it, in a
frame that extends the first normal direction. -/
theorem isNormalPart_tubeCoord (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) (hK : Ends.IsTubeStructure K)
    (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ)
    (h1 : ∀ θ w, Ψ (θ + 1, w) = Ψ (θ, w) ∧ Ends.modelDeriv Ψ (θ + 1, w) = Ends.modelDeriv Ψ (θ, w))
    (hb : ∀ θ : ℝ, Function.Injective (Ends.modelDeriv Ψ (θ, 0)))
    (hΨK : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ (θ : ℝ) (v : ℝ × ℝ × ℂ), ∃ a : ℝ,
      Ends.modelDeriv Ψ (θ, w) (K (θ, w) v).2 = a • FarFloer.Taubes.reebVector α (Ψ (θ, w)) +
        (show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from J (Ψ (θ, w)))
          (Ends.modelDeriv Ψ (θ, w) v.2))
    (hΨψ : ∀ θ : ℝ, ∃ κ a : ℝ, 0 < κ ∧ Ends.modelDeriv Ψ (θ, 0) (0, 1) =
      κ • (show EuclideanSpace ℝ (Fin 3) from ψ (Ψ (θ, 0))) +
        a • FarFloer.Taubes.reebVector α (Ψ (θ, 0))) : IsNormalPart K (tubeCoord α J ψ Ψ) := by
  have ho : IsOpen {q | ψ (Ψ q) ≠ 0} :=
    Manifold.isOpen_setOf_tangent_ne_zero (p := Ψ) (hψ.continuous.comp hΨ.continuous)
  -- the frame has no zeros near the orbit
  have h0 (θ : ℝ) : ψ (Ψ (θ, 0)) ≠ 0 := fun h0 => by
    obtain ⟨κ, a, -, h2⟩ := hΨψ θ
    obtain ⟨b, h3⟩ := hΨK.self_of_nhds θ (1, 0, 0)
    rw [hK.apply_height, Prod.mk_zero_zero, map_zero, map_zero, add_zero] at h3
    have h4 : (show EuclideanSpace ℝ (Fin 3) from ψ (Ψ (θ, 0))) = 0 := h0
    rw [h4, smul_zero, zero_add] at h2
    have h5 := hb θ (a₁ := b • (0, 1)) (a₂ := a • (1, 0))
      (by rw [map_smul, map_smul, h2, h3, smul_comm])
    have h6 : b = 0 := by simpa using congrArg (fun v => v.2.re) h5
    rw [h6, zero_smul, ← map_zero (Ends.modelDeriv Ψ (θ, 0))] at h3
    simpa using hb θ h3
  have hne : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ θ : ℝ, ψ (Ψ (θ, w)) ≠ 0 :=
    Ends.eventually_forall_of_periodic (fun θ => (continuous_swap.tendsto ((0 : ℂ), θ)).eventually
      (ho.mem_nhds (h0 θ))) fun w θ => congrArg (fun y => ψ y ≠ 0) (h1 θ w).1
  have hc : ContinuousOn (tubeCoord α J ψ Ψ) {q | ψ (Ψ q) ≠ 0} := by
    refine continuousOn_clm_apply.2 fun v q hq => ?_
    simp only [tubeCoord_apply]
    refine continuousWithinAt_frameCoord hα hJ
      (hψ.continuous.comp hΨ.continuous).continuousWithinAt ?_ ⟨hψα _, hq⟩
    exact ((hΨ.continuous_tangentMap (by simp)).comp
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℂ)).symm.continuous.comp
        (continuous_id.prodMk (continuous_const (y := v))))).continuousWithinAt
  have he : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ θ : ℝ, ContinuousAt (tubeCoord α J ψ Ψ) (θ, w) ∧
      ∀ X, tubeCoord α J ψ Ψ (θ, w) (K (θ, w) X).2 = I * tubeCoord α J ψ Ψ (θ, w) X.2 := by
    filter_upwards [hne, hΨK] with w h0 h1 θ
    refine ⟨hc.continuousAt (ho.mem_nhds (h0 θ)), fun X => ?_⟩
    obtain ⟨a, ha⟩ := h1 θ X
    rw [tubeCoord_apply, tubeCoord_apply, ha]
    exact frameCoord_smul_reebVector_add hα hJ ⟨hψα _, h0 θ⟩ _ _
  refine ⟨fun θ w => ?_, he, fun θ => ?_⟩
  · rw [tubeCoord, (h1 θ w).1, (h1 θ w).2]
    rfl
  · obtain ⟨κ, a, hκ, hκψ⟩ := hΨψ θ
    have h := (he.self_of_nhds θ).2
    have h1 : tubeCoord α J ψ Ψ (θ, 0) (0, 1) = κ := by
      rw [tubeCoord_apply, hκψ]
      exact frameCoord_smul_add_smul hα hJ ⟨hψα _, h0 θ⟩ κ a
    have h2 : tubeCoord α J ψ Ψ (θ, 0) (0, I) = I * κ := by
      simpa [hK.apply_normal, h1] using h (0, 0, 1)
    have h3 : tubeCoord α J ψ Ψ (θ, 0) (1, 0) = 0 := by
      simpa [hK.apply_angle, Prod.mk_zero_zero, eq_comm] using h (0, 1, 0)
    refine ⟨κ, hκ, fun v => ?_⟩
    have h4 : v = v.1 • (1, 0) + (v.2.re • (0, 1) + v.2.im • (0, I)) := by ext <;> simp
    rw [h4, map_add, map_add, map_smul, map_smul, map_smul, h1, h2, h3]
    apply Complex.ext <;> simp [mul_comm]

/-- The frame has no zeros on the orbit. -/
theorem IsNormalPart.frame_ne_zero (h : IsNormalPart K (tubeCoord α J ψ Ψ)) (θ : ℝ) :
    ψ (Ψ (θ, 0)) ≠ 0 := fun h0 => by
  obtain ⟨κ, hκ, h1⟩ := h.exists_eq θ
  have h2 (η : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ)
      (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) : planeCoord η L 0 = 0 := by
    ext1 v
    rw [planeCoord_apply, η.map_coord_zero (m := ![0, L 0]) 0 rfl, div_zero, div_zero]
    rfl
  have h3 := h1 (0, 1)
  rw [tubeCoord_apply, frameCoord_eq] at h3
  have h4 := h3.symm.trans (DFunLike.congr_fun
    ((congrArg (planeCoord (E := EuclideanSpace ℝ (Fin 3)) _ _) h0).trans (h2 _ _)) _)
  rw [mul_one, zero_apply, ofReal_eq_zero] at h4
  exact hκ.ne' h4

/-- **The contact part** of vectors in the coordinates of a framed tube. -/
theorem IsFramedTube.isNormalPart (hΨ : IsFramedTube α J ψ γ T Ψ K) (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) : IsNormalPart K (tubeCoord α J ψ Ψ) := by
  have h := hΨ.isTube
  refine isNormalPart_tubeCoord hα hJ hψ hψα h.isTubeStructure h.contMDiff
    (fun θ w => ⟨h.map_add_one θ w, ContinuousLinearMap.ext fun v => congrArg Prod.snd
      (DFunLike.congr_fun (Ends.tubeDeriv_add_one (T := T) h.contMDiff h.map_add_one θ w) (0, v))⟩)
    (fun θ => (h.bijective_modelDeriv θ).1)
    (h.eventually_modelDeriv.mono fun w hw θ v => ⟨_, (hw θ v).2⟩) fun θ => ?_
  obtain ⟨κ, hκ, hκψ⟩ := hΨ.exists_smul θ
  refine ⟨κ, 0, hκ, ?_⟩
  rw [zero_smul, add_zero, h.map_zero]
  exact hκψ

end EmbeddedContact
