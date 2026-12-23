/-
The fingers of a finger push on a capped diagram.
-/
import Canon.Lemmas.FloerApplications.Based.Sutured.Capping
import Canon.Lemmas.FloerApplications.Based.Sutured.NotTaut.TailPolygon
import Canon.Lemmas.Sutured.NotTaut.FingerSystem

/-!
# Fingers on a capped diagram

A holomorphic map of surfaces keeps discs, so where the closed fingers of a finger push lie in the
part of the surface inside the capped surface, each is a finger picture on the capped diagram.

## Main results

* `FarFloer.Based.isDisc_map_comp`: discs on the capped surface.
* `FarFloer.Based.isFingerPicture_map_chart`: the picture.
* `FarFloer.Based.indicator_image_eq_extend`: the indicator of an image is the extension.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer FloerAnalysis Sutured
open Manifold3 (circleSet)

noncomputable section

namespace FarFloer.Based

/-- An endomorphism of the plane over the reals that commutes with `i` and is injective has
positive determinant. -/
theorem det_pos_of_map_I_mul {L : ℂ →L[ℝ] ℂ} (hI : ∀ v, L (Complex.I * v) = Complex.I * L v)
    (hinj : Injective L) : 0 < L.det := by
  have h : L = (ContinuousLinearMap.toSpanSingleton ℂ (L 1)).restrictScalars ℝ :=
    ContinuousLinearMap.ext fun z => by
      conv_lhs => rw [← Complex.re_add_im z, mul_comm (z.im : ℂ) Complex.I]
      rw [map_add, hI, ← mul_one (z.re : ℂ), ← mul_one (z.im : ℂ), ← Complex.real_smul,
        ← Complex.real_smul, map_smul, map_smul]
      conv_rhs =>
        rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
          ← Complex.re_add_im z]
      simp only [Complex.real_smul, smul_eq_mul]
      ring
  have hd : ((ContinuousLinearMap.toSpanSingleton ℂ (L 1)).restrictScalars ℝ).det =
      Complex.normSq (L 1) := by
    rw [← Algebra.norm_complex_apply, Algebra.norm_apply]
    exact congrArg LinearMap.det (LinearMap.ext fun z => by simp [mul_comm])
  rw [h, hd]
  exact Complex.normSq_pos.2 fun h0 => zero_ne_one (hinj ((map_zero L).trans h0.symm))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {E : BalancedDiagram γ} {K : Set E.Surface} (C : E.Capping K)

/-- A disc in the part of the surface inside the capped surface is a disc there. -/
theorem isDisc_map_comp {ψ : ℂ → E.Surface} {O : Set ℂ} (h : BP.IsDisc ψ O)
    (hO : MapsTo ψ O C.map.source) : BP.IsDisc (C.map ∘ ψ) O where
  isOpen := h.isOpen
  contMDiffOn := C.isCapOff.contMDiffOn.1.comp h.contMDiffOn hO
  injOn := C.map.injOn.comp h.injOn hO
  det_pos z hz := by
    have : Nonempty E.Surface := ⟨ψ z⟩
    have hs := hO hz
    obtain ⟨he, hes⟩ := C.contMDiffOn_omega
    rw [mfderiv_comp z ((C.isCapOff.contMDiffOn.1.contMDiffAt
      (C.map.open_source.mem_nhds hs)).mdifferentiableAt (by simp)) (h.mdifferentiableAt hz)]
    refine (mul_pos ?_ (h.det_pos z hz)).trans_eq (BP.det_comp _ _).symm
    exact det_pos_of_map_I_mul (fun v => Stab.mfderiv_mul_I C.map he hs v)
      (Stab.bijective_mfderiv C.map he hes hs).1

/-- The indicator of the image of a part of the domain is the extension of its indicator. -/
theorem indicator_image_eq_extend {s : Set E.Surface} (hs : s ⊆ C.map.source) :
    ((C.map '' s).indicator 1 : C.Closed → ℤ) = C.extend (s.indicator 1) := by
  classical
  funext y
  by_cases hy : y ∈ C.map.target
  · rw [← C.map.right_inv hy, C.extend_map _ (C.map.map_target hy)]
    by_cases hm : C.map.symm y ∈ s
    · rw [indicator_of_mem hm, indicator_of_mem (mem_image_of_mem _ hm)]
      rfl
    · rw [indicator_of_notMem hm, indicator_of_notMem]
      rintro ⟨p, hp, he⟩
      exact hm (C.map.injOn (hs hp) (C.map.map_target hy) he ▸ hp)
  · rw [C.extend_of_notMem _ hy, indicator_of_notMem]
    exact fun ⟨p, hp, he⟩ => hy (he ▸ C.map.map_source (hs hp))

/-- The image of a point of the domain is on the image of a family of circles exactly when the
point is on the family. -/
theorem map_mem_circleSet_comp_iff {c : Fin E.size → Circle → E.Surface}
    (hc : ∀ i, range (c i) ⊆ C.map.source) {p : E.Surface} (hp : p ∈ C.map.source) :
    C.map p ∈ circleSet (fun i => C.map ∘ c i) ↔ p ∈ circleSet c := by
  simp only [circleSet, mem_iUnion, range_comp]
  exact ⟨fun ⟨i, q, hq, he⟩ => ⟨i, C.map.injOn (hc i hq) hp he ▸ hq⟩,
    fun ⟨i, hi⟩ => ⟨i, mem_image_of_mem _ hi⟩⟩

variable {Pl Pu : Finset (Fin E.size)} (F : FingerPush E Pl Pu)

/-- **A finger on the capped diagram.**  Where a closed finger lies in the domain of the capping,
its chart followed by the map is a finger picture. -/
theorem isFingerPicture_map_chart (h : 0 < E.size) (k : Fin F.count)
    (hk : F.chart k '' closedFingerStrip ⊆ C.map.source) :
    IsFingerPicture (cappedDiagram C h) (C.map ∘ F.chart k)
      (fingerBox ∩ F.chart k ⁻¹' C.map.source) (F.levels k) (F.arc k) where
  isDisc := isDisc_map_comp C ((F.isDisc k).mono
    ((F.isDisc k).contMDiffOn.continuousOn.isOpen_inter_preimage isOpen_fingerBox
      C.map.open_source) inter_subset_left) fun _ hz => hz.2
  closedStrip_subset z hz := ⟨closedStrip_subset_fingerBox hz, hk (mem_image_of_mem _ hz)⟩
  levels_subset := F.levels_subset k
  mem_lower z hz :=
    (map_mem_circleSet_comp_iff C C.lower_mem_source hz.2).trans (F.mem_lower k z hz.1)
  mem_upper z hz i := by
    refine Iff.trans ?_ (F.mem_upper k z hz.1 i)
    show C.map (F.chart k z) ∈ range (C.map ∘ E.upper i) ↔ _
    rw [range_comp]
    exact C.map.injOn.mem_image_iff (C.upper_mem_source i) hz.2

end FarFloer.Based
