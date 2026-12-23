/-
Winding frames carried by diffeomorphisms that preserve orientation.
-/
import Canon.Lemmas.FloerAnalysis.SURG.FarTransport
import Canon.Lemmas.FloerAnalysis.SURG.PositiveJacobian
import Canon.Lemmas.FloerAnalysis.SURG.WindingFrame
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Surface.DiscType
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Winding frames on a diffeomorphic surface

A winding frame is smooth and oriented data on a surface.  A diffeomorphism with positive Jacobian
to another Riemann surface carries it to a winding frame there, circle by circle.

## Main definitions

* `FloerAnalysis.Surgery.WindingFrame.transport`: the frame carried along.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.core_transport`: its upper circles.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer Manifold3
open FloerAnalysis.Isotopy (IsBand)

noncomputable section

namespace FloerAnalysis.Surgery

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']

variable [RiemannSurface S] [RiemannSurface S'] (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')

omit [RiemannSurface S] [RiemannSurface S'] in
/-- A band carried along. -/
theorem isBand_diffeomorph_comp {G : ℝ × ℝ → S} (hG : IsBand G) : IsBand (e ∘ G) where
  contMDiff := e.contMDiff.comp hG.contMDiff
  periodic s t := congrArg e (hG.periodic s t)
  isLocalDiffeomorphAt p hp := (hG.isLocalDiffeomorphAt p hp).comp _ _ (e.isLocalDiffeomorph _)
  injective p q hp hq h := hG.injective p q hp hq (e.injective h)

omit [RiemannSurface S] [RiemannSurface S'] in
/-- A graph in a band carried along. -/
theorem diffeomorph_comp_graphCircle (G : ℝ × ℝ → S) (h : ℝ → ℝ) :
    ⇑e ∘ graphCircle G h = graphCircle (e ∘ G) h :=
  rfl

namespace WindingFrame

variable {d : ℕ} (F : WindingFrame S d)
  (hpos : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det)

/-- The frame carried to `S'`. -/
def transport : WindingFrame S' d where
  lower i := e ∘ F.lower i
  band j := e ∘ F.band j
  μ := F.μ
  long := e ∘ F.long
  level := F.level
  s₀ := F.s₀
  map := F.map.comp ⟨e.symm, e.symm.continuous⟩
  isOfType := F.isOfType.of_homeomorph e.toHomeomorph
  lower_isSmoothEmbedding i := (F.lower_isSmoothEmbedding i).diffeomorph_comp e
  lower_disjoint i j hij := by
    simp only [onFun, comp_apply, range_comp]
    exact (disjoint_image_iff e.injective).2 (F.lower_disjoint hij)
  isBand j := isBand_diffeomorph_comp e (F.isBand j)
  band_pos j p hp := by
    rw [mfderiv_comp p (e.mdifferentiable (by simp) _)
      ((F.isBand j).contMDiff.mdifferentiableAt (by simp))]
    set A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (F.band j p)
    set B : ℝ × ℝ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (F.band j) p
    show 0 < signedArea (A (B (1, 0))) (A (B (0, 1)))
    have h := MOV.im_conj_mul_apply A (B (1, 0)) (B (0, 1))
    have e1 : ∀ u v : ℂ, signedArea u v = ((starRingEnd ℂ) u * v).im := fun u v => by
      simp [signedArea, Complex.mul_im]
      ring
    rw [e1, h, ← e1]
    exact mul_pos (hpos _) (F.band_pos j p hp)
  band_disjoint i j p q hp hq h := F.band_disjoint i j p q hp hq (e.injective h)
  isRadial j := ⟨fun i => (F.lower_isSmoothEmbedding i).diffeomorph_comp e, fun i p hp => by
    simp only [comp_apply, range_comp]
    exact (Injective.mem_set_image (f := ⇑e) e.injective).trans ((F.isRadial j).mem_iff i p hp), (F.isRadial j).discrete⟩
  zero_notMem := F.zero_notMem
  radius_notMem := F.radius_notMem
  isRadius := ⟨F.isRadius.isSmoothEmbedding.diffeomorph_comp e,
    fun θ hθ => congrArg e (F.isRadius.apply_exp θ hθ),
    fun u p hp h => F.isRadius.eq_exp u p hp (e.injective h)⟩
  long_notMem_band j p u hj hp h := F.long_notMem_band j p u hj hp (e.injective h)
  long_transverse i s t h := by
    rw [MOV.velocity_comp (F.lower_isSmoothEmbedding i).contMDiff e.contMDiff,
      MOV.velocity_comp F.isRadius.isSmoothEmbedding.contMDiff e.contMDiff,
      ← (e.injective h : F.lower i s = F.long t)]
    exact (MOV.im_conj_mul_apply (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (F.lower i s) : ℂ →L[ℝ] ℂ)
      (velocity (F.lower i) s) (velocity F.long t)).trans_ne
        (mul_ne_zero (MOV.det_mfderiv_ne_zero e _) (F.long_transverse i s t (e.injective h)))
  lower_isPreconnected := by
    rw [HS.circleSet_diffeomorph_comp, ← image_compl_eq (f := ⇑e) e.bijective]
    exact F.lower_isPreconnected.image _ e.continuous.continuousOn
  core_isPreconnected := by
    simp only [← diffeomorph_comp_graphCircle]
    rw [HS.circleSet_diffeomorph_comp, ← image_compl_eq (f := ⇑e) e.bijective]
    exact F.core_isPreconnected.image _ e.continuous.continuousOn
  long_isPreconnected := by
    have hup : update (fun j => graphCircle (e ∘ F.band j) translateHeight) F.μ (e ∘ F.long) =
        fun j => e ∘ update (fun j => graphCircle (F.band j) translateHeight) F.μ F.long j :=
      funext fun j => by
        by_cases hj : j = F.μ
        · subst hj
          simp
        · simp [update_of_ne hj, diffeomorph_comp_graphCircle]
    rw [hup, HS.circleSet_diffeomorph_comp, ← image_compl_eq (f := ⇑e) e.bijective]
    exact F.long_isPreconnected.image _ e.continuous.continuousOn
  map_lower i u := by
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, comp_apply, e.symm_apply_apply]
    exact F.map_lower i u
  degree_core j H hH := by
    refine F.degree_core j H ⟨hH.1, fun θ => ?_⟩
    rw [hH.2 θ, ← diffeomorph_comp_graphCircle]
    simp
  degree_long H hH := by
    refine F.degree_long H ⟨hH.1, fun θ => ?_⟩
    rw [hH.2 θ]
    simp

/-- The upper circles of the frame carried along are the images of those of the frame. -/
theorem core_transport : (F.transport e hpos).core = fun j => e ∘ F.core j :=
  rfl

end WindingFrame

end FloerAnalysis.Surgery

end
