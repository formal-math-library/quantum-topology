/-
Coordinates about a disc transverse to the Reeb field.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxMeasure
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxCoordinates
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Densities
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Leaves
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Positivity

/-!
# Cylinders through the points of a disc

The cylinders over the trajectories of the Reeb flow through the points of a holomorphic disc are
coordinates near each point at which the disc is transverse to them.

## Main definitions

* `EmbeddedContact.leafBox ϕ φ`: the map to the cylinders through the points of the disc `φ`.

## Main results

* `EmbeddedContact.injective_boxDeriv_leafBox`: where the map is immersed.
* `EmbeddedContact.intersectionSign_leafMap`: the disc meets the cylinders with the sign one.
* `EmbeddedContact.exists_leafBox`: coordinates in which the disc is a plane.
-/

open Complex Filter Manifold Manifold3 Metric Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The cylinders over the trajectories through the points of a disc. -/
def leafBox (ϕ : ℝ → M → M) (φ : ℂ → ℝ × M) (p : ℂ × ℂ) : ℝ × M := leafMap ϕ (φ p.1) p.2

variable [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {X : M → ℝ × Space →L[ℝ] ℝ × Space} {ϕ : ℝ → M → M}
  (hϕ : IsReebFlow α ϕ) {φ : ℂ → ℝ × M} {U : Set ℂ}
  (hφ : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ φ U)
include hϕ hφ

theorem contMDiffOn_leafBox :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (leafBox ϕ φ) (U ×ˢ univ) := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun p : ℂ × ℂ => φ p.1) (U ×ˢ univ) :=
    hφ.comp contDiff_fst.contMDiff.contMDiffOn fun p hp => hp.1
  have h2 : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ (fun p : ℂ × ℂ => p.2.re) (U ×ˢ univ) :=
    (reCLM.contDiff.comp contDiff_snd).contMDiff.contMDiffOn
  have h3 : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ (fun p : ℂ × ℂ => p.2.im) (U ×ˢ univ) :=
    (imCLM.contDiff.comp contDiff_snd).contMDiff.contMDiffOn
  exact ((contMDiff_fst.comp_contMDiffOn h1).add h2).prodMk
    (hϕ.1.comp_contMDiffOn (h3.prodMk (contMDiff_snd.comp_contMDiffOn h1)))

/-- The differential along the cylinders. -/
theorem boxDeriv_leafBox_right (hU : IsOpen U) {p : ℂ × ℂ} (hp : p.1 ∈ U) (v : ℂ) :
    boxDeriv (leafBox ϕ φ) p (0, v) = curveDeriv (planeMap ∅ (leafMap ϕ (φ p.1))) p.2 v := by
  have h1 := curveDeriv_planeMap_comp (hU.prod isOpen_univ) (contMDiffOn_leafBox hϕ hφ)
    (F := fun z => (p.1, z)) (z := p.2) ⟨hp, mem_univ _⟩
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2).differentiableAt
  rw [(hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2).fderiv] at h1
  exact (congrArg (fun L : ℂ →L[ℝ] ℝ × Space => L v) h1).symm

/-- The differential along the disc. -/
theorem boxDeriv_leafBox_left (hU : IsOpen U) {w : ℂ} (hw : w ∈ U) (v : ℂ) :
    boxDeriv (leafBox ϕ φ) (w, 0) (v, 0) = curveDeriv (planeMap ∅ φ) w v := by
  have h1 := curveDeriv_planeMap_comp (hU.prod isOpen_univ) (contMDiffOn_leafBox hϕ hφ)
    (F := fun w => (w, 0)) (z := w) ⟨hw, mem_univ _⟩
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) w (0 : ℂ)).differentiableAt
  rw [(hasFDerivAt_prodMk_left (𝕜 := ℝ) w (0 : ℂ)).fderiv] at h1
  have h2 : leafBox ϕ φ ∘ (fun w => (w, 0)) = φ := funext fun w => leafMap_zero hϕ _
  rw [h2] at h1
  exact (congrArg (fun L : ℂ →L[ℝ] ℝ × Space => L v) h1).symm

/-- **The coordinates are immersed** where the disc is transverse to the Reeb field. -/
theorem injective_boxDeriv_leafBox (hU : IsOpen U) {w : ℂ} (hw : w ∈ U)
    (h : tamingDensity α 0 1 φ w ≠ 0) : Function.Injective (boxDeriv (leafBox ϕ φ) (w, 0)) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  let B : ℂ →L[ℝ] ℝ × Space := curveDeriv (planeMap ∅ φ) w
  obtain ⟨R, hR, h1⟩ := exists_curveDeriv_leafMap hϕ (φ w) 0
  rw [zero_im, hϕ.2.1] at hR
  have h2 : B u.1 = -(u.2.re, u.2.im • R) := by
    refine eq_neg_of_add_eq_zero_left (Eq.trans ?_ hu)
    have h2 : u = (u.1, 0) + (0, u.2) := by simp
    conv_rhs => rw [h2]
    rw [map_add, boxDeriv_leafBox_left hϕ hφ hU hw,
      boxDeriv_leafBox_right hϕ hφ hU (p := (w, 0)) hw, h1]
  by_cases h0 : u.1 = 0
  · rw [h0, map_zero, eq_comm, neg_eq_zero] at h2
    have h3 : u.2.im • R = 0 := congrArg Prod.snd h2
    have h4 := congrArg (Reeb.linearForm (α (φ w).2)) h3
    rw [map_smul, map_zero, show Reeb.linearForm (α (φ w).2) R = 1 from hR.1, smul_eq_mul,
      mul_one] at h4
    exact Prod.ext h0 (Complex.ext (congrArg Prod.fst h2) h4)
  · have h3 (v : ℂ) : B v = v.re • B 1 + v.im • B I := by
      rw [← map_smul, ← map_smul, ← map_add]
      exact congrArg B (Complex.ext (by simp) (by simp))
    have h4 := tamingForm_smul_add_smul (α := α) 0 1 (φ w).2 (B 1) (B I) u.1.re u.1.im
      (I * u.1).re (I * u.1).im
    let η : Space [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) α (φ w).2
    have h5 : η ![-(u.2.im • R), (B (I * u.1)).2] = 0 := by
      rw [← Reeb.bilinearForm_apply, ← neg_smul, map_smul, smul_apply, Reeb.bilinearForm_apply]
      exact (congrArg (-u.2.im • ·) (hR.2 _)).trans (smul_zero _)
    have h6 : tamingForm α 0 1 (φ w).2 (B u.1) (B (I * u.1)) = 0 := by
      rw [h2, tamingForm, zero_mul, zero_add, one_mul]
      exact h5
    rw [← h3, ← h3, h6, I_mul_im, I_mul_re, mul_neg, sub_neg_eq_add, ← normSq_apply] at h4
    exact (h ((mul_eq_zero.1 h4.symm).resolve_left (normSq_pos.2 h0).ne')).elim

/-- **The sign** of the intersection of the disc with the cylinder over a trajectory. -/
theorem intersectionSign_leafMap (hα : IsContactForm o α) (hX : IsTamedStructure α X)
    (hφX : IsHolomorphicMap X U φ) (hU : IsOpen U) {w : ℂ} (hw : w ∈ U)
    (hi : Function.Injective (boxDeriv (leafBox ϕ φ) (w, 0))) :
    intersectionSign α φ (leafMap ϕ (φ w)) w 0 = 1 := by
  let L := boxDeriv (leafBox ϕ φ) (w, 0)
  have h1 (v : ℂ) : L (v, 0) = pairDeriv φ w v := boxDeriv_leafBox_left hϕ hφ hU hw v
  have h2 (v : ℂ) : L (0, v) = pairDeriv (leafMap ϕ (φ w)) 0 v :=
    boxDeriv_leafBox_right hϕ hφ hU (p := (w, 0)) hw v
  have h3 : pairDeriv φ w I = X (φ w).2 (pairDeriv φ w 1) := by
    have h3 := hφX.2 w hw 1
    rwa [mul_one] at h3
  have h4 : pairDeriv (leafMap ϕ (φ w)) 0 I = X (φ w).2 (pairDeriv (leafMap ϕ (φ w)) 0 1) := by
    have h4 := (isHolomorphicMap_leafMap hα hX hϕ (φ w)).2 0 (mem_univ _) 1
    rwa [mul_one, leafMap_zero hϕ] at h4
  have h5 := hX.volume_pos (φ w).2 (u := pairDeriv φ w 1) (v := pairDeriv (leafMap ϕ (φ w)) 0 1)
    (fun h => ?_) fun a b h => ?_
  · rw [intersectionSign, h3, h4, sign_pos h5]
    rfl
  · rw [← h1] at h
    exact one_ne_zero (congrArg Prod.fst (hi (h.trans (map_zero L).symm)))
  · rw [← h3, ← h1, ← h1, ← h2, ← map_smul, ← map_smul, ← map_add] at h
    exact one_ne_zero ((congrArg Prod.snd (hi h)).trans (by simp))

/-- **Coordinates in which the disc is a plane**, if the support of a curve near the centre of the
disc is the disc. -/
theorem exists_leafBox [T2Space M] (hU : IsOpen U) (h0 : 0 ∈ U)
    (hi : Function.Injective (boxDeriv (leafBox ϕ φ) 0)) {m : ℝ × M → ℕ}
    (hm : ∀ V ∈ 𝓝 (0 : ℂ), ∀ᶠ q in 𝓝 (φ 0), m q ≠ 0 → ∃ z ∈ V, φ z = q)
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ) :
    ∃ r > 0, InjOn (leafBox ϕ φ) (closedBall 0 r) ∧ ∀ p ∈ closedBall (0 : ℂ × ℂ) r, p.1 ∈ U ∧
      Function.Injective (boxDeriv (leafBox ϕ φ) p) ∧ (m (leafBox ϕ φ p) ≠ 0 → p.2 = 0) := by
  have hF := contMDiffOn_leafBox hϕ hφ
  have hW : U ×ˢ univ ∈ 𝓝 (0 : ℂ × ℂ) := (hU.prod isOpen_univ).mem_nhds ⟨h0, mem_univ _⟩
  have hF0 : leafBox ϕ φ 0 = φ 0 := leafMap_zero hϕ _
  obtain ⟨⟨Ψ, -, hΨ⟩, -⟩ := exists_leftInverse_and_map_nhds (hF.contMDiffAt hW) hi
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff_ball.1 (hΨ.and
    ((((continuousOn_det_boxMatrix he (hU.prod isOpen_univ) hF).continuousAt hW).eventually_ne
      (isUnit_det_boxMatrix he hi).ne_zero).and hW))
  obtain ⟨r, hr, h2⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (((hF.contMDiffAt hW).continuousAt.eventually (hF0 ▸ hm _ (ball_mem_nhds 0 hδ))).and
      (ball_mem_nhds 0 hδ))
  refine ⟨r, hr, fun p hp q hq hpq => ?_, fun p hp => ⟨(h1 p (h2 hp).2).2.2.1,
    injective_boxDeriv_of_det_ne_zero he (h1 p (h2 hp).2).2.1, fun hp0 => ?_⟩⟩
  · exact (h1 p (h2 hp).2).1.symm.trans ((congrArg Ψ hpq).trans (h1 q (h2 hq).2).1)
  · obtain ⟨z, hz, hzp⟩ := (h2 hp).1 hp0
    have h3 : leafBox ϕ φ (z, 0) = leafBox ϕ φ p := (leafMap_zero hϕ _).trans hzp
    have h4 : ((z, 0) : ℂ × ℂ) ∈ ball 0 δ := by simpa using hz
    exact congrArg Prod.snd ((h1 p (h2 hp).2).1.symm.trans ((congrArg Ψ h3.symm).trans (h1 _ h4).1))

end EmbeddedContact
