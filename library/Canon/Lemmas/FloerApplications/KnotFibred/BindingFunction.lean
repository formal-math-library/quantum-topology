/-
A smooth function on the 3-sphere with zero set a given knot, from an angle on the exterior.
-/
import Canon.Lemmas.Knot.CrowellMurasugi.Fibred.AngleLift
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold.LocalRightInverse
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The binding as zero set

Let a function of modulus one on the exterior of a tube of a knot of the 3-sphere have regular
angle, also along the boundary torus, and turn once around the meridian.  Capped off in the solid
torus it becomes a smooth complex function on the sphere whose zero set is the knot, with onto
differential there and regular angle elsewhere.

## Main results

* `FarFloer.FibredDetection.exists_bindingFunction`
-/

open scoped Manifold ContDiff ComplexConjugate Topology
open Metric Set Filter Knot

noncomputable section

namespace FarFloer.FibredDetection

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- **A knot as regular zero set.**  An angle on the exterior of a tube of a knot that is regular
up to the boundary and turns once around the meridian gives a smooth complex function on the
sphere that vanishes exactly on the knot, has onto differential there and regular angle
elsewhere. -/
theorem exists_bindingFunction {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (T : Tube L) {P : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ} (hPc : ContinuousOn P T.exterior)
    (hP1 : ∀ x ∈ T.exterior, ‖P x‖ = 1)
    (hPs : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ P T.closedTubeᶜ)
    (hPreg : ∀ x ∈ T.closedTubeᶜ, ∃ v : TangentSpace (𝓡 3) x,
      (conj (P x) * mvfderiv (𝓡 3) P x v).im ≠ 0)
    (hb : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => P (T 0 (q.1, Complex.exp q.2))) {q | 0 ≤ q.2.re})
    (htan : ∀ q : ℝ × ℂ, q.2.re = 0 → ∃ v : ℝ × ℂ, v.2.re = 0 ∧
      (conj (P (T 0 (q.1, Complex.exp q.2))) * fderivWithin ℝ
        (fun q : ℝ × ℂ => P (T 0 (q.1, Complex.exp q.2))) {q | 0 ≤ q.2.re} q v).im ≠ 0)
    (hdeg : ∃ θ : ℝ → ℝ, Continuous θ ∧ θ (2 * Real.pi) = θ 0 + 2 * Real.pi ∧
      ∀ s : ℝ, P (T 0 (0, Complex.exp (s * Complex.I))) = Complex.exp (θ s * Complex.I)) :
    ∃ f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f ∧
      (∀ x, f x = 0 ↔ x ∈ L.carrier) ∧
      (∀ x, f x = 0 → Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f x)) ∧
      ∀ x, f x ≠ 0 → ∃ v : TangentSpace (𝓡 3) x,
        (conj (f x) * mvfderiv (𝓡 3) f x v).im ≠ 0 := by
  classical
  have hout : ∀ {p : ℝ × ℂ}, 1 < ‖p.2‖ → T 0 p ∈ T.closedTubeᶜ := fun {p} hp h => by
    obtain ⟨j, ⟨s, w⟩, ⟨-, hw⟩, h'⟩ := mem_iUnion.1 h
    rw [(T.injective (show T j (s, w) = T 0 (p.1, p.2) from h')).2.1] at hw
    exact (mem_closedBall_zero_iff.1 hw).not_gt hp
  obtain ⟨k, b, c, F, hb1, hbc, hFs, hFper, hF0, hFd, hFG, hFreg⟩ :=
    exists_angleCap (G := fun p => P (T 0 p)) (fun t w => by rw [T.periodic])
      (hPc.comp (T.contMDiff 0).continuous.continuousOn fun p hp => T.apply_mem_exterior_iff.2 hp)
      (fun p hp => hP1 _ (T.apply_mem_exterior_iff.2 hp))
      (contMDiffOn_iff_contDiffOn.1
        (hPs.comp (T.contMDiff_self 0).contMDiffOn fun p hp => hout hp))
      hdeg hb htan
  have hb0 : 0 < b := zero_lt_one.trans hb1
  set D := T 0 '' (univ ×ˢ closedBall (0 : ℂ) b) with hD
  have hDcl : IsClosed D := by
    have h : D = T 0 '' (Icc 0 (2 * Real.pi) ×ˢ closedBall (0 : ℂ) b) := by
      refine Subset.antisymm ?_ (image_mono (prod_mono (subset_univ _) Subset.rfl))
      rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
      obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos t 0
      rw [zero_add] at hm
      have hp : Function.Periodic (fun u => T 0 (u, w)) (2 * Real.pi) := fun u => T.periodic 0 u w
      exact ⟨(t + m • (2 * Real.pi), w), ⟨⟨hm.1, hm.2.le⟩, hw⟩, hp.zsmul m t⟩
    rw [h]
    exact ((isCompact_Icc.prod (isCompact_closedBall _ _)).image
      (T.contMDiff 0).continuous).isClosed
  have hDsub : T.closedTube ⊆ D := iUnion_subset fun i => by
    rw [Subsingleton.elim i 0]
    exact image_mono (prod_mono Subset.rfl (closedBall_subset_closedBall hb1.le))
  let f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ := fun x =>
    if h : ∃ p : ℝ × ℂ, ‖p.2‖ < c ∧ T 0 p = x then F h.choose else P x
  have hfT : ∀ p : ℝ × ℂ, ‖p.2‖ < c → f (T 0 p) = F p := fun p hp => by
    have h : ∃ q : ℝ × ℂ, ‖q.2‖ < c ∧ T 0 q = T 0 p := ⟨p, hp, rfl⟩
    simp only [f, dif_pos h]
    obtain ⟨-, he⟩ := h.choose_spec
    generalize h.choose = q at he
    obtain ⟨s, w⟩ := q
    obtain ⟨t, w'⟩ := p
    obtain ⟨-, rfl, m, hm⟩ := T.injective he
    have hp' : Function.Periodic (fun u => F (u, w)) (2 * Real.pi) := fun u => hFper u w
    have := hp'.int_mul m t
    rwa [show t + m * (2 * Real.pi) = s by linarith] at this
  have hfP : ∀ x ∉ D, f x = P x := fun x hx => by
    by_cases h : ∃ p : ℝ × ℂ, ‖p.2‖ < c ∧ T 0 p = x
    · obtain ⟨p, hp, rfl⟩ := h
      rw [hfT p hp, hFG]
      exact not_lt.1 fun hcon => hx ⟨p, ⟨mem_univ _, mem_closedBall_zero_iff.2 hcon.le⟩, rfl⟩
    · simp only [f, dif_neg h]
  have hcases : ∀ x, (∃ p : ℝ × ℂ, ‖p.2‖ < c ∧ T 0 p = x) ∨ x ∉ D := fun x => by
    refine or_iff_not_imp_right.2 fun hx => ?_
    obtain ⟨p, ⟨-, hp⟩, rfl⟩ := not_not.1 hx
    exact ⟨p, (mem_closedBall_zero_iff.1 hp).trans_lt hbc, rfl⟩
  have hevT : ∀ p : ℝ × ℂ, ‖p.2‖ < c → f ∘ T 0 =ᶠ[𝓝 p] F := fun p hp =>
    ((isOpen_lt continuous_snd.norm continuous_const).eventually_mem hp).mono fun q hq => hfT q hq
  have hevP : ∀ x ∉ D, f =ᶠ[𝓝 x] P := fun x hx =>
    (hDcl.isOpen_compl.eventually_mem hx).mono fun y hy => hfP y hy
  have hfs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f := fun x => by
    rcases hcases x with ⟨p, hp, rfl⟩ | hx
    · exact Manifold.contMDiffAt_of_comp_eventuallyEq (f' := F) (by simp)
        ((T.contMDiff_self 0) p) (T.mfderiv_self_bijective 0 p) hFs.contMDiff.contMDiffAt
        (hevT p hp)
    · exact ((hPs x fun h => hx (hDsub h)).contMDiffAt
        (T.isCompact_closedTube.isClosed.isOpen_compl.mem_nhds
          fun h => hx (hDsub h))).congr_of_eventuallyEq (hevP x hx)
  have hchain : ∀ p : ℝ × ℂ, ‖p.2‖ < c → ∀ v : ℝ × ℂ,
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f (T 0 p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p v) =
        fderiv ℝ F p v := fun p hp v => by
    have h := mfderiv_comp p (hfs.mdifferentiableAt (by simp))
      ((T.contMDiff_self 0).mdifferentiableAt (by simp))
    rw [(hevT p hp).mfderiv_eq, mfderiv_eq_fderiv] at h
    exact (congrArg (fun A : ℝ × ℂ →L[ℝ] ℂ => A v) h).symm
  refine ⟨f, hfs, fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rcases hcases x with ⟨⟨t, w⟩, hp, rfl⟩ | hxD
    · rw [hfT _ hp, hF0]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [show w = 0 from h, T.core]
        exact L.apply_mem_carrier 0 t
      · obtain ⟨i, t', ht'⟩ := Link.mem_carrier.1 h
        rw [← T.core, Subsingleton.elim i 0] at ht'
        exact (T.injective ht').2.1.symm
    · rw [hfP x hxD]
      have hxe : x ∈ T.exterior := fun h => hxD (hDsub (by rw [T.closedTube_eq]; exact Or.inl h))
      refine iff_of_false (fun h => by simpa [h] using hP1 x hxe) fun h => hxD ?_
      obtain ⟨i, t, rfl⟩ := Link.mem_carrier.1 h
      exact ⟨(t, 0), ⟨mem_univ _, mem_closedBall_self hb0.le⟩, by
        rw [T.core, Subsingleton.elim i 0]⟩
  · rcases hcases x with ⟨⟨t, w⟩, hp, rfl⟩ | hxD
    · rw [hfT _ hp, hF0] at hx
      obtain rfl : w = 0 := hx
      intro (z : ℂ)
      refine ⟨mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (t, 0)
        (0, (Complex.exp ((k * t : ℝ) * Complex.I))⁻¹ * z), ?_⟩
      rw [hchain _ hp, hFd]
      exact mul_inv_cancel_left₀ (Complex.exp_ne_zero _) z
    · rw [hfP x hxD] at hx
      have hxe : x ∈ T.exterior := fun h => hxD (hDsub (by rw [T.closedTube_eq]; exact Or.inl h))
      simpa [hx] using hP1 x hxe
  · rcases hcases x with ⟨p, hp, rfl⟩ | hxD
    · rw [hfT p hp] at hx ⊢
      obtain ⟨v, hv⟩ := hFreg p (fun h => hx ((hF0 p).2 h)) hp.le
      refine ⟨mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p v, ?_⟩
      rwa [show mvfderiv (𝓡 3) f (T 0 p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p v) =
        fderiv ℝ F p v from hchain p hp v]
    · obtain ⟨v, hv⟩ := hPreg x fun h => hxD (hDsub h)
      refine ⟨v, ?_⟩
      rw [hfP x hxD]
      have e : mvfderiv (𝓡 3) f x v = mvfderiv (𝓡 3) P x v :=
        congrArg (fun A : TangentSpace (𝓡 3) x →L[ℝ] ℂ => A v) (hevP x hxD).mfderiv_eq
      rwa [e]

end FarFloer.FibredDetection
