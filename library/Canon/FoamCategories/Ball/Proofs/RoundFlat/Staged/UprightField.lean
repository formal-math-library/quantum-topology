/-
Lifts of the time that are upright where the surface is.
-/
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.LiftedField

/-!
# Upright lifts of the time

Where a surface of space-time contains the direction of time, a field tangent to it that advances
the time at unit speed may be taken upright.

## Main results

* `FloerLinks.EventValues.exists_uprightField`.
-/

noncomputable section

open Set Canon Canon.LinkCobordism
open scoped Manifold ContDiff Topology

namespace FloerLinks.EventValues

/-- A compact set without critical points inside the open slab and a closed set of upright places
of the surface carry a field of compact support that is tangent, vanishes outside the open slab,
advances the time at unit speed on the first set and is upright on the second. -/
theorem exists_uprightField {L₀ L₁ : Canon.Link} (T : Canon.LinkCobordism L₀ L₁)
    {K A : Set SpaceTime} (hK : IsCompact K) (hKin : ∀ p ∈ K, p.2 ∈ Ioo (0 : ℝ) 1)
    (hreg : ∀ p ∈ K, ¬ T.IsCriticalPoint p) (hA : IsClosed A)
    (hAT : ∀ p ∈ A, p.2 ∈ Ioo (0 : ℝ) 1 →
      p ∈ T.carrier ∧ ((0, 1) : SpaceTime) ∈ tangentSpan T.carrier p) :
    ∃ V : SpaceTime → SpaceTime, ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
      (∀ p ∈ T.carrier, V p ∈ tangentSpan T.carrier p) ∧
      (∀ p : SpaceTime, p.2 ∉ Ioo (0 : ℝ) 1 → V p = 0) ∧ (∀ p ∈ K, (V p).2 = 1) ∧
      ∀ p ∈ A, (V p).1 = 0 := by
  obtain ⟨n, θ, hθ⟩ := T.exists_surfaceCharts
  set O : Set SpaceTime := {p | p.2 ∈ Ioo (0 : ℝ) 1}
  have hO : IsOpen O := isOpen_Ioo.preimage continuous_snd
  obtain ⟨V, hV⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, SpaceTime)
    (F := SpaceTime) (n := ⊤) (t := fun p => {v : SpaceTime |
      (p ∈ T.carrier → v ∈ tangentSpan T.carrier p) ∧ (p ∈ K → v.2 = 1) ∧
      (p.2 ∉ Ioo (0 : ℝ) 1 → v = 0) ∧ (p ∈ A → v.1 = 0)})
    (fun p v hv w hw a b _ _ hab =>
      ⟨fun h => add_mem (Submodule.smul_mem _ a (hv.1 h)) (Submodule.smul_mem _ b (hw.1 h)),
        fun h => by simp [hv.2.1 h, hw.2.1 h, hab],
        fun h => by simp [hv.2.2.1 h, hw.2.2.1 h],
        fun h => by simp [hv.2.2.2 h, hw.2.2.2 h]⟩)
    fun q => by
      by_cases hqK : q ∈ K
      swap
      · exact ⟨Kᶜ, hK.isClosed.isOpen_compl.mem_nhds hqK, fun _ => 0, contMDiffOn_const,
          fun p hp => ⟨fun _ => zero_mem _, fun h => absurd h hp, fun _ => rfl, fun _ => rfl⟩⟩
      by_cases hqT : q ∈ T.carrier
      swap
      · exact ⟨T.carrierᶜ ∩ O, (T.isCompact.isClosed.isOpen_compl.inter hO).mem_nhds
          ⟨hqT, hKin q hqK⟩, fun _ => (0, 1), contMDiffOn_const,
          fun p hp => ⟨fun h => absurd h hp.1, fun _ => rfl, fun h => absurd hp.2 h,
            fun _ => rfl⟩⟩
      obtain ⟨i, hi⟩ := hθ q hqT (hKin q hqK)
      obtain ⟨hy, hback⟩ := (θ i).right_inv q hi hqT
      set c := θ i
      set U := (c.source ∩ c.inv ⁻¹' c.dom) ∩ O
      have hU : IsOpen U := (c.contDiffOn_inv.continuousOn.isOpen_inter_preimage c.isOpen_source
        c.isOpen_dom).inter hO
      -- the parameters of the direction
      obtain ⟨u, N, hN, hqN, hu, hu2, huA⟩ : ∃ (u : SpaceTime → ℝ × ℝ) (N : Set SpaceTime),
          IsOpen N ∧ q ∈ N ∧ ContDiffOn ℝ ∞ u c.source ∧
            (fderiv ℝ c.toFun (c.inv q) (u q)).2 ≠ 0 ∧
            ∀ p ∈ U ∩ N, p ∈ A → (fderiv ℝ c.toFun (c.inv p) (u p)).1 = 0 := by
        by_cases hqA : q ∈ A
        · have hup : ∀ p ∈ U, p ∈ A →
              fderiv ℝ c.toFun (c.inv p) (fderiv ℝ c.inv p (0, 1)) = (0, 1) := fun p hp hpA => by
            obtain ⟨hpT, hmem⟩ := hAT p hpA hp.2
            obtain ⟨hz, hzp⟩ := c.right_inv p hp.1.1 hpT
            rw [← congrArg (tangentSpan T.carrier) hzp, c.tangentSpan_eq hz] at hmem
            obtain ⟨v, hv : fderiv ℝ c.toFun (c.inv p) v = (0, 1)⟩ := hmem
            have h := (((c.contDiffAt_inv (hzp.symm ▸ hp.1.1)).differentiableAt
              (by simp)).hasFDerivAt.comp (c.inv p) ((c.contDiffAt_toFun hz).differentiableAt
                (by simp)).hasFDerivAt).congr_of_eventuallyEq (f₁ := id)
              (Filter.eventually_of_mem (c.isOpen_dom.mem_nhds hz) fun y hy =>
                (c.left_inv y hy).symm)
            have h' := DFunLike.congr_fun ((hasFDerivAt_id _).unique h) v
            rw [ContinuousLinearMap.comp_apply, hzp, hv] at h'
            exact (congrArg _ h'.symm).trans hv
          exact ⟨fun p => fderiv ℝ c.inv p (0, 1), univ, isOpen_univ, mem_univ q,
            (c.contDiffOn_inv.fderiv_of_isOpen c.isOpen_source (by simp)).clm_apply
              contDiffOn_const,
            by simp [hup q ⟨⟨hi, hy⟩, hKin q hqK⟩ hqA],
            fun p hp hpA => congrArg Prod.fst (hup p hp.1 hpA)⟩
        · obtain ⟨v, hv⟩ : ∃ v, (fderiv ℝ c.toFun (c.inv q) v).2 ≠ 0 := by
            have h := hreg q hqK
            simp only [IsCriticalPoint, hqT, true_and, not_forall] at h
            obtain ⟨v, hv, hv2⟩ := h
            rw [← hback, c.tangentSpan_eq hy] at hv
            obtain ⟨u, rfl⟩ := hv
            exact ⟨u, hv2⟩
          exact ⟨fun _ => v, Aᶜ, hA.isOpen_compl, hqA, contDiffOn_const, hv,
            fun p hp h => absurd h hp.2⟩
      set w : SpaceTime → SpaceTime := fun p => fderiv ℝ c.toFun (c.inv p) (u p)
      have hw : ContDiffOn ℝ ∞ w U :=
        ((c.contDiffOn_toFun.fderiv_of_isOpen c.isOpen_dom (by simp)).comp
          (c.contDiffOn_inv.mono fun p hp => hp.1.1) fun p hp => hp.1.2).clm_apply
            (hu.mono fun p hp => hp.1.1)
      have hW : IsOpen ((U ∩ N) ∩ (fun p => (w p).2) ⁻¹' {0}ᶜ) :=
        (hw.mono inter_subset_left).continuousOn.snd.isOpen_inter_preimage (hU.inter hN)
          isOpen_compl_singleton
      have hsm : ContDiffOn ℝ ∞ (fun p => ((w p).2)⁻¹ • w p)
          ((U ∩ N) ∩ (fun p => (w p).2) ⁻¹' {0}ᶜ) :=
        (ContDiffOn.inv (hw.mono fun p hp => hp.1.1).snd fun p hp => hp.2).smul
          (hw.mono fun p hp => hp.1.1)
      refine ⟨_, hW.mem_nhds ⟨⟨⟨⟨hi, hy⟩, hKin q hqK⟩, hqN⟩, hu2⟩, _,
        contMDiffOn_iff_contDiffOn.2 hsm, fun p hp => ⟨fun hpT => Submodule.smul_mem _ _ ?_,
        fun _ => by simp [inv_mul_cancel₀ (show (w p).2 ≠ 0 from hp.2)],
        fun h => absurd hp.1.1.2 h, fun h => ?_⟩⟩
      · obtain ⟨hz, hzp⟩ := c.right_inv p hp.1.1.1.1 hpT
        rw [← congrArg (tangentSpan T.carrier) hzp, c.tangentSpan_eq hz]
        exact ⟨u p, rfl⟩
      · simp only [Prod.smul_fst, w, huA p hp.1 h, smul_zero]
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_ball_lt 0 0
  let β : ContDiffBump (0 : SpaceTime) := ⟨R, R + 1, hR, by linarith⟩
  refine ⟨fun p => β p • V p, β.contDiff.smul V.contMDiff.contDiff,
    β.hasCompactSupport.smul_right, fun p hp => Submodule.smul_mem _ _ ((hV p).1 hp),
    fun p hp => by simp [(hV p).2.2.1 hp], fun p hp => ?_,
    fun p hp => by simp [(hV p).2.2.2 hp]⟩
  simp [(hV p).2.1 hp, β.one_of_mem_closedBall (Metric.ball_subset_closedBall (hKR hp))]

end FloerLinks.EventValues

end
