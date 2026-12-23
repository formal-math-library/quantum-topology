/-
Motions of a contact manifold move closed orbits off themselves.
-/
import Canon.EmbeddedContact.Index
import Canon.Lemmas.Manifold.ImmersionInjOn
import Canon.Lemmas.Manifold.IntegralCurve.Compact
import Canon.Lemmas.Manifold3.ReebField
import Canon.Lemmas.Manifold3.ReebVector
import Canon.Lemmas.EmbeddedContact.Index.Push.Basic

/-!
# Pushing closed orbits

A motion of a contact three-manifold that starts at the identity, with an initial velocity which on
a closed orbit lies in the contact planes and has no zeros, moves this orbit for a short time off
itself and off every other closed orbit.

## Main definitions

* `EmbeddedContact.IsMotion P ψ`: the maps `P t` start at the identity with the velocity `ψ`.

## Main results

* `EmbeddedContact.eq_of_mem_reebOrbits`: closed orbits with a common point are equal.
* `EmbeddedContact.IsMotion.eventually_notMem`: for small positive times a closed orbit is moved off
  all closed orbits.
-/

open Filter Function Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x} {P : ℝ → M → M}

/-- A Reeb trajectory is smooth. -/
theorem contMDiff_trajectory (hα : IsContactForm o α) {γ : ℝ → M} (hγ : IsReebTrajectory α γ) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ :=
  Manifold.contMDiff_of_isMIntegralCurve (Reeb.isMIntegralCurve_field hα hγ)
    (Reeb.contMDiff_reebField hα)

/-- The motion of a closed orbit is an immersion at the time zero. -/
theorem IsMotion.exists_injOn (hα : IsContactForm o α) (hP : IsMotion P ψ) {γ : ℝ → M}
    (hγ : IsReebTrajectory α γ) {t : ℝ} (hψ : α (γ t) (fun _ => ψ (γ t)) = 0) (h0 : ψ (γ t) ≠ 0) :
    ∃ U ∈ 𝓝 ((0 : ℝ), t), InjOn (fun q : ℝ × ℝ => P q.1 (γ q.2)) U := by
  have hγs := contMDiff_trajectory hα hγ
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun q : ℝ × ℝ => P q.1 (γ q.2) :=
    hP.contMDiff.comp (contMDiff_fst.prodMk (hγs.comp contMDiff_snd))
  refine Manifold.exists_mem_nhds_injOn_of_injective_mfderiv (J := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
    (I := 𝓡 3) (hF.contMDiffAt.of_le (by simp)) ?_
  let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (fun q : ℝ × ℝ => P q.1 (γ q.2)) (0, t)
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := (ContinuousAlternatingMap.ofSubsingleton ℝ
    (EuclideanSpace ℝ (Fin 3)) ℝ (0 : Fin 1)).symm (α (γ t))
  let w : EuclideanSpace ℝ (Fin 3) := ψ (γ t)
  let v : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ)
  have hL : ∀ q : ℝ × ℝ, L q = q.1 • w + q.2 • v := fun q => by
    refine (mfderiv_prod_eq_add_apply (hF.mdifferentiable (by simp) _)).trans
      (congrArg₂ (· + ·) ?_ ?_)
    · exact congrArg (fun B : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => B q.1)
        (hP.hasMFDerivAt (γ t)).mfderiv
    · have h1 : (fun s => P 0 (γ s)) = γ := funext fun s => hP.map_zero _
      have h2 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => P 0 (γ s)) t :
          ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t := by rw [h1]
      refine (congrArg (fun B : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => B q.2) h2).trans ?_
      let B : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t
      exact (congrArg B (mul_one q.2).symm).trans (B.map_smul q.2 1)
  refine (injective_iff_map_eq_zero L).2 fun q hq => ?_
  rw [hL] at hq
  have hA : A w = 0 := hψ
  have hA' : A v = 1 := (hγ.2 t).1
  have h2 : q.2 = 0 := by simpa [hA, hA'] using congrArg A hq
  rw [h2, zero_smul, add_zero] at hq
  have h1 : q.1 = 0 := (smul_eq_zero.1 hq).resolve_right h0
  exact Prod.ext h1 h2

/-- A closed orbit is compact. -/
theorem isCompact_of_mem_reebOrbits (hα : IsContactForm o α) {C : Set M} (hC : C ∈ reebOrbits α) :
    IsCompact C := by
  obtain ⟨γ, T, hγ, rfl⟩ := hC
  exact hγ.2.2.1.compact_of_continuous hγ.1.ne' (contMDiff_trajectory hα hγ.2.1).continuous

/-- For small positive times a motion moves a closed orbit, on which its initial velocity lies in
the contact planes and has no zeros, off all closed orbits. -/
theorem IsMotion.eventually_notMem [T2Space M] (hα : IsContactForm o α) (hP : IsMotion P ψ)
    {C C' : Set M} (hC : C ∈ reebOrbits α) (hC' : C' ∈ reebOrbits α) (hψ : IsFrameOn α ψ C') :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ C', P ε x ∉ C := by
  have hPc : Continuous fun r : ℝ × M => P r.1 r.2 := hP.contMDiff.continuous
  by_cases hCC : C = C'
  · subst hCC
    obtain ⟨γ, T, hγ, rfl⟩ := hC
    have hγc : Continuous γ := (contMDiff_trajectory hα hγ.2.1).continuous
    have hK : IsCompact (Icc 0 T ×ˢ Icc (-(T / 2)) (T / 2)) := isCompact_Icc.prod isCompact_Icc
    have h := hK.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun ε q => 0 < ε → P ε (γ q.1) ≠ γ (q.1 + q.2)) fun q hq => by
        by_cases hq0 : q.2 = 0
        · obtain ⟨U, hU, hi⟩ := hP.exists_injOn hα hγ.2.1 (hψ _ (mem_range_self q.1)).1
            (hψ _ (mem_range_self q.1)).2
          have h1 : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.1)) (𝓝 (0, q)) (𝓝 (0, q.1)) :=
            Continuous.tendsto (by fun_prop) _
          have h2 : Tendsto (fun z : ℝ × ℝ × ℝ => ((0 : ℝ), z.2.1 + z.2.2)) (𝓝 (0, q))
              (𝓝 (0, q.1)) := by
            have := Continuous.tendsto (f := fun z : ℝ × ℝ × ℝ => ((0 : ℝ), z.2.1 + z.2.2))
              (by fun_prop) (0, q)
            simpa [hq0] using this
          filter_upwards [h1 hU, h2 hU] with z hz hz' hpos he
          exact hpos.ne' (congrArg Prod.fst (hi hz hz' (he.trans (hP.map_zero _).symm)))
        · have h1 : P 0 (γ q.1) ≠ γ (q.1 + q.2) := fun he => hq0 (by
            rw [hP.map_zero] at he
            have h1 : q.1 = q.1 + q.2 := eq_of_isReebOrbit hγ he (by
              rw [sub_add_cancel_left, abs_neg]
              exact (abs_le.2 hq.2).trans_lt (half_lt_self hγ.1))
            linarith)
          have h2 : Continuous fun z : ℝ × ℝ × ℝ => P z.1 (γ z.2.1) :=
            hPc.comp (continuous_fst.prodMk (hγc.comp (continuous_fst.comp continuous_snd)))
          have h3 : Continuous fun z : ℝ × ℝ × ℝ => γ (z.2.1 + z.2.2) := hγc.comp (by fun_prop)
          filter_upwards [(isOpen_ne_fun h2 h3).mem_nhds (x := (0, q)) h1] with z hz _ using hz
    filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with ε hε hpos
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    obtain ⟨t, ht, hat⟩ := hγ.2.2.1.exists_mem_Ico₀ hγ.1 a
    obtain ⟨s, hs, hbs⟩ := hγ.2.2.1.exists_mem_Ico hγ.1 b (t - T / 2)
    refine hε (t, s - t) ⟨⟨ht.1, ht.2.le⟩, ⟨?_, ?_⟩⟩ hpos ?_
    · linarith [hs.1]
    · linarith [hs.2]
    · rw [add_sub_cancel, ← hat, ← hbs, hb]
  · have hK : IsCompact (C' ×ˢ C) :=
      (isCompact_of_mem_reebOrbits hα hC').prod (isCompact_of_mem_reebOrbits hα hC)
    have h := hK.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun ε q => P ε q.1 ≠ q.2) fun q hq => by
        have h1 : P 0 q.1 ≠ q.2 := fun he => hCC <| by
          rw [hP.map_zero] at he
          exact eq_of_mem_reebOrbits hα hC hC' hq.2 (he ▸ hq.1)
        have h2 : Continuous fun z : ℝ × M × M => P z.1 z.2.1 :=
          hPc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
        exact (isOpen_ne_fun h2 (continuous_snd.comp continuous_snd)).mem_nhds h1
    filter_upwards [nhdsWithin_le_nhds h] with ε hε x hx hx'
    exact hε (x, P ε x) ⟨hx, hx'⟩ rfl

end EmbeddedContact
