/-
Punctured surfaces have closed curves which are neither trivial nor peripheral.
-/
import Canon.Bridge.Proofs.Surface.FlatCover.Unkept
import Canon.Bridge.Proofs.Surface.HomotopicallyAperiodic.SimpleCurve
import Canon.Lemmas.Covering.LoopLines

/-!
# A closed curve which is not peripheral

A hyperbolic element of a modular uniformisation gives a closed curve whose lines all meet the
thick part, so it is neither null-homotopic nor freely homotopic into a punctured disc.  Hence a
homeomorphism with a positive power homotopic to the identity is not homotopically aperiodic.

## Main results

* `Surface.IsPuncturedSurface.exists_not_nullhomotopic_not_into_puncturedDisc`
* `Surface.IsPuncturedSurface.not_isHomotopicallyAperiodic_of_pow_homotopic_id`
-/

open scoped MatrixGroups UpperHalfPlane
open Set Function Topology Metric

namespace Surface

variable {S Sbar : Type} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- **A closed curve which is not peripheral.** -/
theorem IsPuncturedSurface.exists_not_nullhomotopic_not_into_puncturedDisc
    (hS : IsPuncturedSurface ι g n) (hn : 0 < n) (hgn : 2 < 2 * g + n) :
    ∃ c : C(Circle, S), ¬ c.Nullhomotopic ∧
      ¬ ∃ f : ↥(closedBall (0 : ℂ) 1 \ {0}) → S, IsClosedEmbedding f ∧
        ∃ c' : C(Circle, S), (∀ z, c' z ∈ range f) ∧ c.Homotopic c' := by
  have := hS.1.t2Space
  have : T2Space S := hS.2.1.isEmbedding.t2Space
  have hty := hS.isOfType
  have := hty.pathConnectedSpace
  have := hty.locallyPathConnectedSpace
  obtain ⟨y₀⟩ := (inferInstance : Nonempty S)
  obtain ⟨X, tX, act, p, hp, e, he⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq
      (G := (FundamentalGroup S y₀)ᵐᵒᵖ) (MulEquiv.opOp (FundamentalGroup S y₀)).toMonoidHom
      hty.semilocallySimplyConnected
  have : SimplyConnectedSpace X := hp.simplyConnectedSpace_of_bijective e
    (by rw [he]; exact (MulEquiv.opOp _).bijective)
  have : LocallyPathConnectedSpace X := hp.isCoveringMap.locallyPathConnectedSpace
  have := hp.toContinuousConstSMul
  obtain ⟨Γ, π, hπ, -, -⟩ := exists_isModularUniformization hS hn (by omega : 3 ≤ 2 * g + n)
  obtain ⟨k, hk, hktr⟩ := hπ.isSurfaceGroup.exists_two_lt_trace
  obtain ⟨K, hK, hmeet⟩ := hπ.exists_isCompact_meets
  obtain ⟨x₀⟩ : Nonempty X := PathConnectedSpace.nonempty
  obtain ⟨z₀, hz₀⟩ := hπ.surjective (p x₀)
  obtain ⟨Ψ, ⟨hΨ0, hΨ⟩, -⟩ := hπ.isCoveringMap.existsUnique_continuousMap_lifts
    (⟨p, hp.isCoveringMap.continuous⟩ : C(X, S)) x₀ z₀ hz₀
  obtain ⟨Ψ', ⟨hΨ'0, hΨ'⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts
    (⟨π, hπ.isCoveringMap.continuous⟩ : C(ℍ, S)) z₀ x₀ hz₀.symm
  have hΨp : ∀ x, π (Ψ x) = p x := congrFun hΨ
  have hΨ'p : ∀ z, p (Ψ' z) = π z := congrFun hΨ'
  have hid : ∀ z, Ψ (Ψ' z) = z := congrFun (hπ.isCoveringMap.eq_of_comp_eq
    (Ψ.continuous.comp Ψ'.continuous) continuous_id
    (funext fun z => (hΨp _).trans (hΨ'p z)) z₀ (by simp [hΨ'0, hΨ0]))
  obtain ⟨γ, hγ⟩ := hp.apply_eq_iff_mem_orbit.1
    ((hΨ'p (k • z₀)).trans ((hπ.map_smul hk z₀).trans hz₀) : p (Ψ' (k • z₀)) = p x₀)
  have hγk : ∀ x, Ψ (γ • x) = k • Ψ x := congrFun (hπ.isCoveringMap.eq_of_comp_eq
    (Ψ.continuous.comp (hp.toContinuousConstSMul.continuous_const_smul γ))
    ((continuous_modular_smul k).comp Ψ.continuous)
    (funext fun x => by simp only [Function.comp_apply, hΨp, hp.map_smul, hπ.map_smul hk])
    x₀ (by simp only [show γ • x₀ = Ψ' (k • z₀) from hγ, hid, hΨ0]))
  -- the closed curve under a path from `x₀` to `γ • x₀`
  let ℓ : Path (p x₀) (p x₀) :=
    ((PathConnectedSpace.somePath x₀ (γ • x₀)).map hp.isCoveringMap.continuous).cast rfl
      (hp.map_smul γ).symm
  obtain ⟨c, hc⟩ := FundamentalGroup.exists_circleMap ℓ
  obtain ⟨L₀, δ, hL₀, hδ, hL₀p⟩ := hp.exists_loopLine c
  have hL₀0 : p (L₀ 0) = p x₀ := by
    rw [hL₀p]
    simpa using hc 0
  obtain ⟨a, ha⟩ := hp.apply_eq_iff_mem_orbit.1 hL₀0.symm
  replace ha : a • L₀ 0 = x₀ := ha
  set L : ℝ → X := fun t => a • L₀ t with hLdef
  have hL : Continuous L := (hp.continuous_const_smul a).comp hL₀
  have hLp : ∀ t, p (L t) = c (Circle.exp (2 * Real.pi * t)) := fun t => by
    rw [hLdef, hp.map_smul, hL₀p]
  have hpath := hp.isCoveringMap.eq_of_comp_eq
    (g₁ := fun t : unitInterval => L t) (g₂ := PathConnectedSpace.somePath x₀ (γ • x₀))
    (hL.comp continuous_subtype_val) (PathConnectedSpace.somePath x₀ (γ • x₀)).continuous
    (funext fun t => (hLp t).trans (hc t)) 0 (by simpa [hLdef] using ha)
  have hL1 : L 1 = γ • L 0 := by
    have h1 := congrFun hpath 1
    have h0 := congrFun hpath 0
    simp only [Set.Icc.coe_one, Path.target] at h1
    simp only [Set.Icc.coe_zero, Path.source] at h0
    rw [h1, h0]
  have := hp.isCancelSMul
  have hLγ : ∀ t, L (t + 1) = γ • L t := fun t => by
    have hconj : ∀ t, L (t + 1) = (a * δ * a⁻¹) • L t := fun t => by
      simp only [hLdef, hδ, mul_smul, inv_smul_smul]
    have e : γ = a * δ * a⁻¹ :=
      IsCancelSMul.right_cancel _ _ (L 0) (hL1.symm.trans (by simpa using hconj 0))
    rw [e, hconj]
  refine ⟨c, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    obtain ⟨M, hM, hMγ, hMp⟩ := hp.exists_loopLine_of_homotopic hy hL hLγ hLp
    have hconst : M 1 = M 0 := congrFun (hp.isCoveringMap.eq_of_comp_eq hM continuous_const
      (funext fun t => (hMp t).trans (hMp 0).symm) 0 rfl) 1
    have hfix : k • Ψ (M 0) = Ψ (M 0) := by
      have h1 := hMγ 0
      rw [zero_add, hconst] at h1
      rw [← hγk, ← h1]
    rcases hπ.isSurfaceGroup.eq_one_or_neg_one_of_smul_eq hk hfix with h | h
    · exact (ne_one_of_hyperbolic hktr).1 h
    · exact (ne_one_of_hyperbolic hktr).2 h
  · rintro ⟨f, hf, c', hc', hcc'⟩
    obtain ⟨c'', hh, hout⟩ := exists_homotopic_forall_notMem hf hc' hK
    obtain ⟨M, hM, hMγ, hMp⟩ := hp.exists_loopLine_of_homotopic (hcc'.trans hh) hL hLγ hLp
    obtain ⟨t, ht⟩ := hmeet k hktr (Ψ ∘ M) (Ψ.continuous.comp hM)
      fun t => by simp only [Function.comp_apply, hMγ, hγk]
    simp only [Function.comp_apply, hΨp, hMp] at ht
    exact hout _ ht

/-- **Periodic maps are not aperiodic.** A homeomorphism with a positive power homotopic to the
identity is not homotopically aperiodic. -/
theorem IsPuncturedSurface.not_isHomotopicallyAperiodic_of_pow_homotopic_id
    (hS : IsPuncturedSurface ι g n) (hn : 0 < n) (hgn : 2 < 2 * g + n) {φ : S ≃ₜ S} {m : ℕ}
    (hm : 0 < m) (h : ((φ ^ m : S ≃ₜ S) : C(S, S)).Homotopic (ContinuousMap.id S)) :
    ¬ φ.IsHomotopicallyAperiodic := by
  intro hφ
  obtain ⟨c, hnull, hdisc⟩ := hS.exists_not_nullhomotopic_not_into_puncturedDisc hn hgn
  refine (Homeomorph.isHomotopicallyAperiodic_iff_forall_circle φ).1 hφ m hm c hnull hdisc ?_
  have := h.comp (ContinuousMap.Homotopic.refl c)
  rwa [ContinuousMap.id_comp] at this

end Surface
