/-
A circle around one side of a circle of a complete system takes its place.
-/
import Canon.Bridge.Proofs.Sutured.Moves.Slides.ExchangeChart
import Canon.Lemmas.FloerAnalysis.MOV.PlaneGerms
import Canon.Lemmas.Sutured.Slides.DiscModelSystem

/-!
# The exchange of one circle

Let a circle off a complete system bound a disc of the capped surface that holds one side of the
circle `γ i` and not the other.  In coordinates in which this disc is round the sides in it are
moved to the axis, with the discs of the capping as germs, which gives a disc model.  So the
circle in the place of `γ i` gives a complete system, joined to the old one, and each of the two
circles is killed by the other system.

## Main results

* `Sutured.Slides.exists_exchange`.
-/

open Set Function Filter Topology Metric Canon
open scoped Manifold ContDiff Pointwise

noncomputable section

namespace Sutured.Slides

/-- The identity or the conjugation makes an injective linear map of the plane positive; each
carries polar coordinates to polar coordinates. -/
theorem exists_orientation_pos (L : ℂ →L[ℝ] ℂ) (hL : Injective L) :
    ∃ (σ : ℤ) (τ : ℂ →L[ℝ] ℂ), σ * σ = 1 ∧ 0 < (L.comp τ).det ∧
      ∀ r t : ℝ,
        τ ((r : ℂ) * Complex.exp ((2 * Real.pi * (σ * t) : ℝ) * Complex.I)) = capPolar (t, r) := by
  have hne : L.det ≠ 0 := fun h =>
    (LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo (L : ℂ →ₗ[ℝ] ℂ) hL)).ne_zero h
  rcases hne.lt_or_gt with h | h
  · refine ⟨-1, Complex.conjCLE.toContinuousLinearMap, by norm_num, ?_,
      fun r t => ?_⟩
    · show 0 < LinearMap.det ((L : ℂ →ₗ[ℝ] ℂ) ∘ₗ Complex.conjAe.toLinearMap)
      rw [LinearMap.det_comp, Complex.det_conjAe]
      exact mul_pos_of_neg_of_neg h (by norm_num)
    · simp only [capPolar, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul,
        Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
      push_cast
      ring_nf
  · exact ⟨1, ContinuousLinearMap.id ℝ ℂ, by norm_num, by simpa using h, fun r t => by
      simp [capPolar]⟩

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℝ, ℂ) ∞ X] {n : ℕ} {γ : Fin n → Circle → X} (C : Capping γ)

/-- The circle bounding a disc of the capped surface is the rim of a disc model. -/
theorem exists_discModel {c : Circle → X} (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hd : range c ⊆ (⋃ l, range (γ l))ᶜ) {g : ℂ → C.Surface} (hg : IsDiscMap g)
    (hbd : g '' sphere 0 1 = range (C.incl ∘ c)) {i : Fin n} {s : Bool}
    (hin : C.centre (i, s) ∈ g '' ball 0 1) (hout : C.centre (i, !s) ∉ g '' ball 0 1) :
    ∃ M : DiscModel γ i, range M.circle = range c := by
  classical
  have : Nonempty X := ⟨c 1⟩
  set U := (⋃ l, range (γ l))ᶜ
  have hUo : IsOpen U := C.isClosed_circles.isOpen_compl
  have hcU : ∀ u, c u ∈ U := fun u => hd (mem_range_self u)
  obtain ⟨J, hJU, hJi, hiJ, hJs, hJd⟩ := C.exists_inverse
  have hincl : ∀ x ∈ U, C.incl x ∈ (range C.centre)ᶜ := fun x hx =>
    C.image_incl.subset (mem_image_of_mem _ hx)
  -- the circle in the capped surface
  have hce : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (C.incl ∘ c) := by
    refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp)
      (fun u => (C.contMDiffOn_incl.contMDiffAt (hUo.mem_nhds (hcU u))).comp u
        hc.contMDiff.contMDiffAt)
      (fun u v h => hc.isEmbedding.injective (C.injOn_incl (hcU u) (hcU v) h)) fun u => ?_
    rw [mfderiv_comp u ((C.contMDiffOn_incl.contMDiffAt
      (hUo.mem_nhds (hcU u))).mdifferentiableAt (by simp))
      (hc.contMDiff.mdifferentiableAt (by simp))]
    exact (C.injective_mfderiv_incl _ (hcU u)).comp (hc.isImmersion.injective_mfderiv (by simp) u)
  obtain ⟨Ψ, hΨsrc, hΨ, hΨ', hΨcl, hΨsp, hΨball⟩ := exists_discChart hg hce hbd
  rw [← hΨball] at hin hout
  -- the sides in the disc
  set S : Finset (Fin n × Bool) := Finset.univ.filter fun q => C.centre q ∈ Ψ '' ball 0 1
  have hiS : (i, s) ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hin⟩
  obtain ⟨m, hm⟩ : ∃ m, S.card = m + 1 :=
    ⟨S.card - 1, (Nat.succ_pred_eq_of_pos (Finset.card_pos.2 ⟨_, hiS⟩)).symm⟩
  obtain ⟨p, hp, hp0, hpS⟩ : ∃ p : Fin (m + 1) → Fin n × Bool, Injective p ∧ p 0 = (i, s) ∧
      ∀ q, q ∈ S ↔ ∃ k, p k = q := by
    let u : Fin (m + 1) ≃ S := (S.equivFinOfCardEq hm).symm
    let u' := (Equiv.swap 0 (u.symm ⟨_, hiS⟩)).trans u
    refine ⟨fun k => u' k, Subtype.val_injective.comp u'.injective, by simp [u'],
      fun q => ⟨fun h => ⟨u'.symm ⟨q, h⟩, by simp⟩, ?_⟩⟩
    rintro ⟨k, rfl⟩
    exact (u' k).2
  have hpin : ∀ k, ∃ w ∈ ball (0 : ℂ) 1, Ψ w = C.centre (p k) := fun k =>
    (Finset.mem_filter.1 ((hpS _).2 ⟨k, rfl⟩)).2
  choose w hw hwc using hpin
  have hwT : ∀ k, C.centre (p k) ∈ Ψ.target := fun k =>
    hwc k ▸ Ψ.map_source (hΨsrc (ball_subset_closedBall (hw k)))
  have hsymm : ∀ k, Ψ.symm (C.centre (p k)) = w k := fun k => by
    rw [← hwc k, Ψ.left_inv (hΨsrc (ball_subset_closedBall (hw k)))]
  set R := FloerAnalysis.nestedRadius m with hRdef
  have hR : 0 < R := FloerAnalysis.nestedRadius_pos m
  -- the germs
  set G : Fin (m + 1) → ℂ → ℂ := fun k v => R • Ψ.symm (C.cap (p k) v) with hG
  have hG0 : ∀ k, C.cap (p k) 0 ∈ Ψ.target := fun k => hwT k
  have hGs : ∀ k, ∀ᶠ v in 𝓝 0, C.cap (p k) v ∈ Ψ.target :=
    fun k => (C.contMDiff_cap (p k)).continuous.continuousAt.eventually
      (Ψ.open_target.mem_nhds (hG0 k))
  have hGsm : ∀ k, ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ (G k) v := fun k => (hGs k).mono fun v hv =>
    (contMDiffAt_iff_contDiffAt.1 ((hΨ'.contMDiffAt (Ψ.open_target.mem_nhds hv)).comp v
      ((C.contMDiff_cap (p k)) v))).const_smul R
  have hGi : ∀ k, Injective (fderiv ℝ (G k) 0) := by
    intro k
    set wk := Ψ.symm (C.cap (p k) 0)
    have hF : ∀ᶠ v in 𝓝 0, Ψ (R⁻¹ • G k v) = C.cap (p k) v := (hGs k).mono fun v hv => by
      simp only [hG, inv_smul_smul₀ hR.ne', Ψ.right_inv hv]
    have hs0 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun v => Ψ.symm (C.cap (p k) v)) 0 :=
      (hΨ'.contMDiffAt (Ψ.open_target.mem_nhds (hG0 k))).comp 0 ((C.contMDiff_cap (p k)) 0)
    have h1 := mfderiv_comp (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) (g := Ψ) (0 : ℂ)
      ((hΨ.contMDiffAt (Ψ.open_source.mem_nhds (Ψ.map_target (hG0 k)))).mdifferentiableAt
        (by simp)) (hs0.mdifferentiableAt (by simp))
    rw [(show Ψ ∘ (fun v => Ψ.symm (C.cap (p k) v)) =ᶠ[𝓝 0] C.cap (p k) from
      (hGs k).mono fun v hv => Ψ.right_inv hv).mfderiv_eq] at h1
    have h2 : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun v => Ψ.symm (C.cap (p k) v)) 0) :=
      fun a b hab => C.injective_mfderiv_cap (p k) 0 ((DFunLike.congr_fun h1 a).trans
        ((congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ _) hab).trans (DFunLike.congr_fun h1 b).symm))
    rw [mfderiv_eq_fderiv] at h2
    rw [show G k = fun v => R • Ψ.symm (C.cap (p k) v) from rfl,
      fderiv_fun_const_smul (contMDiffAt_iff_contDiffAt.1 hs0 |>.differentiableAt (by simp))]
    exact fun a b hab => h2 (smul_right_injective ℂ hR.ne' hab)
  choose σ τ hσ hdet hτp using fun k => exists_orientation_pos (fderiv ℝ (G k) 0) (hGi k)
  have hτ0 : ∀ k, τ k 0 = 0 := fun k => map_zero _
  set ψ : Fin (m + 1) → ℂ → ℂ := fun k v => G k (τ k v)
  have hτt : ∀ k, Tendsto (τ k) (𝓝 0) (𝓝 0) := fun k => by
    simpa [hτ0 k] using (τ k).continuous.tendsto 0
  obtain ⟨Θ, hΘ, hΘe⟩ := FloerAnalysis.MOV.exists_supportedFamily_translationGerms
    (O := ball (0 : ℂ) R) isOpen_ball (convex_ball 0 R).isPreconnected (ψ := ψ)
    (a := fun k => FloerAnalysis.axisPoint k)
    (fun k => ((hτt k).eventually (hGsm k)).mono fun v hv =>
      hv.comp v (τ k).contDiff.contDiffAt)
    (fun k => by
      rw [show ψ k = G k ∘ τ k from rfl, fderiv_comp 0
        ((show ContDiffAt ℝ ∞ (G k) (τ k 0) by
          rw [hτ0 k]; exact (hGsm k).self_of_nhds).differentiableAt (by simp))
        (τ k).differentiableAt, (τ k).fderiv, hτ0 k]
      exact hdet k)
    (fun k l h => hp (C.centre_injective (by
      have h' : Ψ.symm (C.centre (p k)) = Ψ.symm (C.centre (p l)) := by
        simpa [ψ, G, hτ0, hR.ne', Capping.centre] using h
      exact Ψ.symm.injOn (hwT k) (hwT l) h')))
    (fun k l h => Fin.val_injective (eq_of_norm_axisPoint_sub_le (by
      have h' : FloerAnalysis.axisPoint k = FloerAnalysis.axisPoint l := h
      simp [h'])))
    (fun k => by
      simp only [ψ, G, hτ0, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hR.le]
      rw [show C.cap (p k) 0 = C.centre (p k) from rfl, hsymm k]
      nlinarith [mem_ball_zero_iff.1 (hw k)])
    (fun k => mem_ball_zero_iff.2 (by
      linarith [norm_axisPoint_le (Nat.lt_succ_iff.1 k.2)]))
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  set a : ℂ → ℂ := fun z => R⁻¹ • Θ' 1 z with ha_def
  have hac : ContDiff ℝ ∞ a := (hΘ'.contDiff 1).const_smul R⁻¹
  have hab : ∀ z, ‖z‖ ≤ R → ‖a z‖ ≤ 1 := fun z hz => by
    rw [ha_def, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_one₀ hR]
    rcases hz.lt_or_eq with h | h
    · exact (mem_ball_zero_iff.1 ((hΘ'.mem_iff 1 z).2 (mem_ball_zero_iff.2 h))).le
    · rw [hΘ'.eq_of_notMem 1 (by simp [h])]; exact h.le
  have hainj : Injective a := fun z z' h =>
    (hΘ'.bijective 1).1 (smul_right_injective ℂ (inv_ne_zero hR.ne') h)
  set Λ : ℂ → C.Surface := fun z => Ψ (a z)
  set P : Set ℂ := {z | a z ∈ Ψ.source ∧ Λ z ∉ range C.centre}ᶜ with hPdef
  have hDo : IsOpen {z | a z ∈ Ψ.source} := Ψ.open_source.preimage hac.continuous
  have hΛc : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Λ {z | a z ∈ Ψ.source} :=
    hΨ.comp hac.contMDiff.contMDiffOn fun z hz => hz
  have hPo : IsClosed P := by
    rw [hPdef, isClosed_compl_iff]
    exact hΛc.continuousOn.isOpen_inter_preimage hDo (finite_range C.centre).isClosed.isOpen_compl
  have hP : ∀ z ∈ Pᶜ, a z ∈ Ψ.source ∧ Λ z ∈ (range C.centre)ᶜ := fun z hz => by
    simpa [hPdef] using hz
  set f : ℂ → X := J ∘ Λ with hf
  have hfs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f Pᶜ :=
    hJs.comp (hΛc.mono fun z hz => (hP z hz).1) fun z hz => (hP z hz).2
  -- near the axis points
  have hgerm : ∀ k : Fin (m + 1), ∀ᶠ v in 𝓝 (0 : ℂ),
      a (FloerAnalysis.axisPoint k + v) ∈ Ψ.source ∧
        Λ (FloerAnalysis.axisPoint k + v) = C.cap (p k) (τ k v) := fun k => by
    filter_upwards [hΘe k, (hτt k).eventually (hGs k)] with v hv hvT
    have h1 : a (FloerAnalysis.axisPoint k + v) = Ψ.symm (C.cap (p k) (τ k v)) := by
      simp only [ha_def]
      rw [← hv, (hinv 1 _).1]
      simp only [ψ, G, inv_smul_smul₀ hR.ne']
    refine ⟨h1 ▸ Ψ.map_target hvT, ?_⟩
    show Ψ (a _) = _
    rw [h1, Ψ.right_inv hvT]
  choose δ hδ hδg using fun k => Metric.eventually_nhds_iff.1 (hgerm k)
  set kk : ℕ → Fin (m + 1) := fun k => if h : k < m + 1 then ⟨k, h⟩ else 0
  have hkk : ∀ k ≤ m, ((kk k : Fin (m + 1)) : ℕ) = k := fun k hk => by
    simp only [kk, dif_pos (Nat.lt_succ_iff.2 hk)]
  -- the ends
  have hends : ∀ k, ∃ (A : ℂ → X) (ε : ℝ), k ≤ m →
      FloerAnalysis.IsSmoothEnd 𝓘(ℝ, ℂ) f (FloerAnalysis.axisPoint k) 0 A ε ∧
        A '' sphere 0 1 = range (γ (p (kk k)).1) := by
    intro k
    by_cases hk : k ≤ m
    swap
    · exact ⟨fun _ => c 1, 1, fun h => absurd h hk⟩
    set q := p (kk k)
    obtain ⟨A, hA, hAr⟩ := FloerAnalysis.MOV.exists_isSmoothEnd_of_band
      (C.contMDiff_band q.1) (C.injective_mfderiv_band q.1) (C.periodic_band q.1)
      (fun t t' h => (C.injective_mod_band q.1 _ _ h).2)
      (f := f) (p := FloerAnalysis.axisPoint k) (hσ (kk k)) (s := bif q.2 then 1 else -1)
      (by cases q.2 <;> simp) (ρ := min 1 (δ (kk k))) (lt_min one_pos (hδ _)) (min_le_left _ _)
      fun r t hr hlt => by
        have hn : dist ((r : ℂ) * Complex.exp ((2 * Real.pi * ((σ (kk k)) * t) : ℝ) * Complex.I))
            0 < δ (kk k) := by
          rw [dist_zero_right, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
            Real.norm_of_nonneg hr.le]
          exact hlt.trans_le (min_le_right _ _)
        obtain ⟨-, hΛ⟩ := hδg (kk k) hn
        rw [hkk k hk] at hΛ
        have hb : C.band q.1 (t, bif q.2 then r else -r) ∈ U := C.band_notMem q.1 (by
          cases q.2 <;> simp [hr.ne'])
        rw [hf, comp_apply, hΛ, hτp, ← C.incl_band q.1 q.2 t r hr, hJi _ hb]
        congr 1
        cases q.2 <;> simp
    refine ⟨A, _, fun _ => ⟨hA, hAr.trans (C.range_core q.1)⟩⟩
  choose A ε hA using hends
  -- the disc
  have hdisc : ∀ z, ‖z‖ ≤ R → a z ∈ Ψ.source ∧ Λ z ∈ Ψ '' closedBall 0 1 := fun z hz =>
    ⟨hΨsrc (mem_closedBall_zero_iff.2 (hab z hz)),
      mem_image_of_mem _ (mem_closedBall_zero_iff.2 (hab z hz))⟩
  have hrimU : ∀ y ∈ Ψ '' sphere 0 1, y ∈ (range C.centre)ᶜ := fun y hy => by
    rw [hΨsp] at hy
    obtain ⟨u, rfl⟩ := hy
    exact hincl _ (hcU u)
  have houtcl : C.centre (i, !s) ∉ Ψ '' closedBall 0 1 := by
    rw [← ball_union_sphere, image_union]
    rintro (h | h)
    · exact hout h
    · exact hrimU _ h (mem_range_self _)
  have haxis : ∀ k : Fin (m + 1), Λ (FloerAnalysis.axisPoint k) = C.centre (p k) := fun k => by
    have h := ((hgerm k).self_of_nhds).2
    rw [add_zero, hτ0 k] at h
    exact h
  refine ⟨⟨f, P, m, fun k => (p (kk k)).1, A, ε, hPo, hfs, fun z hz => ?_, fun z hz z' hz' h => ?_,
    ?_, fun k hk => (hA k hk).1, fun k hk => ?_, ?_, fun k h1 hk => ?_, fun k hk => (hA k hk).2,
    fun z hz hle => ?_, ?_⟩, ?_⟩
  · obtain ⟨haz, hΛz⟩ := hP z hz
    have hsrc : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ (a z)) := by
      have hev : Ψ.symm ∘ Ψ =ᶠ[𝓝 (a z)] id :=
        eventually_of_mem (Ψ.open_source.mem_nhds haz) fun y hy => Ψ.left_inv hy
      have h1 := mfderiv_comp (a z)
        ((hΨ'.contMDiffAt (Ψ.open_target.mem_nhds (Ψ.map_source haz))).mdifferentiableAt
          (by simp)) ((hΨ.contMDiffAt (Ψ.open_source.mem_nhds haz)).mdifferentiableAt
          (by simp : (∞ : ℕ∞ω) ≠ 0))
      rw [hev.mfderiv_eq, mfderiv_id] at h1
      intro x y hxy
      exact (DFunLike.congr_fun h1 x).trans
        ((congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ.symm (Ψ (a z))) hxy).trans
          (DFunLike.congr_fun h1 y).symm)
    have hda : Injective (fderiv ℝ a z) := by
      rw [show a = fun z => R⁻¹ • Θ' 1 z from rfl,
        fderiv_fun_const_smul ((hΘ'.contDiff 1).differentiable (by simp) z)]
      exact fun x y hxy => (hΘ'.bijective_fderiv 1 z).1
        (smul_right_injective ℂ (inv_ne_zero hR.ne') hxy)
    have hΨz := hΨ.contMDiffAt (Ψ.open_source.mem_nhds haz)
    refine FloerAnalysis.injective_mfderiv_comp_plane (g := J ∘ Ψ) (ψ := a) hac.contDiffAt hda
      (ContMDiffAt.comp (g := J) (f := Ψ) (a z)
        (hJs.contMDiffAt ((finite_range C.centre).isClosed.isOpen_compl.mem_nhds hΛz)) hΨz)
      ?_
    have hJz : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ J (Ψ (a z)) :=
      hJs.contMDiffAt ((finite_range C.centre).isClosed.isOpen_compl.mem_nhds hΛz)
    rw [mfderiv_comp (g := J) (f := Ψ) (a z) (hJz.mdifferentiableAt (by simp))
      (hΨz.mdifferentiableAt (by simp))]
    exact (hJd _ hΛz).comp hsrc
  · have h1 := congrArg C.incl h
    rw [hf, comp_apply, comp_apply, hiJ _ (hP z hz).2, hiJ _ (hP z' hz').2] at h1
    exact hainj (Ψ.injOn (hP z hz).1 (hP z' hz').1 h1)
  · rintro _ ⟨z, hz, rfl⟩
    exact hJU (hP z hz).2
  · by_contra h
    exact (hP _ h).2 ⟨_, (hkk k hk ▸ haxis (kk k)).symm⟩
  · show (p (kk 0)).1 = i
    rw [show kk 0 = 0 from Fin.ext (hkk 0 (Nat.zero_le m)), hp0]
  · intro he
    rcases Bool.eq_or_eq_not (p (kk k)).2 s with hb | hb
    · have hk0 : kk k = 0 := hp ((Prod.ext he hb).trans hp0.symm)
      have := congrArg Fin.val hk0
      rw [hkk k hk, Fin.val_zero] at this
      omega
    · have hmem : p (kk k) ∈ S := (hpS _).2 ⟨_, rfl⟩
      rw [show p (kk k) = (i, !s) from Prod.ext he hb] at hmem
      exact hout (Finset.mem_filter.1 hmem).2
  · obtain ⟨hsrc, hcl⟩ := hdisc z hle
    obtain ⟨q, hq⟩ : Λ z ∈ range C.centre := by_contra fun h => hz ⟨hsrc, h⟩
    have hqb : C.centre q ∈ Ψ '' ball 0 1 := by
      rw [← hq, ← ball_union_sphere, image_union] at hcl
      exact hcl.resolve_right fun h => hrimU _ h (mem_range_self _)
    obtain ⟨k, rfl⟩ := (hpS q).1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hqb⟩)
    refine ⟨k, Nat.lt_succ_iff.1 k.2, hainj (Ψ.injOn hsrc ?_ (hq.symm.trans (haxis k).symm))⟩
    have h := (hgerm k).self_of_nhds.1
    rwa [add_zero] at h
  · intro x hx
    rw [← C.range_core i] at hx
    obtain ⟨t, rfl⟩ := hx
    have hcont : Tendsto (fun r : ℝ => C.band i (t, bif !s then r else -r)) (𝓝[>] 0)
        (𝓝 (C.band i (t, 0))) := by
      have h : Continuous fun r : ℝ => C.band i (t, bif !s then r else -r) :=
        (C.contMDiff_band i).continuous.comp (continuous_const.prodMk (by
          cases s <;> simp only [Bool.not_false, Bool.not_true, cond_true, cond_false] <;> fun_prop))
      have h' := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      have h0 : (bif !s then (0 : ℝ) else -0) = 0 := by cases s <;> simp
      rwa [h0] at h'
    refine mem_closure_of_tendsto hcont ?_
    have hcap : Tendsto (fun r : ℝ => C.cap (i, !s) (capPolar (t, r))) (𝓝[>] 0)
        (𝓝 (C.centre (i, !s))) := by
      have h : Continuous fun r : ℝ => C.cap (i, !s) (capPolar (t, r)) :=
        (C.contMDiff_cap _).continuous.comp (by unfold capPolar; fun_prop)
      have h' := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa [capPolar, Capping.centre] using h'
    filter_upwards [hcap.eventually
      ((((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
        (Ψ.continuousOn.mono hΨsrc)).isClosed.isOpen_compl).mem_nhds houtcl),
      self_mem_nhdsWithin] with r hr hr0
    have hrne : (bif !s then r else -r) ≠ 0 := by
      cases s <;> simp [ne_of_gt (show (0 : ℝ) < r from hr0)]
    refine ⟨?_, C.band_notMem i hrne⟩
    rintro ⟨z, hz, he⟩
    have hzP : z ∈ Pᶜ := hz.2
    have h1 := congrArg C.incl he
    rw [hf, comp_apply, hiJ _ (hP z hzP).2, C.incl_band i (!s) t r hr0] at h1
    exact hr (h1 ▸ (hdisc z (mem_closedBall_zero_iff.1 hz.1)).2)
  · -- the rim
    rw [DiscModel.range_circle]
    show f '' sphere 0 R = range c
    have hsph : Λ '' sphere 0 R = Ψ '' sphere 0 1 := by
      have hfix : ∀ z ∈ sphere (0 : ℂ) R, a z = R⁻¹ • z := fun z hz => by
        simp only [ha_def]
        rw [hΘ'.eq_of_notMem 1 (by simp [mem_sphere_zero_iff_norm.1 hz])]
      rw [show Λ = Ψ ∘ a from rfl, image_comp, image_congr hfix]
      congr 1
      rw [show (fun z : ℂ => R⁻¹ • z) '' sphere 0 R = R⁻¹ • sphere (0 : ℂ) R from rfl,
        smul_sphere' (inv_ne_zero hR.ne'), smul_zero, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hR.ne']
    rw [hf, image_comp, hsph, hΨsp, ← range_comp]
    exact congrArg range (funext fun u => hJi _ (hcU u))

/-- **Exchange.** A circle off a complete system that bounds a disc of the capped surface with
one side of `γ i` inside and the other outside takes the place of `γ i`. -/
theorem exists_exchange (hγ : IsCompleteSystem γ) (C : Capping γ) {c : Circle → X}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (hd : range c ⊆ (⋃ l, range (γ l))ᶜ)
    {g : ℂ → C.Surface} (hg : IsDiscMap g) (hbd : g '' sphere 0 1 = range (C.incl ∘ c))
    {i : Fin n} {s : Bool} (hin : C.centre (i, s) ∈ g '' ball 0 1)
    (hout : C.centre (i, !s) ∉ g '' ball 0 1) :
    IsCompleteSystem (update γ i c) ∧ SystemsJoined γ (update γ i c) ∧
      IsKilledBy (fun l => range (γ l)) (range c) ∧
      IsKilledBy (fun l => range (update γ i c l)) (range (γ i)) := by
  obtain ⟨M, hM⟩ := exists_discModel C hc hd hg hbd hin hout
  have hr : ∀ l, range (update γ i c l) = range (update γ i M.circle l) := fun l => by
    rcases eq_or_ne l i with rfl | h
    · rw [update_self, update_self, hM]
    · rw [update_of_ne h, update_of_ne h]
  have hU : (⋃ l, range (update γ i c l)) = ⋃ l, range (update γ i M.circle l) := iUnion_congr hr
  have hM' := M.isCompleteSystem_update hγ
  have hnew : IsCompleteSystem (update γ i c) :=
    ⟨fun l => by
      rcases eq_or_ne l i with rfl | h
      · rw [update_self]; exact hc
      · rw [update_of_ne h]; exact hγ.isSmoothEmbedding l,
      fun l l' h => by
        show Disjoint (range (update γ i c l)) (range (update γ i c l'))
        rw [hr l, hr l']
        exact hM'.disjoint h,
      fun q hq => by rw [hU] at hq ⊢; exact hM'.reaches q hq⟩
  refine ⟨hnew, (M.systemsJoined_update hγ).trans (hM'.systemsJoined hnew (Equiv.refl _) hr),
    hM ▸ M.isKilledBy_circle, ?_⟩
  rw [funext hr]
  exact M.isKilledBy_update

end Sutured.Slides
