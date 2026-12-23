import Canon.Lemmas.DiscEmbedding.Generic.Push
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Drag
import Canon.Lemmas.DiscEmbedding.Grope.FramedNull.Crossing
import Canon.Lemmas.DiscEmbedding.Grope.FramedNull.SimpleSheet
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Rim discs avoiding discs with meridian discs

A rim disc whose circle misses a family of plumbed discs, each with a meridian disc in the
complement of the family, is replaced by a rim disc in that complement with the same germ: after
a small push it crosses the family transversally at finitely many simple points, and each
crossing is exchanged for a copy of a meridian disc.

## Main results

* `DiscEmbedding.IsRimDisc.exists_avoid`: the disc.
-/

open Set Filter Function Metric Module MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M] [T2Space M]

/-- The point `y` of the disc `h` is a transverse crossing with a sheet of the complement of `V`
which has meridian discs there. -/
private def IsCrossing (J : ModelWithCorners ℝ EM HM) (V : Set M) (h : ℂ × ℂ → M) (y : ℂ) :
    Prop :=
  ∃ (C : ℂ × ℂ → M) (U : Set (ℂ × ℂ)) (x : ℂ), IsSheetChart J V C U ∧ (x, (0 : ℂ)) ∈ U ∧
    h (y, 0) = C (x, 0) ∧ HasMeridianDiscs J V C x ∧
    ∀ u w : ℂ, (show EM from mfderiv 𝓘(ℝ, ℂ) J (fun s => h (s, 0)) y u) =
      mfderiv 𝓘(ℝ, ℂ) J (fun s => C (s, 0)) x w → u = 0

omit [FiniteDimensional ℝ EM] [IsManifold J ∞ M] [T2Space M] in
/-- A disc read in a chart near one of its points. -/
private theorem exists_reading {V : Set M} {C h : ℂ × ℂ → M} {U : Set (ℂ × ℂ)}
    (hC : IsSheetChart J V C U) {y x : ℂ}
    (hh : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ h (y, 0)) (hx : (x, (0 : ℂ)) ∈ U)
    (he : h (y, 0) = C (x, 0))
    (htr : ∀ u w : ℂ, (show EM from mfderiv 𝓘(ℝ, ℂ) J (fun s => h (s, 0)) y u) =
      mfderiv 𝓘(ℝ, ℂ) J (fun s => C (s, 0)) x w → u = 0) :
    ∃ (S : Set (ℂ × ℂ)) (Q : ℂ × ℂ → ℂ × ℂ), IsOpen S ∧ (y, (0 : ℂ)) ∈ S ∧
      ContDiffOn ℝ ∞ Q S ∧ (∀ q ∈ S, Q q ∈ U ∧ C (Q q) = h q) ∧ Q (y, 0) = (x, 0) ∧
      Bijective (fderiv ℝ Q (y, 0)) ∧ ∀ u : ℂ, (fderiv ℝ Q (y, 0) (u, 0)).2 = 0 → u = 0 := by
  obtain ⟨P, hP, hPe⟩ := id hh
  have hPd : ∀ q ∈ P.source, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ h q := fun q hq => ⟨P, hq, hPe⟩
  set Q : ℂ × ℂ → ℂ × ℂ := fun q => invFunOn C U (h q)
  set S := P.source ∩ h ⁻¹' (C '' U)
  have hS : IsOpen S := ContinuousOn.isOpen_inter_preimage
    (fun q hq => (hPd q hq).contMDiffAt.continuousAt.continuousWithinAt) P.open_source
    (Manifold.isOpen_image_of_isLocalDiffeomorphAt hC.isOpen hC.isLocalDiffeomorphAt)
  have hyS : (y, (0 : ℂ)) ∈ S := ⟨hP, _, hx, he.symm⟩
  have hQC : ∀ q ∈ S, Q q ∈ U ∧ C (Q q) = h q := fun q hq =>
    ⟨invFunOn_mem hq.2, invFunOn_eq hq.2⟩
  have hQd : ∀ q ∈ S, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ Q q := fun q hq =>
    IsLocalDiffeomorphAt.comp (f := h) (g := invFunOn C U) _ _ (hPd q hq.1) (by
      rw [← (hQC q hq).2]
      exact Manifold.isLocalDiffeomorphAt_invFunOn hC.isOpen hC.injOn (hQC q hq).1
        (hC.isLocalDiffeomorphAt _ (hQC q hq).1))
  have hQ0 : Q (y, 0) = (x, 0) := by
    simp only [Q, he, hC.injOn.leftInvOn_invFunOn hx]
  have hQ : ContDiffOn ℝ ∞ Q S := fun q hq =>
    (contMDiffAt_iff_contDiffAt.1 (hQd q hq).contMDiffAt).contDiffWithinAt
  set dQ := fderiv ℝ Q (y, 0)
  have hdQ : HasFDerivAt Q dQ (y, 0) :=
    ((hQ.contDiffAt (hS.mem_nhds hyS)).differentiableAt (by simp)).hasFDerivAt
  have hinj : Injective dQ := fun a b hab => by
    refine ((hQd _ hyS).mfderivToContinuousLinearEquiv (by simp)).injective ?_
    show mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) Q (y, 0) a = mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) Q (y, 0) b
    rw [mfderiv_eq_fderiv]
    exact hab
  refine ⟨S, Q, hS, hyS, hQ, hQC, hQ0, ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩,
    fun u hu => ?_⟩
  have hdC := ((hC.isLocalDiffeomorphAt _ hx).contMDiffAt.mdifferentiableAt
    (by simp)).hasMFDerivAt
  set dC := mfderiv 𝓘(ℝ, ℂ × ℂ) J C (x, 0)
  have hinl : ∀ s : ℂ, HasFDerivAt (fun s : ℂ => (s, (0 : ℂ)))
      (ContinuousLinearMap.inl ℝ ℂ ℂ) s := fun s => (ContinuousLinearMap.inl ℝ ℂ ℂ).hasFDerivAt
  have h2 := HasMFDerivAt.comp (g := C) (f := fun s : ℂ => (s, (0 : ℂ))) x hdC
    (hinl x).hasMFDerivAt
  have hQy : HasFDerivAt (fun s : ℂ => Q (s, 0)) (dQ.comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) y :=
    HasFDerivAt.comp (g := Q) (f := fun s : ℂ => (s, (0 : ℂ))) y hdQ (hinl y)
  have hdC' : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) J C (Q (y, 0)) dC := by
    rw [hQ0]
    exact hdC
  have h1 := HasMFDerivAt.comp (g := C) (f := fun s : ℂ => Q (s, 0)) y hdC' hQy.hasMFDerivAt
  have hev : (fun s : ℂ => h (s, 0)) =ᶠ[𝓝 y] C ∘ fun s : ℂ => Q (s, 0) := by
    filter_upwards [((Continuous.prodMk_left (0 : ℂ)).tendsto' y (y, 0) rfl).eventually
      (hS.eventually_mem hyS)] with s hs
    exact (hQC _ hs).2.symm
  refine htr u (dQ (u, 0)).1 ?_
  rw [(h1.congr_of_eventuallyEq hev).mfderiv]
  erw [h2.mfderiv]
  show dC (dQ (u, 0)) = dC ((dQ (u, 0)).1, 0)
  rw [show ((dQ (u, 0)).1, (0 : ℂ)) = dQ (u, 0) from Prod.ext rfl hu.symm]

omit [FiniteDimensional ℝ EM] [IsManifold J ∞ M] in
/-- **A crossing is exchanged for a meridian disc.** -/
private theorem exists_swap {V : Set M} {h : ℂ × ℂ → M}
    (hh : ∀ y : ℂ, ‖y‖ < 2 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ h (y, 0)) {y₀ : ℂ}
    (hy₀ : ‖y₀‖ < 2) (hcr : IsCrossing J V h y₀) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ h' : ℂ × ℂ → M, (∀ y : ℂ, ‖y‖ < 2 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ h' (y, 0)) ∧
      (∀ y v : ℂ, ρ ≤ ‖y - y₀‖ → h' (y, v) = h (y, v)) ∧
      ∀ y : ℂ, h (y, 0) ∈ V ∨ y = y₀ → h' (y, 0) ∈ V := by
  classical
  obtain ⟨C, U, x, hC, hx, he, hmer, htr⟩ := hcr
  obtain ⟨S, Q, hS, hy₀S, hQ, hQC, hQ0, hQb, hQtr⟩ := exists_reading hC (hh y₀ hy₀) hx he htr
  obtain ⟨e, he0, heU⟩ := Metric.isOpen_iff.1
    (hC.isOpen.preimage (Continuous.prodMk_left (0 : ℂ))) x hx
  obtain ⟨Ψ, Θ, Θ', sa, sb, hΨs, hΨcore, hΨb, hΨid, ⟨hΘ, hΘ'⟩, ⟨hkeep, hkeep'⟩, hnorm⟩ :=
    exists_crossingNormalForm hS hQ hy₀S hQb hQ0 hQtr hC.isOpen isOpen_ball
      (convex_ball x e).isPreconnected (fun y hy => heU hy) (mem_ball_self he0) (mem_ball_self he0)
      (r := ρ / 2) (by positivity)
  obtain ⟨Φ, -, hΦV, hΦC⟩ := hC.exists_move (hΘ'.comp hΘ) fun t q =>
    (hkeep' t _).trans (hkeep t q)
  set τ : ℂ × ℂ → ℂ × ℂ := fun q => (y₀, 0) + Ψ (q - (y₀, 0))
  have hτs : ContDiff ℝ ∞ τ := contDiff_const.add (hΨs.comp (contDiff_id.sub contDiff_const))
  have hτcore : ∀ y : ℂ, τ (y, 0) = (y, 0) := fun y => by simp [τ, hΨcore]
  have hτd : ∀ y : ℂ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ τ (y, 0) := fun y => by
    refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (Eventually.of_forall fun _ => hτs.contDiffAt) ?_ (hΨb (y - y₀))
    have h1 : HasFDerivAt Ψ (fderiv ℝ Ψ (y - y₀, 0)) ((y, (0 : ℂ)) - (y₀, 0)) := by
      simpa using (hΨs.differentiable (by simp) (y - y₀, 0)).hasFDerivAt
    exact (h1.comp (y, (0 : ℂ)) ((hasFDerivAt_id _).sub_const _)).const_add _
  -- the germ at the crossing
  obtain ⟨η, hη, hgerm⟩ : ∃ η > 0, ∀ p : ℂ × ℂ, ‖p‖ < η →
      Φ (h (τ ((y₀, 0) + p))) = C (normalGerm x sa sb p) := by
    have ht : Tendsto (fun p => (y₀, (0 : ℂ)) + Ψ p) (𝓝 0) (𝓝 (y₀, 0)) := by
      refine (continuous_const.add hΨs.continuous).tendsto' _ _ ?_
      rw [Pi.add_apply, show (0 : ℂ × ℂ) = (0, 0) from rfl, hΨcore]
      simp
    obtain ⟨η, hη, hη'⟩ :=
      Metric.eventually_nhds_iff.1 ((ht.eventually (hS.eventually_mem hy₀S)).and hnorm)
    refine ⟨η, hη, fun p hp => ?_⟩
    obtain ⟨hpS, hpe⟩ := hη' (show dist p 0 < η by rwa [dist_zero_right])
    show Φ (h ((y₀, 0) + Ψ ((y₀, 0) + p - (y₀, 0)))) = _
    rw [add_sub_cancel_left, ← (hQC _ hpS).2, hΦC _ (hQC _ hpS).1]
    exact congrArg C hpe
  obtain ⟨c, ⟨hc0, hc1⟩, δ, hδ⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT (show 0 < min η (ρ / 2) by positivity)) hmer).exists
  have hcη : c < η := hc1.trans_le (min_le_left _ _)
  have hcρ : c < ρ / 2 := hc1.trans_le (min_le_right _ _)
  -- reparametrise the meridian disc
  set A : ℂ × ℂ →L[ℝ] ℂ × ℂ := c⁻¹ • (flipCLM sa).prodMap (flipCLM sb)
  set L : ℂ × ℂ → ℂ × ℂ := fun q => A (q - (y₀, 0))
  have hA : ∀ u, A u = (c⁻¹ • sheetFlip sa u.1, c⁻¹ • sheetFlip sb u.2) := fun u => by
    simp only [A, ← flipCLM_apply]
    rfl
  have hLd : ∀ q, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ L q := fun q => by
    refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (Eventually.of_forall fun _ => (A.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt)
      (A.hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const _)) ?_
    have hi : Injective A := fun u u' huu => by
      rw [hA, hA, Prod.ext_iff] at huu
      have h1 := congrArg (sheetFlip sa) (smul_right_injective ℂ (inv_ne_zero hc0.ne') huu.1)
      have h2 := congrArg (sheetFlip sb) (smul_right_injective ℂ (inv_ne_zero hc0.ne') huu.2)
      rw [sheetFlip_sheetFlip, sheetFlip_sheetFlip] at h1 h2
      exact Prod.ext h1 h2
    exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  have hL : ∀ y : ℂ, L (y, 0) = ((L (y, 0)).1, 0) := fun y =>
    Prod.ext rfl (by simp [L, hA, sheetFlip_zero])
  have hnL : ∀ y : ℂ, ‖(L (y, 0)).1‖ = ‖y - y₀‖ / c := fun y => by
    simp [L, hA, PlumbedDiscs.norm_sheetFlip, abs_of_pos hc0, inv_mul_eq_div]
  set h' : ℂ × ℂ → M := fun q => if ‖q.1 - y₀‖ < c then Φ.symm (δ (L q)) else h (τ q) with hh'
  have hd : ∀ y : ℂ, ‖y‖ < 2 →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ (fun q => h (τ q)) (y, 0) := fun y hy =>
    IsLocalDiffeomorphAt.comp (f := τ) (g := h) _ _ (hτd y) (by rw [hτcore]; exact hh y hy)
  have hside : ∀ y : ℂ, ‖y - y₀‖ = c → h' =ᶠ[𝓝 (y, 0)] fun q => h (τ q) := fun y hy => by
    obtain ⟨η', hη', hδg⟩ := hδ.germ
    have hLc : Continuous L := A.continuous.comp (continuous_id.sub continuous_const)
    have h1 : ∀ᶠ p in 𝓝 (L (y, 0)), |‖p.1‖ - 1| < η' ∧ ‖p.2‖ < η' := by
      refine (((continuous_fst.norm).sub continuous_const).abs.continuousAt.eventually_lt_const
        ?_).and ((continuous_snd.norm).continuousAt.eventually_lt_const ?_)
      · show |‖(L (y, 0)).1‖ - 1| < η'
        rw [hnL, hy, div_self hc0.ne', sub_self, abs_zero]
        exact hη'
      · rw [hL]
        simpa using hη'
    have h2 : ∀ᶠ q in 𝓝 (y, (0 : ℂ)), ‖q - (y₀, 0)‖ < η := by
      refine ((continuous_id.sub continuous_const).norm).continuousAt.eventually_lt_const ?_
      simpa [Prod.norm_def, hy] using And.intro hcη hη
    filter_upwards [hLc.continuousAt.eventually h1, h2] with q ⟨hq1, hq2⟩ hq3
    simp only [hh']
    split_ifs
    · refine Φ.injective ?_
      show Φ (Φ.symm (δ (L q))) = Φ (h (τ q))
      rw [Φ.apply_symm_apply, hδg _ _ hq1 hq2, meridianGerm,
        ← add_sub_cancel ((y₀, (0 : ℂ))) q, hgerm _ hq3]
      simp [normalGerm, L, hA, hc0.ne']
    · rfl
  have hcn : Continuous fun q : ℂ × ℂ => ‖q.1 - y₀‖ := (continuous_fst.sub continuous_const).norm
  refine ⟨h', fun y hy => ?_, fun y v hy => ?_, fun y hy => ?_⟩
  · rcases lt_trichotomy ‖y - y₀‖ c with hlt | heq | hgt
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp (f := fun q => δ (L q)) (g := Φ.symm) _ _
          (IsLocalDiffeomorphAt.comp (f := L) (g := δ) _ _ (hLd _) ?_)
          (Φ.symm.isLocalDiffeomorph _)) ?_
      · rw [hL]
        refine hδ.isLocalDiffeomorphAt _ ?_
        rw [hnL, div_lt_iff₀ hc0]
        linarith
      · filter_upwards [(hcn.continuousAt (x := (y, (0 : ℂ)))).eventually_lt_const hlt] with q hq
        exact (if_pos hq).symm
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hd y hy) (hside y heq).symm
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hd y hy) ?_
      filter_upwards [(hcn.continuousAt (x := (y, (0 : ℂ)))).eventually_const_lt hgt] with q hq
      exact (if_neg hq.not_gt).symm
  · show (if ‖y - y₀‖ < c then Φ.symm (δ (L (y, v))) else h (τ (y, v))) = h (y, v)
    rw [if_neg (by linarith), show τ (y, v) = (y, v) by
      simp only [τ]
      rw [hΨid _ (show ρ / 2 ≤ ‖y - y₀‖ by linarith), add_sub_cancel]]
  · show (if ‖y - y₀‖ < c then Φ.symm (δ (L (y, 0))) else h (τ (y, 0))) ∈ V
    split_ifs with hyc
    · refine hΦV _ ?_
      rw [Φ.apply_symm_apply, hL]
      exact hδ.mem _ (by rw [hnL, div_lt_one hc0]; exact hyc)
    · rw [hτcore]
      refine hy.resolve_right fun h0 => hyc ?_
      rw [h0, sub_self, norm_zero]
      exact hc0

omit [FiniteDimensional ℝ EM] [IsManifold J ∞ M] in
/-- Finitely many crossings are exchanged one after the other. -/
private theorem exists_cleared {V : Set M} {g : ℂ × ℂ → M} (S : Finset ℂ) :
    ∀ h : ℂ × ℂ → M, (∀ y : ℂ, ‖y‖ < 2 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ h (y, 0)) →
      (∃ η > 0, ∀ y v : ℂ, |‖y‖ - 1| < η → ‖v‖ < η → h (y, v) = g (y, v)) →
      (∀ y : ℂ, ‖y‖ < 1 → h (y, 0) ∈ V ∨ y ∈ S) →
      (∀ y ∈ S, ‖y‖ < 1 ∧ IsCrossing J V h y) → ∃ δ, IsRimDisc J V g δ := by
  classical
  induction S using Finset.induction_on with
  | empty => exact fun h hd hg hV _ => ⟨h, hd, hg, fun y hy => (hV y hy).resolve_right (by simp)⟩
  | insert y₀ S hy₀S IH =>
    intro h hd ⟨η, hη, hg⟩ hV hS
    obtain ⟨hy₀, hcr⟩ := hS y₀ (Finset.mem_insert_self _ _)
    obtain ⟨ρ, ⟨hρ1, hρS⟩, hρ⟩ : ∃ ρ : ℝ, (ρ < 1 - ‖y₀‖ ∧ ∀ y ∈ S, ρ < ‖y - y₀‖) ∧ 0 < ρ := by
      have h1 : ∀ᶠ ρ in 𝓝 (0 : ℝ), ρ < 1 - ‖y₀‖ ∧ ∀ y ∈ S, ρ < ‖y - y₀‖ :=
        (eventually_lt_nhds (by linarith)).and ((Finset.eventually_all S).2 fun y hy =>
          eventually_lt_nhds (norm_pos_iff.2 (sub_ne_zero.2 fun e => hy₀S (e ▸ hy))))
      exact ((h1.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin :
        ∀ᶠ ρ in 𝓝[>] (0 : ℝ), _ ∧ 0 < ρ).exists
    obtain ⟨h', hd', hoff, hV'⟩ := exists_swap hd (hy₀.trans one_lt_two) hcr hρ
    refine IH h' hd' ⟨min η (1 - ‖y₀‖ - ρ), lt_min hη (by linarith), fun y v hy hv => ?_⟩
      (fun y hy => ?_) fun y hy => ?_
    · rw [hoff y v]
      · exact hg y v (hy.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _))
      · linarith [(abs_lt.1 hy).1, min_le_right η (1 - ‖y₀‖ - ρ), norm_sub_norm_le y y₀]
    · rcases hV y hy with h1 | h1
      · exact Or.inl (hV' y (Or.inl h1))
      · rcases Finset.mem_insert.1 h1 with h1 | h1
        · exact Or.inl (hV' y (Or.inr h1))
        · exact Or.inr h1
    · obtain ⟨hy1, C, U, x, hC, hx, he, hmer, htr⟩ := hS y (Finset.mem_insert_of_mem hy)
      have hev : (fun s : ℂ => h' (s, 0)) =ᶠ[𝓝 y] fun s => h (s, 0) := by
        filter_upwards [(continuous_id.sub continuous_const).norm.continuousAt.eventually_const_lt
          (hρS y hy)] with s hs
        exact hoff s 0 hs.le
      refine ⟨hy1, C, U, x, hC, hx, hev.eq_of_nhds.trans he, hmer, fun u w huw => htr u w ?_⟩
      rw [hev.mfderiv_eq] at huw
      exact huw

variable {O : Set M} {g δ : ℂ × ℂ → M} {κ : Type*} [Finite κ] {D : PlumbedDiscs J M κ}

/-- A rim disc is pushed, relative to its collar, to meet the family in finitely many transverse
crossings with simple points. -/
private theorem exists_pushed (hdim : finrank ℝ EM = 4) (hO : IsOpen O)
    (hδ : IsRimDisc J O g δ) (hrim : ∀ i x, ‖x‖ = 1 → D.toFun i (x, 0) ∉ O)
    (hg : ∀ y, ‖y‖ = 1 → g (y, 0) ∉ D.support) :
    ∃ δ₁ : ℂ × ℂ → M, IsRimDisc J O g δ₁ ∧ {y : ℂ | ‖y‖ < 1 ∧ δ₁ (y, 0) ∈ D.support}.Finite ∧
      ∀ y, ‖y‖ < 1 → δ₁ (y, 0) ∈ D.support → ∃ i x, D.IsSimple i x ∧
        δ₁ (y, 0) = D.toFun i (x, 0) ∧
        ∀ u w : ℂ, (show EM from mfderiv 𝓘(ℝ, ℂ) J (fun s => δ₁ (s, 0)) y u) =
          mfderiv 𝓘(ℝ, ℂ) J (fun s => D.toFun i (s, 0)) x w → u = 0 := by
  have : CompleteSpace EM := FiniteDimensional.complete ℝ EM
  set K : Set ℂ := closedBall 0 1
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKm : ∀ y : ℂ, y ∈ K ↔ ‖y‖ ≤ 1 := fun y => mem_closedBall_zero_iff
  set N₀ : Set (ℂ × ℂ) := {p | IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ δ p}
  have hN₀ : IsOpen N₀ := isOpen_iff_mem_nhds.2 fun p hp => by
    obtain ⟨P, hP, hPe⟩ := hp
    exact mem_of_superset (P.open_source.mem_nhds hP) fun q hq => ⟨P, hq, hPe⟩
  have hδc : ContinuousOn δ N₀ := fun p hp =>
    (IsLocalDiffeomorphAt.contMDiffAt hp).continuousAt.continuousWithinAt
  have hKN : ∀ y ∈ K, (y, (0 : ℂ)) ∈ N₀ := fun y hy =>
    hδ.isLocalDiffeomorphAt y (((hKm y).1 hy).trans_lt one_lt_two)
  obtain ⟨η, hη, hgerm⟩ := hδ.germ
  -- the part of the disc to be pushed
  obtain ⟨r, hr0, hr1, hrE⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ y : ℂ, r ≤ ‖y‖ → ‖y‖ ≤ 1 → δ (y, 0) ∉ D.support := by
    have hc : ContinuousOn (fun y : ℂ => δ (y, 0)) K := hδc.comp (by fun_prop) hKN
    obtain ⟨r, hr, hsub⟩ := exists_lt_subset_ball
      (hc.preimage_isClosed_of_isClosed isClosed_closedBall D.isClosed_support)
      (show K ∩ (fun y : ℂ => δ (y, 0)) ⁻¹' D.support ⊆ ball 0 1 from fun y ⟨hy, hys⟩ => by
        rw [mem_ball_zero_iff]
        refine ((hKm y).1 hy).lt_of_ne fun h1 => hg y h1 ?_
        rw [← hgerm y 0 (by simpa [h1] using hη) (by simpa using hη)]
        exact hys)
    exact ⟨max r (1 / 2), by positivity, max_lt hr (by norm_num), fun y hy hy1 hys => by
      linarith [le_max_left r (1 / 2), mem_ball_zero_iff.1 (hsub ⟨(hKm y).2 hy1, hys⟩)]⟩
  let χ : ContDiffBump (0 : ℂ) := ⟨r + (1 - r) / 3, r + 2 * (1 - r) / 3, by linarith, by linarith⟩
  have hχr : χ.rOut < 1 := show r + 2 * (1 - r) / 3 < 1 by linarith
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hχ0 : ∀ y : ℂ, χ.rOut ≤ ‖y‖ → χ y = 0 := fun y hy => χ.zero_of_le_dist (by simpa using hy)
  have hχne : ∀ y : ℂ, ‖y‖ < r → χ y ≠ 0 := fun y hy => by
    rw [χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2
      (show ‖y‖ ≤ r + (1 - r) / 3 by linarith))]
    exact one_ne_zero
  -- the coefficient
  obtain ⟨A, ⟨hAN, hAO, hAs, hAb⟩, hAt, hAd⟩ := exists_of_eventually_of_ae
    (P := fun A => (∀ y ∈ K, push χ A y ∈ N₀) ∧
      (∀ y ∈ closedBall (0 : ℂ) χ.rOut, push χ A y ∈ N₀ ∩ δ ⁻¹' O) ∧
      (∀ y ∈ K ∩ {y : ℂ | r ≤ ‖y‖}, push χ A y ∈ N₀ ∩ δ ⁻¹' D.supportᶜ) ∧
      ∀ y ∈ K, Bijective (fderiv ℝ (pushMap χ A) (y, 0)))
    (Q := fun A => (∀ i, ∀ y : ℂ, χ y ≠ 0 → push χ A y ∈ N₀ → ∀ s ∈ ball (0 : ℂ) 1,
        δ (push χ A y) = D.toFun i (s, 0) → ∀ u w : ℂ,
          (show EM from mfderiv 𝓘(ℝ, ℂ) J (fun z => δ (push χ A z)) y u) =
            mfderiv 𝓘(ℝ, ℂ) J (fun s => D.toFun i (s, 0)) s w → u = 0 ∧ w = 0) ∧
      ∀ z ∈ D.pairs, ∀ y : ℂ, χ y ≠ 0 → push χ A y ∈ N₀ → ∀ s ∈ (univ : Set ℝ),
        δ (push χ A y) ≠ D.toFun z.1.1 (z.1.2, 0))
    (Filter.eventually_and.2 ⟨eventually_push_mem hχ.continuous hK hN₀ hKN,
      Filter.eventually_and.2 ⟨eventually_push_mem hχ.continuous (isCompact_closedBall _ _)
        (hδc.isOpen_inter_preimage hN₀ hO) (fun y hy => by
          have hy' : ‖y‖ < 1 := (mem_closedBall_zero_iff.1 hy).trans_lt hχr
          exact ⟨hKN y ((hKm y).2 hy'.le), hδ.mem y hy'⟩),
      Filter.eventually_and.2 ⟨eventually_push_mem hχ.continuous
        (hK.inter_right (isClosed_le continuous_const continuous_norm))
        (hδc.isOpen_inter_preimage hN₀ D.isClosed_support.isOpen_compl)
        (fun y hy => ⟨hKN y hy.1, hrE y hy.2 ((hKm y).1 hy.1)⟩),
      eventually_bijective_fderiv_pushMap hχ1 hK⟩⟩⟩)
    (Filter.eventually_and.2 ⟨ae_all_iff.2 fun i => ae_transverse_surface hN₀ (fun _ hp => hp) hdim
        hχ1 _ isOpen_ball (((D.contMDiffOn i).comp (contDiff_id.prodMk
          contDiff_const).contMDiff.contMDiffOn fun s hs =>
            ⟨ball_subset_ball one_le_two hs, mem_ball_self D.radius_pos⟩).of_le (by simp))
        Complex.finrank_real_complex,
      (ae_ball_iff (Finset.countable_toSet D.pairs)).2 fun z _ => ae_ne_of_finrank_lt hN₀
        (fun _ hp => hp) hdim hχ1 _ isOpen_univ
        (contMDiffOn_const (c := D.toFun z.1.1 (z.1.2, 0))) (by simp)⟩)
  set δ₁ : ℂ × ℂ → M := fun p => δ (pushMap χ A p)
  have hfix : ∀ y v : ℂ, χ.rOut ≤ ‖y‖ → δ₁ (y, v) = δ (y, v) := fun y v hy => by
    simp only [δ₁, pushMap_eq_of_eq_zero A (p := (y, v)) (hχ0 y hy)]
  have hδ₁ : IsRimDisc J O g δ₁ := by
    refine ⟨fun y hy => ?_, ⟨min η (1 - χ.rOut), lt_min hη (by linarith), fun y v hy hv => ?_⟩,
      fun y hy => ?_⟩
    · rcases le_or_gt ‖y‖ 1 with hy1 | hy1
      · exact IsLocalDiffeomorphAt.comp (f := pushMap χ A) (g := δ) _ _
          (isLocalDiffeomorphAt_pushMap hχ A (hAb y ((hKm y).2 hy1))) (hAN y ((hKm y).2 hy1))
      · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
          (hδ.isLocalDiffeomorphAt y hy) ?_
        filter_upwards [(continuous_fst.norm.continuousAt
          (x := (y, (0 : ℂ)))).eventually_const_lt (hχr.trans hy1)] with q hq
        exact (hfix q.1 q.2 hq.le).symm
    · rw [hfix y v (by linarith [(abs_lt.1 hy).1, min_le_right η (1 - χ.rOut)])]
      exact hgerm y v (hy.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _))
    · rcases le_or_gt ‖y‖ χ.rOut with hy' | hy'
      · exact (hAO y (mem_closedBall_zero_iff.2 hy')).2
      · rw [hfix y 0 hy'.le]
        exact hδ.mem y hy
  have hlt : ∀ y : ℂ, ‖y‖ ≤ 1 → δ₁ (y, 0) ∈ D.support → ‖y‖ < r := fun y hy hys =>
    not_le.1 fun hry => (hAs y ⟨(hKm y).2 hy, hry⟩).2 hys
  have hcross : ∀ y : ℂ, ‖y‖ < r → ∀ i, ∀ s : ℂ, ‖s‖ ≤ 1 → δ₁ (y, 0) = D.toFun i (s, 0) →
      D.IsSimple i s ∧ ∀ u w : ℂ,
        (show EM from mfderiv 𝓘(ℝ, ℂ) J (fun z => δ₁ (z, 0)) y u) =
          mfderiv 𝓘(ℝ, ℂ) J (fun t => D.toFun i (t, 0)) s w → u = 0 ∧ w = 0 := by
    intro y hy i s hs he
    have hy1 : ‖y‖ < 1 := hy.trans hr1
    have hyN := hAN y ((hKm y).2 hy1.le)
    have hs1 : ‖s‖ < 1 := hs.lt_of_ne fun h1 => hrim i s h1 (he ▸ hδ₁.mem y hy1)
    have hne := fun z hz => hAd z hz y (hχne y hy) hyN 0 (mem_univ _)
    refine ⟨⟨hs1, fun z hz => ⟨fun e => hne z hz ?_, fun e => hne z hz ?_⟩⟩,
      hAt i y (hχne y hy) hyN s (mem_ball_zero_iff.2 hs1) he⟩
    · rw [e]; exact he
    · refine he.trans ?_
      have hp := D.plumbed z hz 0 0 (by simpa using D.radius_pos) (by simpa using D.radius_pos)
      simp only [add_zero, sheetFlip_zero] at hp
      rw [hp, e]
  refine ⟨δ₁, hδ₁, ?_, fun y hy hys => ?_⟩
  · have hfin : ∀ i, ((closedBall (0 : ℂ) r ×ˢ closedBall (0 : ℂ) 1) ∩
        {z : ℂ × ℂ | ‖z.1‖ < r ∧ δ₁ (z.1, 0) = D.toFun i (z.2, 0)}).Finite := fun i => by
      refine finite_inter_of_eventually ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
        fun z hz => ?_
      have hz1 : ‖z.1‖ < 2 := by linarith [mem_closedBall_zero_iff.1 hz.1]
      have hz2 : ‖z.2‖ < 2 := by linarith [mem_closedBall_zero_iff.1 hz.2]
      have hdy : MDifferentiableAt 𝓘(ℝ, ℂ) J (fun t => δ₁ (t, 0)) z.1 :=
        ((hδ₁.isLocalDiffeomorphAt z.1 hz1).contMDiffAt.mdifferentiableAt (by simp)).comp z.1
          (f := fun t : ℂ => (t, (0 : ℂ)))
          (ContinuousLinearMap.inl ℝ ℂ ℂ).differentiableAt.mdifferentiableAt
      have hds : MDifferentiableAt 𝓘(ℝ, ℂ) J (fun t => D.toFun i (t, 0)) z.2 :=
        ((D.isLocalDiffeomorphAt_toFun i (z := (z.2, 0)) ⟨mem_ball_zero_iff.2 hz2,
          mem_ball_self D.radius_pos⟩).contMDiffAt.mdifferentiableAt (by simp)).comp z.2
          (f := fun t : ℂ => (t, (0 : ℂ)))
          (ContinuousLinearMap.inl ℝ ℂ ℂ).differentiableAt.mdifferentiableAt
      by_cases he : δ₁ (z.1, 0) = D.toFun i (z.2, 0)
      · have hy : ‖z.1‖ < r := hlt z.1 ((mem_closedBall_zero_iff.1 hz.1).trans hr1.le)
          (mem_iUnion.2 ⟨i, z.2, hz.2, he.symm⟩)
        exact (eventually_eq_of_transverse hdy hds he
          (hcross z.1 hy i z.2 (mem_closedBall_zero_iff.1 hz.2) he).2).mono fun w hw hwP => hw hwP.2
      · exact ((hdy.continuousAt.comp continuous_fst.continuousAt).ne_iff_eventually_ne
          (hds.continuousAt.comp continuous_snd.continuousAt)).1 he |>.mono
          fun w hw hwP => absurd hwP.2 hw
    refine ((finite_iUnion hfin).image Prod.fst).subset fun y ⟨hy, hys⟩ => ?_
    obtain ⟨i, s, hs, he⟩ := mem_iUnion.1 hys
    exact ⟨(y, s), mem_iUnion.2 ⟨i, ⟨mem_closedBall_zero_iff.2 (hlt y hy.le hys).le, hs⟩,
      hlt y hy.le hys, he.symm⟩, rfl⟩
  · obtain ⟨i, s, hs, he⟩ := mem_iUnion.1 hys
    obtain ⟨hsimp, htr⟩ :=
      hcross y (hlt y hy.le hys) i s (mem_closedBall_zero_iff.1 hs) he.symm
    exact ⟨i, s, hsimp, he.symm, fun u w huw => (htr u w huw).1⟩

/-- **Rim discs avoid discs with meridian discs.**  If each disc of a plumbed family, with
circle outside `O` and open disc in it, has a meridian disc in the complement of the family in
`O`, a rim disc in `O` with circle off the family can be chosen in that complement. -/
theorem IsRimDisc.exists_avoid (hdim : finrank ℝ EM = 4) (hO : IsOpen O)
    (hδ : IsRimDisc J O g δ) (hrim : ∀ i x, ‖x‖ = 1 → D.toFun i (x, 0) ∉ O)
    (hin : ∀ i x, ‖x‖ < 1 → D.toFun i (x, 0) ∈ O)
    (hg : ∀ y, ‖y‖ = 1 → g (y, 0) ∉ D.support)
    (hmer : ∀ i, ∃ x, D.IsSimple i x ∧ HasMeridianDiscs J (O \ D.support) (D.toFun i) x) :
    ∃ δ', IsRimDisc J (O \ D.support) g δ' := by
  classical
  obtain ⟨δ₁, hδ₁, hfin, hcr⟩ := exists_pushed hdim hO hδ hrim hg
  refine exists_cleared hfin.toFinset δ₁ hδ₁.isLocalDiffeomorphAt hδ₁.germ
    (fun y hy => ?_) fun y hy => ?_
  · by_cases hys : δ₁ (y, 0) ∈ D.support
    · exact Or.inr (hfin.mem_toFinset.2 ⟨hy, hys⟩)
    · exact Or.inl ⟨hδ₁.mem y hy, hys⟩
  · obtain ⟨hy1, hys⟩ := hfin.mem_toFinset.1 hy
    obtain ⟨i, x, hx, he, htr⟩ := hcr y hy1 hys
    obtain ⟨U, hU, hUx⟩ := D.exists_isSheetChart hO i
    obtain ⟨x₀, hx₀, hmer₀⟩ := hmer i
    exact ⟨hy1, D.toFun i, U, x, hU, hUx x hx (hin i x hx.1), he,
      D.hasMeridianDiscs_of_isSimple hO (hin i) hx₀ hx hmer₀, htr⟩

end DiscEmbedding
