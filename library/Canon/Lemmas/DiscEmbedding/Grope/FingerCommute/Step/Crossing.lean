/-
Oriented thickenings and transverse crossings for one finger move.
-/
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Chart
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.SimplyConnectedFour.Position.FingerModel
import Canon.Manifold.Orientation

/-!
# Crossings of thickened discs

Thickenings of plumbed discs that preserve orientation, the transversality of the two sheets at a
pair, and that of a sheet in the graph of the finger profile and a sheet in the first plane.

## Main definitions and results

* `DiscEmbedding.PlumbedDiscs.PreservesOrientation`.
* `DiscEmbedding.PlumbedDiscs.eq_zero_of_crossing`.
-/

open Set Metric Filter Topology
open scoped Manifold ContDiff
open SimplyConnectedFour.Finger (pt)

noncomputable section

namespace DiscEmbedding.PlumbedDiscs

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {D : PlumbedDiscs J M ι} {W T : Set M}

/-- Every thickened disc preserves orientation. -/
def PreservesOrientation [IsManifold J 1 M] (D : PlumbedDiscs J M ι)
    (ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (Module.finrank ℝ (ℂ × ℂ))))
    (o : Manifold.Orientation J M) : Prop :=
  ∀ i, ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius,
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o (D.toFun i) p

section Oriented

variable [IsManifold J 1 M] {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (Module.finrank ℝ (ℂ × ℂ)))}
  {o : Manifold.Orientation J M}

/-- Thickenings equal to those of the discs near a point beyond the rims preserve orientation. -/
theorem PreservesOrientation.of_eventuallyEq [FiniteDimensional ℝ EM]
    (hD : D.PreservesOrientation ν o) {r : ℝ} (hr : 0 < r) {i : ι} {k : ℂ × ℂ → M}
    (hk : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) J ∞ k (ball 0 2 ×ˢ ball 0 r))
    (hb : ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r,
      Function.Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J k p))
    (he : k =ᶠ[𝓝 ((3 / 2 : ℂ), 0)] D.toFun i) {p : ℂ × ℂ}
    (hp : p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o k p :=
  Manifold.Orientation.PreservesAt.of_isPreconnected
    ((convex_ball _ _).prod (convex_ball _ _)).isPreconnected
    (fun q hq => ((hk.contMDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds hq)).of_le (by simp)))
    hb (x₀ := ((3 / 2 : ℂ), 0))
    ⟨mem_ball_zero_iff.2 (by norm_num), mem_ball_self hr⟩
    ((hD i _ ⟨mem_ball_zero_iff.2 (by norm_num), mem_ball_self D.radius_pos⟩).congr_of_eventuallyEq
      he.symm) hp

end Oriented

/-- The sheets at a pair are transverse. -/
theorem eq_zero_of_mfderiv_eq (D : PlumbedDiscs J M ι) {z : (ι × ℂ) × (ι × ℂ)} (hz : z ∈ D.pairs)
    {u w : ℂ} (h : (show EM from mfderiv 𝓘(ℝ, ℂ × ℂ) J (D.toFun z.1.1) (z.1.2, 0) (u, 0)) =
      mfderiv 𝓘(ℝ, ℂ × ℂ) J (D.toFun z.2.1) (z.2.2, 0) (w, 0)) : u = 0 ∧ w = 0 := by
  have hdom : ∀ k {c : ℂ}, ‖c‖ < 1 → (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius) ∈ 𝓝 (c, (0 : ℂ)) ∧
      MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) J (D.toFun k) (c, 0) := fun k c hc => by
    have hm : (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius) ∈ 𝓝 (c, (0 : ℂ)) :=
      (isOpen_ball.prod isOpen_ball).mem_nhds
        ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_self D.radius_pos⟩
    exact ⟨hm, ((D.contMDiffOn k).contMDiffAt hm).mdifferentiableAt (by simp)⟩
  obtain ⟨hn₁, hn₂⟩ := D.norm_pairs z hz
  obtain ⟨hm₁, hd₁⟩ := hdom z.1.1 (c := z.1.2) (by linarith [D.radius_pos])
  obtain ⟨hm₂, hd₂⟩ := hdom z.2.1 (c := z.2.2) (by linarith [D.radius_pos])
  let F : ℂ →L[ℝ] ℂ := if D.sign z then ContinuousLinearMap.id ℝ ℂ else Complex.conjCLE
  have hF : ∀ c, F c = sheetFlip (D.sign z) c := fun c => by
    simp only [F, sheetFlip]
    split_ifs <;> simp
  let R : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
    (F.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).prod (F.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))
  let S : ℂ × ℂ → ℂ × ℂ := fun q => (z.2.2, 0) + R (q - (z.1.2, 0))
  have hS : HasFDerivAt S R (z.1.2, 0) :=
    (R.hasFDerivAt.comp _ ((hasFDerivAt_id _).sub_const _)).const_add _
  have hS0 : S (z.1.2, 0) = (z.2.2, 0) := by simp [S]
  have he : D.toFun z.1.1 =ᶠ[𝓝 (z.1.2, 0)] D.toFun z.2.1 ∘ S := by
    filter_upwards [ball_mem_nhds _ D.radius_pos] with q hq
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_zero_right] at hq
    have := D.plumbed z hz (q.1 - z.1.2) q.2 hq.1 hq.2
    rw [add_sub_cancel] at this
    simpa [S, R, hF] using this
  have hd : mfderiv 𝓘(ℝ, ℂ × ℂ) J (D.toFun z.2.1 ∘ S) (z.1.2, 0) (u, 0) =
      mfderiv 𝓘(ℝ, ℂ × ℂ) J (D.toFun z.2.1) (z.2.2, 0) (R (u, 0)) := by
    rw [mfderiv_comp _ (by rw [hS0]; exact hd₂) hS.hasMFDerivAt.mdifferentiableAt,
      hS.hasMFDerivAt.mfderiv, hS0]
    rfl
  rw [he.mfderiv_eq] at h
  have h' : R (u, 0) = (w, 0) :=
    (D.bijective_mfderiv _ _ (mem_of_mem_nhds hm₂)).1 (hd.symm.trans h)
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
  refine ⟨?_, ?_⟩
  · simpa [R, hF, sheetFlip_sheetFlip, sheetFlip_zero] using congrArg (sheetFlip (D.sign z)) h2
  · simpa [R, hF, sheetFlip_zero] using h1.symm

/-- Along a chart a sheet in the graph of the profile and a sheet in the first plane are
transverse at `(0, 0, 0, ±2)`. -/
theorem eq_zero_of_crossing {e : ℂ × ℂ → M}
    (he : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) J ∞ e) (hinj : Function.Injective e) {s : ℝ}
    (hs : s = 1 ∨ s = -1) {k k' : ℂ × ℂ → M} {x x' u v : ℂ}
    (hk : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) J k (x, 0))
    (hki : Function.Injective (mfderiv 𝓘(ℝ, ℂ × ℂ) J k (x, 0)))
    (hk' : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) J k' (x', 0))
    (hk'i : Function.Injective (mfderiv 𝓘(ℝ, ℂ × ℂ) J k' (x', 0)))
    (hx : k (x, 0) = e (pt 0 0 0 (2 * s))) (hx' : k' (x', 0) = e (pt 0 0 0 (2 * s)))
    (hA : ∀ᶠ y in 𝓝 x, ∃ z, k (y, 0) = e z ∧ z.2.re = 0 ∧ z.1.re = s * z.2.im - 2)
    (hB : ∀ᶠ y in 𝓝 x', ∃ z, k' (y, 0) = e z ∧ z.1 = 0)
    (huv : (show EM from mfderiv 𝓘(ℝ, ℂ × ℂ) J k (x, 0) (u, 0)) =
      mfderiv 𝓘(ℝ, ℂ × ℂ) J k' (x', 0) (v, 0)) : u = 0 ∧ v = 0 := by
  set q₀ := pt 0 0 0 (2 * s)
  set g := Function.invFunOn e univ
  have hg : ∀ z, g (e z) = z := fun z => hinj.injOn.leftInvOn_invFunOn (mem_univ z)
  have hgl := Manifold.isLocalDiffeomorphAt_invFunOn isOpen_univ hinj.injOn (mem_univ q₀) (he q₀)
  have hgd : MDifferentiableAt J 𝓘(ℝ, ℂ × ℂ) g (e q₀) :=
    hgl.contMDiffAt.mdifferentiableAt (by simp)
  have hgi : Function.Injective (mfderiv J 𝓘(ℝ, ℂ × ℂ) g (e q₀)) :=
    (hgl.mfderivToContinuousLinearEquiv (by simp)).injective
  have hder : ∀ (m : ℂ × ℂ → M) (c : ℂ), MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) J m (c, 0) →
      m (c, 0) = e q₀ → ∀ t : ℂ,
        HasFDerivAt (fun y => g (m (y, 0))) (fderiv ℝ (fun y => g (m (y, 0))) c) c ∧
        fderiv ℝ (fun y => g (m (y, 0))) c t = mfderiv J 𝓘(ℝ, ℂ × ℂ) g (e q₀)
          (mfderiv 𝓘(ℝ, ℂ × ℂ) J m (c, 0) (t, 0)) := fun m c h1 hc t => by
    have h2 : MDifferentiableAt J 𝓘(ℝ, ℂ × ℂ) g (m (c, 0)) := hc.symm ▸ hgd
    have h3 := ((h2.hasMFDerivAt.comp (c, 0) h1.hasMFDerivAt).hasFDerivAt).comp c
      (f := fun y : ℂ => (y, (0 : ℂ))) (ContinuousLinearMap.inl ℝ ℂ ℂ).hasFDerivAt
    refine ⟨h3.differentiableAt.hasFDerivAt, ?_⟩
    rw [show (fun y => g (m (y, 0))) = (g ∘ m) ∘ fun y => (y, (0 : ℂ)) from rfl, h3.fderiv, hc]
    rfl
  obtain ⟨hAd, hAu⟩ := hder k x hk hx u
  obtain ⟨hBd, hBv⟩ := hder k' x' hk' hx' v
  set d := fderiv ℝ (fun y => g (k (y, 0))) x u with hd
  have hdB : fderiv ℝ (fun y => g (k' (y, 0))) x' v = d :=
    hBv.trans ((congrArg (fun y : EM => mfderiv J 𝓘(ℝ, ℂ × ℂ) g (e q₀) y) huv.symm).trans hAu.symm)
  have hd1 : d.1 = 0 := by
    have h1 := hBd.fst.congr_of_eventuallyEq (f₁ := fun _ => (0 : ℂ))
      (hB.mono fun y ⟨z, hz, h0⟩ => by simp [hz, hg, h0])
    have h2 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) ((hasFDerivAt_const (0 : ℂ) x').unique h1)
    simpa [← hdB] using h2.symm
  have hd2 : d.2.re = 0 ∧ d.1.re - s * d.2.im = 0 := by
    have h1 := ((Complex.reCLM.hasFDerivAt.comp x hAd.snd).prodMk
      ((Complex.reCLM.hasFDerivAt.comp x hAd.fst).sub
        ((Complex.imCLM.hasFDerivAt.comp x hAd.snd).const_mul s))).congr_of_eventuallyEq
      (f₁ := fun _ => ((0 : ℝ), (-2 : ℝ)))
      (hA.mono fun y ⟨z, hz, h0, h1⟩ => by simp [hz, hg, h0, h1])
    have h2 := congrArg (fun L : ℂ →L[ℝ] ℝ × ℝ => L u)
      ((hasFDerivAt_const ((0 : ℝ), (-2 : ℝ)) x).unique h1)
    simpa [hd, Prod.ext_iff, eq_comm] using h2
  have hd0 : d = 0 := by
    refine Prod.ext hd1 (Complex.ext hd2.1 ?_)
    have h2 := hd2.2
    rw [hd1] at h2
    rcases hs with rfl | rfl <;> simpa using h2
  exact ⟨congrArg Prod.fst (hki ((hgi ((hAu.symm.trans hd0).trans (map_zero _).symm)).trans
      (map_zero _).symm)),
    congrArg Prod.fst (hk'i ((hgi (((hBv.symm.trans hdB).trans hd0).trans (map_zero _).symm)).trans
      (map_zero _).symm))⟩

/-- The preimages of a pair lie in the open discs, and their point is outside every chart in
which the discs are met at simple points only. -/
theorem IsChartMissing.notMem_range_of_mem_pairs {e : ℂ × ℂ → M} (he : D.IsChartMissing W T e)
    {z : (ι × ℂ) × (ι × ℂ)} (hz : z ∈ D.pairs) :
    z.1 ≠ z.2 ∧ ‖z.1.2‖ < 1 ∧ ‖z.2.2‖ < 1 ∧
      D.toFun z.1.1 (z.1.2, 0) = D.toFun z.2.1 (z.2.2, 0) ∧
      D.toFun z.1.1 (z.1.2, 0) ∉ range e := by
  obtain ⟨n₁, n₂⟩ := D.norm_pairs z hz
  have hr := D.radius_pos
  refine ⟨fun heq => ?_, by linarith, by linarith, ?_, fun hm =>
    ((he.isSimple z.1.1 z.1.2 (mem_closedBall_zero_iff.2 (by linarith)) hm).2 z hz).1 rfl⟩
  · have h3 := (D.separated z hz z hz).2.2 (congrArg Prod.fst heq)
    rw [congrArg Prod.snd heq, sub_self, norm_zero] at h3
    linarith
  · simpa [sheetFlip_zero] using
      D.plumbed z hz 0 0 (by simpa using D.radius_pos) (by simpa using D.radius_pos)

end DiscEmbedding.PlumbedDiscs
