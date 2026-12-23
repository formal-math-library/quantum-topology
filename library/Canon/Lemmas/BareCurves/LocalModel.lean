/-
Curves over a ring are parts of a model.
-/
import Canon.Lemmas.BareCurves.AxisModel
import Canon.Lemmas.BareCurves.HolomorphicIdentity
import Canon.Lemmas.BareCurves.OneSide

/-!
# Curves near a disc

On a part of a surface let `g` be a curve that is over a ring near the boundary of this part, and
small elsewhere.  In the coordinates along the curve over the ring, `g` is a part of the global
curve of the model.

## Main results

* `BareCurves.fst_mem_half`: the first coordinate stays in the half-plane.
* `BareCurves.IsNearDisc.eq_model`: the curve is a part of the model.
-/

open Complex Filter HolderDbar Manifold Metric Set Topology
open FurtherProofs.OoguriVafa
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {H : Set ℂ} {J : Along → Along →L[ℝ] Along}
  {ε δ : ℝ} {O Q : Set S} {g : S → Along} {t : S → ℂ} {v w : ℂ → Along} {k : ℂ → ℂ}

/-- A curve that is near the first axis of `H` outside a compact set is over `H`. -/
theorem fst_mem_half (hH : IsHalf H) (hJ : IsNearStandard J (1 / 100)) (hw : IsAxisMap H δ w k)
    (hδ : δ ≤ 1 / 400) {K : Set S} (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (hg : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, Along) ∞ g O) (hm : MapsTo g O (ball 0 1))
    (he : ∀ p ∈ O, partialDeriv g 0 p = J (g p) (partialDeriv g 1 p))
    (hb : ∀ p ∈ O, p ∈ (𝓡∂ 2).boundary S → star (g p) = g p)
    (hc : ∀ p ∈ O, ∃ q ∈ connectedComponent p, q ∈ O → g q ≠ g p)
    (h0 : ∀ p ∈ O, p ∉ K → ∃ z ∈ H, ‖z‖ ≤ 7 / 8 ∧ g p = w z) {p : S} (hp : p ∈ O) :
    (g p).1 ∈ H := by
  rcases hH with rfl | rfl
  · exact mem_univ _
  have hJL : LipschitzOnWith (1 / 100) J (ball 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_eq_norm, dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    have h1 := hJ.norm_sub_le' x (ball_subset_ball (by norm_num) hx) y
      (ball_subset_ball (by norm_num) hy) u
    simpa using h1
  by_contra h
  have h1 : (g p).1.im < (g p).1.im ^ 2 + ∑ j, ((g p).2 j).im ^ 2 :=
    (not_le.1 h).trans_le (by positivity)
  have h2 := eq_of_im_lt hO hK hKO hg (hJ.contDiffOn.mono (ball_subset_ball (by norm_num)))
    (fun x hx => hJ.sq x (ball_subset_ball (by norm_num) hx))
    (fun x hx => hJ.norm_sub_le x (ball_subset_ball (by norm_num) hx)) hJL hm he hb
    (fun q hq hqK => ?_) hp h1
  · obtain ⟨q, hq, hq1⟩ := hc p hp
    exact hq1 (h2 q hq).1 (h2 q hq).2
  · obtain ⟨z, hz, hz1, h3⟩ := h0 q hq hqK
    obtain ⟨h4, h5⟩ := abs_im_sub_le (hw.contDiff.differentiable (by simp)) hw.norm_fderiv_sub_le
      (fun z hz => hw.star_eq z (by rwa [frontier_setOfPred_le_im])) hz
    have h6 : z.im ≤ 7 / 8 := (le_abs_self _).trans ((abs_im_le_norm z).trans hz1)
    have hz0 : 0 ≤ z.im := hz
    have h7 : δ * z.im ≤ 1 / 400 * z.im := mul_le_mul_of_nonneg_right hδ hz
    have h8 (j : Fin 2) : ((w z).2 j).im ^ 2 ≤ 1 / 100 * z.im := by
      have h9 := pow_le_pow_left₀ (abs_nonneg _) ((h5 j).trans h7) 2
      rw [sq_abs] at h9
      nlinarith
    obtain ⟨h9, h10⟩ := abs_le.1 (h4.trans h7)
    rw [h3, Fin.sum_univ_two]
    have h11 : (w z).1.im ^ 2 ≤ 9 / 10 * (w z).1.im := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith [h8 0, h8 1]

/-- The coordinates along `w`. -/
def axisCoord (w : ℂ → Along) (k : ℂ → ℂ) (y : Along) : Along :=
  (k y.1, y.2 - (w (k y.1)).2)

theorem IsAxisMap.contDiff_axisCoord (hw : IsAxisMap H δ w k) : ContDiff ℝ ∞ (axisCoord w k) :=
  (hw.contDiff_inv.comp contDiff_fst).prodMk (contDiff_snd.sub
    (hw.contDiff.comp (hw.contDiff_inv.comp contDiff_fst)).snd)

theorem IsAxisMap.add_axisCoord (hw : IsAxisMap H δ w k) {y : Along} (hy : y.1 ∈ H) :
    w (axisCoord w k y).1 + (0, (axisCoord w k y).2) = y := by
  refine Prod.ext ?_ ?_
  · simpa [axisCoord] using hw.fst_inv _ hy
  · simp [axisCoord]

theorem IsAxisMap.axisCoord_apply (hw : IsAxisMap H δ w k) {z : ℂ} (hz : z ∈ H) :
    axisCoord w k (w z) = (z, 0) := by
  rw [axisCoord, hw.inv_fst z hz, sub_self]

theorem IsAxisMap.norm_axisCoord_le (hw : IsAxisMap H δ w k) {y : Along} (hy : y.1 ∈ H) :
    ‖(axisCoord w k y).1‖ ≤ ‖y‖ + δ ∧ ‖(axisCoord w k y).2‖ ≤ ‖y‖ + δ := by
  have h1 := hw.norm_sub_le _ (hw.inv_mem _ hy)
  have h2 : ‖y.1 - k y.1‖ ≤ δ := by
    simpa [hw.fst_inv _ hy] using (norm_fst_le _).trans h1
  have h3 : ‖(w (k y.1)).2‖ ≤ δ := by simpa using (norm_snd_le _).trans h1
  refine ⟨?_, (_root_.norm_sub_le _ _).trans (add_le_add (norm_snd_le y) h3)⟩
  show ‖k y.1‖ ≤ _
  linarith [norm_sub_norm_le (k y.1) y.1, norm_sub_rev (k y.1) y.1, norm_fst_le y]

theorem IsAxisMap.axisFrame_injective (hw : IsAxisMap H δ w k) (hδ : δ < 1) {z : ℂ} (hz : z ∈ H) :
    Function.Injective (axisFrame w z) := fun y y' h => by
  rw [axisFrame_apply, axisFrame_apply] at h
  have h1 : y.1 = y'.1 := eq_of_sub_eq_zero (eq_zero_of_fst hδ (hw.norm_fderiv_sub_le z hz) (by
    have := congrArg Prod.fst h
    rw [map_sub]
    simpa [sub_eq_zero] using this))
  rw [h1, add_right_inj] at h
  exact Prod.ext h1 (Prod.mk.inj h).2

omit [BorderedRiemannSurface S] [CompactSpace S] in
/-- The derivatives in the coordinates along `w`. -/
theorem IsAxisMap.partialDeriv_eq (hw : IsAxisMap H δ w k) {p : S}
    (hg : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Along) g p) (h : ∀ᶠ q in 𝓝 p, (g q).1 ∈ H) (j : Fin 2) :
    partialDeriv g j p = axisFrame w (axisCoord w k (g p)).1
      (partialDeriv (fun q => axisCoord w k (g q)) j p) := by
  have h1 : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Along) (fun q => axisCoord w k (g q)) p :=
    ((hw.contDiff_axisCoord.differentiable (by simp) _).mdifferentiableAt.comp p hg)
  have h2 : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (fun q => (axisCoord w k (g q)).1) p :=
    differentiableAt_fst.mdifferentiableAt.comp p h1
  have h3 : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℂ) (fun q => (axisCoord w k (g q)).2) p :=
    differentiableAt_snd.mdifferentiableAt.comp p h1
  have h4 := partialDeriv_eq_of_eventuallyEq (hw.contDiff.differentiable (by simp))
    (h.mono fun q hq => (hw.add_axisCoord hq).symm) h2 h3 j
  have h5 : partialDeriv (fun q => axisCoord w k (g q)) j p = _ := partialDeriv_prodMk h2 h3 j
  rw [axisFrame_apply, h5]
  exact h4

/-- On the open part `O` of a surface `g` is a curve for `J`, and on its part `Q` it is the curve
`v` over a ring, which is near the first axis; `t` is the projection to the ring. -/
structure IsNearDisc (J : Along → Along →L[ℝ] Along) (H : Set ℂ) (ε : ℝ) (O Q : Set S)
    (g : S → Along) (t : S → ℂ) (v : ℂ → Along) : Prop where
  isOpen : IsOpen O
  contMDiffOn : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, Along) ∞ g O
  partialDeriv_eq : ∀ p ∈ O, partialDeriv g 0 p = J (g p) (partialDeriv g 1 p)
  boundary : ∀ p ∈ O, p ∈ (𝓡∂ 2).boundary S → H = {z | 0 ≤ z.im} ∧ star (g p) = g p
  exists_ne : ∀ p ∈ O, ∃ q ∈ connectedComponent p, q ∈ O → g q ≠ g p
  isOpen_ring : IsOpen Q
  subset : Q ⊆ O
  contMDiffOn_ring : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ t Q
  partialDeriv_ring : ∀ p ∈ Q, partialDeriv t 0 p = I * partialDeriv t 1 p
  bijOn : BijOn t Q (H ∩ {z | 1 / 4 < ‖z‖ ∧ ‖z‖ < 1})
  boundary_ring : ∀ p ∈ Q, p ∈ (𝓡∂ 2).boundary S → t p ∈ frontier H
  eq_curve : ∀ p ∈ Q, g p = v (t p)
  norm_sub_le : ∀ z ∈ H ∩ {z | 1 / 4 < ‖z‖ ∧ ‖z‖ < 1}, ‖v z - (z, 0)‖ ≤ ε
  norm_le : ∀ p ∈ O \ Q, ‖g p‖ ≤ 1 / 4 + ε
  isCompact : ∀ r < 1, IsCompact (O \ {p ∈ Q | r < ‖t p‖})

namespace IsNearDisc

variable (h : IsNearDisc J H ε O Q g t v)
include h

omit [BorderedRiemannSurface S] [CompactSpace S] in
theorem norm_sub_ring_le {p : S} (hp : p ∈ Q) : ‖g p - (t p, 0)‖ ≤ ε := by
  rw [h.eq_curve p hp]
  exact h.norm_sub_le _ (h.bijOn.mapsTo hp)

omit [BorderedRiemannSurface S] [CompactSpace S] in
/-- The norm of the curve over the ring. -/
theorem abs_norm_sub_norm_le {p : S} (hp : p ∈ Q) : |‖g p‖ - ‖t p‖| ≤ ε := by
  have h1 : ‖((t p, 0) : Along)‖ = ‖t p‖ := by simp [Prod.norm_def]
  rw [← h1]
  exact (_root_.abs_norm_sub_norm_le _ _).trans (h.norm_sub_ring_le hp)

omit [BorderedRiemannSurface S] [CompactSpace S] in
/-- The part of the surface off the outer part of the ring is open. -/
theorem isOpen_inner (hε : ε ≤ 1 / 400) {r : ℝ} (hr : 1 / 2 ≤ r) :
    IsOpen {p ∈ O | p ∈ Q → ‖t p‖ < r} := by
  refine isOpen_iff_mem_nhds.2 fun p hp => ?_
  by_cases hpQ : p ∈ Q
  · filter_upwards [h.isOpen_ring.mem_nhds hpQ, (h.contMDiffOn_ring.continuousOn.continuousAt
      (h.isOpen_ring.mem_nhds hpQ)).norm.eventually_lt continuousAt_const (hp.2 hpQ)] with q hq hq1
      using ⟨h.subset hq, fun _ => hq1⟩
  · have h1 := h.norm_le p ⟨hp.1, hpQ⟩
    filter_upwards [h.isOpen.mem_nhds hp.1, (h.contMDiffOn.continuousOn.continuousAt
      (h.isOpen.mem_nhds hp.1)).norm.eventually_lt continuousAt_const
        (show ‖g p‖ < 3 / 8 by linarith)] with q hq hq1
    exact ⟨hq, fun hqQ => by linarith [(abs_le.1 (h.abs_norm_sub_norm_le hqQ)).1]⟩

omit [BorderedRiemannSurface S] [CompactSpace S] in
theorem isCompact_inner {r : ℝ} (hr : r < 1) : IsCompact {p ∈ O | p ∈ Q → ‖t p‖ ≤ r} := by
  refine (congrArg IsCompact (Set.ext fun p => ?_)).mp (h.isCompact r hr)
  simp only [Set.mem_sdiff, mem_ofPred_eq, not_and, not_lt]

omit [BorderedRiemannSurface S] [CompactSpace S] in
/-- Either the curve is on the axis map, or it is small. -/
theorem eq_or_norm_le (hwv : ∀ z ∈ H, 5 / 16 ≤ ‖z‖ → ‖z‖ ≤ 7 / 8 → w z = v z) {p : S}
    (hp : p ∈ O) (hp1 : p ∈ Q → ‖t p‖ ≤ 7 / 8) :
    (p ∈ Q ∧ 5 / 16 ≤ ‖t p‖ ∧ g p = w (t p)) ∨ ‖g p‖ ≤ 5 / 16 + ε := by
  by_cases hpQ : p ∈ Q
  · rcases le_or_gt (5 / 16) ‖t p‖ with h1 | h1
    · exact .inl ⟨hpQ, h1, (h.eq_curve p hpQ).trans
        (hwv _ (h.bijOn.mapsTo hpQ).1 h1 (hp1 hpQ)).symm⟩
    · exact .inr (by linarith [(abs_le.1 (h.abs_norm_sub_norm_le hpQ)).2])
  · exact .inr ((h.norm_le p ⟨hp, hpQ⟩).trans (by linarith))

/-- The curve is over `H`. -/
theorem fst_mem (hH : IsHalf H) (hJ : IsNearStandard J (1 / 100)) (hw : IsAxisMap H δ w k)
    (hwv : ∀ z ∈ H, 5 / 16 ≤ ‖z‖ → ‖z‖ ≤ 7 / 8 → w z = v z) (hδ : δ ≤ 1 / 400) (hε : ε ≤ 1 / 400)
    {p : S} (hp : p ∈ O) (hp1 : p ∈ Q → ‖t p‖ < 7 / 8) : (g p).1 ∈ H := by
  refine fst_mem_half (O := {p ∈ O | p ∈ Q → ‖t p‖ < 7 / 8}) hH hJ hw hδ
    (h.isOpen_inner hε (by norm_num)) (h.isCompact_inner (r := 3 / 4) (by norm_num))
    (fun q hq => ⟨hq.1, fun hqQ => (hq.2 hqQ).trans_lt (by norm_num)⟩)
    (h.contMDiffOn.mono fun q hq => hq.1) (fun q hq => ?_) (fun q hq => h.partialDeriv_eq q hq.1)
    (fun q hq hqb => (h.boundary q hq.1 hqb).2) (fun q hq => ?_) (fun q hq hqK => ?_) ⟨hp, hp1⟩
  · rw [mem_ball_zero_iff]
    by_cases hqQ : q ∈ Q
    · linarith [(abs_le.1 (h.abs_norm_sub_norm_le hqQ)).2, hq.2 hqQ]
    · linarith [h.norm_le q ⟨hq.1, hqQ⟩]
  · obtain ⟨r, hr, hr1⟩ := h.exists_ne q hq.1
    exact ⟨r, hr, fun hrO => hr1 hrO.1⟩
  · have hqQ : q ∈ Q := by_contra fun hqQ => hqK ⟨hq.1, fun h => absurd h hqQ⟩
    have h1 : 3 / 4 < ‖t q‖ := not_le.1 fun h1 => hqK ⟨hq.1, fun _ => h1⟩
    have h2 := (h.bijOn.mapsTo hqQ).1
    exact ⟨t q, h2, (hq.2 hqQ).le, (h.eq_curve q hqQ).trans
      (hwv _ h2 (by linarith) (hq.2 hqQ).le).symm⟩

variable {J' : Along → Along →L[ℝ] Along} {U : Set Along} {V : ℂ → Along} {χ : ℂ → Fin 2 → ℂ}
  {l : ℂ → ℂ}

/-- **The curve is a part of the model.** -/
theorem eq_model (hH : IsHalf H) (hJ : IsNearStandard J (1 / 100)) (hδ : δ ≤ 1 / 400)
    (hε : ε ≤ 1 / 400) (m : IsDiscModel J H δ v w k J' U V χ l) {p : S} (hp : p ∈ O)
    (hp1 : p ∈ Q → ‖t p‖ < 7 / 8) :
    V (l (axisCoord w k (g p)).1) = axisCoord w k (g p) ∧
      partialDeriv (fun p => l (axisCoord w k (g p)).1) 0 p =
        I * partialDeriv (fun p => l (axisCoord w k (g p)).1) 1 p := by
  obtain ⟨hw, hV, hJ', hVχ, hwv, hJw, hJa⟩ := m
  have hgH {q : S} (hq : q ∈ O ∧ (q ∈ Q → ‖t q‖ < 7 / 8)) : (g q).1 ∈ H :=
    h.fst_mem hH hJ hw hwv hδ hε hq.1 hq.2
  have hO := h.isOpen_inner hε (r := 7 / 8) (by norm_num)
  have hx {q : S} (hq : q ∈ O ∧ (q ∈ Q → ‖t q‖ < 7 / 8)) :
      (q ∈ Q ∧ 5 / 16 ≤ ‖t q‖ ∧ axisCoord w k (g q) = (t q, 0)) ∨
        ‖(axisCoord w k (g q)).1‖ ≤ 11 / 32 ∧ ‖(axisCoord w k (g q)).2‖ ≤ 11 / 32 := by
    refine (h.eq_or_norm_le hwv hq.1 fun hqQ => (hq.2 hqQ).le).imp (fun h1 => ⟨h1.1, h1.2.1, ?_⟩)
      fun h1 => ?_
    · rw [h1.2.2, hw.axisCoord_apply (h.bijOn.mapsTo h1.1).1]
    · obtain ⟨h2, h3⟩ := hw.norm_axisCoord_le (hgH hq)
      exact ⟨by linarith, by linarith⟩
  have hxt {q : S} (hqQ : q ∈ Q) (h1 : 5 / 16 ≤ ‖t q‖) (h2 : ‖t q‖ ≤ 7 / 8) :
      axisCoord w k (g q) = (t q, 0) := by
    have h3 := (h.bijOn.mapsTo hqQ).1
    rw [h.eq_curve q hqQ, ← hwv _ h3 h1 h2, hw.axisCoord_apply h3]
  have hxd {q : S} (hqQ : q ∈ Q) (h1 : 5 / 16 < ‖t q‖) (h2 : ‖t q‖ < 7 / 8) (j : Fin 2) :
      partialDeriv (fun q => axisCoord w k (g q)) j q = (partialDeriv t j q, 0) := by
    have h3 : (fun q => axisCoord w k (g q)) =ᶠ[𝓝 q] fun q => (t q, 0) := by
      filter_upwards [h.isOpen_ring.mem_nhds hqQ, (h.contMDiffOn_ring.continuousOn.continuousAt
        (h.isOpen_ring.mem_nhds hqQ)).norm.eventually (Ioo_mem_nhds h1 h2)] with r hr hr1
        using hxt hr hr1.1.le hr1.2.le
    have h4 := partialDeriv_prodMk ((h.contMDiffOn_ring.contMDiffAt
      (h.isOpen_ring.mem_nhds hqQ)).mdifferentiableAt (by simp))
        (mdifferentiableAt_const (c := (0 : Fin 2 → ℂ))) j
    rw [partialDeriv, h3.mfderiv_eq]
    refine h4.trans (Prod.ext rfl ?_)
    show partialDeriv (fun _ : S => (0 : Fin 2 → ℂ)) j q = 0
    rw [partialDeriv, mfderiv_const]
    rfl
  refine hVχ.eq_of_curve hH hδ hJ' hV.contDiff_inv hV.inv_mem hV.fst_inv hV.inv_frontier hO
    (x := fun q => axisCoord w k (g q)) (hw.contDiff_axisCoord.contMDiff.comp_contMDiffOn
      (h.contMDiffOn.mono fun q hq => hq.1)) (fun q hq => ⟨hw.inv_mem _ (hgH hq), ?_⟩)
    (fun q hq => ?_) (fun q hq hqb => ?_) (fun q hq => ?_) (fun q hq hq1 => ?_) ?_ ?_ p ⟨hp, hp1⟩
  · rcases hx hq with ⟨h1, -, h2⟩ | ⟨h1, h2⟩
    · rw [h2]
      exact ⟨(hq.2 h1).le, by simp⟩
    · exact ⟨by linarith, by linarith⟩
  · rcases le_or_gt ‖(axisCoord w k (g q)).1‖ (3 / 8) with h1 | h1
    · have h2 (j : Fin 2) := hw.partialDeriv_eq ((h.contMDiffOn.contMDiffAt
        (h.isOpen.mem_nhds hq.1)).mdifferentiableAt (by simp)) ((hO.eventually_mem hq).mono
          fun r hr => hgH hr) j
      have h3 : ‖(axisCoord w k (g q)).2‖ ≤ 1 := by
        rcases hx hq with ⟨-, -, h2⟩ | ⟨-, h2⟩
        · rw [h2, norm_zero]
          exact zero_le_one
        · linarith
      refine hw.axisFrame_injective (by linarith) (hw.inv_mem _ (hgH hq)) ((h2 0).symm.trans ?_)
      refine Eq.trans ?_ (hJw (axisCoord w k (g q)) (hw.inv_mem _ (hgH hq)) h1 h3 _).symm
      rw [hw.add_axisCoord (hgH hq), ← h2 1, h.partialDeriv_eq q hq.1]
    · obtain ⟨h2, -, h3⟩ := (hx hq).resolve_right fun h2 => by linarith
      have h4 := hq.2 h2
      rw [h3] at h1
      have h5 : 5 / 16 < ‖t q‖ := lt_trans (by norm_num) h1
      show partialDeriv _ 0 q = J' (axisCoord w k (g q)) (partialDeriv _ 1 q)
      rw [hxd h2 h5 h4, hxd h2 h5 h4, h3, hJa _ (h.bijOn.mapsTo h2).1 h5 h4,
        h.partialDeriv_ring q h2]
  · obtain ⟨rfl, h1⟩ := h.boundary q hq.1 hqb
    have h2 : (g q).1 ∈ frontier {z : ℂ | 0 ≤ z.im} := by
      rw [frontier_setOfPred_le_im]
      exact conj_eq_iff_im.1 (congrArg Prod.fst h1)
    have h3 := hw.inv_frontier _ h2
    have h4 := hw.star_eq _ h3
    rw [frontier_setOfPred_le_im] at h3
    exact ⟨rfl, Prod.ext (conj_eq_iff_im.2 h3) ((star_sub _ _).trans
      (congrArg₂ (· - ·) (congrArg Prod.snd h1) (congrArg Prod.snd h4)))⟩
  · obtain ⟨r, hr, hr1⟩ := h.exists_ne q hq.1
    refine ⟨r, hr, fun hrO h1 => hr1 hrO.1 ?_⟩
    rw [← hw.add_axisCoord (hgH hrO), ← hw.add_axisCoord (hgH hq), h1]
  · rcases hx hq with ⟨h1, -, h2⟩ | ⟨h1, h2⟩
    · rw [h2]
    · linarith
  · have h1 := h.isCompact_inner (r := 13 / 16) (by norm_num)
    have h2 : {q : S | (q ∈ O ∧ (q ∈ Q → ‖t q‖ < 7 / 8)) ∧ ‖(axisCoord w k (g q)).1‖ ≤ 13 / 16} =
        {q | q ∈ O ∧ (q ∈ Q → ‖t q‖ ≤ 13 / 16)} ∩
          (fun q => (axisCoord w k (g q)).1) ⁻¹' closedBall 0 (13 / 16) := by
      ext q
      rw [mem_inter_iff, mem_preimage, mem_closedBall_zero_iff]
      refine ⟨fun hq => ⟨⟨hq.1.1, fun hqQ => ?_⟩, hq.2⟩, fun hq => ⟨⟨hq.1.1, fun hqQ => ?_⟩, hq.2⟩⟩
      · rcases le_or_gt (5 / 16) ‖t q‖ with h3 | h3
        · have h4 := hq.2
          rwa [hxt hqQ h3 (hq.1.2 hqQ).le] at h4
        · linarith
      · linarith [hq.1.2 hqQ]
    refine (congrArg IsCompact h2).mpr (h1.of_isClosed_subset
      (ContinuousOn.preimage_isClosed_of_isClosed ?_ h1.isClosed isClosed_closedBall)
        inter_subset_left)
    exact (hw.contDiff_axisCoord.continuous.comp_continuousOn
      (h.contMDiffOn.continuousOn.mono fun q hq => hq.1)).fst
  · have h1 : IsOpen {q | q ∈ Q ∧ ‖t q‖ ∈ Ioo (41 / 64 : ℝ) (43 / 64)} :=
      h.contMDiffOn_ring.continuousOn.norm.isOpen_inter_preimage h.isOpen_ring isOpen_Ioo
    obtain ⟨r, hr, hr1⟩ := h.bijOn.surjOn (a := ((21 / 32 : ℝ) : ℂ)) ⟨hH.ofReal_mem _, by norm_num⟩
    obtain ⟨q, hq, hq1⟩ := exists_partialDeriv_ne_zero_of_injOn h1 ⟨r, hr, by
      rw [hr1, norm_real]
      norm_num⟩ (h.contMDiffOn_ring.mono fun q hq => hq.1) (fun q hq => h.partialDeriv_ring q hq.1)
        (h.bijOn.injOn.mono fun q hq => hq.1)
    have h2 : 5 / 16 < ‖t q‖ := lt_trans (by norm_num) hq.2.1
    have h3 : ‖t q‖ < 7 / 8 := hq.2.2.trans (by norm_num)
    refine ⟨q, ⟨h.subset hq.1, fun _ => h3⟩, ?_⟩
    rw [hxt hq.1 h2.le h3.le, hxd hq.1 h2 h3]
    exact ⟨hq.2.1, hq.2.2, hq1⟩

end IsNearDisc

end BareCurves
