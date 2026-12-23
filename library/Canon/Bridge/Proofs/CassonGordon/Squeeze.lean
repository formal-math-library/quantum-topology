/-
A disc in a chart is squeezed off a nowhere dense closed set by a motion through diffeomorphisms.
-/
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.RadialPush
import Canon.Other.Proofs.Lemmas.Knot.PrimeSummand.Coordinates
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Squeezing through diffeomorphisms

A flat disc of a smooth chart lies in a round ball of an affinely changed chart whose centre misses
a given nowhere dense closed set.  Pushing the ball radially away from a small ball about the centre
carries that set off the rim of the disc.  All stages are diffeomorphisms of the manifold fixed off
a given open set about the disc.

## Main results

* `CassonGordon.exists_smoothSqueeze`
-/

open Set Metric Filter Function Topology Manifold Canon
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace CassonGordon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N]

/-- The two coordinates of a point are bounded by its norm. -/
private theorem norm_cylCoord_le (v : E3) :
    ‖(Knot.cylCoord v).1‖ ≤ ‖v‖ ∧ |(Knot.cylCoord v).2| ≤ ‖v‖ := by
  have h := Knot.sqNorm_cylCoord v
  rw [Alexander.sqNorm] at h
  exact ⟨le_of_sq_le_sq (by nlinarith [sq_nonneg (Knot.cylCoord v).2]) (norm_nonneg v),
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ‖(Knot.cylCoord v).1‖]) (norm_nonneg v)⟩

/-- A disc in a smooth chart is squeezed off a nowhere dense closed set through diffeomorphisms
fixed off an open set about it. -/
theorem exists_smoothSqueeze {e : OpenPartialHomeomorph (ℂ × ℝ) N}
    (he : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source)
    (he' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target)
    (hsrc : closedBall 0 1 ×ˢ {0} ⊆ e.source) {O : Set N} (hO : IsOpen O)
    (heO : MapsTo e (closedBall 0 1 ×ˢ {0}) O) {K : Set N} (hK : IsClosed K) (hKd : Dense Kᶜ) :
    ∃ Φ : C(I × N, N), (∀ x, Φ (0, x) = x) ∧
      (∀ t, ∃ Ψ : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N,
        (∀ x ∉ O, Ψ x = x) ∧ ∀ x, Φ (t, x) = Ψ x) ∧
      ∀ x ∈ K, Φ (1, x) ∉ (fun z : ℂ => e (z, 0)) '' sphere 0 1 := by
  -- a box about the disc
  obtain ⟨ρ, hρ, hbox⟩ : ∃ ρ > (0 : ℝ), ∀ p : ℂ × ℝ, ‖p.1‖ ≤ 1 + ρ → |p.2| ≤ ρ →
      p ∈ e.source ∩ e ⁻¹' O := by
    obtain ⟨δ, hδ, hthick⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod
      (isCompact_singleton (x := (0 : ℝ)))).exists_cthickening_subset_open
      (e.isOpen_inter_preimage hO) fun p hp => ⟨hsrc hp, heO hp⟩
    refine ⟨δ, hδ, fun p h1 h2 => hthick ?_⟩
    have hp : p.1 ∈ cthickening δ (closedBall (0 : ℂ) 1) := by
      rw [cthickening_closedBall hδ.le zero_le_one, mem_closedBall_zero_iff]
      linarith
    rw [(isCompact_closedBall (0 : ℂ) 1).cthickening_eq_biUnion_closedBall hδ.le] at hp
    obtain ⟨u, hu, hpu⟩ := mem_iUnion₂.1 hp
    refine mem_cthickening_of_dist_le p (u, 0) δ _ ⟨hu, rfl⟩ ?_
    rw [Prod.dist_eq, Real.dist_eq, sub_zero]
    exact max_le (mem_closedBall.1 hpu) h2
  -- the affine change of coordinates
  set η := ρ / 4
  have hη : 0 < η := by simp only [η]; positivity
  have hd : (1 + ρ) / (1 + η) ≠ 0 := by positivity
  have hs : ρ / (1 + η) ≠ 0 := by positivity
  let L : E3 ≃L[ℝ] ℂ × ℝ := Knot.cylCoord.trans
    ((ContinuousLinearEquiv.smulLeft (Units.mk0 _ hd)).prodCongr
      (ContinuousLinearEquiv.smulLeft (Units.mk0 _ hs)))
  have hL : ∀ v, L v = (((1 + ρ) / (1 + η)) • (Knot.cylCoord v).1,
      ρ / (1 + η) * (Knot.cylCoord v).2) := fun _ => rfl
  have hLbox : ∀ v : E3, ‖v‖ ≤ 1 + η → L v ∈ e.source ∩ e ⁻¹' O := fun v hv => by
    obtain ⟨h1, h2⟩ := norm_cylCoord_le v
    refine hbox _ ?_ ?_ <;> rw [hL]
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (1 + ρ) / (1 + η) * ‖(Knot.cylCoord v).1‖ ≤ (1 + ρ) / (1 + η) * (1 + η) := by
            gcongr
            exact h1.trans hv
        _ = 1 + ρ := div_mul_cancel₀ _ (by positivity)
    · rw [abs_mul, abs_of_pos (by positivity)]
      calc ρ / (1 + η) * |(Knot.cylCoord v).2| ≤ ρ / (1 + η) * (1 + η) := by
            gcongr
            exact h2.trans hv
        _ = ρ := div_mul_cancel₀ _ (by positivity)
  -- the rim, and a centre off the set
  set r := (1 + η) / (1 + ρ)
  have hr : r < 1 := (div_lt_one (by linarith)).2 (by simp only [η]; linarith)
  have hrim : ∀ z : ℂ, ‖z‖ = 1 → ‖L.symm (z, 0)‖ = r := fun z hz => by
    have h := hL (L.symm (z, 0))
    rw [L.apply_symm_apply, Prod.mk.injEq] at h
    have h2 : (Knot.cylCoord (L.symm (z, 0))).2 = 0 := (mul_eq_zero.1 h.2.symm).resolve_left hs
    have h3 := congrArg norm h.1
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hz] at h3
    have h4 : ‖(Knot.cylCoord (L.symm (z, 0))).1‖ = r := by
      simp only [r]
      field_simp at h3 ⊢
      linarith
    have h5 := Knot.sqNorm_cylCoord (L.symm (z, 0))
    rw [Alexander.sqNorm, h2, h4] at h5
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (by linarith)
  obtain ⟨v₀, hv₀, hv₀K⟩ : ∃ v₀ : E3, ‖v₀‖ < min η ((1 - r) / 2) ∧ e (L v₀) ∉ K := by
    have hop : IsOpen (e '' (L '' ball 0 (min η ((1 - r) / 2)))) :=
      e.isOpen_image_of_subset_source (L.toHomeomorph.isOpenMap _ isOpen_ball) (by
        rintro _ ⟨v, hv, rfl⟩
        exact (hLbox v (by linarith [mem_ball_zero_iff.1 hv, min_le_left η ((1 - r) / 2)])).1)
    obtain ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, hy⟩ := hKd.inter_open_nonempty _ hop
      ((nonempty_ball.2 (lt_min hη (by linarith))).image _ |>.image _)
    exact ⟨v, mem_ball_zero_iff.1 hv, hy⟩
  have hv₀η := hv₀.trans_le (min_le_left _ _)
  have hv₀r := hv₀.trans_le (min_le_right _ _)
  let κ : OpenPartialHomeomorph E3 N :=
    ((Homeomorph.addRight v₀).trans L.toHomeomorph).transOpenPartialHomeomorph e
  have hκ : ∀ v, κ v = e (L (v + v₀)) := fun _ => rfl
  set W : Set E3 := {v | L (v + v₀) ∈ e.source ∩ e ⁻¹' O}
  have hW : IsOpen W :=
    (e.isOpen_inter_preimage hO).preimage (L.continuous.comp (continuous_add_const v₀))
  have hWκ : W ⊆ κ.source := fun v hv => hv.1
  have hinj : InjOn κ W := κ.injOn.mono hWκ
  have hqd : ∀ v ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, E3) (𝓡 3) ∞ κ v := fun v hv => by
    refine ⟨⟨κ.toPartialEquiv, κ.open_source, κ.open_target, ?_, ?_⟩, hWκ hv, fun _ _ => rfl⟩
    · exact (he.comp (L.contDiff.comp (contDiff_id.add contDiff_const)).contMDiff.contMDiffOn
        fun w hw => hw).congr fun w _ => rfl
    · exact ((L.symm.contDiff.sub contDiff_const).contMDiff.comp_contMDiffOn
        he').congr fun y _ => (sub_eq_add_neg _ _).symm
  -- pushing away from the centre
  have hball : closedBall (0 : E3) 1 ⊆ W := fun v hv => hLbox _ (by
    linarith [norm_add_le v v₀, mem_closedBall_zero_iff.1 hv])
  obtain ⟨r₀, hr₀, hr₀K⟩ : ∃ r₀ > (0 : ℝ), ∀ v : E3, ‖v‖ < r₀ → κ v ∉ K := by
    have h0 : (0 : E3) ∈ κ.source := hWκ (hball (mem_closedBall_self zero_le_one))
    obtain ⟨r₀, hr₀, hsub⟩ := Metric.mem_nhds_iff.1
      ((κ.isOpen_inter_preimage hK.isOpen_compl).mem_nhds
        ⟨h0, by simpa [hκ] using hv₀K⟩)
    exact ⟨r₀, hr₀, fun v hv => (hsub (mem_ball_zero_iff.2 hv)).2⟩
  have hgauge : ∀ v : E3, gauge (closedBall (0 : E3) 1) v = ‖v‖ := fun v => by
    rw [gauge_closedBall zero_le_one, div_one]
  set r₁ := r + (1 - r) / 2
  obtain ⟨T, hT, hTN⟩ := exists_supportedFamily_radialPush (isCompact_closedBall (0 : E3) 1)
    (convex_closedBall 0 1) (by rw [interior_closedBall _ one_ne_zero]; exact mem_ball_self one_pos)
    (N := {v | r₁ < ‖v‖}) (isOpen_lt continuous_const continuous_norm)
    (by rw [frontier_closedBall _ one_ne_zero]
        exact fun v hv => by
          show r₁ < ‖v‖
          rw [mem_sphere_zero_iff_norm.1 hv]
          simp only [r₁]; linarith)
    (P := closedBall 0 1 ∩ {v | r₀ ≤ ‖v‖}) inter_subset_left le_rfl zero_lt_one hr₀
    fun v hv => (hgauge v).symm ▸ hv.2
  have hT1 : IsSupportedFamily (ball (0 : E3) 1) T := hT.mono (inter_subset_left.trans
    (interior_closedBall (0 : E3) one_ne_zero).subset)
  obtain ⟨T', hT', hTT'⟩ := hT1.exists_inverse
  have hsm : ∀ {R : ℝ → E3 → E3}, IsSupportedFamily (ball (0 : E3) 1) R →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × N => implantOn κ W (R p.1) p.2) ∧
        ∀ t, MapsTo (R t) W W ∧ ∀ x ∉ O, implantOn κ W (R t) x = x := fun {R} hR => by
    obtain ⟨-, -, -, C, hC, hCb, hCR⟩ := id hR
    have hmaps : ∀ t, MapsTo (R t) W W := fun t v hv => by
      by_cases hvb : v ∈ ball (0 : E3) 1
      · exact hball (ball_subset_closedBall (hR.mapsTo t hvb))
      · rwa [hR.eq_of_notMem t hvb]
    refine ⟨contMDiff_implantOn (V := ℝ) hW hqd hinj hC
      (hCb.trans (ball_subset_closedBall.trans hball)) hR.1 hCR hmaps, fun t => ⟨hmaps t,
        fun x hx => implantOn_of_notMem_image (C := ball (0 : E3) 1) hinj
        (fun v hv => hR.eq_of_notMem t hv) ?_⟩⟩
    rintro ⟨v, hv, rfl⟩
    exact hx (hball (ball_subset_closedBall hv)).2
  have hinv : ∀ {R R' : ℝ → E3 → E3} (t : ℝ), IsSupportedFamily (ball (0 : E3) 1) R' →
      (∀ v, R t (R' t v) = v) → ∀ x, implantOn κ W (R t) (implantOn κ W (R' t) x) = x := by
    intro R R' t hR' hRR' x
    by_cases hx : x ∈ κ '' W
    · obtain ⟨v, hv, rfl⟩ := hx
      rw [implantOn_apply hinj _ hv, implantOn_apply hinj _ ((hsm hR').2 t |>.1 hv), hRR']
    · rw [implantOn_of_notMem _ hx, implantOn_of_notMem _ hx]
  refine ⟨⟨fun p => implantOn κ W (T p.1) p.2, (hsm hT1).1.continuous.comp
    (continuous_subtype_val.prodMap continuous_id)⟩, fun x => ?_, fun t => ?_, fun x hx => ?_⟩
  · show implantOn κ W (T ((0 : I) : ℝ)) x = x
    rw [Icc.coe_zero, show T 0 = fun v => v from funext hT1.2.1, implantOn_id hinj]
  · exact ⟨{ toFun := implantOn κ W (T t)
             invFun := implantOn κ W (T' t)
             left_inv := hinv (t : ℝ) hT1 fun v => (hTT' t v).1
             right_inv := hinv (t : ℝ) hT' fun v => (hTT' t v).2
             contMDiff_toFun := (hsm hT1).1.comp (contMDiff_const.prodMk contMDiff_id)
             contMDiff_invFun := (hsm hT').1.comp (contMDiff_const.prodMk contMDiff_id) },
      ((hsm hT1).2 t).2, fun x => rfl⟩
  · rintro ⟨z, hz, hzx⟩
    have hv : ‖L.symm (z, 0) - v₀‖ < r₁ := by
      have := norm_sub_le (L.symm (z, 0)) v₀
      rw [hrim z (mem_sphere_zero_iff_norm.1 hz)] at this
      simp only [r₁]; linarith
    have hvb : L.symm (z, 0) - v₀ ∈ closedBall (0 : E3) 1 :=
      mem_closedBall_zero_iff.2 (hv.le.trans (by simp only [r₁]; linarith))
    have hzv : e (z, 0) = κ (L.symm (z, 0) - v₀) := by simp [hκ]
    change e (z, 0) = implantOn κ W (T 1) x at hzx
    obtain ⟨v, hvW, rfl⟩ : x ∈ κ '' W := by
      by_contra hn
      rw [implantOn_of_notMem _ hn] at hzx
      exact hn ⟨_, hball hvb, by rw [← hzv, hzx]⟩
    rw [implantOn_apply hinj _ hvW, hzv] at hzx
    have hTv : L.symm (z, 0) - v₀ = T 1 v := hinj (hball hvb) ((hsm hT1).2 1 |>.1 hvW) hzx
    by_cases hvb1 : v ∈ closedBall (0 : E3) 1
    · have hv0 : r₀ ≤ ‖v‖ := not_lt.1 fun h => hr₀K v h hx
      exact (hTN ⟨v, ⟨hvb1, hv0⟩, rfl⟩).1.not_gt (hTv ▸ hv)
    · rw [hT1.eq_of_notMem 1 fun h => hvb1 (ball_subset_closedBall h)] at hTv
      exact hvb1 (hTv ▸ hvb)

end CassonGordon
