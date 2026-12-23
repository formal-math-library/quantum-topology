/-
An embedded column carried onto a box.
-/
import Canon.DGGPR.Proofs.Local.BallStraighten
import Canon.DGGPR.Proofs.Local.RowMove
import Canon.Homfly.GraphBasis.Proofs.Spanning.Drawable
import Canon.Homfly.GraphBasis.Proofs.Spanning.Upright
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.RibbonGraph.Replace
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Normed.Module.Convex

/-!
# An embedded column is a box

A positively embedded column in an open set of space is carried onto a small box by a
diffeomorphism of space with compact support in the set: the column is shrunk inside its image and
the small column is straightened.

## Main results

* `SkeinStructure.GraphBasis.exists_column_box`.
-/

open DGGPR DGGPR.Spanning RibbonGraphB Set Function Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinStructure.GraphBasis

/-- A map of space smooth near a point agrees near it with one smooth everywhere. -/
theorem exists_contDiff_eqOn_ball {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΨ : ContDiffOn ℝ ∞ Ψ U) {c : ℝ × ℝ × ℝ} (hc : c ∈ U) :
    ∃ Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ Φ ∧
      ∃ r > (0 : ℝ), ball c r ⊆ U ∧ EqOn Φ Ψ (ball c r) := by
  obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hc)
  let b : ContDiffBump c := ⟨R / 2, R, by positivity, by linarith⟩
  refine ⟨fun p => Ψ c + b p • (Ψ p - Ψ c), contDiff_iff_contDiffAt.2 fun p => ?_, R / 2,
    by positivity, (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans
      hRU, fun p hp => ?_⟩
  · by_cases hp : p ∈ U
    · exact contDiffAt_const.add (b.contDiffAt.smul
        ((hΨ.contDiffAt (hU.mem_nhds hp)).sub contDiffAt_const))
    · have hout : p ∈ (closedBall c R)ᶜ := fun h => hp (hRU h)
      refine (contDiffAt_const (c := Ψ c)).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hout] with x hx
      rw [b.zero_of_le_dist (le_of_lt (not_le.1 hx)), zero_smul, add_zero]
  · show Ψ c + b p • (Ψ p - Ψ c) = Ψ p
    rw [b.one_of_mem_closedBall (ball_subset_closedBall hp), one_smul, add_sub_cancel]

/-- **An embedded column is a box.** -/
theorem exists_column_box {O U : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O) (hU : IsOpen U)
    (hcol : column ⊆ U) {Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΨ : ContDiffOn ℝ ∞ Ψ U) (hinj : InjOn Ψ U)
    (hmaps : MapsTo Ψ U O)
    (hdet : ∀ p ∈ U, 0 < det3 (fderiv ℝ Ψ p (1, 0, 0)) (fderiv ℝ Ψ p (0, 1, 0))
      (fderiv ℝ Ψ p (0, 0, 1))) :
    ∃ (φ : SpaceDiffeo) (o : ℝ × ℝ × ℝ) (ε : ℝ) (U₀ : Set (ℝ × ℝ × ℝ)), 0 < ε ∧ IsOpen U₀ ∧
      column ⊆ U₀ ∧ U₀ ⊆ U ∧ IsSupportedIn φ O ∧ EqOn (φ ∘ Ψ) (boxMap o ε) U₀ ∧
      MapsTo (boxMap o ε) U₀ O := by
  set c₀ : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, 1 / 2) with hc₀
  have hcolc : IsCompact column := by
    have e : column = (fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.1.2, p.2)) ''
        (unitSquare ×ˢ Icc (-1 : ℝ) 2) := by
      ext ⟨x, y, z⟩
      simp [column]
    rw [e]
    exact ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).image (by fun_prop)
  have hcolconv : Convex ℝ column := by
    have e : column = Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 2) := by
      ext ⟨x, y, z⟩
      simp [column, unitSquare]
      tauto
    rw [e]
    exact (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  have hc₀col : c₀ ∈ column := by
    simp only [hc₀, column, unitSquare, mem_ofPred_eq, mem_prod, mem_Icc]
    norm_num
  obtain ⟨η, hη, hηU⟩ := hcolc.exists_cthickening_subset_open hU hcol
  have hη' : thickening η column ⊆ U := (thickening_subset_cthickening η column).trans hηU
  set U₁ := thickening η column with hU₁
  have hU₁c : Convex ℝ U₁ := hcolconv.thickening η
  have hc₁ : c₀ ∈ U₁ := self_subset_thickening hη _ hc₀col
  have hder : ∀ p ∈ U, Bijective (fderiv ℝ Ψ p) := fun p hp =>
    have h := injective_of_det3_pos _ (hdet p hp)
    ⟨h, LinearMap.injective_iff_surjective.1
      (show Injective (fderiv ℝ Ψ p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) from h)⟩
  obtain ⟨hO'o, hinv⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv isOpen_thickening
    (hΨ.mono hη') (hinj.mono hη') fun p hp => hder p (hη' hp)
  set O' := Ψ '' U₁ with hO'
  set κ := invFunOn Ψ U₁
  have hκ : ∀ p ∈ U₁, κ (Ψ p) = p := fun p hp => (hinj.mono hη').leftInvOn_invFunOn hp
  -- the straightening near the centre
  obtain ⟨Φ, hΦ, r₀, hr₀, hr₀U, hΦeq⟩ := exists_contDiff_eqOn_ball hU hΨ (hcol hc₀col)
  obtain ⟨ρ, hρ, hρO⟩ := Metric.isOpen_iff.1 hO (Φ c₀)
    (hΦeq (mem_ball_self hr₀) ▸ hmaps (hcol hc₀col))
  obtain ⟨r₁, hr₁, hr₁ρ⟩ := Metric.continuous_iff.1 hΦ.continuous c₀ ρ hρ
  set r := min r₀ r₁ with hr
  have hr0 : 0 < r := lt_min hr₀ hr₁
  have hrΨ : ∀ x ∈ ball c₀ r, x ∈ ball c₀ r₀ := fun x hx => ball_subset_ball (min_le_left _ _) hx
  have hfd : ∀ x ∈ ball c₀ r, fderiv ℝ Φ x = fderiv ℝ Ψ x := fun x hx =>
    Filter.EventuallyEq.fderiv_eq (eventually_of_mem (isOpen_ball.mem_nhds (hrΨ x hx)) hΦeq)
  obtain ⟨g₂, K₂, hK₂, hK₂O, hfix₂, hor₂, heq₂⟩ := exists_straighten_ball hr0 hρ hΦ
    (((hinj.mono hr₀U).mono fun x hx => hrΨ x hx).congr fun x hx => (hΦeq (hrΨ x hx)).symm)
    (fun x hx => by rw [hfd x hx]; exact hdet x (hr₀U (hrΨ x hx)))
    fun x hx => hr₁ρ x (lt_of_lt_of_le (mem_ball.1 hx) (min_le_right _ _))
  have hg₂ : IsSupportedIn g₂ O := by
    refine ⟨fun p => ?_, K₂, hK₂, hK₂O.trans hρO, hfix₂⟩
    exact det3_pos_of_preservesAt
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1 (hor₂ _) p)
  -- the shrinking
  obtain ⟨R, hR⟩ := (hcolc.cthickening (r := η / 2)).isBounded.subset_closedBall c₀
  set R' := max R 1 with hR'
  have hR'0 : 0 < R' := lt_max_of_lt_right one_pos
  set l := min 1 (r / (8 * R')) with hl
  have hl0 : 0 < l := lt_min one_pos (by positivity)
  set lam : ℝ → ℝ := fun u => 1 + Real.smoothTransition u * (l - 1) with hlam
  have hlam01 : ∀ u, 0 < lam u ∧ lam u ≤ 1 := fun u => by
    have h1 := Real.smoothTransition.nonneg u
    have h2 := Real.smoothTransition.le_one u
    have h3 : l - 1 ≤ 0 := sub_nonpos.2 (min_le_left _ _)
    refine ⟨?_, ?_⟩ <;> simp only [hlam] <;> nlinarith
  set θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun u x => Ψ (c₀ + lam u • (κ x - c₀)) with hθ
  have hκmem : ∀ x ∈ O', κ x ∈ U₁ ∧ Ψ (κ x) = x := fun x hx =>
    ⟨invFunOn_mem hx, invFunOn_eq hx⟩
  have hshr : ∀ u, ∀ x ∈ O', c₀ + lam u • (κ x - c₀) ∈ U₁ := fun u x hx =>
    hU₁c.add_smul_sub_mem hc₁ (hκmem x hx).1 ⟨(hlam01 u).1.le, (hlam01 u).2⟩
  have hθs : ContDiffOn ℝ ∞ (uncurry θ) (univ ×ˢ O') := by
    have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ => lam q.1) (univ ×ˢ O') :=
      (contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        contDiff_const)).contDiffOn
    have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ => κ q.2 - c₀) (univ ×ˢ O') :=
      (hinv.comp contDiff_snd.contDiffOn fun q hq => hq.2).sub contDiffOn_const
    have h3 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ => c₀ + lam q.1 • (κ q.2 - c₀))
        (univ ×ˢ O') := contDiffOn_const.add (h1.smul h2)
    exact (hΨ.mono hη').comp h3 fun q hq => hshr q.1 q.2 hq.2
  set K := Ψ '' cthickening (η / 2) column with hK
  have hsub : cthickening (η / 2) column ⊆ U₁ := cthickening_subset_thickening' hη (by linarith) _
  obtain ⟨g₁, C₁, hC₁, hC₁O, hfix₁, hdet₁, heq₁⟩ := exists_supported_diffeomorph hO'o hθs
    (fun u x hx => mem_image_of_mem _ (hshr u x hx))
    (fun u x hx y hy e => by
      have h := hinj (hη' (hshr u x hx)) (hη' (hshr u y hy)) e
      have h' := smul_right_injective _ (hlam01 u).1.ne' (add_left_cancel h)
      rw [← (hκmem x hx).2, ← (hκmem y hy).2, sub_left_inj.1 h'])
    (fun u x hx => by
      obtain ⟨hxU, hxe⟩ := hκmem x hx
      have hdκ : HasFDerivAt κ (fderiv ℝ κ x) x :=
        ((hinv.contDiffAt (hO'o.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
      have hdΨ : ∀ p ∈ U₁, HasFDerivAt Ψ (fderiv ℝ Ψ p) p := fun p hp =>
        ((hΨ.contDiffAt (hU.mem_nhds (hη' hp))).differentiableAt (by simp)).hasFDerivAt
      have hκinj : Injective (fderiv ℝ κ x) := by
        have hid : HasFDerivAt (fun y => Ψ (κ y)) (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) x :=
          (hasFDerivAt_id x).congr_of_eventuallyEq
            (eventually_of_mem (hO'o.mem_nhds hx) fun y hy => (hκmem y hy).2)
        have e := ((hdΨ _ hxU).comp x hdκ).unique hid
        intro v w hvw
        have := congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ => L v) e
        have h' := congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ => L w) e
        simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
          ContinuousLinearMap.id_apply] at this h'
        rw [← this, hvw, h']
      have hd : HasFDerivAt (θ u)
          ((fderiv ℝ Ψ (c₀ + lam u • (κ x - c₀))).comp (lam u • fderiv ℝ κ x)) x :=
        (hdΨ _ (hshr u x hx)).comp x (((hdκ.sub_const c₀).const_smul (lam u)).const_add c₀)
      rw [hd.fderiv]
      exact (hder _ (hη' (hshr u x hx))).1.comp fun v w hvw =>
        hκinj (smul_right_injective _ (hlam01 u).1.ne' hvw))
    (fun x hx => by
      show Ψ (c₀ + lam 0 • (κ x - c₀)) = x
      rw [show lam 0 = 1 by simp [hlam, Real.smoothTransition.zero], one_smul, add_sub_cancel,
        (hκmem x hx).2])
    ((hcolc.cthickening).image_of_continuousOn (hΨ.continuousOn.mono (hsub.trans hη')))
    (image_mono hsub)
  have hg₁ : IsSupportedIn g₁ O :=
    ⟨hdet₁, C₁, hC₁, hC₁O.trans (image_subset_iff.2 fun p hp => hmaps (hη' hp)), hfix₁⟩
  have hsup := hg₁.trans hg₂
  refine ⟨g₁.trans g₂, Φ c₀ - (ρ / r * l) • c₀, ρ / r * l, thickening (η / 2) column,
    by positivity, isOpen_thickening, self_subset_thickening (by positivity) _,
    (thickening_mono (by linarith) _).trans hη', hsup, ?_, ?_⟩
  all_goals
    have key : EqOn ((g₁.trans g₂) ∘ Ψ) (boxMap (Φ c₀ - (ρ / r * l) • c₀) (ρ / r * l))
        (thickening (η / 2) column) := fun p hp => by
      have hpc := thickening_subset_cthickening _ _ hp
      show g₂ (g₁ (Ψ p)) = _
      rw [heq₁ (mem_image_of_mem _ hpc)]
      show g₂ (Ψ (c₀ + lam 1 • (κ (Ψ p) - c₀))) = _
      rw [show lam 1 = l by simp [hlam, Real.smoothTransition.one], hκ p (hsub hpc)]
      have hp1 : ‖p - c₀‖ ≤ R' := (mem_closedBall_iff_norm.1 (hR hpc)).trans (le_max_left _ _)
      have hsmall : ‖c₀ + l • (p - c₀) - c₀‖ < r / 4 := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hl0.le]
        calc l * ‖p - c₀‖ ≤ r / (8 * R') * R' :=
              mul_le_mul (min_le_right _ _) hp1 (norm_nonneg _) (by positivity)
          _ < r / 4 := by field_simp; linarith
      have hball : c₀ + l • (p - c₀) ∈ ball c₀ r :=
        mem_ball_iff_norm.2 (hsmall.trans (by linarith))
      rw [← hΦeq (hrΨ _ hball), heq₂ _ hsmall, add_sub_cancel_left, smul_smul, boxMap, smul_sub]
      abel
  · exact key
  · intro p hp
    rw [← key hp]
    exact hsup.apply_mem_iff.2 (hmaps ((thickening_mono (by linarith) _).trans hη' hp))

end SkeinStructure.GraphBasis

end
