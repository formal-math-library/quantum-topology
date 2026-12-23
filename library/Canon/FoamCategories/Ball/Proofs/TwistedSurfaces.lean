/-
Surfaces twisted inside small columns about triple points.
-/
import Canon.FoamCategories.Ball.Proofs.EventShapes
import Canon.FoamCategories.Ball.Proofs.InsideChanges
import Canon.Lemmas.FloerLinks.DiscArcs.Proofs.EventLinks
import Canon.Lemmas.FloerLinks.DiscArcs.Proofs.TripleTime
import Canon.Lemmas.FloerLinks.MovieDictionary.CyclicThird.Proofs.TwistMaps
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.ImageFamily

/-!
# Twisted surfaces

Small twists about a triple point of the moving slices of a fine surface, run during the time of a
small column about it, carry the surface to one that agrees with it outside the column and whose
slices there avoid a kind of triple points.

## Main results

* `FloerLinks.LocalMaps.familyAvoids_of_curves`: moving links of curves avoiding triple points.
* `FloerLinks.LocalMaps.exists_twisted_column`: **the twisted surface.**
-/

noncomputable section

open Set Filter Real Canon.LinkCobordism
open scoped Topology Manifold ContDiff
open Diagram (coordPairL planeDet vertProj)
open FloerLinks.CyclicThird

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3

/-- A moving link that reads curves of period `2π` avoiding triple points avoids them. -/
theorem familyAvoids_of_curves {Bad : ℝ → ℝ → ℝ → Prop}
    (hscale : ∀ k > 0, ∀ x y z, Bad (k * x) (k * y) (k * z) ↔ Bad x y z) {G : Canon.CurveFamily}
    (h : ∀ σ ∈ Icc (0 : ℝ) 1, ∃ γ : Fin G.numComponents → ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ i, Differentiable ℝ (γ i)) ∧ AvoidsTriplesAt Bad γ ∧
        ∀ i v, G.plane i (σ, v) = coordPairL (vertProj (γ i (2 * π * v))) ∧
          G.height i (σ, v) = γ i (2 * π * v) 2) :
    FamilyAvoids Bad G := by
  intro σ hσ
  obtain ⟨γ, hγ, ⟨himm, htri⟩, hG⟩ := h σ hσ
  have hd : ∀ i v, Canon.partialParam (G.plane i) (σ, v) =
      (2 * π) • coordPairL (deriv (fun x => vertProj (γ i x)) (2 * π * v)) := fun i v => by
    refine (G.hasDerivAt_plane i σ v).unique ?_
    have hc : DifferentiableAt ℝ (fun x => vertProj (γ i x)) (2 * π * v) :=
      Diagram.vertProjL.differentiableAt.comp _ (hγ i _)
    have := coordPairL.hasFDerivAt.comp_hasDerivAt v
      (HasDerivAt.scomp (g₁ := fun x => vertProj (γ i x)) v hc.hasDerivAt
        ((hasDerivAt_id v).const_mul (2 * π)))
    simp only [mul_one, map_smul] at this
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun x => (hG i x).1)
  refine ⟨fun i v h0 => himm i (2 * π * v) ?_, fun x y z hxy hyz h₁ h₂ hbad => ?_⟩
  · rw [hd, smul_eq_zero, map_eq_zero_iff _ Diagram.coordPairL_injective] at h0
    exact h0.resolve_left (by positivity)
  have e₁ := hxy.1
  have e₂ := hyz.1
  rw [(hG _ _).1, (hG _ _).1, Diagram.coordPairL_injective.eq_iff] at e₁ e₂
  rw [(hG _ _).2, (hG _ _).2] at h₁ h₂
  simp only [Canon.CurveFamily.cross, hd, Diagram.planeCross_smul_coordPairL] at hbad
  exact htri _ _ _ _ _ _ e₁ e₂ h₁ h₂ ((hscale _ (by positivity) _ _ _).1 hbad)

variable {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {a₀ b₀ s t : ℝ}
  {F : Canon.CurveFamily} {y : ℝ × ℝ}

/-- **The twisted surface.**  About the place of an event, with small twists avoiding `Bad` there,
some short columns as small as wished have a surface agreeing outside a smaller one whose moving
slices avoid `Bad`. -/
theorem exists_twisted_column {Bad : ℝ → ℝ → ℝ → Prop}
    (hscale : ∀ k > 0, ∀ x y z, Bad (k * x) (k * y) (k * z) ↔ Bad x y z)
    (hfine : T.IsFine) (ht : t ∈ Icc (0 : ℝ) 1) (hev : ¬ T.IsGenericOver t univ)
    (hF : T.IsSliceFamily a₀ b₀ F) (hs : s ∈ Ioo (0 : ℝ) 1) (hst : a₀ + s * (b₀ - a₀) = t)
    (hy : ¬ T.IsGenericOver t {y})
    {Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.numComponents}
    (hnear : ∀ᶠ u in 𝓝 s, ∀ hu : u ∈ Icc (0 : ℝ) 1, Φ u = DiscArcs.linkAt F hu)
    {c : EuclideanSpace ℝ (Fin 2)} (hc : coordPairL c = y) (h : HasTwistMaps Bad Φ s c)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (r r' a a' b' b : ℝ) (S : Canon.LinkCobordism L₀ L₁) (G : Canon.CurveFamily),
      r < δ ∧ t - δ < a ∧ a < a' ∧ a' < t ∧ t < b' ∧ b' < b ∧ b < t + δ ∧ 0 < r' ∧ r' < r ∧
      T.IsElementaryColumn y r a b 0 ∧
      (∀ τ ∈ Icc a b, T.IsGenericOver τ (Canon.openRoundDisc y r')ᶜ) ∧
      (∀ τ ∈ Icc a b, τ ∉ Ioo a' b' → T.IsGenericOver τ univ) ∧
      AgreeOutsideColumn T S y r' a' b' ∧ S.IsSliceFamily a b G ∧ FamilyAvoids Bad G := by
  obtain ⟨hgen, r, θ, hrδ, hθ, hwindow⟩ := exists_eventWindows hfine ht hev hF hs hst hy hδ
  have hlen : 0 < b₀ - a₀ := sub_pos.2 hF.1
  obtain ⟨δ₀, hδ₀, htwist⟩ := h
  obtain ⟨η, hη, hΦ⟩ := Metric.eventually_nhds_iff.1 hnear
  obtain ⟨κ, hκ, hκθ, hκδ, hκ₀, hκη, hκs, hκs'⟩ : ∃ κ > 0, κ * (b₀ - a₀) < θ ∧
      κ * (b₀ - a₀) < δ ∧ κ < δ₀ ∧ κ < η ∧ κ < s ∧ κ < 1 - s := by
    have hlim : ∀ {m : ℝ}, 0 < m → ∀ᶠ k in 𝓝[>] (0 : ℝ), k * (b₀ - a₀) < m := fun {m} hm =>
      (((continuous_id.mul continuous_const).continuousAt).eventually
        (gt_mem_nhds (by simpa using hm))).filter_mono nhdsWithin_le_nhds
    obtain ⟨k, hk, h₁, h₂⟩ := ((show ∀ᶠ k in 𝓝[>] (0 : ℝ),
      k ∈ Ioo 0 (min (min δ₀ η) (min s (1 - s))) from
        Ioo_mem_nhdsGT (lt_min (lt_min hδ₀ hη) (lt_min hs.1 (sub_pos.2 hs.2)))).and
      ((hlim hθ).and (hlim hδ))).exists
    exact ⟨k, hk.1, h₁, h₂, hk.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
      hk.2.trans_le ((min_le_left _ _).trans (min_le_right _ _)),
      hk.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      hk.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  set d := κ * (b₀ - a₀) with hd_def
  have hd : 0 < d := mul_pos hκ hlen
  obtain ⟨hel, hother⟩ := hwindow d ⟨hd, hκθ⟩
  have hr := hel.radius_pos
  set δD := min (r / 4) (κ / 2) with hδD_def
  have hδD : 0 < δD := lt_min (by linarith) (by linarith)
  have hδr : δD ≤ r / 4 := min_le_left _ _
  have hδκ : δD ≤ κ / 2 := min_le_right _ _
  obtain ⟨D, hD, -, hinv, hfar, hav⟩ := htwist δD hδD
  -- the isotopy of space-time
  set tm : ℝ → ℝ := fun τ => (τ - a₀) / (b₀ - a₀) with htm
  have htms : ∀ τ, tm τ - s = (τ - t) / (b₀ - a₀) := fun τ => by
    simp only [htm, ← hst]
    field_simp
    ring
  let E : ℝ → Canon.SpaceTime ≃ Canon.SpaceTime := fun ρ =>
    { toFun := fun p => (D ρ (tm p.2) p.1, p.2)
      invFun := fun p => (D (-ρ) (tm p.2) p.1, p.2)
      left_inv := fun p => Prod.ext (hinv ρ _ _) rfl
      right_inv := fun p => Prod.ext (by simpa using hinv (-ρ) (tm p.2) p.1) rfl }
  have htmc : ContDiff ℝ ∞ tm := (contDiff_id.sub contDiff_const).div_const _
  have hE : ContDiff ℝ ∞ fun q : ℝ × Canon.SpaceTime => E q.1 q.2 :=
    (hD.comp ((contDiff_fst.prodMk (htmc.comp (contDiff_snd.comp contDiff_snd))).prodMk
      (contDiff_fst.comp contDiff_snd))).prodMk (contDiff_snd.comp contDiff_snd)
  have hE' : ContDiff ℝ ∞ fun q : ℝ × Canon.SpaceTime => (E q.1).symm q.2 :=
    (hD.comp ((contDiff_fst.neg.prodMk (htmc.comp (contDiff_snd.comp contDiff_snd))).prodMk
      (contDiff_fst.comp contDiff_snd))).prodMk (contDiff_snd.comp contDiff_snd)
  have hrest : ∀ ρ p, δD ≤ |tm p.2 - s| ∨ δD ≤ dist (vertProj p.1) c →
      E ρ p = p ∧ (E ρ).symm p = p := fun ρ p hp =>
    ⟨Prod.ext (hfar ρ _ _ hp) rfl, Prod.ext (hfar (-ρ) _ _ hp) rfl⟩
  have hsub := hel.subset
  have hends : ∀ ρ x, E ρ (x, 0) = (x, 0) ∧ E ρ (x, 1) = (x, 1) := fun ρ x => by
    have h₀ := (hsub (left_mem_Icc.2 (by linarith))).1
    have h₁ := (hsub (right_mem_Icc.2 (by linarith))).2
    constructor <;> refine (hrest ρ _ (.inl ?_)).1 <;>
      rw [htms, abs_div, abs_of_pos hlen, le_div_iff₀ hlen]
    · rw [abs_of_nonpos (by linarith)]
      nlinarith
    · rw [abs_of_nonneg (by linarith)]
      nlinarith
  have he : ContDiff ℝ ∞ ⇑(E 1) := hE.comp (contDiff_const.prodMk contDiff_id)
  have he' : ContDiff ℝ ∞ ⇑(E 1).symm := hE'.comp (contDiff_const.prodMk contDiff_id)
  set S := T.map (E 1) he he' (hends 1) (fun p => Iff.rfl) with hS
  have hag : AgreeOutsideColumn T S y (r / 2) (t - 3 * d / 4) (t + 3 * d / 4) := by
    intro p u v hp
    have hpU : δD < |tm p.2 - s| ∨ δD < dist (vertProj p.1) c := by
      refine hp.imp (fun hp => ?_) fun hp => ?_
      · rw [htms, abs_div, abs_of_pos hlen, lt_div_iff₀ hlen]
        simp only [mem_Ioo, not_and_or, not_lt] at hp
        rcases hp with hp | hp
        · rw [abs_of_nonpos (by linarith)]
          nlinarith
        · rw [abs_of_nonneg (by linarith)]
          nlinarith
      · have hdist : (r / 2) ^ 2 ≤ dist (vertProj p.1) c ^ 2 := by
          rw [← Diagram.sqDist_eq]
          subst hc
          simpa [Canon.openRoundDisc, Canon.shadowPoint, Diagram.sqDist, vertProj] using hp
        nlinarith [dist_nonneg (x := vertProj p.1) (y := c)]
    have hcont : Continuous fun q : Canon.SpaceTime => vertProj q.1 :=
      Diagram.vertProjL.continuous.comp continuous_fst
    have hev : (E 1).symm =ᶠ[𝓝 p] id := by
      have hopen : IsOpen {q : Canon.SpaceTime |
          δD < |tm q.2 - s| ∨ δD < dist (vertProj q.1) c} :=
        (isOpen_lt continuous_const ((htmc.continuous.comp continuous_snd).sub
          continuous_const).abs).union (isOpen_lt continuous_const (hcont.dist continuous_const))
      filter_upwards [hopen.mem_nhds hpU] with q hq
      exact (hrest 1 q (hq.imp le_of_lt le_of_lt)).2
    simp only [hS, Canon.LinkCobordism.map, Canon.LinkCobordism.pushforward,
      hev.eq_of_nhds, hev.fderiv_eq, id_eq, fderiv_id, ContinuousLinearMap.id_apply]
  -- the moving slices
  have hα : s - κ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hs.2]⟩
  have hβ : s + κ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith⟩
  have hsubF := hF.subFamily hα hβ (by linarith)
  rw [show a₀ + (s - κ) * (b₀ - a₀) = t - d by rw [hd_def, ← hst]; ring,
    show a₀ + (s + κ) * (b₀ - a₀) = t + d by rw [hd_def, ← hst]; ring] at hsubF
  have hsnd : ∀ p, (E 1 p).2 = p.2 := fun p => rfl
  have hG := hsubF.image (T' := S) he (he'.differentiable (by simp)) hsnd rfl fun p u v hp => by
    simp only [hS, Canon.LinkCobordism.map, Canon.LinkCobordism.pushforward,
      Equiv.symm_apply_apply, Canon.EndFixed.fderiv_symm_fderiv (he.differentiable (by simp))
        (he'.differentiable (by simp))]
    exact hp
  refine ⟨r, r / 2, t - d, t - 3 * d / 4, t + 3 * d / 4, t + d, S, _, hrδ, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    hel, fun τ hτ => ?_, fun τ hτ hτ' => hother τ hτ fun h => hτ' ?_, hag, hG,
    familyAvoids_of_curves hscale fun σ hσ => ?_⟩
  · rcases eq_or_ne τ t with rfl | hne
    · refine hgen.mono fun x hx hxy => hx ?_
      rw [mem_singleton_iff.1 hxy]
      simp [Canon.openRoundDisc, hr]
    · exact (hother τ hτ hne).mono (subset_univ _)
  · subst h
    constructor <;> linarith
  set u := s - κ + σ * (s + κ - (s - κ)) with hu_def
  have hu : |u - s| ≤ κ := by
    rw [hu_def, abs_le]
    constructor <;> nlinarith [hσ.1, hσ.2]
  have hu01 : u ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [(abs_le.1 hu).1], by linarith [(abs_le.1 hu).2]⟩
  have hΦu : Φ u = DiscArcs.linkAt F hu01 :=
    hΦ (y := u) (by rw [Real.dist_eq]; linarith) hu01
  refine ⟨fun i v => D 1 u (Φ u i v), fun i => ?_, hav u (by linarith), fun i v => ?_⟩
  · have : Differentiable ℝ fun v => Φ u i v := ((Φ u).contDiff i).differentiable (by simp)
    exact ((hD.comp ((contDiff_const (c := ((1 : ℝ), u))).prodMk contDiff_id)).differentiable
      (by simp)).comp this
  have htime : tm (t - d + σ * (t + d - (t - d))) = u := by
    have h := htms (t - d + σ * (t + d - (t - d)))
    rw [show t - d + σ * (t + d - (t - d)) - t = (u - s) * (b₀ - a₀) by rw [hu_def, hd_def]; ring,
      mul_div_cancel_right₀ _ hlen.ne'] at h
    linarith
  have hpt : Φ u i (2 * π * v) = !₂[(F.plane i (u, v)).1, (F.plane i (u, v)).2,
      F.height i (u, v)] := by
    have h₁ := DiscArcs.planeProj_linkAt (F := F) hu01 i v
    have h₂ := DiscArcs.linkAt_apply_two (F := F) hu01 i v
    rw [hΦu]
    simp only [FoamCat.planeProj, Prod.ext_iff] at h₁
    ext k
    fin_cases k
    exacts [by simpa using h₁.1, by simpa using h₁.2, by simpa using h₂]
  refine ⟨?_, ?_⟩ <;>
    simp only [Canon.CurveFamily.image, Canon.CurveFamily.spaceTimePoint,
      Canon.CurveFamily.subFamily, E, Equiv.coe_fn_mk, htime, ← hu_def, hpt]
  simp [Canon.shadowPoint, vertProj]

end FloerLinks.LocalMaps

end
