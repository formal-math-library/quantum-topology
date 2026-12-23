import Canon.CobordismSingularities.Structured.Proofs.Extend.Flatten.DeepFamily

/-!
# The deeper walls after a step of flattening

## Main results

* `CobordismSingularities.Extend.isWallMap_deepWall`: a deeper wall after the push is an
  identification of the wall.
-/

open Bundle Function HigherBord Set Filter Topology

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {X : SingularityShape n k} {K : Fin n → ℕ}
  {p : X.toStructured.Tuple m K l} {β : Fin m} {i₀ i : Fin k} {W : ℝ} {d : ExtSimplex l → ℝ}

/-- A coordinate read from the sources varies continuously with them. -/
theorem continuous_sourceCoord (c : ℕ) :
    Continuous fun q : FamilyVector n l × PointVector => q.2.1 c :=
  (continuous_apply c).comp (continuous_fst.comp continuous_snd)

/-- **A deeper wall after the push is an identification of the wall.** -/
theorem isWallMap_deepWall (hk : k ≤ n) (hX : ∀ i x, X.IsLink i x) (hi : i₀ < i)
    (j : Fin ((i₀ : ℕ) + 1)) (hd : IsPushDepth W d)
    (hwide : ∀ z ∈ p.strata i.succ β, IsWideLink X i z.2.proj.ofTopology (4 * W)) :
    IsWallMap k i (wallSource p i (upIndex hi j) β)
      (deepWall (radialCoord k i₀) (radialCoord i i₀) W d (p.walls i (upIndex hi j) β)) := by
  have hW := hd.pos
  have hspec := fun q hq => deepFun_spec hX hi j hd hwide hk (q := q) hq
  have hsrc : ∀ q ∈ wallSource p i (upIndex hi j) β,
      pushSource (radialCoord i i₀) W d q ∈ wallSource p i (upIndex hi j) β := fun q hq =>
    (pushSource_mem_iff hX hi j hd hwide (coord_nonneg_of_mem hX hi j hwide hW hq)).2 hq
  have hne : radialCoord k i₀ ≠ radialCoord k i := fun h => by
    have := i.isLt
    have : (i₀ : ℕ) < i := hi
    simp only [radialCoord] at h
    omega
  have hnot : radialCoord k i₀ ∉ stratumCoords k ((i : ℕ) + 1) :=
    radialCoord_notMem_stratumCoords i₀.isLt (Nat.lt_succ_of_lt hi)
  refine ⟨deepIdent W d p β hi j, deepWall_eq hX hi j hd hwide hk, ?_, ?_, ?_, ?_, ?_,
    fun q₀ hq₀ => exists_deepFamily hk hX hi j hd hwide hq₀⟩
  · -- continuity
    intro q₀ hq₀
    obtain ⟨δ, hδc, hδ, htr⟩ := exists_cornerTranslate hk hX hi hW (p := p) (β := β)
      (fun z hz => (hwide z hz).mono X (by linarith)) j
    have hy : ContinuousWithinAt
        (fun q => wallFun p i (upIndex hi j) β (pushSource (radialCoord i i₀) W d q))
        (wallSource p i (upIndex hi j) β) q₀ :=
      (continuousOn_wallFun.comp (continuous_pushSource _ hd).continuousOn hsrc) q₀ hq₀
    have hy1 : ContinuousWithinAt (fun q => (wallFun p i (upIndex hi j) β
        (pushSource (radialCoord i i₀) W d q)).1 (radialCoord k i₀))
        (wallSource p i (upIndex hi j) β) q₀ :=
      ((continuous_apply _).comp continuous_fst).continuousAt.comp_continuousWithinAt hy
    have hy2 : ContinuousWithinAt (fun q => (wallFun p i (upIndex hi j) β
        (pushSource (radialCoord i i₀) W d q)).2 (radialCoord k i₀))
        (wallSource p i (upIndex hi j) β) q₀ :=
      ((continuous_apply _).comp continuous_snd).continuousAt.comp_continuousWithinAt hy
    have hb : ∀ q ∈ wallSource p i (upIndex hi j) β, q.1.1.2 ∈ boxFamily p.intervals := by
      intro q hq
      obtain ⟨zS, hS, e, -⟩ := mem_wallSource_iff.1 hq
      rw [← e]
      exact p.subset_box i.succ β hS
    have hsum : ContinuousWithinAt (fun q : FamilyVector n l × PointVector =>
        d q.1.1.2.2 + δ q.1.1.2) (wallSource p i (upIndex hi j) β) q₀ :=
      hd.continuous_source.continuousWithinAt.add ((hδc.comp
        (continuous_snd.comp (continuous_fst.comp continuous_fst)).continuousOn hb) q₀ hq₀)
    have hu := continuous_sourceCoord (n := n) (l := l) (radialCoord i i₀)
    rcases lt_or_ge (d q₀.1.1.2.2) (q₀.2.1 (radialCoord i i₀)) with hlt | hle
    · have hH : ContinuousWithinAt (fun q => pushInv W (d q.1.1.2.2)
          ((wallFun p i (upIndex hi j) β (pushSource (radialCoord i i₀) W d q)).1
            (radialCoord k i₀))) (wallSource p i (upIndex hi j) β) q₀ := by
        have h := (contDiff_pushInv_sq hW).continuous.continuousAt.comp_continuousWithinAt
          (ContinuousWithinAt.prodMk
            (Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
              hd.continuous_source.continuousWithinAt) hy1)
        refine h.congr (fun q _ => ?_) ?_ <;> simp [Real.sq_sqrt (hd.mem _).1]
      refine ContinuousWithinAt.congr_of_eventuallyEq
        (f := fun q => (update (wallFun p i (upIndex hi j) β
            (pushSource (radialCoord i i₀) W d q)).1 (radialCoord k i₀) (pushInv W (d q.1.1.2.2)
              ((wallFun p i (upIndex hi j) β (pushSource (radialCoord i i₀) W d q)).1
                (radialCoord k i₀))),
          update (wallFun p i (upIndex hi j) β (pushSource (radialCoord i i₀) W d q)).2
            (radialCoord k i₀) ((pushRate W (d q.1.1.2.2) (pushInv W (d q.1.1.2.2)
              ((wallFun p i (upIndex hi j) β (pushSource (radialCoord i i₀) W d q)).1
                (radialCoord k i₀))))⁻¹ * (wallFun p i (upIndex hi j) β
                  (pushSource (radialCoord i i₀) W d q)).2 (radialCoord k i₀)))) ?_ ?_ ?_
      · refine ContinuousWithinAt.prodMk
          ((continuous_fst.continuousAt.comp_continuousWithinAt hy).update _ hH) ?_
        refine (continuous_snd.continuousAt.comp_continuousWithinAt hy).update _ (.mul ?_ hy2)
        exact ((continuous_pushRate W).continuousAt.comp_continuousWithinAt
          (hd.continuous_source.continuousWithinAt.prodMk hH)).inv₀
            (one_pos.trans_le (one_le_pushRate hW (hd.mem _).1 _)).ne'
      · filter_upwards [nhdsWithin_le_nhds (hd.continuous_source.continuousAt.eventually_lt
          hu.continuousAt hlt)] with q hq
        simp only [deepIdent, deepFun, deepCoord, if_neg (not_le.2 hq)]
      · simp only [deepIdent, deepFun, deepCoord, if_neg (not_le.2 hlt)]
    · have h0 : q₀.2.1 (radialCoord i i₀) < d q₀.1.1.2.2 + δ q₀.1.1.2 :=
        lt_of_le_of_lt hle (lt_add_of_pos_right _ (hδ _ (hb q₀ hq₀)).1)
      refine ContinuousWithinAt.congr_of_eventuallyEq
        (f := fun q => (update (wallFun p i (upIndex hi j) β
            (pushSource (radialCoord i i₀) W d q)).1 (radialCoord k i₀) (q.2.1 (radialCoord i i₀)),
          update (wallFun p i (upIndex hi j) β (pushSource (radialCoord i i₀) W d q)).2
            (radialCoord k i₀) (q.2.2 (radialCoord i i₀)))) ?_ ?_ ?_
      · refine ContinuousWithinAt.prodMk
          ((continuous_fst.continuousAt.comp_continuousWithinAt hy).update _
            hu.continuousWithinAt) ?_
        exact (continuous_snd.continuousAt.comp_continuousWithinAt hy).update _
          ((continuous_apply _).comp (continuous_snd.comp continuous_snd)).continuousWithinAt
      · filter_upwards [hu.continuousWithinAt.tendsto.eventually_lt hsum.tendsto h0,
          self_mem_nhdsWithin] with q hq hmem
        exact (deepFun_of_lt hX hi j hd hwide hδ htr hmem hq).2
      · exact (deepFun_of_lt hX hi j hd hwide hδ htr hq₀ h0).2
  · -- injectivity
    intro q hq q' hq' he
    obtain ⟨h1, hdown, hup⟩ := hspec q hq
    obtain ⟨h1', hdown', hup'⟩ := hspec q' hq'
    have he1 : deepIdent W d p β hi j q = deepIdent W d p β hi j q' := congrArg Prod.fst he
    have het : q.1.1.2 = q'.1.1.2 := congrArg (fun x => x.2.1) he
    have hev : q.1.2.2 = q'.1.2.2 := congrArg (fun x => x.2.2) he
    rw [he1, het] at h1
    rw [het] at hdown hup
    have hwall : wallImage p i (upIndex hi j) β (pushSource (radialCoord i i₀) W d q) =
        wallImage p i (upIndex hi j) β (pushSource (radialCoord i i₀) W d q') := by
      unfold wallImage
      rw [show wallFun p i (upIndex hi j) β (pushSource (radialCoord i i₀) W d q) =
        wallFun p i (upIndex hi j) β (pushSource (radialCoord i i₀) W d q') from
          h1.symm.trans h1']
      exact Prod.ext (Prod.ext rfl het) (Prod.ext rfl hev)
    have hps := injOn_wallImage (hsrc q hq) (hsrc q' hq') hwall
    have hq1 : q.1 = q'.1 := (congrArg Prod.fst hps :)
    have hpp := congrArg Prod.snd hps
    simp only [pushSource, hq1] at hpp
    refine Prod.ext hq1 (eq_of_pushPair_eq hW (hd.mem _).1 hpp ?_)
    rcases le_or_gt (q.2.1 (radialCoord i i₀)) (d q'.1.1.2.2) with hl | hl <;>
      rcases le_or_gt (q'.2.1 (radialCoord i i₀)) (d q'.1.1.2.2) with hl' | hl'
    · rw [← (hdown hl).1, ← (hdown' hl').1, he1]
    · have h := hup' hl'
      rw [← he1, (hdown hl).1] at h
      exact absurd hl (not_le.2 h)
    · have h := hup hl
      rw [he1, (hdown' hl').1] at h
      exact absurd hl' (not_le.2 h)
    · have h := congrArg (fun u : PointVector => u.1 (radialCoord i i₀)) hpp
      simp only [pushPair_fst_apply] at h
      exact eq_of_push_eq hW (hd.mem _).1 (hd.le_three _) hl h
  · -- the parts in the coordinates of the stratum and the radial one
    intro q hq
    obtain ⟨p1, p2, p3, p4⟩ := wallFun_proj (hsrc q hq)
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine Eq.trans ?_ p1
      funext c
      by_cases hc : c ∈ stratumCoords k ((i : ℕ) + 1)
      · simp [deepIdent, deepFun, indicator_of_mem hc,
          update_of_ne (fun h : c = radialCoord k i₀ => hnot (h ▸ hc))]
      · simp [indicator_of_notMem hc]
    · refine Eq.trans ?_ p2
      funext c
      by_cases hc : c ∈ stratumCoords k ((i : ℕ) + 1)
      · simp [deepIdent, deepFun, indicator_of_mem hc,
          update_of_ne (fun h : c = radialCoord k i₀ => hnot (h ▸ hc))]
      · simp [indicator_of_notMem hc]
    · simpa [deepIdent, deepFun, update_of_ne hne.symm] using p3
    · simpa [deepIdent, deepFun, update_of_ne hne.symm] using p4
  · -- the point depends on the points alone
    intro q hq q' hq' h1 h2
    have h := wallFun_fst_eq (hsrc q hq) (hsrc q' hq') h1
      (by simp [pushSource, pushPair, h1, h2])
    simp only [deepIdent, deepFun, deepCoord, h, h1, h2]
  · -- linearity
    intro s e
    obtain ⟨L, hL⟩ := (p.2.2.2.1 i (upIndex hi j) β).choose_spec.2.2.2.2.2.1 s
      (update e (radialCoord i i₀) (push W (d s.2.2) (e (radialCoord i i₀))))
    change ∀ q ∈ wallSource p i (upIndex hi j) β, q.1.1 = s → q.2.1 = _ →
      (wallFun p i (upIndex hi j) β q).2 = L (q.1.2, q.2.2) at hL
    by_cases hex : ∃ q ∈ wallSource p i (upIndex hi j) β, q.1.1 = s ∧ q.2.1 = e
    swap
    · exact ⟨0, fun q hq h1 h2 => absurd ⟨q, hq, h1, h2⟩ hex⟩
    obtain ⟨qr, hqr, hr1, hr2⟩ := hex
    let H := deepCoord (radialCoord k i₀) (radialCoord i i₀) W d
      (wallFun p i (upIndex hi j) β) qr
    let Φ : ((ℕ → ℝ) × (Fin n → ℝ)) × (ℕ → ℝ) →ₗ[ℝ] ((ℕ → ℝ) × (Fin n → ℝ)) × (ℕ → ℝ) :=
      { toFun := fun v => (v.1, update v.2 (radialCoord i i₀)
          (pushRate W (d s.2.2) (e (radialCoord i i₀)) * v.2 (radialCoord i i₀)))
        map_add' := fun v w => Prod.ext rfl (funext fun c => by
          rcases eq_or_ne c (radialCoord i i₀) with rfl | hc <;> simp [mul_add, *])
        map_smul' := fun a v => Prod.ext rfl (funext fun c => by
          rcases eq_or_ne c (radialCoord i i₀) with rfl | hc <;> simp [mul_left_comm, *]) }
    let Θ : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
      { toFun := fun v => update v (radialCoord k i₀)
          ((pushRate W (d s.2.2) H)⁻¹ * v (radialCoord k i₀))
        map_add' := fun v w => funext fun c => by
          rcases eq_or_ne c (radialCoord k i₀) with rfl | hc <;> simp [mul_add, *]
        map_smul' := fun a v => funext fun c => by
          rcases eq_or_ne c (radialCoord k i₀) with rfl | hc <;> simp [mul_left_comm, *] }
    refine ⟨Θ.comp (L.comp Φ), fun q hq h1 h2 => ?_⟩
    have hH : deepCoord (radialCoord k i₀) (radialCoord i i₀) W d
        (wallFun p i (upIndex hi j) β) q = H := by
      have h := wallFun_fst_eq (hsrc q hq) (hsrc qr hqr) (h1.trans hr1.symm)
        (by simp [pushSource, pushPair, h1, h2, hr1, hr2])
      simp only [H, deepCoord, h, h1, h2, hr1, hr2]
    have hv := hL _ (hsrc q hq) h1 (by simp [pushSource, pushPair, h1, h2])
    simp only [deepIdent, deepFun, hH, hv]
    simp [Θ, Φ, pushSource, pushPair, h1, h2]

end CobordismSingularities.Extend
