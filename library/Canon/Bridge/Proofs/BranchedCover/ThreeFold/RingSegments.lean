/-
Short segments through the crossings of a shadow in general position.
-/
import Canon.Bridge.Proofs.BranchedCover.ThreeFold.RingedDiagram
import Canon.Other.Proofs.Lemmas.Knot.ProjectionCode
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Corner

/-!
# Segments through crossings

A short curve through a double point of a shadow in general position, transverse to both
branches, meets the shadow only there, uniformly along a segment of such curves.  Hence all
small radii are small for a ringed diagram.

## Main results

* `BranchedCover.exists_radius_of_crossing`
* `BranchedCover.RingedDiagram.exists_isSmall`
-/

open Function Set Filter Topology
open scoped ContDiff

noncomputable section

namespace BranchedCover

open Canon
open Canon.Link (planeCross)

variable {L : Canon.Link}

/-- A convex combination of two curves with a common value and velocity meets a transverse curve
only once nearby, and is injective there, uniformly in the weight. -/
theorem exists_transverse_radius {g α β : ℝ → ℝ × ℝ} {v w : ℝ × ℝ}
    (hg : HasStrictDerivAt g v 0) (hα : HasStrictDerivAt α w 0) (hβ : HasStrictDerivAt β w 0)
    (h0 : α 0 = g 0) (h1 : β 0 = g 0) (hc : planeCross w v ≠ 0) :
    ∃ δ > (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ x s, |x| < δ → |s| < δ → g x = (1 - u) • α s + u • β s → x = 0 ∧ s = 0) ∧
      ∀ s s', |s| < δ → |s'| < δ →
        (1 - u) • α s + u • β s = (1 - u) • α s' + u • β s' → s = s' := by
  set φ : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.toSpanSingleton ℝ v).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) -
      (ContinuousLinearMap.toSpanSingleton ℝ w).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) with hφ
  obtain ⟨C, hC0, hC⟩ := LinearMap.exists_antilipschitzWith φ.toLinearMap
    (LinearMap.ker_eq_bot'.2 fun h hh => by
      simp [hφ] at hh
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 hh
      simp at e₁ e₂
      have k₁ : h.1 * planeCross w v = 0 := by
        simp only [planeCross]; linear_combination w.1 * e₂ - w.2 * e₁
      have k₂ : h.2 * planeCross w v = 0 := by
        simp only [planeCross]; linear_combination v.1 * e₂ - v.2 * e₁
      simp [hc] at k₁ k₂
      exact Prod.ext k₁ k₂)
  have hC' : (0 : ℝ) < C := hC0
  have hanti : ∀ x s : ℝ, max |x| |s| ≤ C * ‖x • v - s • w‖ := fun x s => by
    have := hC.le_mul_dist (x, s) 0
    simpa [hφ, dist_eq_norm, Prod.norm_def] using this
  have hw : w ≠ 0 := fun h => hc (by simp [h, planeCross])
  set η : ℝ := 1 / (4 * C)
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1
    ((hg.isLittleO.def hη).and ((hα.isLittleO.def hη).and (hβ.isLittleO.def hη)))
  simp only [ContinuousLinearMap.toSpanSingleton_apply] at hδ'
  have hbd : ∀ {p : ℝ × ℝ}, |p.1| < δ → |p.2| < δ → dist p 0 < δ := fun {p} h₁ h₂ => by
    simp [dist_eq_norm, Prod.norm_def, h₁, h₂]
  refine ⟨δ, hδ, fun u hu => ?_⟩
  have hu' : 0 ≤ 1 - u := by linarith [hu.2]
  have hX : ∀ s s', |s| < δ → |s'| < δ →
      ‖((1 - u) • α s + u • β s) - ((1 - u) • α s' + u • β s') - (s - s') • w‖ ≤
        η * |s - s'| := fun s s' hs hs' => by
    obtain ⟨-, ha, hb⟩ := hδ' (y := (s, s')) (hbd hs hs')
    rw [show ((1 - u) • α s + u • β s) - ((1 - u) • α s' + u • β s') - (s - s') • w =
      (1 - u) • (α s - α s' - (s - s') • w) + u • (β s - β s' - (s - s') • w) by
        simp only [smul_sub, sub_smul, smul_smul]; module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hu', Real.norm_of_nonneg hu.1]
    calc (1 - u) * ‖α s - α s' - (s - s') • w‖ + u * ‖β s - β s' - (s - s') • w‖
        ≤ (1 - u) * (η * |s - s'|) + u * (η * |s - s'|) :=
          add_le_add (mul_le_mul_of_nonneg_left (by simpa using ha) hu')
            (mul_le_mul_of_nonneg_left (by simpa using hb) hu.1)
      _ = η * |s - s'| := by ring
  have h00 : |(0 : ℝ)| < δ := by simpa using hδ
  refine ⟨fun x s hx hs e => ?_, fun s s' hs hs' e => ?_⟩
  · obtain ⟨hgx, -, -⟩ := hδ' (y := (x, 0)) (hbd hx h00)
    simp only [sub_zero, Real.norm_eq_abs] at hgx
    have hXs := hX s 0 hs h00
    rw [sub_zero, h0, h1, ← add_smul, sub_add_cancel, one_smul, ← e] at hXs
    have hsum : ‖x • v - s • w‖ ≤ η * |x| + η * |s| := by
      rw [show x • v - s • w = (g x - g 0 - s • w) - (g x - g 0 - x • v) by abel]
      exact (norm_sub_le _ _).trans (by linarith)
    have hmax := hanti x s
    have hm : max |x| |s| ≤ max |x| |s| / 2 := by
      refine hmax.trans ((mul_le_mul_of_nonneg_left hsum hC'.le).trans ?_)
      have e1 : η * |x| + η * |s| ≤ 2 * η * max |x| |s| := by
        nlinarith [le_max_left |x| |s|, le_max_right |x| |s|]
      refine (mul_le_mul_of_nonneg_left e1 hC'.le).trans (le_of_eq ?_)
      simp only [η]; field_simp; ring
    have h2 : max |x| |s| ≤ 0 := by linarith
    exact ⟨abs_nonpos_iff.1 ((le_max_left _ _).trans h2),
      abs_nonpos_iff.1 ((le_max_right _ _).trans h2)⟩
  · have hXs := hX s s' hs hs'
    rw [e, sub_self, zero_sub, norm_neg] at hXs
    have hmax := hanti 0 (s - s')
    simp only [abs_zero, zero_smul, zero_sub, norm_neg, max_eq_right (abs_nonneg (s - s'))] at hmax
    have := mul_le_mul_of_nonneg_left hXs hC'.le
    rw [show (C : ℝ) * (η * |s - s'|) = |s - s'| / 4 by simp only [η]; field_simp] at this
    exact sub_eq_zero.1 (abs_nonpos_iff.1 (by linarith [abs_nonneg (s - s')]))

/-- Near a double point the shadow consists of the two branches through it. -/
theorem eventually_mem_branches (hL : L.IsGeneric) {p q : Fin L.numComponents × ℝ}
    (hne : ¬Canon.SameParam p q) (hs : L.shadow p.1 p.2 = L.shadow q.1 q.2) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ z in 𝓝 (L.shadow p.1 p.2), ∀ k t, L.shadow k t = z → ∃ x, |x| < δ ∧
      (Canon.SameParam (k, t) (p.1, p.2 + x) ∨
        Canon.SameParam (k, t) (q.1, q.2 + x)) := by
  have hcont : ∀ i, Continuous (L.shadow i) := fun i => (L.contDiff_shadow i).continuous
  have hper : ∀ k, ∀ᶠ z in 𝓝 (L.shadow p.1 p.2), ∀ t ∈ Icc (0 : ℝ) 1, L.shadow k t = z →
      ∃ x, |x| < δ ∧ (Canon.SameParam (k, t) (p.1, p.2 + x) ∨
        Canon.SameParam (k, t) (q.1, q.2 + x)) := by
    refine fun k => isCompact_Icc.eventually_forall_of_forall_eventually fun t₀ _ => ?_
    rcases ne_or_eq (L.shadow k t₀) (L.shadow p.1 p.2) with h | h
    · have hc : ContinuousAt (fun y : (ℝ × ℝ) × ℝ => L.shadow k y.2 - y.1)
          (L.shadow p.1 p.2, t₀) :=
        (((hcont k).comp continuous_snd).sub continuous_fst).continuousAt
      filter_upwards [hc.eventually_ne (sub_ne_zero.2 h)] with y hy h' using
        absurd (sub_eq_zero.2 h') hy
    · have hclose : ∀ᶠ y : (ℝ × ℝ) × ℝ in 𝓝 (L.shadow p.1 p.2, t₀), |y.2 - t₀| < δ :=
        ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using hδ)
      filter_upwards [hclose] with y hy _
      refine ⟨y.2 - t₀, hy, ?_⟩
      rcases hL.sameParam_or (p := p) (q := (k, t₀)) (r := q) h.symm hs with
        ⟨e, m, hm⟩ | e | ⟨e, m, hm⟩
      · exact Or.inl ⟨e.symm, -m, by simp only at hm ⊢; push_cast; linarith⟩
      · exact absurd e hne
      · exact Or.inr ⟨e, m, by simp only at hm ⊢; linarith⟩
  filter_upwards [eventually_all.2 hper] with z hz k t e
  obtain ⟨x, hx, h⟩ := hz k (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    ((L.shadow_eq_of_sameParam (L.sameParam_fract' (k, t))).symm.trans e)
  exact ⟨x, hx, h.imp (L.sameParam_fract' (k, t)).symm.trans
    (L.sameParam_fract' (k, t)).symm.trans⟩

/-- Near a crossing a segment of curves through it, transverse to both branches, meets the shadow
at the crossing only, and each of them is injective. -/
theorem exists_radius_of_crossing (hL : L.IsGeneric) {p q : Fin L.numComponents × ℝ}
    (hne : ¬Canon.SameParam p q) (hs : L.shadow p.1 p.2 = L.shadow q.1 q.2)
    {α β : ℝ → ℝ × ℝ} {w : ℝ × ℝ} (hα : HasStrictDerivAt α w 0) (hβ : HasStrictDerivAt β w 0)
    (h0 : α 0 = L.shadow p.1 p.2) (h1 : β 0 = L.shadow p.1 p.2)
    (hp : planeCross w (deriv (L.shadow p.1) p.2) ≠ 0)
    (hq : planeCross w (deriv (L.shadow q.1) q.2) ≠ 0) :
    ∃ δ > (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ s, |s| < δ → ∀ k t, L.shadow k t = (1 - u) • α s + u • β s →
        s = 0 ∧ (Canon.SameParam (k, t) p ∨ Canon.SameParam (k, t) q)) ∧
      ∀ s s', |s| < δ → |s'| < δ →
        (1 - u) • α s + u • β s = (1 - u) • α s' + u • β s' → s = s' := by
  have hd : ∀ r : Fin L.numComponents × ℝ,
      HasStrictDerivAt (fun x => L.shadow r.1 (r.2 + x)) (deriv (L.shadow r.1) r.2) 0 := fun r =>
    (((L.contDiff_shadow r.1).contDiffAt.hasStrictDerivAt (by simp)).scomp_of_eq (0 : ℝ)
      ((hasStrictDerivAt_id (0 : ℝ)).const_add r.2) (add_zero _).symm).congr_deriv (one_smul ℝ _)
  obtain ⟨δ₁, hδ₁, hP⟩ := exists_transverse_radius (hd p) hα hβ (by simpa using h0)
    (by simpa using h1) hp
  obtain ⟨δ₂, hδ₂, hQ⟩ := exists_transverse_radius (hd q) hα hβ
    (by rw [h0, hs]; simp) (by rw [h1, hs]; simp) hq
  obtain ⟨r, hr, hnear⟩ := Metric.eventually_nhds_iff.1
    (eventually_mem_branches hL hne hs (lt_min hδ₁ hδ₂))
  have hclose : ∀ᶠ s in 𝓝 (0 : ℝ), dist (α s) (L.shadow p.1 p.2) < r ∧
      dist (β s) (L.shadow p.1 p.2) < r :=
    ((hα.hasDerivAt.continuousAt.tendsto.eventually
        (Metric.eventually_nhds_iff.2 ⟨r, hr, fun _ h => by rwa [h0] at h⟩)).and
      (hβ.hasDerivAt.continuousAt.tendsto.eventually
        (Metric.eventually_nhds_iff.2 ⟨r, hr, fun _ h => by rwa [h1] at h⟩)))
  obtain ⟨δ₃, hδ₃, hcl⟩ := Metric.eventually_nhds_iff.1 hclose
  refine ⟨min (min δ₁ δ₂) δ₃, lt_min (lt_min hδ₁ hδ₂) hδ₃, fun u hu =>
    ⟨fun s hs' k t e => ?_, fun s s' h h' =>
      (hP u hu).2 s s' (h.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        (h'.trans_le ((min_le_left _ _).trans (min_le_left _ _)))⟩⟩
  have hs₁ : |s| < δ₁ := hs'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hs₂ : |s| < δ₂ := hs'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨hda, hdb⟩ := hcl (y := s) (by simpa using hs'.trans_le (min_le_right _ _))
  have hmem : (1 - u) • α s + u • β s ∈ Metric.ball (L.shadow p.1 p.2) r :=
    convex_ball _ _ hda hdb (by linarith [hu.2]) hu.1 (sub_add_cancel 1 u)
  obtain ⟨x, hx, h | h⟩ := hnear hmem k t e
  · obtain ⟨rfl, rfl⟩ := (hP u hu).1 x s (hx.trans_le (min_le_left _ _)) hs₁
      (by rw [← e]; exact L.shadow_eq_of_sameParam h)
    exact ⟨rfl, Or.inl (by simpa using h)⟩
  · obtain ⟨rfl, rfl⟩ := (hQ u hu).1 x s (hx.trans_le (min_le_right _ _)) hs₂
      (by rw [← e]; exact L.shadow_eq_of_sameParam h)
    exact ⟨rfl, Or.inr (by simpa using h)⟩

namespace RingedDiagram

variable (D : RingedDiagram)

/-- The two visits of a marked crossing are different points of the link. -/
theorem not_sameParam_visit (j : Fin D.numRings) :
    ¬Canon.SameParam (D.visit j false) (D.visit j true) := fun h => by
  simpa using congrArg Prod.snd (D.visit_injective (a₁ := (j, false)) (a₂ := (j, true))
    (D.link.eq_of_sameParam_of_mem (D.visit_mem j _) (D.visit_mem j _) h))

/-- The marked crossings lie over different points of the plane. -/
theorem segmentPoint_zero_injective : Injective fun j => D.segmentPoint j 0 := fun i j h => by
  simp only [segmentPoint, zero_smul, add_zero] at h
  rcases D.isGeneric.double (D.visit i false) (D.visit i true) (D.visit j false) (D.visit_mem i _)
    (D.visit_mem i _) (D.visit_mem j _) (D.shadow_visit i) h with e | e | e
  · simpa using congrArg Prod.snd (D.visit_injective (a₁ := (i, false)) (a₂ := (i, true)) e)
  · simpa using congrArg Prod.fst (D.visit_injective (a₁ := (i, false)) (a₂ := (j, false)) e)
  · simpa using congrArg Prod.snd (D.visit_injective (a₁ := (i, true)) (a₂ := (j, false)) e)

/-- A radius below a small one is small. -/
theorem IsSmall.mono {D : RingedDiagram} {ε ε' : ℝ} (h : D.IsSmall ε) (h0 : 0 < ε')
    (hle : ε' ≤ ε) : D.IsSmall ε' :=
  ⟨h0, fun j s hs => h.shadow_eq j s (hs.trans hle),
    fun i j s u hs hu => h.segmentPoint_eq i j s u (hs.trans hle) (hu.trans hle)⟩

/-- All small enough radii are small. -/
theorem exists_isSmall : ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) ε₀, D.IsSmall ε := by
  have hev₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, ∀ s, |s| ≤ ε → ∀ k t,
      D.link.shadow k t = D.segmentPoint j s → s = 0 := by
    refine eventually_all.2 fun j => ?_
    have hd : HasStrictDerivAt (D.segmentPoint j) (D.dir j) 0 :=
      (((hasStrictDerivAt_id (0 : ℝ)).smul_const (D.dir j)).const_add _).congr_deriv
        (one_smul ℝ _)
    obtain ⟨δ, hδ, h⟩ := exists_radius_of_crossing D.isGeneric (D.not_sameParam_visit j)
      (D.shadow_visit j) hd hd (by simp [segmentPoint]) (by simp [segmentPoint])
      (D.planeCross_dir j false) (D.planeCross_dir j true)
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε s hs k t e
    refine ((h 0 (left_mem_Icc.2 zero_le_one)).1 s (hs.trans_lt hε.2) k t ?_).1
    simp [e]
  have hev₂ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, ∀ s u, |s| ≤ ε → |u| ≤ ε →
      D.segmentPoint i s = D.segmentPoint j u → i = j := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    rcases eq_or_ne i j with rfl | hij
    · exact Eventually.of_forall fun _ _ _ _ _ _ => rfl
    have hc : ContinuousAt (fun y : ℝ × ℝ => D.segmentPoint i y.1 - D.segmentPoint j y.2) 0 := by
      unfold segmentPoint; fun_prop
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (hc.eventually_ne
      (sub_ne_zero.2 fun e => hij (D.segmentPoint_zero_injective e)))
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε s u hs hu e
    exact absurd (sub_eq_zero.2 e) (h (y := (s, u)) (by
      simp [hs.trans_lt hε.2, hu.trans_lt hε.2]))
  obtain ⟨ε₀, ⟨h₁, h₂⟩, hpos⟩ := ((hev₁.and hev₂).and self_mem_nhdsWithin).exists
  exact ⟨ε₀, hpos, fun ε hε => IsSmall.mono ⟨hpos, h₁, h₂⟩ hε.1 hε.2⟩

end RingedDiagram

end BranchedCover
