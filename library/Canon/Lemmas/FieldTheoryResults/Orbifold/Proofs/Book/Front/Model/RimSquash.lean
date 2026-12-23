/-
Pushing the disc with holes towards its circles.
-/
import Canon.Lemmas.Analysis.PointPush
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.Model.PlanePush
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.Region

/-!
# The squash at the rims

A plane family, which starts at the identity and keeps the disc with holes, carries the part of
the disc over which the rounded handlebody is higher than a given level onto a part as near to the
circles as one likes.

## Main results

* `FieldTheoryResults.Orbifold.exists_rimSquash`: the family.
-/

open Set Function Filter Topology
open scoped ContDiff
open Canon.HandlebodyProfile (factor bump edge)

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- The point of the horizontal plane over a point of the plane. -/
def rimPoint (u : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  Skein.ofCoords3 (u.re, u.im, 0)

/-- The profile at a point of the plane. -/
theorem planeProfile_eq_rimPoint (g : ℕ) (u : ℂ) :
    planeProfile g (u.re, u.im) = Canon.HandlebodyProfile.profile g (rimPoint u) :=
  rfl

/-- The centre of a circle of the disc with holes, in the plane. -/
def rimCentre (i : ℕ) : ℂ :=
  ((3 * ((i : ℝ) + 1) : ℝ) : ℂ)

/-- The factors by the distances from the centres. -/
theorem factor_rimPoint (g : ℕ) (u : ℂ) :
    factor g none (rimPoint u) = (3 * (g : ℝ) + 2) ^ 2 - Complex.normSq u ∧
      ∀ i : Fin g, factor g (some i) (rimPoint u) = Complex.normSq (u - rimCentre i) - 1 := by
  constructor
  · simp [factor, rimPoint, Complex.normSq_apply, Skein.ofCoords3]
    ring
  · intro i
    simp [factor, rimPoint, rimCentre, Complex.normSq_apply, Skein.ofCoords3]
    ring

/-- **The squash at the rims.** -/
theorem exists_rimSquash (g : ℕ) {e : ℝ} (he : 0 < e) {L : ℝ} (hLe : L < edge) :
    ∃ M : ℝ → ℂ → ℂ, IsPlaneFamily M ∧ (∀ u, M 0 u = u) ∧
      (∀ τ u, 0 < planeProfile g (u.re, u.im) →
        0 < planeProfile g ((M τ u).re, (M τ u).im)) ∧
      (∀ v, 0 < planeProfile g (v.re, v.im) →
        ∃ u, 0 < planeProfile g (u.re, u.im) ∧ M 1 u = v) ∧
      ∃ η > 0, ∀ v, (∀ k, e ≤ factor g k (rimPoint v)) →
        ∃ u, L + η ≤ planeProfile g (u.re, u.im) ∧ M 1 u = v := by
  simp only [planeProfile_eq_rimPoint, Canon.HandlebodyProfile.profile_pos_iff]
  -- the level reached from the flat part
  obtain ⟨x, hxbump, hx0, hx1⟩ : ∃ x : ℝ, bump x < edge - L ∧ 0 < x ∧ x < 1 := by
    have h : ∀ᶠ x in 𝓝[>] (0 : ℝ), bump x < edge - L :=
      ((Canon.HandlebodyProfile.contDiff_bump.continuous.continuousAt).eventually_lt
        continuousAt_const (by
          rw [Canon.HandlebodyProfile.bump_of_nonpos le_rfl]; linarith)).filter_mono
            nhdsWithin_le_nhds
    obtain ⟨x, hx, hx'⟩ := (h.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
    exact ⟨x, hx, hx'.1, hx'.2⟩
  set s := (1 - x) / 2 with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  have hs1 : s < 1 / 2 := by rw [hs]; linarith
  set q := min e s with hq
  have hq0 : 0 < q := lt_min he hs0
  have hq1 : q < 1 / 2 := (min_le_right _ _).trans_lt hs1
  set R := (3 * (g : ℝ) + 2) ^ 2 with hR
  have hR4 : 4 ≤ R := by rw [hR]; nlinarith [(g.cast_nonneg : (0 : ℝ) ≤ g)]
  obtain ⟨h, hh, hhd, hha, hhb, hhp⟩ := SmoothReparam.exists_contDiff_deriv_pos_apply_eq_of_mem
    (a := 1) (b := 3 / 2) (p := 1 + s) (q := 1 + q) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have P : IsPushProfile 1 (3 / 2) h := ⟨one_pos, hh, hhd, hha, hhb⟩
  obtain ⟨o, ho, hod, hoa, hob, hop⟩ := SmoothReparam.exists_contDiff_deriv_pos_apply_eq_of_mem
    (a := R - 1 / 2) (b := R) (p := R - s) (q := R - q) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have Q : IsPushProfile (R - 1 / 2) R o := ⟨by linarith, ho, hod, hoa, hob⟩
  set c := rimCentre
  have hc : ∀ i < g, ∀ j < g, i ≠ j → 4 * (3 / 2 : ℝ) ≤ Complex.normSq (c i - c j) := by
    intro i _ j _ hij
    have h1 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · rw [abs_sub_comm]
        exact le_trans (by linarith [(by exact_mod_cast hlt : (i : ℝ) + 1 ≤ j)]) (le_abs_self _)
      · exact le_trans (by linarith [(by exact_mod_cast hlt : (j : ℝ) + 1 ≤ i)]) (le_abs_self _)
    simp [c, rimCentre, Complex.normSq_apply]
    nlinarith [sq_abs ((i : ℝ) - j)]
  -- the circles are apart
  have hapart : ∀ w : ℂ, ∀ i < g, Complex.normSq (w - c i) < 3 / 2 →
      Complex.normSq w ≤ R - 1 / 2 := fun w i hi hw => by
    obtain ⟨h0, h1⟩ := factor_rimPoint g w
    have := Canon.HandlebodyProfile.half_le_factor (g := g) (k := some ⟨i, hi⟩) (l := none)
      (q := rimPoint w) (by rw [h1]; linarith) (by simp)
    rw [h0] at this
    linarith
  let M : ℝ → ℂ → ℂ := fun τ => seqPush c h τ g ∘ radialPush 0 o τ
  -- the squash in terms of the squared distances
  have hrim : ∀ τ u, Complex.normSq (radialPush 0 o τ u) = pushLevel o τ (Complex.normSq u) :=
    fun τ u => by simpa using Q.normSq_radialPush τ 0 u
  have hfix : ∀ τ u, ∀ i < g, Complex.normSq (u - c i) < 3 / 2 →
      M τ u = radialPush (c i) h τ u := fun τ u i hi hu => by
    show seqPush c h τ g (radialPush 0 o τ u) = _
    rw [Q.radialPush_of_notMem τ (Or.inl (by simpa using hapart u i hi hu)),
      P.seqPush_of_mem τ hc hi hu]
  have hnear : ∀ τ u, R - 1 / 2 < Complex.normSq u → M τ u = radialPush 0 o τ u := fun τ u hu => by
    refine P.seqPush_of_far τ g fun i hi => ?_
    by_contra hlt
    push Not at hlt
    have := hapart _ i hi hlt
    rw [hrim τ, ← Q.pushLevel_of_notMem τ (Or.inl (le_refl (R - 1 / 2)))] at this
    exact absurd ((Q.strictMono_pushLevel τ).le_iff_le.1 this) hu.not_ge
  have hflat : ∀ τ u, Complex.normSq u ≤ R - 1 / 2 →
      (∀ i < g, 3 / 2 ≤ Complex.normSq (u - c i)) → M τ u = u := fun τ u h0 h1 => by
    show seqPush c h τ g (radialPush 0 o τ u) = _
    rw [Q.radialPush_of_notMem τ (Or.inl (by simpa using h0)), P.seqPush_of_far τ g h1]
  have hsurj : ∀ v, ∃ u, M 1 u = v := (P.surjective_seqPush 1 g).comp (Q.surjective_radialPush 1 0)
  have hlev : ∀ t, pushLevel o 1 t = o t ∧ pushLevel h 1 t = h t := fun t => by
    simp [pushLevel, Real.smoothTransition.one]
  refine ⟨M, (P.isPlaneFamily_seqPush g).comp (Q.isPlaneFamily_radialPush 0), fun u => ?_,
    fun τ u hu => ?_, fun v hv => ?_, edge - bump (1 - 2 * s) - L, ?_, fun v hv => ?_⟩
  · have e : ∀ m w, seqPush c h 0 m w = w := fun m w => by
      induction m with
      | zero => rfl
      | succ m ih => simp [seqPush, ih, radialPush, radialPushFactor, Real.smoothTransition.zero]
    simp [M, e, radialPush, radialPushFactor, Real.smoothTransition.zero]
  · obtain ⟨h0, h1⟩ := factor_rimPoint g u
    have hn := hu none
    rw [h0] at hn
    intro k
    obtain ⟨h0', h1'⟩ := factor_rimPoint g (M τ u)
    by_cases hd : ∃ i < g, Complex.normSq (u - c i) < 3 / 2
    · obtain ⟨i, hi, hd⟩ := hd
      have hi' := (P.radialPush_lt_iff τ (c i) u).2 hd
      rw [hfix τ u i hi hd] at h0' h1' ⊢
      rcases eq_or_ne k (some ⟨i, hi⟩) with rfl | hk
      · have hpos := hu (some ⟨i, hi⟩)
        rw [h1] at hpos
        rw [h1', P.normSq_radialPush τ, sub_pos,
          ← P.pushLevel_of_notMem τ (Or.inl (le_refl (1 : ℝ)))]
        exact P.strictMono_pushLevel τ (by linarith)
      · have := Canon.HandlebodyProfile.half_le_factor (g := g) (k := some ⟨i, hi⟩) (l := k)
          (q := rimPoint (radialPush (c i) h τ u)) (by rw [h1']; linarith) hk.symm
        linarith
    · push Not at hd
      rcases le_or_gt (Complex.normSq u) (R - 1 / 2) with hle | hgt
      · rw [hflat τ u hle hd]
        exact hu k
      rw [hnear τ u hgt] at h0' h1' ⊢
      rw [hrim] at h0'
      have hlt : pushLevel o τ (Complex.normSq u) < R := by
        conv_rhs => rw [← Q.pushLevel_of_notMem τ (Or.inr (le_refl R))]
        exact Q.strictMono_pushLevel τ (by linarith)
      cases k with
      | none => rw [h0']; linarith
      | some j =>
        rw [h1']
        by_contra hlt'
        push Not at hlt'
        have := hapart (radialPush 0 o τ u) j j.isLt
          (by simp only [c]; linarith)
        rw [hrim, ← Q.pushLevel_of_notMem τ (Or.inl (le_refl (R - 1 / 2)))] at this
        exact absurd ((Q.strictMono_pushLevel τ).le_iff_le.1 this) hgt.not_ge
  · obtain ⟨u, hu⟩ := hsurj v
    refine ⟨u, fun k => ?_, hu⟩
    by_contra hk
    push Not at hk
    obtain ⟨h0, h1⟩ := factor_rimPoint g u
    suffices M 1 u = u from (hv k).not_ge (by rwa [← hu, this])
    cases k with
    | none =>
      rw [h0] at hk
      rw [hnear 1 u (by linarith), Q.radialPush_of_notMem 1 (Or.inr (by simp; linarith))]
    | some i =>
      rw [h1] at hk
      rw [hfix 1 u i i.isLt (by linarith),
        P.radialPush_of_notMem 1 (Or.inl (by linarith : Complex.normSq (u - c i) ≤ 1))]
  · have : 1 - 2 * s = x := by rw [hs]; ring
    rw [this]
    linarith
  · obtain ⟨u, hu⟩ := hsurj v
    obtain ⟨h0, h1⟩ := factor_rimPoint g u
    obtain ⟨h0', h1'⟩ := factor_rimPoint g v
    refine ⟨u, ?_, hu⟩
    suffices hfac : ∀ k, s ≤ factor g k (rimPoint u) by
      rw [add_sub_cancel]
      by_cases hall : ∀ k, 1 / 2 ≤ factor g k (rimPoint u)
      · rw [Canon.HandlebodyProfile.profile_eq_edge hall]
        linarith [Canon.HandlebodyProfile.bump_nonneg (1 - 2 * s)]
      · push Not at hall
        obtain ⟨k, hk⟩ := hall
        rw [Canon.HandlebodyProfile.profile_eq_of_factor_lt hk]
        linarith [Canon.HandlebodyProfile.monotone_bump
          (show 1 - 2 * factor g k (rimPoint u) ≤ 1 - 2 * s by linarith [hfac k])]
    intro k
    by_contra hk
    push Not at hk
    have hek := hv k
    cases k with
    | none =>
      rw [h0] at hk
      have hgt : R - 1 / 2 < Complex.normSq u := by linarith
      rw [h0', ← hu, hnear 1 u hgt, hrim, (hlev _).1] at hek
      have := Q.strictMono (show R - s < Complex.normSq u by linarith)
      rw [hop] at this
      linarith [min_le_left e s]
    | some i =>
      rw [h1] at hk
      have hlt : Complex.normSq (u - c i) < 1 + s := by linarith
      rw [h1', ← hu, hfix 1 u i i.isLt (by linarith), P.normSq_radialPush 1, (hlev _).2] at hek
      have := P.strictMono hlt
      rw [hhp] at this
      linarith [min_le_left e s]

end FieldTheoryResults.Orbifold

end
