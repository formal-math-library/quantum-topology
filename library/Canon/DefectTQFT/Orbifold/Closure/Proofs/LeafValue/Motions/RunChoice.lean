/-
The choices of the squash of a picture with straightened crossings onto its runs.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.RunCrossing
import Canon.Lemmas.RibbonGraph.TangleBridge.Isotopy

/-!
# The choices of the squash onto the runs

For a small width of the crossings, and coupons small against it and against the turns, the data
of the squash exist: a margin about the bands, a margin at the faces, a radius about the crossings
and a scale so small that the heights of the sides have the signs of their runs.

## Main results

* `FurtherProofs.Orbifold.StraightenedPicture.eventually_place_mem`: the places are off the
  faces.
* `FurtherProofs.Orbifold.StraightenedPicture.exists_runSetting`: the data for one picture.
* `FurtherProofs.Orbifold.eventually_exists_runSetting`: the data for every small width.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold RibbonGraphB.Diagram
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (slitDir)
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] {g : ℕ} {E : Figure C} {T : C} {sl : Fin g → C}
  {R : ℝ × ℝ → ℝ × ℝ} {N : ℕ} {coupon : RegionIndex g → Bool → Arrow C}

namespace StraightenedPicture

variable {P : StraightenedPicture E T sl R N coupon}

variable (P) in
/-- **A side stays in the described times, not over the far end of the band.** -/
theorem side_sheet_mem (x : RegionIndex g) (c out : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    P.sheet x c (outLeg x out) t ∈ Icc 0 P.q := by
  have hband : ∀ s ∈ Icc 0 P.tip, P.sheet x c (outLeg x out) s ∈ Ioo P.p P.q :=
    P.middle_band x c _ ((leg_ne x).2.1 out).2
  have hp : 0 < P.p := P.lev_pos.trans P.lev_lt
  rcases le_total t P.tip with h | h
  · exact ⟨(hp.trans (hband t ⟨ht.1, h⟩).1).le, (hband t ⟨ht.1, h⟩).2.le⟩
  by_cases hx : IsRim x out
  · have hanti : StrictAntiOn (P.sheet x c (outLeg x out)) (Icc P.tip 1) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun s hs => (((P.leg_differentiable x c _ s
          ⟨(show (0 : ℝ) ≤ P.tip by linarith [P.tip_mem.1]).trans hs.1,
            hs.2⟩).continuousAt.snd.snd.sub continuousAt_const).const_mul _).continuousWithinAt)
        fun s hs => (P.side_rim x c out hx s (interior_subset hs)).1
    have h1 : P.sheet x c (outLeg x out) 1 = 0 := by
      obtain ⟨e₁, e₂⟩ := P.rim_meet x out hx
      cases c <;> simp [sheet, sheetTime, e₁, e₂]
    have h0 : P.tip ∈ Icc (0 : ℝ) P.tip := ⟨by linarith [P.tip_mem.1], le_rfl⟩
    exact ⟨h1 ▸ hanti.antitoneOn ⟨h, ht.2⟩ (right_mem_Icc.2 P.tip_mem.2.le) ht.2,
      (hanti.antitoneOn (left_mem_Icc.2 P.tip_mem.2.le) ⟨h, ht.2⟩ h).trans (hband _ h0).2.le⟩
  · obtain ⟨h₁, h₂⟩ := (P.side_across x c out hx t ⟨h, ht.2⟩).2
    exact ⟨hp.le.trans h₁, h₂⟩

variable (P) in
/-- **The places of the legs are off the faces.** -/
theorem eventually_place_mem (hroom : P.room < 1 / 4)
    (hcube : ∀ z ∈ E.1, z.1.2.2 ∈ Ioo (0 : ℝ) 1 → z.1 ∈ openCube) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ x c j, ∀ t ∈ Icc (0 : ℝ) 1,
      (P.leg x c j t).2.1 ∈ Icc e (1 - e) := by
  refine eventually_all.2 fun x => eventually_all.2 fun c => eventually_all.2 fun j => ?_
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (P.leg x c j t).2.1 ∈ Ioo (0 : ℝ) 1 := fun t ht => by
    have hs := abs_lt.1 (abs_rayPlace_sub_half_lt x)
    have hstrand : j = oldLeg x ∨ j = freshLeg x → (P.leg x c j t).2.1 ∈ Ioo (0 : ℝ) 1 :=
      fun hj => by
        obtain ⟨h₁, h₂⟩ := abs_lt.1 (P.strand_place x c j hj t ht)
        exact ⟨by linarith, by linarith⟩
    have hside : ∀ out, (P.leg x c (outLeg x out) t).2.1 ∈ Ioo (0 : ℝ) 1 := fun out => by
      obtain ⟨h₁, h₂⟩ := P.side_sheet_mem x c out ht
      have := P.q_lt_fin
      have := P.fin_lt
      have hT : (P.leg x c (outLeg x out) t).2.2 ∈ Icc (1 / 2 - P.fin) (1 / 2 + P.fin) := by
        cases c <;> simp only [sheet, sheetTime, outward, Bool.false_eq_true, if_false,
          if_true] at h₁ h₂ <;> constructor <;> linarith
      obtain ⟨-, -, ν, -, hν⟩ := P.leg_shows x c (outLeg x out) t ⟨ht, hT⟩
      exact (hcube _ hν ⟨by linarith [hT.1], by linarith [hT.2]⟩).1.2
    rcases crossingLeg_cases x j with rfl | rfl | rfl | rfl
    exacts [hstrand (.inl rfl), hstrand (.inr rfl), hside false, hside true]
  have hev : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      e < (P.leg x c j t).2.1 ∧ (P.leg x c j t).2.1 < 1 - e := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have hf : ContinuousAt (fun z : ℝ × ℝ => (P.leg x c j z.2).2.1) (0, t) :=
      ((P.leg_differentiable x c j t ht).continuousAt.comp'
        (f := fun z : ℝ × ℝ => z.2) (x := ((0 : ℝ), t)) continuousAt_snd).snd.fst
    exact (continuousAt_fst.eventually_lt hf (hmem t ht).1).and
      (hf.eventually_lt (continuousAt_const.sub continuousAt_fst) (by simpa using (hmem t ht).2))
  exact (hev.filter_mono nhdsWithin_le_nhds).mono fun e he t ht =>
    ⟨(he t ht).1.le, (he t ht).2.le⟩

variable (P) in
/-- **The data of the squash for one picture**, with the signs of the sides. -/
theorem exists_runSetting {B start first last top stop : ℝ} {φ : Fin 2 → ℝ → ℝ}
    (hp : IsRunProfile g P.room P.gap B start first last top stop φ) (hroom : P.room < 1 / 4)
    {ρ : ℝ}
    (hmotion : ∀ {p q δ ε e : ℝ}, 0 < p - δ → 0 < δ → p < q → q + δ < 1 / 2 → 0 < e → 0 < ε →
      20 * ε * (q - p + 2 * δ) ≤ q - p → ∀ {φ : Fin 2 → ℝ → ℝ},
      (∀ i, ContDiff ℝ ∞ (φ i)) → (∀ i u, φ i u ∈ Icc (-1 : ℝ) 1) →
      ∃ (M : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (K : Set (ℝ × ℝ × ℝ)),
        ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => M z.1 z.2) ∧ IsCompact K ∧ K ⊆ openCube ∧
        (∀ y, M 0 y = y) ∧ (∀ t, ∀ y ∉ K, M t y = y) ∧ (∀ t, Function.Injective (M t)) ∧
        (∀ t y, 0 < det3 (fderiv ℝ (M t) y (1, 0, 0)) (fderiv ℝ (M t) y (0, 1, 0))
          (fderiv ℝ (M t) y (0, 0, 1))) ∧
        IsRunMotion g p q δ ε e ρ φ (M 1))
    (hρ : 0 < ρ) (hρroom : 2 * ρ < P.room) (hρturn : 2 * ρ < P.m)
    (hfits : ∀ x, |raySlope x| * P.lam x ≤ ρ ∧ P.lam x ≤ ρ ∧
      |straightScale (g + 2) * (slitDir.im / 20)| * P.lam x ≤ ρ)
    (hcube : ∀ z ∈ E.1, z.1.2.2 ∈ Ioo (0 : ℝ) 1 → z.1 ∈ openCube) :
    ∃ S : RunSetting P, S.IsRunScale := by
  obtain ⟨δ, hδ, hlev, hfin⟩ : ∃ δ, 0 < δ ∧ P.lev < P.p - δ ∧ P.q + δ < P.fin := by
    have h₁ := P.lev_lt
    have h₂ := P.q_lt_fin
    refine ⟨min (P.p - P.lev) (P.fin - P.q) / 2, ?_, ?_, ?_⟩ <;>
      linarith [min_le_left (P.p - P.lev) (P.fin - P.q), min_le_right (P.p - P.lev) (P.fin - P.q),
        lt_min (sub_pos.2 h₁) (sub_pos.2 h₂)]
  have hnear : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ x : RegionIndex g,
      Icc (rayPlace (.inl x) - P.room) (rayPlace (.inl x) + P.room) ⊆ Icc e (1 - e) :=
    eventually_all.2 fun x => by
      obtain ⟨h₁, h₂⟩ := abs_lt.1 (abs_rayPlace_sub_half_lt x)
      filter_upwards [nhdsWithin_le_nhds (eventually_le_nhds (show (0 : ℝ) < 1 / 4 - P.room by
        linarith))] with e he
      exact Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨e, he, hplace, hnear⟩ :=
    (Eventually.and (self_mem_nhdsWithin : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e)
      ((P.eventually_place_mem hroom hcube).and hnear)).exists
  have hroom' : ∀ x, |raySlope x| * P.lam x < P.room := fun x => by linarith [(hfits x).1]
  have hstart : ∀ x c j, |P.across x c j 0 - rayPlace (.inl x)| < P.room := fun x c j => by
    obtain ⟨a, ha, e'⟩ := P.leg_start x c j
    rw [across, e']
    show |rayPlace (.inl x) + RunSetting.couponAcross (P := P) x a - rayPlace (.inl x)| < P.room
    rw [add_sub_cancel_left]
    linarith [RunSetting.abs_couponAcross_le (P := P) x (Ioo_subset_Icc_self ha), hroom' x,
      P.room_pos]
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 20 * ε * (P.q - P.p + 2 * δ) ≤ P.q - P.p :=
    (((continuous_const.mul continuous_id).mul continuous_const).continuousAt.eventually
      (eventually_le_nhds (by simpa using P.p_lt))).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, hε, hεle, hclimb, hfall, hturn⟩ :=
    (Eventually.and (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε) (hsmall.and
      ((eventually_all.2 fun x : RegionIndex g => eventually_all.2 fun c : Bool =>
          eventually_all.2 fun out : Bool => eventually_imp_distrib_left.2 fun hx : ¬ IsRim x out =>
            eventually_climbs (P := P) hp c hx).and
        ((eventually_all.2 fun x : RegionIndex g => eventually_all.2 fun c : Bool =>
            eventually_falls (P := P) hp x c).and
          (eventually_all.2 fun x : RegionIndex g => eventually_all.2 fun c : Bool =>
            eventually_imp_distrib_left.2 fun hx : IsRim x true =>
              eventually_turns hp c hx (hstart x c _)))))).exists
  obtain ⟨M, K, hM, hK, hKc, hM0, hMoff, hMinj, hMdet, hrun⟩ :=
    hmotion (by linarith [P.lev_pos]) hδ P.p_lt (by linarith [P.fin_lt]) he hε hεle
      hp.smooth hp.range
  exact ⟨{ bound := B, start := start, first := first, last := last, top := top, stop := stop,
           φ := φ, profile := hp, δ := δ, δ_pos := hδ, lev_lt := hlev, lt_fin := hfin,
           e := e, place_mem := hplace, near_mem := hnear,
           ρ := ρ, ρ_pos := hρ, ρ_room := hρroom, ρ_turn := hρturn, coupon_fits := hfits,
           coupon_room := hroom',
           ε := ε, ε_pos := hε, ε_le := hεle,
           motion := M, support := K, motion_smooth := hM, support_compact := ⟨hK, hKc⟩,
           motion_zero := hM0, motion_off := hMoff, motion_injective := hMinj,
           motion_det := hMdet, run := hrun },
    RunSetting.isRunScale_of _ hclimb (fun x c _ => hfall x c) hturn⟩

end StraightenedPicture

variable [MonoidalCategory C] [RightRigidCategory C]

/-- **The data of the squash for every small width**: for coupons small against the width and the
turns there are a setting and signs of the runs along its sides. -/
theorem eventually_exists_runSetting (g : ℕ) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ m : ℝ, 0 < m → m ≤ w → ∀ᶠ e in 𝓝[>] (0 : ℝ),
      ∀ {A B : Boundary C} (E : Diagram A B) {T : C} {sl : Fin g → C} {R : ℝ × ℝ → ℝ × ℝ} {N : ℕ}
        {coupon : RegionIndex g → Bool → Arrow C}
        (P : StraightenedPicture E.figure T sl R N coupon),
        P.room = w → P.m = m → (∀ x, P.lam x ≤ e) → ∃ S : RunSetting P, S.IsRunScale := by
  have hw : ∀ᶠ w in 𝓝[>] (0 : ℝ), w < 1 / 4 :=
    nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num))
  filter_upwards [eventually_exists_runProfile g, hw, self_mem_nhdsWithin]
    with w hprof hw4 (hw0 : 0 < w) m hm hmw
  have hev := (eventually_exists_runMotion g).and
    (nhdsWithin_le_nhds (eventually_lt_nhds (show (0 : ℝ) < m / 2 by linarith)))
  obtain ⟨ρ, ⟨hmotion, hρm⟩, hρ⟩ :=
    (Eventually.and hev (self_mem_nhdsWithin : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ)).exists
  have hlin : ∀ k : ℝ, ∀ᶠ e in 𝓝[>] (0 : ℝ), k * e ≤ ρ := fun k =>
    ((continuous_const.mul continuous_id).continuousAt.eventually
      (eventually_le_nhds (by simpa using hρ))).filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_all.2 fun x : RegionIndex g => hlin |raySlope x|, hlin 1,
    hlin |straightScale (g + 2) * (slitDir.im / 20)|]
    with e h₁ h₂ h₃ A B E T sl R N coupon P hPw hPm hPe
  subst hPw hPm
  obtain ⟨B, start, first, last, top, stop, φ, hp⟩ := hprof P.gap P.room_lt
  refine P.exists_runSetting hp hw4 hmotion hρ (by linarith) (by linarith)
    (fun x => ⟨(mul_le_mul_of_nonneg_left (hPe x) (abs_nonneg _)).trans (h₁ x),
      (hPe x).trans (by linarith),
      (mul_le_mul_of_nonneg_left (hPe x) (abs_nonneg _)).trans h₃⟩) fun z hz hT => ?_
  rcases E.mem_openCube_or_of_mem_figure hz with h | ⟨top, a, -, e'⟩
  · exact h
  · rw [e'] at hT
    cases top <;> simp [level] at hT

end FurtherProofs.Orbifold

end
