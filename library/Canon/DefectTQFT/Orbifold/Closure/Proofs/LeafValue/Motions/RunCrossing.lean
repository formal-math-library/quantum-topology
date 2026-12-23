/-
The legs of each crossing on its run, for a small scale of the times.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.RunCoupons

/-!
# The crossings on their runs

For a scale small enough the sides climb, fall and turn as the profiles say.  Then the legs of
each triangle, with their places and their heights counted from the level of its strand, are
those of a crossing on a run.

## Main definitions

* `FurtherProofs.Orbifold.RunSetting.IsRunScale`: the signs along the sides.
* `FurtherProofs.Orbifold.RunSetting.window`: where a side is between the first and last place.

## Main results

* `FurtherProofs.Orbifold.RunSetting.isRunScale_of`: the signs from those of the small scale.
* `FurtherProofs.Orbifold.RunSetting.isCrossingRun`: the crossing on its run.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold RibbonGraphB.Diagram
open DefectTQFT.DualModel (abs_outward)
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] {g : ℕ} {E : Figure C} {T : C} {sl : Fin g → C}
  {R : ℝ × ℝ → ℝ × ℝ} {N : ℕ} {coupon : RegionIndex g → Bool → Arrow C}
  {P : StraightenedPicture E T sl R N coupon}

/-- Up to the tip a side is in the band. -/
theorem StraightenedPicture.side_band (x : RegionIndex g) (c out : Bool) {t : ℝ}
    (ht : t ∈ Icc 0 P.tip) : P.sheet x c (outLeg x out) t ∈ Ioo P.p P.q :=
  P.middle_band x c _ ((leg_ne x).2.1 out).2 t ht

namespace RunSetting

variable (S : RunSetting P)

/-- **The signs along the sides after the squash.** -/
structure IsRunScale : Prop where
  climbs : ∀ x c out, ¬ IsRim x out → ∀ t ∈ Icc (0 : ℝ) 1,
    0 < outward out * deriv (S.height x c (outLeg x out)) t
  falls : ∀ x c, IsRim x false → ∀ t ∈ Icc (0 : ℝ) 1,
    deriv (S.height x c (outLeg x false)) t < 0
  turns : ∀ x c, IsRim x true → ∃ t₀ ∈ Ioo 0 P.tip,
    S.last < P.across x c (outLeg x true) t₀ ∧
    (∀ t ∈ Ico 0 t₀, 0 < deriv (S.height x c (outLeg x true)) t) ∧
    (∀ t ∈ Ioc t₀ 1, deriv (S.height x c (outLeg x true)) t < 0) ∧
    iteratedDeriv 2 (S.height x c (outLeg x true)) t₀ ≠ 0 ∧
    ∀ t ∈ Icc 0 t₀, P.across x c (outLeg x true) t = S.last →
      S.height x c (outLeg x true) P.tip < S.height x c (outLeg x true) t

/-- The times at which a side is between the first and the last place. -/
def window (x : RegionIndex g) (c out : Bool) : Set ℝ :=
  {t | t ∈ Icc (0 : ℝ) 1 ∧ P.across x c (outLeg x out) t ∈ Icc S.first S.last}

/-- Beyond the tip the height of a rim falls. -/
theorem rim_falls (x : RegionIndex g) (c out : Bool) (hx : IsRim x out) {t : ℝ}
    (ht : t ∈ Icc P.tip 1) : deriv (S.height x c (outLeg x out)) t < 0 := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [P.tip_mem.1, ht.1], ht.2⟩
  obtain ⟨-, -, -, D, χ, hD, e⟩ := S.exists_deriv_height x c (outLeg x out) ht'
  have h0 : deriv (S.φ (layerOf x)) (P.across x c (outLeg x out) t) = 0 := by
    have := StraightenedPicture.rim_beyond S.profile c hx ht
    cases out
    · exact S.profile.before _ _ (le_of_lt (by simpa using this))
    · exact S.profile.beyond _ _ (le_of_lt (by simpa using this))
  rw [e, h0, mul_zero, zero_mul, add_zero]
  exact mul_neg_of_pos_of_neg hD (P.side_rim x c out hx t ht).1

/-- **The signs from those of the combination of the profile and the old times.** -/
theorem isRunScale_of
    (hclimb : ∀ x c out, ¬ IsRim x out → ∀ t ∈ Icc (0 : ℝ) 1,
      0 < outward out * deriv (fun s => (P.q - P.p) / 10 *
        S.φ (layerOf x) (P.across x c (outLeg x out) s) + S.ε * P.sheet x c (outLeg x out) s) t)
    (hfall : ∀ x c, IsRim x false → ∀ t ∈ Icc 0 P.tip,
      deriv (fun s => (P.q - P.p) / 10 * S.φ (layerOf x) (P.across x c (outLeg x false) s) +
        S.ε * P.sheet x c (outLeg x false) s) t < 0)
    (hturn : ∀ x c, IsRim x true → ∃ t₀ ∈ Ioo 0 P.tip,
      S.last < P.across x c (outLeg x true) t₀ ∧
      (∀ t ∈ Ico 0 t₀, 0 < deriv (fun s => (P.q - P.p) / 10 *
        S.φ (layerOf x) (P.across x c (outLeg x true) s) + S.ε * P.sheet x c (outLeg x true) s) t) ∧
      (∀ t ∈ Ioc t₀ P.tip, deriv (fun s => (P.q - P.p) / 10 *
        S.φ (layerOf x) (P.across x c (outLeg x true) s) +
          S.ε * P.sheet x c (outLeg x true) s) t < 0) ∧
      iteratedDeriv 2 (fun s => (P.q - P.p) / 10 *
        S.φ (layerOf x) (P.across x c (outLeg x true) s) +
          S.ε * P.sheet x c (outLeg x true) s) t₀ ≠ 0 ∧
      ∀ t ∈ Icc 0 t₀, P.across x c (outLeg x true) t = S.last →
        (P.q - P.p) / 10 * S.φ (layerOf x) (P.across x c (outLeg x true) P.tip) +
            S.ε * P.sheet x c (outLeg x true) P.tip <
          (P.q - P.p) / 10 * S.φ (layerOf x) (P.across x c (outLeg x true) t) +
            S.ε * P.sheet x c (outLeg x true) t) :
    S.IsRunScale := by
  have hband : ∀ x c out, ¬ IsRim x out → ∀ t ∈ Icc (0 : ℝ) 1,
      P.sheet x c (outLeg x out) t ∈ Icc P.p P.q := fun x c out hx t ht => by
    rcases le_total t P.tip with h | h
    · exact Ioo_subset_Icc_self (P.side_band x c out ⟨ht.1, h⟩)
    · exact (P.side_across x c out hx t ⟨h, ht.2⟩).2
  have htip : ∀ t ∈ Icc 0 P.tip, t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨ht.1, ht.2.trans P.tip_mem.2.le⟩
  refine ⟨fun x c out hx t ht => ?_, fun x c hx t ht => ?_, fun x c hx => ?_⟩
  · rw [(S.height_band x c _ ht (hband x c out hx t ht)).2]
    exact hclimb x c out hx t ht
  · rcases le_total t P.tip with h | h
    · rw [(S.height_band x c _ ht (Ioo_subset_Icc_self (P.side_band x c false ⟨ht.1, h⟩))).2]
      exact hfall x c hx t ⟨ht.1, h⟩
    · exact S.rim_falls x c false hx ⟨h, ht.2⟩
  · obtain ⟨t₀, ht₀, hl, hb, ha, h2, hlast⟩ := hturn x c hx
    have hd : ∀ t ∈ Icc 0 P.tip, deriv (S.height x c (outLeg x true)) t =
        deriv (fun s => (P.q - P.p) / 10 * S.φ (layerOf x) (P.across x c (outLeg x true) s) +
          S.ε * P.sheet x c (outLeg x true) s) t := fun t ht =>
      (S.height_band x c _ (htip t ht) (Ioo_subset_Icc_self (P.side_band x c true ht))).2
    refine ⟨t₀, ht₀, hl, fun t ht => ?_, fun t ht => ?_, fun h0 => h2 ?_, fun t ht e => ?_⟩
    · rw [hd t ⟨ht.1, (ht.2.trans ht₀.2).le⟩]
      exact hb t ht
    · rcases le_total t P.tip with h | h
      · rw [hd t ⟨(ht₀.1.trans ht.1).le, h⟩]
        exact ha t ⟨ht.1, h⟩
      · exact S.rim_falls x c true hx ⟨h, ht.2⟩
    · have hev : deriv (fun s => (P.q - P.p) / 10 *
          S.φ (layerOf x) (P.across x c (outLeg x true) s) + S.ε * P.sheet x c (outLeg x true) s)
            =ᶠ[𝓝 t₀] deriv (S.height x c (outLeg x true)) :=
        eventually_of_mem (Ioo_mem_nhds ht₀.1 ht₀.2) fun s hs =>
          (hd s (Ioo_subset_Icc_self hs)).symm
      rw [iteratedDeriv_succ, iteratedDeriv_one] at h0 ⊢
      rw [hev.deriv_eq, h0]
    · have ht' : t ∈ Icc 0 P.tip := ⟨ht.1, ht.2.trans ht₀.2.le⟩
      have htp : P.tip ∈ Icc 0 P.tip := ⟨ht'.1.trans ht'.2, le_rfl⟩
      rw [(S.height_band x c _ (htip _ htp) (Ioo_subset_Icc_self (P.side_band x c true htp))).1,
        (S.height_band x c _ (htip _ ht') (Ioo_subset_Icc_self (P.side_band x c true ht'))).1]
      linarith [hlast t ht e]

variable {S}

/-- The height counted from the level of the strand falls as the height rises. -/
theorem scaled_lt_iff (x : RegionIndex g) (c : Bool) (j j' : Fin 4) (t t' : ℝ) :
    S.scaled x c j t < S.scaled x c j' t' ↔ S.height x c j' t' < S.height x c j t := by
  rw [scaled, scaled, div_lt_div_iff_of_pos_right S.unit_pos, sub_lt_sub_iff_left]

/-- **The right rim has not turned yet while it is between the first and the last place.** -/
theorem before_turn (x : RegionIndex g) (c : Bool) (hx : IsRim x true) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ Ioo 0 P.tip) (hl : S.last < P.across x c (outLeg x true) t₀)
    (ht : t ∈ S.window x c true) : t < t₀ := by
  refine not_le.1 fun h => ?_
  obtain ⟨⟨ht0, ht1⟩, -, hu⟩ := ht
  have hlt := S.profile.last_lt.trans S.profile.top_lt
  have hr := P.room_lt
  have hr0 := P.room_pos
  have hlx := S.profile.lt_last (.inl x)
  rcases lt_or_ge P.tip t with htt | htt
  · have := StraightenedPicture.rim_beyond S.profile c hx (t := t) ⟨htt.le, ht1⟩
    rw [if_pos rfl] at this
    linarith
  · rcases h.eq_or_lt with rfl | h
    · linarith
    refine hu.not_gt (hl.trans (lt_of_deriv_pos_of_le h (fun s hs =>
      (P.leg_differentiable x c _ s ⟨ht₀.1.le.trans hs.1,
        hs.2.trans ht1⟩).continuousAt.snd.fst.continuousWithinAt) (fun s hs hsl => ?_) hl.le))
    rcases P.side_screen x c true ⟨ht₀.1.le.trans hs.1, hs.2.trans htt⟩ with h' | ⟨-, h'⟩
    · linarith [(abs_lt.1 h').2]
    · simpa [outward] using h'

/-- In its window a side keeps one sense in height up to there. -/
theorem side_sense (hS : S.IsRunScale) (x : RegionIndex g) (c out : Bool) {t : ℝ}
    (ht : t ∈ S.window x c out) :
    StrictMonoOn (fun s => outward out * S.height x c (outLeg x out) s) (Icc 0 t) := by
  have hsub : ∀ s ∈ Icc 0 t, s ∈ Icc (0 : ℝ) 1 := fun s hs => ⟨hs.1, hs.2.trans ht.1.2⟩
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun s hs =>
    ((S.exists_deriv_height x c (outLeg x out) (hsub s hs)).2.2.1.continuousAt.const_mul
      _).continuousWithinAt) fun s hs => ?_
  rw [interior_Icc] at hs
  have hs' := hsub s (Ioo_subset_Icc_self hs)
  rw [deriv_const_mul _ (S.exists_deriv_height x c (outLeg x out) hs').2.2.1]
  by_cases hx : IsRim x out
  · cases out
    · simpa [outward] using hS.falls x c hx s hs'
    · obtain ⟨t₀, ht₀, hl, hb, -⟩ := hS.turns x c hx
      simpa [outward] using hb s ⟨hs.1.le, hs.2.trans (before_turn x c hx ht₀ hl ht)⟩
  · exact hS.climbs x c out hx s hs'

/-- **The legs of a crossing on its run.** -/
theorem isCrossingRun (hS : S.IsRunScale) (x : RegionIndex g) (c : Bool) :
    IsCrossingRun x P.K P.room P.tip P.G (P.twist x) (S.window x c)
      (fun j t => P.across x c j t - rayPlace (.inl x)) (S.scaled x c) := by
  have hr := P.room_pos
  have hacr : ∀ j, ∀ t ∈ Icc 0 P.tip, P.across x c j t - rayPlace (.inl x) =
      crossingAcross x P.G (P.twist x) j t := fun j t ht => by
    have e := (P.leg_across x c j t ht).self_of_nhds
    simp only at e
    rw [StraightenedPicture.across, e, add_sub_cancel_left]
  obtain ⟨hmono, hid⟩ := S.readLevel_mono x c
  have hlev : ∀ j, ∀ t ∈ Icc 0 P.tip, |P.across x c j t - rayPlace (.inl x)| ≤ 2 * P.room →
      crossingLevel x P.G (P.twist x) P.K j t ∈ Icc (-(1 / 4) : ℝ) (1 / 12) := fun j t ht hu =>
    (P.leg_level x c j t ht (by rwa [← hacr j t ht])).1
  refine ⟨P.tip_mem.2.le, P.slope x, hacr, ⟨S.readLevel x c, Icc (-(1 / 4)) (1 / 12),
    Icc_subset_Icc (by norm_num) (by norm_num), hmono, hid, fun j t ht hu =>
      ⟨hlev j t ht hu, fun hu' => S.scaled_eq x c j ht hu'⟩⟩, fun j hj t ht => ?_,
    fun out t ht htt => ?_, fun out t ht => ⟨ht.1, ?_, ?_⟩, fun out => ?_, fun out t ht => ?_⟩
  · refine ⟨P.strand_place x c j hj t ht, fun htt => ?_⟩
    have htp : P.tip ∈ Icc 0 P.tip := ⟨by linarith [P.tip_mem.1], le_rfl⟩
    have hutip : |P.across x c j P.tip - rayPlace (.inl x)| ≤ 3 / 2 * P.room := by
      have h := P.strand_place x c j hj P.tip ⟨htp.1, P.tip_mem.2.le⟩
      simp only [StraightenedPicture.across]
      linarith
    have hS₀ := hlev j P.tip htp (by linarith)
    have hmem : ∀ s ∈ Icc P.tip t, s ∈ Icc (0 : ℝ) 1 := fun s hs =>
      ⟨htp.1.trans hs.1, hs.2.trans ht.2⟩
    have hder : ∀ s ∈ Icc P.tip t, ∃ D : ℝ, 0 < D ∧
        deriv (S.height x c j) s = D * deriv (P.sheet x c j) s := fun s hs =>
      S.deriv_height_flat x c j (hmem s hs) (by
        have h := P.strand_place x c j hj s (hmem s hs)
        simp only [StraightenedPicture.across]
        linarith)
    have hcont : ContinuousOn (S.height x c j) (Icc P.tip t) := fun s hs =>
      (S.exists_deriv_height x c j (hmem s hs)).2.2.1.continuousAt.continuousWithinAt
    have he := S.scaled_eq x c j htp hutip
    constructor <;> rintro rfl
    · have h : S.height x c (oldLeg x) t < S.height x c (oldLeg x) P.tip :=
        strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont (fun s hs => by
          obtain ⟨D, hD, e⟩ := hder s (interior_subset hs)
          rw [e]
          exact mul_neg_of_pos_of_neg hD (P.old_falls x c s
            ⟨(interior_subset hs).1, (interior_subset hs).2.trans ht.2⟩))
          (left_mem_Icc.2 htt.le) (right_mem_Icc.2 htt.le) htt
      have h' := hmono (show (1 / 24 : ℝ) ∈ Icc (-(1 / 4)) (1 / 12) by constructor <;> norm_num)
        hS₀ (P.strand_tip x).1
      rw [hid _ ⟨by norm_num, le_rfl⟩] at h'
      exact h'.trans_le (he.symm.le.trans ((scaled_lt_iff x c _ _ _ _).2 h).le)
    · have h : S.height x c (freshLeg x) P.tip < S.height x c (freshLeg x) t :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont (fun s hs => by
          obtain ⟨D, hD, e⟩ := hder s (interior_subset hs)
          rw [e]
          exact mul_pos hD (P.fresh_rises x c s
            ⟨(interior_subset hs).1, (interior_subset hs).2.trans ht.2⟩))
          (left_mem_Icc.2 htt.le) (right_mem_Icc.2 htt.le) htt
      have h' := hmono hS₀
        (show (-(1 / 24) : ℝ) ∈ Icc (-(1 / 4)) (1 / 12) by constructor <;> norm_num)
        (P.strand_tip x).2
      rw [hid _ ⟨le_rfl, by norm_num⟩] at h'
      exact ((scaled_lt_iff x c _ _ _ _).2 h).trans (he.le.trans_lt h')
  · refine (P.side_own x c out t ⟨htt.le, ht.2⟩).trans_le ((le_abs_self _).trans ?_)
    rw [abs_mul, abs_outward, one_mul]
    exact le_rfl
  · exact fun s hs => ((P.leg_differentiable x c _ s
      ⟨hs.1, hs.2.trans ht.1.2⟩).continuousAt.snd.fst.sub continuousAt_const).continuousWithinAt
  · intro a ha b hb hab
    have h := side_sense hS x c out ht ha hb hab
    simp only [scaled] at h ⊢
    have hu := S.unit_pos
    rw [mul_div_assoc', mul_div_assoc', ← neg_div, ← neg_div, div_lt_div_iff_of_pos_right hu]
    linarith
  · exact (S.scaled_zero x c (outLeg x out)).1
  · rcases le_total t P.tip with h | h
    · exact (P.side_screen x c out ⟨ht.1, h⟩).imp id And.left
    · refine .inr ?_
      have := P.side_own x c out t ⟨h, ht.2⟩
      simp only [StraightenedPicture.across]
      linarith

end RunSetting

end FurtherProofs.Orbifold

end
