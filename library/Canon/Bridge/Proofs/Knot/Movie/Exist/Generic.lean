import Canon.Bridge.Proofs.Knot.Movie.Exist.Between
import Canon.Bridge.Proofs.Knot.Movie.Exist.TrackEvents

/-!
# Stretches in general position

A stretch that is one moving link, in general position at its ends, is between suitable frames the
track of an isotopy, so it holds every closed property. So does a stretch in which all pictures of
the slices are in general position: it is a stack of such tracks after isotopies of windows.

## Main results

* `Canon.LinkCobordism.HoldsBetween.of_isSliceFamily`,
  `Canon.LinkCobordism.HoldsBetween.of_isGenericOver`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Real

namespace Knot

/-- A smooth map of the line into the unit interval that fixes the middle, keeps both ends and
stands still near and beyond them. -/
theorem exists_clamp {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ t, σ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Icc ε (1 - ε), σ t = t) ∧ (∀ t < ε, σ t < ε) ∧ (∀ t > 1 - ε, 1 - ε < σ t) ∧
      (∀ t < ε / 2, σ t = 0) ∧ ∀ t > 1 - ε / 2, σ t = 1 := by
  let A : ℝ → ℝ := fun t => smoothStep (ε / 2) ε t
  let B : ℝ → ℝ := fun t => smoothStep (1 - ε) (1 - ε / 2) t
  have hA : ∀ t, A t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨smoothStep_nonneg _ _ t, smoothStep_le_one _ _ t⟩
  have hB : ∀ t, B t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨smoothStep_nonneg _ _ t, smoothStep_le_one _ _ t⟩
  have hA0 : ∀ t ≤ ε / 2, A t = 0 := fun t ht => smoothStep_of_le (by linarith) ht
  have hA1 : ∀ t, ε ≤ t → A t = 1 := fun t ht => smoothStep_of_ge (by linarith) ht
  have hB0 : ∀ t ≤ 1 - ε, B t = 0 := fun t ht => smoothStep_of_le (by linarith) ht
  have hB1 : ∀ t, 1 - ε / 2 ≤ t → B t = 1 := fun t ht => smoothStep_of_ge (by linarith) ht
  refine ⟨fun t => A t * t * (1 - B t) + B t, ?_, fun t => ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_, fun t ht => by simp [hA0 t ht.le, hB0 t (by linarith)],
    fun t ht => by simp [hB1 t ht.le]⟩
  · exact (((contDiff_smoothStep _ _).mul contDiff_id).mul
      (contDiff_const.sub (contDiff_smoothStep _ _))).add (contDiff_smoothStep _ _)
  · obtain ⟨a0, a1⟩ := hA t
    obtain ⟨b0, b1⟩ := hB t
    show 0 ≤ A t * t * (1 - B t) + B t ∧ A t * t * (1 - B t) + B t ≤ 1
    rcases le_or_gt t 0 with h | h
    · simp [hA0 t (by linarith), b0, b1]
    rcases le_or_gt t 1 with h1 | h1
    · have h0 : 0 ≤ A t * t := mul_nonneg a0 h.le
      have h2 : A t * t ≤ 1 := mul_le_one₀ a1 h.le h1
      constructor <;> nlinarith
    · simp [hB1 t (by linarith)]
  · simp [hA1 t ht.1, hB0 t ht.2]
  · obtain ⟨a0, a1⟩ := hA t
    simp only [hB0 t (by linarith), sub_zero, mul_one, add_zero]
    rcases le_or_gt t 0 with h | h
    · simpa [hA0 t (by linarith)] using hε
    · nlinarith
  · obtain ⟨b0, b1⟩ := hB t
    simp only [hA1 t (by linarith), one_mul]
    rcases le_or_gt t 1 with h1 | h1
    · nlinarith
    · simp [hB1 t (by linarith), hε]

/-- Cobordisms with the same frames hold the same properties. -/
theorem Holds.congr {P : ∀ {X Y : Σ P : Diagram.PD, P.Orientation} (F : Frame X) (G : Frame Y),
      LinkCobordism F.link G.link → Prop} {n₀ n₁ m₀ m₁ : ℕ}
    {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    {M₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m₀}
    {M₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m₁}
    {S : LinkCobordism L₀ L₁} {T : LinkCobordism M₀ M₁} (hS : Holds P S)
    (h : S.SameFrames T) : Holds P T :=
  fun _ _ F G _ hU => hS _ _ F G _ (h.trans hU)

end Knot

namespace Canon.LinkCobordism

open _root_.Knot (IsMovieClosed Holds exists_clamp)

variable {L₀ L₁ : Link} {T T' : LinkCobordism L₀ L₁}
  {P : ∀ {X Y : Σ P : Diagram.PD, P.Orientation} (F : Knot.Frame X) (G : Knot.Frame Y),
    Knot.LinkCobordism F.link G.link → Prop} {deaths : Prop}
  {a b t : ℝ}

/-- Where two surfaces agree they have general position at the same times. -/
theorem IsGenericOver.congr_time (h : T.IsGenericOver t univ) (ht : t ∈ Icc (0 : ℝ) 1)
    (hT : ∀ p u v, p.2 = t → (T.IsPositiveFrame p u v ↔ T'.IsPositiveFrame p u v)) :
    T'.IsGenericOver t univ := by
  obtain ⟨D, L, hL, ⟨W⟩⟩ := T.exists_drawing_of_isGenericOver ht h
  exact ((isSliceAt_congr (a := t) (b := t) (T' := T')
    (fun p u v hp => hT p u v (le_antisymm hp.2 hp.1)) (left_mem_Icc.2 le_rfl)).1
      hL).isGenericOver_of_drawing W

/-- A stretch that is one moving link, in general position at its ends, has every closed
property. -/
theorem HoldsBetween.of_isSliceFamily (hP : IsMovieClosed P deaths) {F : CurveFamily}
    (hF : T.IsSliceFamily a b F) (ha : T.IsGenericOver a univ) (hb : T.IsGenericOver b univ) :
    T.HoldsBetween P a b := by
  intro n₀ n₁ A₀ A₁ S hS
  obtain ⟨ε₀, hε₀, hbot⟩ := S.bottom'
  obtain ⟨ε₁, hε₁, htop⟩ := S.top'
  let ε := min (1 / 2) (min ε₀ ε₁)
  have hεb : ε ≤ ε₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hεt : ε ≤ ε₁ := (min_le_right _ _).trans (min_le_right _ _)
  have hε : 0 < ε := by positivity
  obtain ⟨σ, hσ, hσI, hσmid, hσlo, hσhi, hσ0', hσ1'⟩ := exists_clamp hε (min_le_left _ _)
  let Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
      F.numComponents := fun t => Knot.Link.ofPeriodOne (F.link (hσI t)) (Equiv.refl _)
  have hsl : ∀ t, S.toSlab.IsSliceAt (σ t) (Φ t).toPeriodOne := fun t => by
    rw [hS.isSliceAt_iff hF.1 (hσI t)]
    exact (Knot.Link.toPeriodOne_ofPeriodOne (F.link (hσI t))).symm ▸ hF.2 _ (hσI t)
  have hlev : ∀ t x, (x, t) ∈ S.carrier ↔ (x, σ t) ∈ S.carrier := fun t x => by
    rcases lt_or_ge t ε with h | h
    · rw [(hbot t (h.trans_le hεb)).1 x, (hbot (σ t) ((hσlo t h).trans_le hεb)).1 x]
    rcases le_or_gt t (1 - ε) with h' | h'
    · rw [hσmid t ⟨h, h'⟩]
    · rw [(htop t (show 1 - ε₁ < t by linarith)).1 x,
        (htop (σ t) (show 1 - ε₁ < σ t by linarith [hσhi t h'])).1 x]
  have hcar : ∀ t x, (x, t) ∈ S.carrier ↔ x ∈ (Φ t).carrier := fun t x => by
    rw [hlev, ← Knot.Link.image_toPeriodOne, ← (hsl t).1]
    exact ⟨fun hx => ⟨hx, hσI t⟩, fun hx => hx.1⟩
  -- near an end the family runs the way of the end
  have hend : ∀ t, t = 0 ∨ t = 1 → S.toSlab.IsSliceAt t (Φ t).toPeriodOne := fun t ht => by
    rcases ht with rfl | rfl
    · have h0 : S.toSlab.IsSliceAt (σ 0) A₀.toPeriodOne :=
        S.isOrientedSlice_end (hσI 0) (hbot _ ((hσlo 0 hε).trans_le hεb)) isOpen_Iio
          ((hσlo 0 hε).trans_le hεb) fun r hr => hbot r hr
      exact h0.transfer (hsl 0) S.toSlab.slice_zero
    · have h1 : 1 - ε₁ < σ 1 := by linarith [hσhi 1 (show 1 - ε < 1 by linarith)]
      have h1' : S.toSlab.IsSliceAt (σ 1) A₁.toPeriodOne :=
        S.isOrientedSlice_end (hσI 1) (htop _ h1) isOpen_Ioi h1 fun r hr => htop r hr
      exact h1'.transfer (hsl 1) S.toSlab.slice_one
  obtain ⟨E, hE⟩ := S.exists_sameFrames_of_isSliceAt (hend 0 (Or.inl rfl)) (hend 1 (Or.inr rfl))
  have hdia : ∀ t, σ t = 0 ∨ σ t = 1 → ∃ D : Diagram.PlaneDiagram F.numComponents,
      D.IsProjectionOf (Φ t) := fun t ht =>
    Diagram.exists_isProjectionOf_of_isGeneric_toPeriodOne (L := Φ t)
      (((hS.isSliceAt_iff hF.1 (hσI t)).1 (hsl t)).isGeneric
        (by rcases ht with h | h <;> simp [h, ha, hb]))
  obtain ⟨D₀, hD₀⟩ := hdia 0 (Or.inl (hσ0' 0 (half_pos hε)))
  obtain ⟨D₁, hD₁⟩ := hdia 1 (Or.inr (hσ1' 1 (by linarith)))
  obtain ⟨P₀, o₀, comp₀, par₀, hm₀⟩ := Diagram.PD.exists_presents D₀
  obtain ⟨P₁, o₁, comp₁, par₁, hm₁⟩ := Diagram.PD.exists_presents D₁
  let F₀ : Knot.Frame ⟨P₀, o₀⟩ := ⟨_, Φ 0, D₀, hD₀, comp₀, par₀, hm₀,
    (Finite.equivFinOfCardEq hm₀.2.2.2.2.2.2.symm).symm⟩
  let F₁ : Knot.Frame ⟨P₁, o₁⟩ := ⟨_, Φ 1, D₁, hD₁, comp₁, par₁, hm₁,
    (Finite.equivFinOfCardEq hm₁.2.2.2.2.2.2.symm).symm⟩
  have hsmooth : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2 := fun i => by
    have hq : ContDiff ℝ ∞ fun p : ℝ × ℝ => (σ p.1, (2 * π)⁻¹ * p.2) :=
      (hσ.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j
    exacts [((F.contDiff_plane i).comp hq).fst, ((F.contDiff_plane i).comp hq).snd,
      (F.contDiff_height i).comp hq]
  have htr : Knot.IsTrace F₀ F₁ E Φ (Equiv.refl _) :=
    ⟨hsmooth, rfl, fun _ _ => rfl, fun t _ x => by rw [← hE.carrier_eq]; exact hcar t x⟩
  have hconst : ∀ t t', σ t = σ t' → Φ t = Φ t' := fun t t' h => by
    simp only [Φ]
    congr 2
  have hp : Knot.IsIsotopyPath (Φ 0) (Φ 1) Φ :=
    ⟨hsmooth, ε / 2, half_pos hε,
      fun t ht => hconst t 0 ((hσ0' t ht).trans (hσ0' 0 (half_pos hε)).symm),
      fun t ht => hconst t 1 ((hσ1' t ht).trans (hσ1' 1 (by linarith)).symm)⟩
  have htr' : Knot.IsTrace F₀ F₁ (Knot.LinkCobordism.track Φ hp) Φ (Equiv.refl _) :=
    ⟨hsmooth, rfl, fun _ _ => rfl, fun _ _ _ => Iff.rfl⟩
  have he : E.toSlab = (Knot.LinkCobordism.track Φ hp).toSlab :=
    IsTracedBy.ext (c := fun i t s => (Φ t).toPeriodOne.curve i s)
      (fun t ht => htr.isSliceAt_toSlab ht) fun t ht => htr'.isSliceAt_toSlab ht
  exact (hP.holds_track hp hD₀ hD₁).congr fun p u v =>
    (iff_of_eq (congrArg (fun T => T.IsPositiveFrame p u v) he.symm)).trans (hE p u v).symm

/-- A stretch in which all pictures are in general position has every closed property. -/
theorem HoldsBetween.of_isGenericOver (hP : IsMovieClosed P deaths) (hab : a < b)
    (hsub : Icc a b ⊆ Icc 0 1) (hgen : ∀ τ ∈ Icc a b, T.IsGenericOver τ univ) :
    T.HoldsBetween P a b := by
  choose δ hδ hF using fun τ : Icc a b => T.exists_isSliceFamily_of_regular (hsub τ.2)
    fun p hp hpt => ((hgen τ τ.2).1 p ⟨hp, hpt, mem_univ _⟩).1
  obtain ⟨u, hu₀, hum, ⟨m, hm⟩, huc⟩ := exists_monotone_Icc_subset_open_cover_Icc hab.le
    (c := fun τ : Icc a b => Subtype.val ⁻¹' Metric.ball (τ : ℝ) (δ τ))
    (fun τ => Metric.isOpen_ball.preimage continuous_subtype_val)
    fun τ _ => mem_iUnion.2 ⟨τ, Metric.mem_ball_self (hδ τ)⟩
  have hfam : ∀ k, (u k : ℝ) < u (k + 1) → ∃ G, T.IsSliceFamily (u k) (u (k + 1)) G := by
    intro k hlt
    obtain ⟨τ, hτ⟩ := huc k
    have hin : ∀ v ∈ Icc (u k : ℝ) (u (k + 1)), v ∈ Icc a b := fun v hv =>
      ⟨(u k).2.1.trans hv.1, hv.2.trans (u (k + 1)).2.2⟩
    refine hF τ _ _ hlt fun v hv => ?_
    have hb : v ∈ Metric.ball (τ : ℝ) (δ τ) :=
      hτ (show (⟨v, hin v hv⟩ : Icc a b) ∈ Icc (u k) (u (k + 1)) from hv)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hb
    exact ⟨⟨by linarith, by linarith⟩, hsub (hin v hv)⟩
  suffices main : ∀ n, ∀ T : LinkCobordism L₀ L₁,
      (∀ k < n, (u k : ℝ) < u (k + 1) → ∃ G, T.IsSliceFamily (u k) (u (k + 1)) G) →
      (∀ τ ∈ Icc a (u n : ℝ), T.IsGenericOver τ univ) →
      (u n : ℝ) = a ∨ T.HoldsBetween P a (u n) by
    have := main m T (fun k _ => hfam k) fun τ hτ =>
      hgen τ ⟨hτ.1, hτ.2.trans (u m).2.2⟩
    rw [hm m le_rfl] at this
    exact this.resolve_left hab.ne'
  intro n
  induction n with
  | zero => exact fun _ _ _ => Or.inl hu₀
  | succ n ih =>
    intro T hfam hgen
    rcases eq_or_lt_of_le (Subtype.coe_le_coe.2 (hum n.le_succ)) with he | hlt
    · rw [← he] at hgen ⊢
      exact ih T (fun k hk => hfam k (hk.trans n.lt_succ_self)) hgen
    obtain ⟨G, hG⟩ := hfam n n.lt_succ_self hlt
    rcases eq_or_lt_of_le (u n).2.1 with he | hlt'
    · rw [← he] at hG hlt
      exact Or.inr (.of_isSliceFamily hP hG (hgen _ ⟨le_rfl, hlt.le⟩) (hgen _ ⟨hlt.le, le_rfl⟩))
    have ht : (u n : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨(hsub (left_mem_Icc.2 hab.le)).1.trans_lt hlt',
        hlt.trans_le ((u (n + 1)).2.2.trans (hsub (right_mem_Icc.2 hab.le)).2)⟩
    obtain ⟨η, H, L, hη, hηε, hwin01, hwin, hstill⟩ := T.exists_stillWindow ht
      (hgen _ ⟨hlt'.le, hlt.le⟩)
      (lt_min (sub_pos.2 hlt') (sub_pos.2 hlt) :
        (0 : ℝ) < min ((u n : ℝ) - a) (u (n + 1) - u n))
    have ha' : a < (u n : ℝ) - 2 * η := by
      linarith [min_le_left ((u n : ℝ) - a) (u (n + 1) - u n)]
    have hb' : (u n : ℝ) + 2 * η < u (n + 1) := by
      linarith [min_le_right ((u n : ℝ) - a) (u (n + 1) - u n)]
    obtain ⟨Φ, hΦ⟩ := hwin.exists_map (L₀ := L₀) (L₁ := L₁)
      (hwin01 (left_mem_Icc.2 (by linarith))).1 (hwin01 (right_mem_Icc.2 (by linarith))).2
    obtain ⟨hcar, hfr, -, hout, -⟩ := hΦ T
    obtain ⟨hst, hgw, -⟩ := hstill (Φ T) hcar hfr
    have hgen' : ∀ τ ∈ Icc a (u (n + 1) : ℝ), (Φ T).IsGenericOver τ univ := fun τ hτ => by
      by_cases hτw : τ ∈ Icc ((u n : ℝ) - 2 * η) (u n + 2 * η)
      · exact hgw τ hτw
      · exact (hgen τ hτ).congr_time (hsub ⟨hτ.1, hτ.2.trans (u (n + 1)).2.2⟩) fun p v w hp =>
          (hout p v w fun hm => hτw (hp ▸ Ioo_subset_Icc_self hm)).symm
    have himage : ∀ {c d : ℝ} {G : CurveFamily}, T.IsSliceFamily c d G →
        ∃ G', (Φ T).IsSliceFamily c d G' := fun hG =>
      ⟨_, hG.image (contDiff_apply_one hwin.contDiff)
        ((contDiff_symm_apply_one hwin.contDiff_symm).differentiable (by simp)) (hwin.snd_eq 1)
        hcar hfr⟩
    obtain ⟨G', hG'⟩ := himage hG
    have h₁ : (Φ T).HoldsBetween P a (u n) :=
      (ih (Φ T) (fun k hk hlt => (hfam k (hk.trans n.lt_succ_self) hlt).elim fun _ h => himage h)
        fun τ hτ => hgen' τ ⟨hτ.1, hτ.2.trans hlt.le⟩).resolve_left hlt'.ne'
    have h₂ : (Φ T).HoldsBetween P (u n) (u (n + 1)) :=
      .of_isSliceFamily hP hG' (hgen' _ ⟨hlt'.le, hlt.le⟩) (hgen' _ ⟨hlt'.le.trans hlt.le, le_rfl⟩)
    exact Or.inr ((h₁.trans h₂ hP hlt' hlt (hsub (left_mem_Icc.2 hab.le)).1
      ((u (n + 1)).2.2.trans (hsub (right_mem_Icc.2 hab.le)).2) hst
      (hgw _ ⟨by linarith, by linarith⟩)).of_window hP hwin ha' hb' (hlt'.trans hlt) hcar hfr)

end Canon.LinkCobordism

end
