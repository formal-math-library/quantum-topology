/-
The ribbons of a picture of stairs outside the middle.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.StairBands
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Runs.PathTimes

/-!
# The ribbons of the stairs

Outside the middle every ribbon of a picture of stairs has two ends: the legs start at coupons,
the moving lines, turns and sides chain to legs, and a strand runs to a face or into a coupon.
There every pass is seen immersed and framed to the viewer, and at every level between the pieces
it is transversal.

## Main results

* `FurtherProofs.Orbifold.StairPicture.outside_pass`: the passes outside the middle.
* `FurtherProofs.Orbifold.StairPicture.isSteepLevel_step`: the levels are steep.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB RibbonGraphB.Diagram
open FieldTheoryResults.Orbifold
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {g : ℕ}
  {A B : Boundary C} {D : Diagram A B} {T : C} {sl : Fin g → C}
  {coupon : RegionIndex g → Bool → Arrow C}

/-- No annulus passes a point. -/
def IsOpenPoint (D : Diagram A B) (y : ℝ × ℝ × ℝ) : Prop :=
  ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s = y → D.graph.annular r = false

/-- Along a shown path either all points are open or none. -/
theorem IsOpenPoint.of_path {X : C} {d : Bool} {γ : ℝ → ℝ × ℝ × ℝ} {a b : ℝ}
    (h : ShowsPath D.figure X d γ (Icc a b)) {t t' : ℝ} (ht : t ∈ Icc a b) (ht' : t' ∈ Icc a b)
    (ho : IsOpenPoint D (γ t)) : IsOpenPoint D (γ t') := fun r s hs e => by
  obtain ⟨R, -, hR⟩ := exists_pathRibbon (ht.1.trans ht.2) h
  obtain ⟨u, hu, eu⟩ := hR t ht
  obtain ⟨u', hu', eu'⟩ := hR t' ht'
  obtain ⟨rfl, -⟩ := D.strand_injective r R s u' hs hu' (e.trans eu'.symm)
  exact ho r u hu eu

/-- An annulus repeats its points over all times. -/
theorem exists_time_of_annular {r : Fin D.graph.ribbons} (hr : D.graph.annular r = true) (v : ℝ) :
    ∃ w ∈ Icc (0 : ℝ) 1, D.strand r w = D.strand r v :=
  ⟨Int.fract v, ⟨Int.fract_nonneg v, (Int.fract_lt_one v).le⟩, by
    simpa [Int.self_sub_floor] using (D.annular_periodic r hr).1.sub_int_mul_eq (x := v) ⌊v⌋⟩

namespace StairPicture

variable (P : StairPicture D.figure T sl coupon)

/-- The legs start at coupons. -/
theorem corner_isOpenPoint (h : Bool) (x : RegionIndex g) (k : Bool × Bool) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : IsOpenPoint D (P.corner h x k t) := by
  refine IsOpenPoint.of_path (P.corner_shows h x k) (left_mem_Icc.2 zero_le_one) ht
    fun r s hs e => ?_
  obtain ⟨n, hn⟩ := List.mem_iff_get.1 (mem_regionOrder (.inl x : RegionStrand g))
  obtain ⟨l, r', lo, hi, hlr, hlh, -, -, ⟨c, hc⟩, -, hk⟩ := P.box_mem h x n hn
  obtain ⟨u, hu, e₀⟩ := (hk k).1
  set q : unitSquare := ⟨((u - l) / (r' - l), bif k.1 then 1 else 0),
    ⟨div_nonneg (by linarith [hu.1]) (by linarith), (div_le_one (by linarith)).2
      (by linarith [hu.2])⟩, by cases k.1 <;> simp⟩
  have e' := congrFun (congrArg Prod.fst hc) q
  refine annular_eq_false_of_plaque (c := c) hs q.2 (e.trans (e₀.trans ?_))
  refine Eq.trans ?_ e'.symm
  show _ = ((1 : ℝ) / 2, l + (r' - l) * ((u - l) / (r' - l)),
    lo + (hi - lo) * bif k.1 then 1 else 0)
  rw [mul_div_cancel₀ _ (by linarith), add_sub_cancel]
  cases k.1 <;> simp

/-- The moving line of a run passes its levels on no annulus. -/
theorem point_isOpenPoint (h : Bool) (i : Fin 2) {m : ℕ} (hm : m ≤ (regionOrder g).length) :
    IsOpenPoint D (P.point h i m) := by
  have own : ∀ (n : Fin (regionOrder g).length) x, (regionOrder g)[n] = .inl x → layerOf x = i →
      IsOpenPoint D (P.point h i n) ∧ IsOpenPoint D (P.point h i (n + 1)) := by
    intro n x hx hxi
    subst hxi
    obtain ⟨k, -, -, -, e⟩ := P.corner_ends h x n hx false
    obtain ⟨k', -, -, -, e'⟩ := P.corner_ends h x n hx true
    exact ⟨by simpa [← e, levelEnd] using
        (show IsOpenPoint D (levelEnd (P.point h (layerOf x)) n false) from
          e ▸ P.corner_isOpenPoint h x k (right_mem_Icc.2 zero_le_one)),
      show IsOpenPoint D (levelEnd (P.point h (layerOf x)) n true) from
        e' ▸ P.corner_isOpenPoint h x k' (right_mem_Icc.2 zero_le_one)⟩
  have step : ∀ n : ℕ, n ≤ (regionOrder g).length →
      (IsOpenPoint D (P.point h i n) ↔ IsOpenPoint D (P.point h i 0)) := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih (Nat.le_of_succ_le hn)]
      set k : Fin (regionOrder g).length := ⟨n, hn⟩
      by_cases hc : ∀ x, (regionOrder g)[k] = .inl x → layerOf x ≠ i
      · obtain ⟨p, q, hpq, epq⟩ := exists_Icc_eq_runTime (P.step_lt h i n hn)
        have hp := (P.runner_shows h i k hc).1
        rw [epq] at hp
        have hmem : ∀ z, z ∈ runTime h (P.step h i n) (P.step h i (n + 1)) → z ∈ Icc p q :=
          fun z hz => epq ▸ hz
        have m₀ := hmem _ (mem_runTime_iff.2 ⟨le_rfl, (P.step_lt h i n hn).le⟩)
        have m₁ := hmem _ (mem_runTime_iff.2 ⟨(P.step_lt h i n hn).le, le_rfl⟩)
        obtain ⟨e₀, e₁⟩ := P.runner_ends h i k hc
        rw [show P.point h i (n + 1) = P.runner h i k (P.step h i (n + 1)) from e₁.symm,
          show P.point h i n = P.runner h i k (P.step h i n) from e₀.symm]
        exact ⟨IsOpenPoint.of_path hp m₁ m₀, IsOpenPoint.of_path hp m₀ m₁⟩
      · push Not at hc
        obtain ⟨x, hx, hxi⟩ := hc
        exact iff_of_true (own k x hx hxi).2 (own k x hx hxi).1
  obtain ⟨n, hn⟩ := List.mem_iff_get.1
    (mem_regionOrder (.inl (.inr (0, decide (i = 1))) : RegionStrand g))
  have h₁ := (own n (.inr (0, decide (i = 1))) hn (by fin_cases i <;> rfl)).1
  exact (step m hm).2 ((step n n.2.le).1 h₁)

/-- The turns are on no annuli. -/
theorem apex_isOpenPoint (h : Bool) (i : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsOpenPoint D (P.apex h i t) :=
  IsOpenPoint.of_path (P.apex_shows h i) (left_mem_Icc.2 zero_le_one) ht
    ((P.apex_shape h i).1 ▸ P.point_isOpenPoint h i le_rfl)

/-- The sides are on no annuli. -/
theorem side_isOpenPoint (i : Fin 2) (right : Bool) {z : ℝ}
    (hz : z ∈ sideSpan P.step g i right) : IsOpenPoint D (P.side i right z) := by
  cases right
  · exact IsOpenPoint.of_path (P.side_shows i false).1 (P.level_mem_sideSpan true i false).1 hz
      (P.side_ends true i ▸ P.point_isOpenPoint true i (Nat.zero_le _))
  · have hm : P.step true i (regionOrder g).length ∈ sideSpan P.step g i true := by
      have h₁ := hz.1.trans hz.2
      exact ⟨h₁, le_rfl⟩
    exact IsOpenPoint.of_path (P.side_shows i true).1 hm hz
      ((P.apex_shape true i).2.1 ▸ P.apex_isOpenPoint true i (right_mem_Icc.2 zero_le_one))

include P in
/-- The bands of a triangle are one band. -/
theorem index_unique {n m : Fin (regionOrder g).length}
    (e : (regionOrder g)[n] = (regionOrder g)[m]) :
    n = m := by
  rcases lt_trichotomy n m with hlt | heq | hgt
  · have := P.place_apart n m hlt
    rw [e] at this
    linarith [P.gap_pos]
  · exact heq
  · have := P.place_apart m n hgt
    rw [e] at this
    linarith [P.gap_pos]

/-- Threads at the levels between the pieces are steep. -/
theorem thread_step_pass (h : Bool) (i : Fin 2) {m : ℕ} (hm : m ≤ (regionOrder g).length)
    {s : RegionStrand g} (hs : P.step h i m ∈ threadSpan P.cut P.step s h)
    {r : Fin D.graph.ribbons} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (e : D.strand r u = P.thread s h (P.step h i m)) : (deriv (D.strand r) u).2.2 ≠ 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · exact (P.thread_pass h i s hu e).1
  set n : Fin (regionOrder g).length := ⟨m - 1, by omega⟩
  have hn : (n : ℕ) + 1 = m := Nat.sub_add_cancel hpos
  by_cases hne : s ≠ (regionOrder g)[n]
  · have hlt := P.step_lt h i n n.2
    refine (pass_of_showsThread (P.thread_shows s h) (min_lt_max.2 fun e' => ?_)
      (fun z hz => P.band_mem_threadSpan (i := i) (m := n) hz (.inl hne)) ?_ hu e).1
    · rw [e'] at hlt
      exact lt_irrefl _ hlt
    · rw [hn]
      exact ⟨min_le_right _ _, le_max_right _ _⟩
  push Not at hne
  rcases hm.lt_or_eq with hlt | rfl
  · set k : Fin (regionOrder g).length := ⟨m, hlt⟩
    have hne' : s ≠ (regionOrder g)[k] := fun e' => by
      have := congrArg Fin.val (P.index_unique (hne.symm.trans e'))
      simp [n, k] at this
      omega
    refine (pass_of_showsThread (P.thread_shows s h) (min_lt_max.2 fun e' => ?_)
      (fun z hz => P.band_mem_threadSpan (i := i) (m := k) hz (.inl hne')) ?_ hu e).1
    · have := P.step_lt h i m hlt
      rw [e'] at this
      exact lt_irrefl _ this
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
  · -- from the last level to half way towards the next cut or face
    set top := P.step h i (regionOrder g).length
    set b : ℝ := bif h then ![P.cut 3, 1] i else ![P.cut 0, 0] i
    set w := (top + b) / 2
    have hlast : outward h * top < outward h * b := P.step_last h i
    have hmid : outward h * top < outward h * w ∧ outward h * w < outward h * b := by
      simp only [w]
      cases h <;> simp [outward] at hlast ⊢ <;> constructor <;> linarith
    obtain ⟨p, q, hpq, epq⟩ := exists_Icc_eq_runTime hmid.1
    have htop : P.step h i (regionOrder g).length ∈ Ioo (0 : ℝ) 1 := hs.1.2
    refine (pass_of_showsThread (P.thread_shows s h) hpq (fun z hz => ?_) ?_ hu e).1
    · rw [← epq, mem_runTime_iff] at hz
      have hb : b ∈ Icc (0 : ℝ) 1 := by
        obtain ⟨a₀, a₁⟩ := P.cut_mem 0
        obtain ⟨d₀, d₁⟩ := P.cut_mem 3
        fin_cases i <;> cases h <;> simp [b, a₀.le, a₁.le, d₀.le, d₁.le]
      refine (P.turn_mem_span (i := i) ⟨mem_runTime_iff.2 ⟨hz.1, hz.2.trans hmid.2.le⟩, ?_⟩).1 s
      have := hz.2.trans_lt hmid.2
      have := hz.1
      cases h <;> simp [outward, top] at * <;> constructor <;>
        linarith [htop.1, htop.2, hb.1, hb.2]
    · rw [← epq, mem_runTime_iff]
      exact ⟨le_rfl, hmid.1.le⟩

/-- The strands are on no annuli. -/
theorem thread_isOpenPoint (s : RegionStrand g) (h : Bool) {z : ℝ}
    (hz : z ∈ threadSpan P.cut P.step s h) : IsOpenPoint D (P.thread s h z) := by
  obtain ⟨h₁, h₂⟩ := mem_runTime_iff.1 hz.1.1
  set face : ℝ := bif h then 1 else 0
  -- up to a face
  have up : (∀ x, s = .inl x → ∀ m : Fin (regionOrder g).length, (regionOrder g)[m] = s →
      outward h * P.step h (layerOf x) (m + 1) ≤ outward h * z) →
      IsOpenPoint D (P.thread s h z) := fun hup r u hu e => by
    refine annular_eq_false_of_low fun ε hε => ?_
    set w : ℝ := bif h then max z (1 - ε / 2) else min z (ε / 2)
    obtain ⟨z₀, z₁⟩ := hz.1.2
    have hw : outward h * z ≤ outward h * w ∧ outward h * w < outward h * face ∧
        w ∈ Ioo (0 : ℝ) 1 ∧ (w < ε ∨ 1 - ε < w) := by
      cases h <;> simp [w, face, outward, z₀, z₁, hε]
    have hsub : ∀ y ∈ runTime h z w, y ∈ threadSpan P.cut P.step s h := fun y hy => by
      obtain ⟨y₁, y₂⟩ := mem_runTime_iff.1 hy
      refine ⟨⟨mem_runTime_iff.2 ⟨h₁.trans y₁, y₂.trans hw.2.1.le⟩, ?_⟩,
        fun x hx m hm hms hy' => ?_⟩
      · obtain ⟨-, hlt, ⟨w₀, w₁⟩, -⟩ := hw
        cases h <;> simp [outward] at y₁ y₂ <;> constructor <;> linarith
      · have := ((mem_band_iff (P.step_lt h (layerOf x) m hm)).1.1 hy').2
        exact this.not_ge ((hup x hx ⟨m, hm⟩ hms).trans y₁)
    rcases hw.1.eq_or_lt with heq | hlt
    · refine ⟨u, hu, ?_⟩
      have : w = z := by cases h <;> simp [outward] at heq <;> exact heq.symm
      rw [e, (P.thread_shows s h).2 z hz, ← this]
      exact hw.2.2.2
    obtain ⟨p, q, hpq, epq⟩ := exists_Icc_eq_runTime hlt
    have hp : ShowsPath D.figure (regionFactor T sl s).1 (regionFactor T sl s).2 (P.thread s h)
        (Icc p q) := (P.thread_shows s h).1.mono fun y hy => hsub y (epq.symm ▸ hy)
    obtain ⟨R, -, hR⟩ := exists_pathRibbon hpq.le hp
    obtain ⟨a, ha, ea⟩ := hR z (epq ▸ mem_runTime_iff.2 ⟨le_rfl, hlt.le⟩)
    obtain ⟨a', ha', ea'⟩ := hR w (epq ▸ mem_runTime_iff.2 ⟨hlt.le, le_rfl⟩)
    obtain ⟨rfl, -⟩ := D.strand_injective r R u a hu ha (e.trans ea.symm)
    refine ⟨a', ha', ?_⟩
    rw [ea', (P.thread_shows s h).2 w (hsub w (mem_runTime_iff.2 ⟨hlt.le, le_rfl⟩))]
    exact hw.2.2.2
  rcases s with x | k
  swap
  · exact up fun x hx => absurd hx (by simp)
  obtain ⟨m, hm⟩ := List.mem_iff_get.1 (mem_regionOrder (.inl x : RegionStrand g))
  have hlt := P.step_lt h (layerOf x) m m.2
  by_cases hzle : outward h * P.step h (layerOf x) (m + 1) ≤ outward h * z
  · refine up fun y hy n hn => ?_
    obtain rfl : x = y := Sum.inl.inj hy
    rw [P.index_unique (hn.trans hm.symm)]
    exact hzle
  have hzm : outward h * z ≤ outward h * P.step h (layerOf x) m := by
    by_contra hgt
    exact hz.2 x rfl m m.2 hm ((mem_band_iff hlt).1.2 ⟨not_le.1 hgt, not_le.1 hzle⟩)
  -- down to the band, and from there into it
  set z₁ := P.step h (layerOf x) m
  have hsub : ∀ y ∈ runTime h z z₁, y ∈ threadSpan P.cut P.step (.inl x) h := fun y hy => by
    obtain ⟨y₁, y₂⟩ := mem_runTime_iff.1 hy
    obtain ⟨z₀, z₀'⟩ := hz.1.2
    obtain ⟨a₀, a₁⟩ :=
      (P.mem_Ioo_of_band m.2 ((P.bandTimes_eq h _ m.2).2 ⟨le_rfl, hlt.le⟩)).1
    refine ⟨⟨mem_runTime_iff.2 ⟨h₁.trans y₁, ?_⟩, ?_⟩, fun y' hy' n hn hns hy'' => ?_⟩
    · cases h <;> simp [outward, z₁] at y₂ ⊢ <;> linarith
    · cases h <;> simp [outward, z₁] at y₁ y₂ <;> constructor <;> linarith
    · obtain rfl : x = y' := Sum.inl.inj hy'
      obtain rfl : (⟨n, hn⟩ : Fin (regionOrder g).length) = m := P.index_unique (hns.trans hm.symm)
      exact ((mem_band_iff hlt).1.1 hy'').1.not_ge y₂
  have hz₁ : z₁ ∈ threadSpan P.cut P.step (.inl x) h := hsub z₁ (mem_runTime_iff.2 ⟨hzm, le_rfl⟩)
  have key : IsOpenPoint D (P.thread (.inl x) h z₁) := fun r u hu e => by
    by_contra hann
    rw [Bool.not_eq_false] at hann
    have hd := P.thread_step_pass h (layerOf x) m.2.le hz₁ hu e
    set f := fun v => outward h * (D.strand r v).2.2
    have hf : HasDerivAt f (outward h * (deriv (D.strand r) u).2.2) u :=
      (D.hasDerivAt_strand_height r u).const_mul _
    have hf0 : outward h * (deriv (D.strand r) u).2.2 ≠ 0 :=
      mul_ne_zero (by cases h <;> simp [outward]) hd
    have hfu : f u = outward h * z₁ := by simp only [f, e, (P.thread_shows _ h).2 z₁ hz₁]
    -- times near on the side of the band
    obtain ⟨l, hl, hle, hgt⟩ : ∃ l : Filter ℝ, l.NeBot ∧ l ≤ 𝓝 u ∧ ∀ᶠ v in l, f u < f v := by
      have hs := hasDerivAt_iff_tendsto_slope.1 hf
      rcases lt_or_gt_of_ne hf0 with hneg | hpos
      · refine ⟨𝓝[<] u, inferInstance, nhdsWithin_le_nhds, ?_⟩
        filter_upwards [(hs.eventually (gt_mem_nhds hneg)).filter_mono (nhdsWithin_mono _
          fun v hv => ne_of_lt hv), self_mem_nhdsWithin] with v hv (hvu : v < u)
        simp only [slope_def_field] at hv
        rcases div_neg_iff.1 hv with h' | h' <;> linarith [h'.1, h'.2]
      · refine ⟨𝓝[>] u, inferInstance, nhdsWithin_le_nhds, ?_⟩
        filter_upwards [(hs.eventually (lt_mem_nhds hpos)).filter_mono (nhdsWithin_mono _
          fun v hv => ne_of_gt hv), self_mem_nhdsWithin] with v hv (hvu : u < v)
        simp only [slope_def_field] at hv
        rcases div_pos_iff.1 hv with h' | h' <;> linarith [h'.1, h'.2]
    have := hl
    have hnear : ∀ᶠ v in 𝓝 u, f v < outward h * P.step h (layerOf x) (m + 1) ∧
        |(D.strand r v).2.1 - P.place (.inl x)| < P.gap := by
      have hc := (D.strand_contDiff r).continuous
      exact (((continuous_const.mul hc.snd.snd).continuousAt.eventually
        (gt_mem_nhds (by show f u < _; rw [hfu]; exact hlt))).and
        ((hc.snd.fst.sub continuous_const).abs.continuousAt.eventually
          (gt_mem_nhds (by show |(D.strand r u).2.1 - _| < _
                           rw [e]; exact P.thread_place _ h z₁ hz₁))))
    obtain ⟨v, hv, hvn, hvp⟩ := (hgt.and (hnear.filter_mono hle)).exists
    obtain ⟨w, hw, ew⟩ := exists_time_of_annular hann v
    rw [hfu] at hv
    rcases P.band_point h (layerOf x) m
      (show ((D.strand r w, _, _, _) : _) ∈ D.figure.1 from
        ⟨r, w, hw, 1, one_pos, 1, one_pos, 0, rfl⟩)
      ((mem_band_iff hlt).1.2 (by rw [ew]; exact ⟨hv, hvn⟩)) with
      ⟨c, hc, ec⟩ | ⟨hcross, -⟩ | ⟨y, k, -, -, t, ht, et⟩
    · simp only at ec
      rw [ew] at ec
      have hoff := line_off_place (P := P) h (layerOf x) m
        ((mem_band_iff hlt).2.2 ⟨hv.le, hvn.le⟩) c hc
      rw [← ec, show (regionOrder g)[m] = .inl x from hm] at hoff
      exact hoff.not_gt hvp
    · exact hcross x hm rfl
    · rw [P.corner_isOpenPoint h y k ht r w hw et.symm] at hann
      exact Bool.false_ne_true hann
  rcases hzm.eq_or_lt with heq | hlt'
  · have : z = z₁ := by cases h <;> simp [outward, z₁] at heq ⊢ <;> exact heq
    rwa [this]
  obtain ⟨p, q, hpq, epq⟩ := exists_Icc_eq_runTime hlt'
  exact IsOpenPoint.of_path ((P.thread_shows _ h).1.mono fun y hy => hsub y (epq.symm ▸ hy))
    (epq ▸ mem_runTime_iff.2 ⟨hlt'.le, le_rfl⟩) (epq ▸ mem_runTime_iff.2 ⟨le_rfl, hlt'.le⟩) key

/-- **The passes outside the middle**: on ribbons with two ends, and inside the cube seen immersed
and framed to the viewer. -/
theorem outside_pass (r : Fin D.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hz : (D.strand r s).2.2 ∉ Ioo (P.cut 1) (P.cut 2)) :
    D.graph.annular r = false ∧ ((D.strand r s).2.2 ∈ Ioo (0 : ℝ) 1 →
      (deriv (D.strand r) s).2 ≠ 0 ∧ IsToViewer (deriv (D.strand r) s) (D.framing r s)) := by
  have key : ∀ {X : C} {d : Bool} {γ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ},
      ShowsPath D.figure X d γ I → ∀ {t}, t ∈ I → IsOpenPoint D (γ t) → D.strand r s = γ t →
      D.graph.annular r = false ∧ ((D.strand r s).2.2 ∈ Ioo (0 : ℝ) 1 →
        (deriv (D.strand r) s).2 ≠ 0 ∧ IsToViewer (deriv (D.strand r) s) (D.framing r s)) := by
    intro X d γ I h t ht ho e
    obtain ⟨-, hv, κ, hκ, hd⟩ := pass_of_showsPath h ht hs e
    refine ⟨ho r s hs e, fun _ => ⟨?_, hv⟩⟩
    rw [hd, Prod.smul_snd, smul_ne_zero_iff]
    exact ⟨fun h0 => by simp [h0] at hκ, (h t ht).2.1⟩
  by_cases hin : (D.strand r s).2.2 ∈ Ioo (0 : ℝ) 1
  · have hz' : (D.strand r s).2.2 ∈ Ioc 0 (P.cut 1) ∪ Ico (P.cut 2) 1 := by
      simp only [mem_Ioo, not_and, not_lt] at hz
      by_cases h' : (D.strand r s).2.2 ≤ P.cut 1
      exacts [.inl ⟨hin.1, h'⟩, .inr ⟨hz (not_le.1 h'), hin.2⟩]
    rcases P.covered (D.strand r s, _, _, _) ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩ hz' with
      ⟨x, h, hx, e⟩ | ⟨j, right, hj, e⟩ | ⟨h, i, n, hn, hnt, e⟩ | ⟨h, x, k, t, ht, e⟩ |
      ⟨h, i, t, ht, e⟩
    · exact key (P.thread_shows x h).1 hx (P.thread_isOpenPoint x h hx) e
    · exact key (P.side_shows j right).1 hj (P.side_isOpenPoint j right hj) e
    · refine key (P.runner_shows h i n hn).1 hnt ?_ e
      obtain ⟨p, q, hpq, epq⟩ := exists_Icc_eq_runTime (P.step_lt h i n n.2)
      refine IsOpenPoint.of_path (epq ▸ (P.runner_shows h i n hn).1)
        (epq ▸ mem_runTime_iff.2 ⟨le_rfl, (P.step_lt h i n n.2).le⟩) (epq ▸ hnt) ?_
      rw [(P.runner_ends h i n hn).1]
      exact P.point_isOpenPoint h i n.2.le
    · exact key (P.corner_shows h x k) ht (P.corner_isOpenPoint h x k ht) e.symm
    · exact key (P.apex_shows h i) ht (P.apex_isOpenPoint h i ht) e.symm
  · refine ⟨Bool.eq_false_iff.2 fun hann => hin ?_, fun h' => absurd h' hin⟩
    exact
      (D.strand_mem_openCube r s hs fun b hb => absurd (hann.symm.trans hb.1) Bool.noConfusion).2

/-- **The levels between the pieces are steep.** -/
theorem isSteepLevel_step (h : Bool) (i : Fin 2) {m : ℕ} (hm : m ≤ (regionOrder g).length) :
    IsSteepLevel D (P.step h i m) := by
  intro r s hs hz
  set z := P.step h i m
  have hlen := regionOrder_length_pos g
  have h₀ := P.step_mono h i (Nat.zero_le m) hm
  have hbound : i = 0 → outward h * z < outward h * P.step h 1 0 := fun h0 => by
    simp only [z, h0]
    exact (P.step_mono h 0 hm le_rfl).trans_lt (P.last_lt h)
  obtain ⟨hin, hout⟩ : z ∈ Ioo (0 : ℝ) 1 ∧ z ∈ Ioc 0 (P.cut 1) ∪ Ico (P.cut 2) 1 := by
    rcases hm.lt_or_eq with hlt | heq
    · exact P.mem_Ioo_of_band hlt ((P.bandTimes_eq h i hlt).2 ⟨le_rfl, (P.step_lt h i m hlt).le⟩)
    · exact P.mem_Ioo_of_band (m := m - 1) (h := h) (i := i) (by omega)
        ((P.bandTimes_eq h i (by omega)).2 (by
          rw [Nat.sub_add_cancel (heq ▸ hlen)]
          exact ⟨P.step_mono h i (Nat.sub_le m 1) hm, le_rfl⟩))
  -- no band has the level inside
  have notIn : ∀ h' j (n : Fin (regionOrder g).length),
      outward h' * z ∉ Ioo (outward h' * P.step h' j n) (outward h' * P.step h' j (n + 1)) := by
    intro h' j n hn
    have hs' := P.band_stretch n.2 ((P.bandTimes_eq h' j n.2).2 ⟨hn.1.le, hn.2.le⟩)
    obtain ⟨rfl, rfl⟩ := P.stretch_eq h₀ hbound hs'.1 hs'.2
    rcases le_or_gt m n with hmn | hnm
    · exact hn.1.not_ge (P.step_mono h' j hmn n.2.le)
    · exact hn.2.not_ge (P.step_mono h' j hnm hm)
  have hmid : z ∉ Ioo (P.cut 1) (P.cut 2) := by
    simp only [mem_Ioo, not_and, not_lt]
    rcases hout with h' | h' <;> intro <;> linarith [h'.1, h'.2]
  obtain ⟨hann, -⟩ := P.outside_pass r hs (by rw [hz]; exact hmid)
  refine ⟨time_mem_Ioo_of_height hann hs (by rw [hz]; exact hin) fun c q hq e => ?_, ?_⟩
  · rcases P.boxes _ (show (unitSquare.domRestrict (D.plaque c),
      Arrow.mk (D.colouring.coupon c)) ∈ D.figure.2 from ⟨c, rfl⟩) with hm' | ⟨h', x, n, -, -, hb⟩
    · exact hmid (by rw [← hz, ← e]; exact hm' ⟨q, hq⟩)
    · have hb' := (hb ⟨q, hq⟩).2.2
      change (D.plaque c q).2.2 ∈ _ at hb'
      rw [e, hz, (mem_band_iff (P.step_lt h' (layerOf x) n n.2)).1] at hb'
      exact notIn _ _ _ hb'
  rcases P.covered (D.strand r s, _, _, _) ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
      (by show (D.strand r s).2.2 ∈ _; rw [hz]; exact hout) with
    ⟨x, h', hx, e⟩ | ⟨j, right, hj, e⟩ | ⟨h', i', n, hn, hnt, e⟩ | ⟨h', x, k, t, ht, e⟩ |
    ⟨h', i', t, ht, e⟩
  · simp only at hx e
    rw [hz] at hx e
    obtain rfl : h' = h := P.side_eq ((P.inner_le h i).trans h₀) (by
      have := (mem_runTime_iff.1 hx.1.1).1
      rw [P.step_zero h' 0]
      cases h' <;> simpa using this)
    exact P.thread_step_pass h' i hm hx hs e
  · simp only at hj e
    exact (P.side_pass hj hs e).1
  · obtain ⟨p, q, hpq, epq⟩ := exists_Icc_eq_runTime (P.step_lt h' i' n n.2)
    exact (pass_of_showsThread (P.runner_shows h' i' n hn) hpq (epq ▸ Subset.rfl)
      (epq ▸ hnt) hs e).1
  · simp only at e
    obtain ⟨n, hn⟩ := List.mem_iff_get.1 (mem_regionOrder (.inl x : RegionStrand g))
    obtain ⟨-, hstr, hbend, -, hall⟩ := P.corner_shape h' x n hn
    have ht1 : t = 1 := by
      by_contra hne
      have := (hall k t ht).2.1 (lt_of_le_of_ne ht.2 hne)
      rw [e, hz, (mem_band_iff (P.step_lt h' (layerOf x) n n.2)).1] at this
      exact notIn _ _ _ this
    subst ht1
    obtain ⟨-, -, κ, hκ, hd⟩ := pass_of_showsPath (P.corner_shows h' x k) ht hs e.symm
    rw [hd, Prod.smul_snd, Prod.smul_snd, smul_eq_mul]
    refine mul_ne_zero (fun h0 => by simp [h0] at hκ) ?_
    cases hb : cornerBent T sl h' x k
    · exact right_ne_zero_of_mul (hstr k hb 1 ht).ne'
    · obtain ⟨t₀, ht₀, -, hdown, -⟩ := hbend k hb
      exact right_ne_zero_of_mul (hdown 1 ⟨ht₀.2, le_rfl⟩).ne
  · simp only at e
    obtain ⟨-, -, κ, hκ, hd⟩ := pass_of_showsPath (P.apex_shows h' i') ht hs e.symm
    rw [hd, Prod.smul_snd, Prod.smul_snd, smul_eq_mul]
    refine mul_ne_zero (fun h0 => by simp [h0] at hκ) ?_
    obtain ⟨e₀, -, hbnd, t₀, ht₀, -, hup, hdown⟩ := P.apex_shape h' i'
    rcases lt_trichotomy t t₀ with hlt | heq | hgt
    · exact right_ne_zero_of_mul (hup t ⟨ht.1, hlt⟩).ne'
    · exfalso
      subst heq
      have hlow := P.apex_height h' i' ht
      rw [e, hz] at hlow
      obtain ⟨rfl, rfl⟩ := P.stretch_eq h₀ hbound
        ((P.step_mono h' i' (Nat.zero_le _) le_rfl).trans hlow) fun h0 => by
          subst h0
          have hb := (hbnd t ht).2.2.2
          rw [e, hz] at hb
          rw [P.step_zero h' 1]
          cases h' <;> simpa using hb
      -- the level is the last one, and the turn would be back at it
      have hheight : outward h' * (P.apex h' i' 0).2.2 = outward h' * (P.apex h' i' t).2.2 := by
        rw [e, hz, e₀, P.point_height h' i' le_rfl]
        exact le_antisymm hlow (P.step_mono h' i' hm le_rfl)
      have hd' : ∀ v ∈ Icc (0 : ℝ) 1, HasDerivAt (fun v => outward h' * (P.apex h' i' v).2.2)
          (outward h' * (deriv (P.apex h' i') v).2.2) v := fun v hv =>
        (((P.apex_shows h' i' v hv).1.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.snd.snd
          |>.hasDerivAt.congr_deriv (by simp)).const_mul _
      obtain ⟨v, hv, hv0⟩ := exists_hasDerivAt_eq_zero ht₀.1
        (fun v hv => (hd' v ⟨hv.1, hv.2.trans ht₀.2.le⟩).continuousAt.continuousWithinAt) hheight
        fun v hv => hd' v ⟨hv.1.le, hv.2.le.trans ht₀.2.le⟩
      exact (hup v ⟨hv.1.le, hv.2⟩).ne' hv0
    · exact right_ne_zero_of_mul (hdown t ⟨hgt, ht.2⟩).ne

end StairPicture

end FurtherProofs.Orbifold

end
