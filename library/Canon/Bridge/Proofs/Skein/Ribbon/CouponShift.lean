import Canon.Bridge.Proofs.CGP.Graph.Shear
import Canon.Bridge.Proofs.Skein.Ribbon.CouponLegs
import Canon.Bridge.Proofs.Skein.Ribbon.PlaneShift

/-!
# Shifts that change the ports of a coupon

In the middle square of a slice the legs of a coupon are shifted to other ports by a function that
near every leg is affine across the leg, and the coupon by the cut-off of a change of parameter
along its horizontal lines. Both are shifts that agree to first order at the ports.

## Main definitions

* `RibbonSkein.OtherBridge.legPoints`, `couponSquare`, `couponPoint`: the legs and the coupon.

## Main results

* `RibbonSkein.OtherBridge.exists_baseShift`, `exists_legShift`.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace RibbonSkein.OtherBridge

open RibbonGraphB (smoothStep contDiff_smoothStep smoothStep_of_le smoothStep_of_ge unitSquare level
  shear bijOn_shear exists_baseShear)

variable {n : Bool → ℕ} {y u u' : ∀ top, Fin (n top) → ℝ}

/-- The points of the legs in the middle square. -/
def legPoints (y u : ∀ top, Fin (n top) → ℝ) : Set (ℝ × ℝ) :=
  {x | ∃ top i, x.2 ∈ legTimes top ∧ x.1 = portPath top (y top i) (u top i) x.2}

/-- The coupon in the middle square. -/
def couponSquare : Set (ℝ × ℝ) := Icc (1 / 4) (3 / 4) ×ˢ Icc (1 / 3) (2 / 3)

/-- A point of the coupon in the middle square. -/
def couponPoint (q : ℝ × ℝ) : ℝ × ℝ := (1 / 4 + q.1 / 2, 1 / 3 + q.2 / 3)

theorem couponSquare_eq : couponSquare = couponPoint '' unitSquare := by
  ext x
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨(2 * x.1 - 1 / 2, 3 * x.2 - 1), ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
      Prod.ext (by simp [couponPoint]; ring) (by simp [couponPoint]; ring)⟩
  · rintro ⟨q, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    exact ⟨⟨by simp [couponPoint]; linarith, by simp [couponPoint]; linarith⟩,
      by simp [couponPoint]; linarith, by simp [couponPoint]; linarith⟩

theorem couponPoint_injective : Injective couponPoint := fun q q' h => by
  have h1 : 1 / 4 + q.1 / 2 = 1 / 4 + q'.1 / 2 := congrArg Prod.fst h
  have h2 : 1 / 3 + q.2 / 3 = 1 / 3 + q'.2 / 3 := congrArg Prod.snd h
  exact Prod.ext (by linarith) (by linarith)

/-- A leg ends at its port. -/
theorem portPath_port (top : Bool) (y u : ℝ) :
    (portPath top y u (1 / 3 + level top / 3), 1 / 3 + level top / 3) =
      couponPoint (u, level top) := by
  rw [portPath, portStep_port, one_mul, add_sub_cancel]
  rfl

theorem port_mem_legTimes (top : Bool) : 1 / 3 + level top / 3 ∈ legTimes top := by
  cases top <;> norm_num [legTimes, level]

theorem legTimes_subset (top : Bool) : legTimes top ⊆ Icc 0 1 := by
  cases top <;> exact Icc_subset_Icc (by norm_num) (by norm_num)

theorem eq_of_mem_legTimes {top top' : Bool} {t : ℝ} (h : t ∈ legTimes top)
    (h' : t ∈ legTimes top') : top = top' := by
  cases top <;> cases top'
  all_goals first
    | rfl
    | (simp only [legTimes, mem_Icc] at h h'; linarith [h.1, h.2, h'.1, h'.2])

/-- Ports moved linearly stay ports. -/
theorem IsPorts.convex (hu : IsPorts u) (hu' : IsPorts u') {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsPorts fun top i => (1 - s) * u top i + s * u' top i := by
  refine fun top => ⟨fun i j h => ?_, fun i => ?_⟩
  · have h1 := (hu top).1 h
    have h2 := (hu' top).1 h
    rcases hs.1.eq_or_lt with e | e
    · simp only [← e]; linarith
    · nlinarith [mul_pos e (sub_pos.2 h2), mul_nonneg (sub_nonneg.2 hs.2) (sub_pos.2 h1).le]
  · have := (convex_Ioo (0 : ℝ) 1) ((hu top).2 i) ((hu' top).2 i) (sub_nonneg.2 hs.2) hs.1 (by ring)
    simpa using this

/-- The derivative along the first coordinate of a function on the plane. -/
theorem fderiv_apply_one_zero {f : ℝ × ℝ → ℝ} {x : ℝ × ℝ} {r : ℝ} (hf : DifferentiableAt ℝ f x)
    (h : HasDerivAt (fun w => f (w, x.2)) r x.1) : fderiv ℝ f x (1, 0) = r :=
  (HasFDerivAt.comp_hasDerivAt (f := fun w : ℝ => (w, x.2)) x.1 hf.hasFDerivAt
    ((hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2))).unique h

/-- **The shift of the coupon.** The points `u` of the two sides are taken to the points `u'` by a
change of parameter along horizontal lines; cut off, it is a shift. -/
theorem exists_baseShift (hu : IsPorts u) (hu' : IsPorts u') :
    ∃ g G : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ v, g (0, v) = 0 ∧ g (1, v) = 1) ∧
      (∀ p ∈ unitSquare, 0 < fderiv ℝ g p (1, 0)) ∧ IsShift G couponSquare ∧
      (∀ q ∈ unitSquare, shiftPoint G 1 (couponPoint q) = couponPoint (shear g q)) ∧
      ∀ top i, G (couponPoint (u top i, level top)) = (u' top i - u top i) / 2 ∧
        ∃ c > (-1 : ℝ), fderiv ℝ G (couponPoint (u top i, level top)) =
          c • ContinuousLinearMap.fst ℝ ℝ ℝ := by
  obtain ⟨g, hg, h01, hpos, hport⟩ := exists_baseShear u u' (fun _ _ => 0) (fun b => (hu b).1)
    (fun b => (hu' b).1) (fun b => (hu b).2) fun b => (hu' b).2
  set κ : ℝ × ℝ → ℝ := fun x => smoothStep (1 / 8) (3 / 16) x.1 *
    (1 - smoothStep (13 / 16) (7 / 8) x.1) * (smoothStep (1 / 6) (1 / 4) x.2 *
      (1 - smoothStep (3 / 4) (5 / 6) x.2))
  set A : ℝ × ℝ → ℝ × ℝ := fun x => (2 * x.1 - 1 / 2, 3 * x.2 - 1)
  set G : ℝ × ℝ → ℝ := fun x => κ x * ((g (A x) - (A x).1) / 2) with hG
  have hκs : ContDiff ℝ ∞ κ := by
    have := contDiff_smoothStep (1 / 8) (3 / 16); have := contDiff_smoothStep (13 / 16) (7 / 8)
    have := contDiff_smoothStep (1 / 6) (1 / 4); have := contDiff_smoothStep (3 / 4) (5 / 6)
    fun_prop
  have hGs : ContDiff ℝ ∞ G := by
    have : ContDiff ℝ ∞ A := by fun_prop
    exact hκs.mul (((hg.comp this).sub (contDiff_fst.comp this)).div_const _)
  have hA : ∀ q, A (couponPoint q) = q := fun q => by
    refine Prod.ext ?_ ?_ <;> simp [A, couponPoint] <;> ring
  have hnear : ∀ q ∈ unitSquare,
      G =ᶠ[𝓝 (couponPoint q)] fun x => (g (A x) - (A x).1) / 2 := by
    intro q ⟨⟨h1, h2⟩, h3, h4⟩
    have hopen : IsOpen (Ioo (3 / 16 : ℝ) (13 / 16) ×ˢ Ioo (1 / 4 : ℝ) (3 / 4)) :=
      isOpen_Ioo.prod isOpen_Ioo
    have hmem : couponPoint q ∈ Ioo (3 / 16 : ℝ) (13 / 16) ×ˢ Ioo (1 / 4 : ℝ) (3 / 4) := by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [couponPoint] <;> linarith
    filter_upwards [hopen.mem_nhds hmem] with x ⟨⟨e1, e2⟩, e3, e4⟩
    have : κ x = 1 := by
      simp only [κ]
      rw [smoothStep_of_ge (by norm_num) e1.le, smoothStep_of_le (by norm_num) e2.le,
        smoothStep_of_ge (by norm_num) e3.le, smoothStep_of_le (by norm_num) e4.le]
      norm_num
    simp only [hG, this, one_mul]
  have hval : ∀ q ∈ unitSquare, G (couponPoint q) = (g q - q.1) / 2 := fun q hq => by
    rw [(hnear q hq).eq_of_nhds, hA]
  have hfd : ∀ q ∈ unitSquare, ∀ v : ℝ × ℝ, fderiv ℝ G (couponPoint q) v =
      (fderiv ℝ g q (2 * v.1, 3 * v.2) - 2 * v.1) / 2 := by
    intro q hq v
    set L : ℝ × ℝ →L[ℝ] ℝ × ℝ := ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((3 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hAd : HasFDerivAt A L (couponPoint q) :=
      ((hasFDerivAt_fst.const_mul 2).sub_const _).prodMk ((hasFDerivAt_snd.const_mul 3).sub_const _)
    have hgd : HasFDerivAt g (fderiv ℝ g q) (A (couponPoint q)) := by
      rw [hA]; exact (hg.differentiable (by simp) q).hasFDerivAt
    rw [(hnear q hq).fderiv_eq]
    have h := ((hgd.comp _ hAd).sub (hasFDerivAt_fst.comp _ hAd)).mul_const (1 / 2 : ℝ)
    have e : (fun x => (g (A x) - (A x).1) / 2) = fun x => (g (A x) - (A x).1) * (1 / 2) :=
      funext fun x => by ring
    rw [e, show fderiv ℝ (fun x => (g (A x) - (A x).1) * (1 / 2)) (couponPoint q) = _ from h.fderiv]
    simp [L]
    ring
  have hfd1 : ∀ q ∈ unitSquare,
      fderiv ℝ G (couponPoint q) (1, 0) = fderiv ℝ g q (1, 0) - 1 := fun q hq => by
    rw [hfd q hq, show ((2 : ℝ) * (1, (0 : ℝ)).1, (3 : ℝ) * ((1 : ℝ), (0 : ℝ)).2) =
      (2 : ℝ) • ((1 : ℝ), (0 : ℝ)) by simp, map_smul, smul_eq_mul]
    simp
    ring
  have hbij : ∀ s ∈ Icc (0 : ℝ) 1, BijOn (shear fun p => (1 - s) * p.1 + s * g p) unitSquare
      unitSquare := fun s hs => by
    refine bijOn_shear (by fun_prop) (fun v => ?_) fun p hp => ?_
    · simp [(h01 v).1, (h01 v).2]
    · rw [show fderiv ℝ (fun p : ℝ × ℝ => (1 - s) * p.1 + s * g p) p = _ from
        ((hasFDerivAt_fst.const_mul (1 - s)).add
          ((hg.differentiable (by simp) p).hasFDerivAt.const_mul s)).fderiv]
      have := hpos p hp
      simp
      rcases hs.1.eq_or_lt with e | e
      · rw [← e]; norm_num
      · nlinarith [hs.2, mul_pos e this]
  have hshift : ∀ (s : ℝ), ∀ q ∈ unitSquare, shiftPoint G s (couponPoint q) =
      couponPoint (shear (fun p => (1 - s) * p.1 + s * g p) q) := fun s q hq => by
    rw [shiftPoint, hval q hq]
    exact Prod.ext (by simp [couponPoint, shear]; ring) rfl
  refine ⟨g, G, hg, h01, hpos, ⟨hGs, fun x hx => ?_, ?_, ?_, ?_⟩, fun q hq => ?_, fun top i => ?_⟩
  · by_contra hne
    refine hx ?_
    have hκ : κ x ≠ 0 := fun h => hne (by simp [hG, h])
    simp only [κ, mul_ne_zero_iff, sub_ne_zero] at hκ
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hκ
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> by_contra hc
    · exact a1 (smoothStep_of_le (by norm_num) (by linarith))
    · exact a3 (smoothStep_of_le (by norm_num) (by linarith))
    · exact a2 (smoothStep_of_ge (by norm_num) (by linarith)).symm
    · exact a4 (smoothStep_of_ge (by norm_num) (by linarith)).symm
  · intro s hs x hx
    obtain ⟨q, hq, rfl⟩ := couponSquare_eq ▸ hx
    rw [hfd1 q hq]
    rcases hs.1.eq_or_lt with e | e
    · rw [← e]; norm_num
    · nlinarith [hs.2, mul_pos e (hpos q hq)]
  · intro s hs x hx
    obtain ⟨q, hq, rfl⟩ := couponSquare_eq ▸ hx
    rw [hshift s q hq]
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ :=
        couponSquare_eq ▸ mem_image_of_mem couponPoint ((hbij s hs).mapsTo hq)
    exact ⟨⟨by simp; linarith, by simp; linarith⟩, by simp; linarith, by simp; linarith⟩
  · intro s hs x hx x' hx' he
    obtain ⟨q, hq, rfl⟩ := couponSquare_eq ▸ hx
    obtain ⟨q', hq', rfl⟩ := couponSquare_eq ▸ hx'
    rw [hshift s q hq, hshift s q' hq'] at he
    rw [(hbij s hs).injOn hq hq' (couponPoint_injective he)]
  · rw [hshift 1 q hq]
    simp [shear]
  · have hq : (u top i, level top) ∈ unitSquare :=
      ⟨Ioo_subset_Icc_self ((hu top).2 i), by cases top <;> norm_num [level]⟩
    refine ⟨by rw [hval _ hq, (hport top i).1], fderiv ℝ g (u top i, level top) (1, 0) - 1,
      by linarith [hpos _ hq], ContinuousLinearMap.ext fun v => ?_⟩
    rw [hfd _ hq, show ((2 : ℝ) * v.1, (3 : ℝ) * v.2) = (2 * v.1) • ((1 : ℝ), (0 : ℝ)) +
      (3 * v.2) • ((0 : ℝ), (1 : ℝ)) by simp, map_add, map_smul, map_smul, (hport top i).2]
    simp
    ring

/-- One near the middle of the unit interval around `0`, zero near and beyond its ends. -/
def bumpCutoff (x : ℝ) : ℝ :=
  smoothStep (-(2 / 3)) (-(1 / 3)) x * (1 - smoothStep (1 / 3) (2 / 3) x)

theorem bumpCutoff_eq_zero {x : ℝ} (h : 2 / 3 ≤ |x|) : bumpCutoff x = 0 := by
  rcases le_abs.1 h with h' | h'
  · rw [bumpCutoff, smoothStep_of_ge (a := 1 / 3) (by norm_num) h', sub_self, mul_zero]
  · rw [bumpCutoff, smoothStep_of_le (by norm_num) (by linarith), zero_mul]

theorem bumpCutoff_eq_one {x : ℝ} (h : |x| ≤ 1 / 3) : bumpCutoff x = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [bumpCutoff, smoothStep_of_ge (by norm_num) (by linarith),
    smoothStep_of_le (by norm_num) h2]
  norm_num

/-- The weight of the legs on one side. -/
def legWeight (top : Bool) (t : ℝ) : ℝ :=
  bif top then smoothStep (11 / 20) (3 / 5) t else 1 - smoothStep (2 / 5) (9 / 20) t

theorem legWeight_eventually {top : Bool} {t : ℝ} (ht : t ∈ legTimes top) :
    ∀ᶠ t' in 𝓝 t, legWeight top t' = 1 ∧ legWeight (!top) t' = 0 := by
  cases top
  · filter_upwards [Iio_mem_nhds (show t < 2 / 5 by linarith [ht.2])] with t' ht'
    simp only [legWeight, cond_false, Bool.not_false, cond_true]
    rw [smoothStep_of_le (a := 2 / 5) (by norm_num) ht'.le,
      smoothStep_of_le (by norm_num) (by linarith [mem_Iio.1 ht'])]
    norm_num
  · filter_upwards [Ioi_mem_nhds (show 3 / 5 < t by linarith [ht.1])] with t' ht'
    simp only [legWeight, cond_true, Bool.not_true, cond_false]
    rw [smoothStep_of_ge (by norm_num) ht'.le,
      smoothStep_of_ge (a := 2 / 5) (by norm_num) (by linarith [mem_Ioi.1 ht'])]
    norm_num

/-- Outside the unit interval the weighted steps vanish. -/
theorem legWeight_mul_eq_zero {top : Bool} {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) :
    legWeight top t * portStep top t = 0 := by
  rcases not_and_or.1 ht with h | h <;> cases top
  · rw [portStep_false.1 (by linarith [not_le.1 h]), mul_zero]
  · rw [legWeight, cond_true, smoothStep_of_le (by norm_num) (by linarith [not_le.1 h]), zero_mul]
  · rw [legWeight, cond_false, smoothStep_of_ge (by norm_num) (by linarith [not_le.1 h]), sub_self,
      zero_mul]
  · rw [portStep_true.1 (by linarith [not_le.1 h]), mul_zero]

/-- **The shift of the legs.** Near each leg it is affine across the leg. -/
theorem exists_legShift (hy : IsPorts y) (hu : IsPorts u) (hu' : IsPorts u')
    (c : ∀ top, Fin (n top) → ℝ) (hc : ∀ top i, -1 < c top i) :
    ∃ f : ℝ × ℝ → ℝ, IsShift f (legPoints y u) ∧
      (∀ s top i, ∀ t ∈ legTimes top, shiftPoint f s (portPath top (y top i) (u top i) t, t) =
        (portPath top (y top i) ((1 - s) * u top i + s * u' top i) t, t)) ∧
      ∀ top i, f (couponPoint (u top i, level top)) = (u' top i - u top i) / 2 ∧
        fderiv ℝ f (couponPoint (u top i, level top)) =
          c top i • ContinuousLinearMap.fst ℝ ℝ ℝ := by
  set P : (Σ top, Fin (n top)) → ℝ → ℝ := fun p => portPath p.1 (y p.1 p.2) (u p.1 p.2)
  have hP : ∀ p, ContDiff ℝ ∞ (P p) := fun p => contDiff_portPath ..
  have hmem : ∀ p t, P p t ∈ Ioo (0 : ℝ) 1 := fun p t =>
    portPath_mem _ ((hy _).2 _) ((hu _).2 _) t
  obtain ⟨ε, hε, hin, hgap⟩ : ∃ ε > 0, (∀ p, ∀ t ∈ Icc (0 : ℝ) 1, ε ≤ P p t ∧ ε ≤ 1 - P p t) ∧
      ∀ top (i j : Fin (n top)), i ≠ j → ∀ t ∈ Icc (0 : ℝ) 1,
        ε ≤ |P ⟨top, i⟩ t - P ⟨top, j⟩ t| := by
    have key : ∀ {F : ℝ → ℝ}, Continuous F → (∀ t ∈ Icc (0 : ℝ) 1, 0 < F t) →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ε ≤ F t := fun {F} hF h0 => by
      obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
        hF.continuousOn
      exact eventually_nhdsWithin_of_eventually_nhds ((eventually_le_nhds (h0 t₀ ht₀)).mono
        fun ε hε t ht => hε.trans (hmin ht))
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, ε ≤ P p t ∧ ε ≤ 1 - P p t := by
      refine eventually_all.2 fun p => ?_
      filter_upwards [key (hP p).continuous fun t _ => (hmem p t).1,
        key (F := fun t => 1 - P p t) (continuous_const.sub (hP p).continuous)
          fun t _ => sub_pos.2 (hmem p t).2] with ε e1 e2 t ht
      exact ⟨e1 t ht, e2 t ht⟩
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ top (i j : Fin (n top)), i ≠ j → ∀ t ∈ Icc (0 : ℝ) 1,
        ε ≤ |P ⟨top, i⟩ t - P ⟨top, j⟩ t| := by
      refine eventually_all.2 fun top => eventually_all.2 fun i => eventually_all.2 fun j => ?_
      by_cases hij : i = j
      · exact Eventually.of_forall fun ε h => absurd hij h
      · refine (key (F := fun t => |P ⟨top, i⟩ t - P ⟨top, j⟩ t|)
          ((hP _).continuous.sub (hP _).continuous).abs fun t _ =>
          abs_pos.2 (sub_ne_zero.2 ?_)).mono
            fun ε h _ => h
        rcases lt_or_gt_of_ne hij with h | h
        · exact (portPath_lt top ((hy top).1 h) ((hu top).1 h) t).ne
        · exact (portPath_lt top ((hy top).1 h) ((hu top).1 h) t).ne'
    obtain ⟨ε, hε, h1, h2⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      (h1.and h2)).exists
    exact ⟨ε, hε, h1, h2⟩
  set δ : (Σ top, Fin (n top)) → ℝ × ℝ → ℝ := fun p x =>
    (u' p.1 p.2 - u p.1 p.2) / 2 + c p.1 p.2 * (x.1 - P p x.2)
  set f : ℝ × ℝ → ℝ := fun x => ∑ p : Σ top, Fin (n top),
    legWeight p.1 x.2 * portStep p.1 x.2 * δ p x * bumpCutoff ((x.1 - P p x.2) / ε) with hf
  have hδs : ∀ p, ContDiff ℝ ∞ (δ p) := fun p => by
    have := hP p
    fun_prop
  have hfs : ContDiff ℝ ∞ f := ContDiff.sum fun p _ => by
    have := hP p
    have := hδs p
    have := contDiff_portStep p.1
    have hw : ContDiff ℝ ∞ (legWeight p.1) := by
      obtain ⟨_ | _, i⟩ := p
      exacts [contDiff_const.sub (contDiff_smoothStep _ _), contDiff_smoothStep _ _]
    have hb : ContDiff ℝ ∞ bumpCutoff :=
      (contDiff_smoothStep _ _).mul (contDiff_const.sub (contDiff_smoothStep _ _))
    fun_prop
  have hlocal : ∀ p : Σ top, Fin (n top), ∀ t ∈ legTimes p.1,
      f =ᶠ[𝓝 (P p t, t)] fun x => portStep p.1 x.2 * δ p x := by
    rintro ⟨top, i⟩ t ht
    have hcont : ∀ j : Fin (n top),
        Continuous fun x : ℝ × ℝ => |x.1 - P ⟨top, j⟩ x.2| := fun j =>
      (continuous_fst.sub ((hP _).continuous.comp continuous_snd)).abs
    have h1 : ∀ᶠ x in 𝓝 (P ⟨top, i⟩ t, t), |x.1 - P ⟨top, i⟩ x.2| < ε / 3 :=
      (hcont i).continuousAt.eventually_lt_const (by simp; linarith)
    have h2 : ∀ᶠ x in 𝓝 (P ⟨top, i⟩ t, t), ∀ j, i ≠ j → 2 * ε / 3 < |x.1 - P ⟨top, j⟩ x.2| :=
      eventually_all.2 fun j => by
        by_cases hij : i = j
        · exact Eventually.of_forall fun _ h => absurd hij h
        · exact ((hcont j).continuousAt.eventually_const_lt (by
            show 2 * ε / 3 < |P ⟨top, i⟩ t - P ⟨top, j⟩ t|
            linarith [hgap top i j hij t (legTimes_subset top ht)])).mono fun _ h _ => h
    filter_upwards [h1, h2,
      continuous_snd.continuousAt.eventually (legWeight_eventually ht)] with x e1 e2 ⟨e3, e4⟩
    simp only [hf]
    rw [Finset.sum_eq_single (⟨top, i⟩ : Σ top, Fin (n top))]
    · rw [e3, bumpCutoff_eq_one (by rw [abs_div, abs_of_pos hε, div_le_iff₀ hε]; linarith)]
      ring
    · rintro ⟨top', j⟩ - hne
      by_cases htop : top' = top
      · subst htop
        have hij : i ≠ j := fun h => hne (by rw [h])
        rw [bumpCutoff_eq_zero (x := (x.1 - P ⟨top', j⟩ x.2) / ε)
          (by rw [abs_div, abs_of_pos hε, le_div_iff₀ hε]; linarith [e2 j hij]), mul_zero]
      · obtain rfl : top' = !top := by revert htop; cases top' <;> cases top <;> simp
        rw [e4]
        ring
    · exact fun h => absurd (Finset.mem_univ _) h
  have hshift : ∀ (s : ℝ) top i, ∀ t ∈ legTimes top,
      shiftPoint f s (portPath top (y top i) (u top i) t, t) =
        (portPath top (y top i) ((1 - s) * u top i + s * u' top i) t, t) := fun s top i t ht => by
    rw [shiftPoint, show f (portPath top (y top i) (u top i) t, t) = _ from
      (hlocal ⟨top, i⟩ t ht).eq_of_nhds, portPath_convex]
    simp [δ, P]
  refine ⟨f, ⟨hfs, fun x hx => Finset.sum_eq_zero fun p _ => ?_, ?_, ?_, ?_⟩, hshift,
    fun top i => ?_⟩
  · by_cases ht : x.2 ∈ Icc (0 : ℝ) 1
    · have hw : x.1 ∉ Icc (0 : ℝ) 1 := fun h => hx ⟨⟨h.1, ht.1⟩, h.2, ht.2⟩
      have habs : ε ≤ |x.1 - P p x.2| := by
        obtain ⟨e1, e2⟩ := hin p x.2 ht
        rcases not_and_or.1 hw with h | h
        · rw [abs_sub_comm]
          exact le_trans (by linarith [not_le.1 h]) (le_abs_self _)
        · exact le_trans (by linarith [not_le.1 h]) (le_abs_self _)
      rw [bumpCutoff_eq_zero (x := (x.1 - P p x.2) / ε)
        (by rw [abs_div, abs_of_pos hε, le_div_iff₀ hε]; linarith), mul_zero]
    · rw [legWeight_mul_eq_zero ht, zero_mul, zero_mul]
  · rintro s hs ⟨w, t⟩ ⟨top, i, ht, hx⟩
    obtain rfl : w = P ⟨top, i⟩ t := hx
    have e : fderiv ℝ f (P ⟨top, i⟩ t, t) (1, 0) = portStep top t * c top i := by
      refine fderiv_apply_one_zero (hfs.differentiable (by simp) _) ?_
      have hl : (fun w => f (w, t)) =ᶠ[𝓝 (P ⟨top, i⟩ t)]
          fun w => portStep top t * δ ⟨top, i⟩ (w, t) :=
        ((continuous_id.prodMk continuous_const).tendsto (P ⟨top, i⟩ t)).eventually
          (hlocal ⟨top, i⟩ t ht)
      refine HasDerivAt.congr_of_eventuallyEq ?_ hl
      simpa [δ] using ((((hasDerivAt_id (P ⟨top, i⟩ t)).sub_const (P ⟨top, i⟩ t)).const_mul
        (c top i)).const_add ((u' top i - u top i) / 2)).const_mul (portStep top t)
    rw [e]
    have h0 := portStep_nonneg top t
    have h1 := portStep_le_one top t
    have hst : s * portStep top t ≤ 1 := mul_le_one₀ hs.2 h0 h1
    rcases (mul_nonneg hs.1 h0).eq_or_lt with e0 | e0
    · rw [← mul_assoc, ← e0]; norm_num
    · have := mul_pos e0 (show 0 < c top i + 1 by linarith [hc top i])
      nlinarith
  · rintro s hs ⟨w, t⟩ ⟨top, i, ht, hx⟩
    obtain rfl : w = portPath top (y top i) (u top i) t := hx
    rw [hshift s top i t ht]
    have := portPath_mem top ((hy top).2 i) ((hu.convex hu' hs top).2 i) t
    exact ⟨⟨this.1.le, (legTimes_subset top ht).1⟩, this.2.le, (legTimes_subset top ht).2⟩
  · rintro s hs ⟨w, t⟩ ⟨top, i, ht, hx⟩ ⟨w', t'⟩ ⟨top', i', ht', hx'⟩ he
    obtain rfl : w = portPath top (y top i) (u top i) t := hx
    obtain rfl : w' = portPath top' (y top' i') (u top' i') t' := hx'
    rw [hshift s top i t ht, hshift s top' i' t' ht'] at he
    obtain rfl : t = t' := congrArg Prod.snd he
    obtain rfl : top = top' := eq_of_mem_legTimes ht ht'
    have hP' : portPath top (y top i) ((1 - s) * u top i + s * u' top i) t =
        portPath top (y top i') ((1 - s) * u top i' + s * u' top i') t := congrArg Prod.fst he
    rcases lt_trichotomy i i' with h | rfl | h
    · exact absurd hP' (portPath_lt top ((hy top).1 h) ((hu.convex hu' hs top).1 h) t).ne
    · rfl
    · exact absurd hP'.symm (portPath_lt top ((hy top).1 h) ((hu.convex hu' hs top).1 h) t).ne
  · have hl := hlocal ⟨top, i⟩ _ (port_mem_legTimes top)
    simp only [P, portPath_port] at hl
    have hconst : ∀ᶠ t in 𝓝 (1 / 3 + level top / 3), portStep top t = 1 := by
      cases top
      · filter_upwards [Ioi_mem_nhds (show (2 / 9 : ℝ) < 1 / 3 + level false / 3 by
          norm_num [level])] with t ht
        exact portStep_false.2 ht.le
      · filter_upwards [Iio_mem_nhds (show (1 / 3 + level true / 3 : ℝ) < 7 / 9 by
          norm_num [level])] with t ht
        exact portStep_true.2 ht.le
    have hl' : f =ᶠ[𝓝 (couponPoint (u top i, level top))] fun x =>
        (u' top i - u top i) / 2 + c top i * (x.1 - (1 / 4 + u top i / 2)) := by
      filter_upwards [hl, continuous_snd.continuousAt.eventually
        (show ∀ᶠ t in 𝓝 (couponPoint (u top i, level top)).2, portStep top t = 1 from hconst)]
        with x hx h1
      rw [hx, h1]
      simp [δ, P, portPath, h1]
    refine ⟨by rw [hl'.eq_of_nhds]; simp [couponPoint], ?_⟩
    rw [hl'.fderiv_eq]
    exact (((hasFDerivAt_fst.sub_const _).const_mul (c top i)).const_add _).fderiv

end RibbonSkein.OtherBridge
