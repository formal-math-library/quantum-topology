/-
The regular points of the middle part of a slab are forced zeros.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.LevelZero
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Basic

/-!
# Forced zeros in the middle of a slab

In a tube in which the field of a side flow is the product, a point between the angles of the
slopes `±3` is regular exactly when its foot is regular on the sheet: as long as the orbit of the
foot stays in the open side so does its own, and conversely.  So the tube segment from a regular
point to its foot is regular, and the regular points of the middle part are forced zeros.

## Main results

* `Canon.Sutured.BetweenData.IsProduct.mem_regular_iff_foot`
* `Canon.Sutured.BetweenData.IsProduct.middle_subset_forcedZero`
* `Canon.Sutured.BetweenData.IsProduct.exists_outer_low`,
  `Canon.Sutured.BetweenData.IsProduct.exists_outer_high`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff
open Sutured

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {h s : N → ℝ} {φ : N → ℂ}

/-- Flows of two fields agree along an orbit segment on which the fields agree. -/
theorem flow_eq_of_field_eq {X Y : N → EuclideanSpace ℝ (Fin 3)} {Φ Ψ : ℝ → N → N}
    (hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) N))
    (hΦ : IsFlowOf Φ X) (hΨ : IsFlowOf Ψ Y) {y : N} {t : ℝ}
    (he : ∀ u ∈ uIcc 0 t, X (Φ u y) = Y (Φ u y)) : Φ t y = Ψ t y := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [hΦ.map_zero, hΨ.map_zero]
  have hab : min 0 t < max 0 t := by rcases lt_or_gt_of_ne ht with h' | h' <;> simp [h', h'.le]
  obtain ⟨m, hm⟩ : (Ioo (min 0 t) (max 0 t)).Nonempty := nonempty_Ioo.2 hab
  have hcl : closure (Ioo (min 0 t) (max 0 t)) = uIcc 0 t := closure_Ioo hab.ne
  have hc : Continuous fun u => Φ u y :=
    hΦ.continuous.comp (continuous_id.prodMk continuous_const)
  have hc' : Continuous fun u => Ψ (u - m) (Φ m y) :=
    hΨ.continuous.comp ((continuous_id.sub continuous_const).prodMk continuous_const)
  have heq : EqOn (fun u => Φ u y) (fun u => Ψ (u - m) (Φ m y)) (uIcc 0 t) := by
    refine EqOn.of_subset_closure (fun u hu => eq_flow_Ioo hY hΨ (γ := fun u => Φ u y)
      (fun v hv => (((hΦ.isIntegralCurve y) v).hasMFDerivWithinAt).congr_mfderiv ?_) hm hu)
      hc.continuousOn hc'.continuousOn Ioo_subset_Icc_self hcl.ge
    exact congrArg (fun w : EuclideanSpace ℝ (Fin 3) => (1 : ℝ →L[ℝ] ℝ).smulRight w)
      (he v (Ioo_subset_Icc_self hv))
  have h0 : y = Ψ (-m) (Φ m y) := by simpa [hΦ.map_zero] using heq left_mem_uIcc
  rw [show Φ t y = Ψ (t - m) (Φ m y) from heq right_mem_uIcc, h0, ← hΨ.map_add, ← h0,
    sub_eq_add_neg]

namespace SheetTube

variable (T : SheetTube h φ)

omit [T2Space N] in
/-- An angle between those of the slopes `±3` is one of the tube. -/
theorem abs_arg_le {r : ℝ} (hw : slabAngle r 3 < T.width) {y : N}
    (ha : (φ y).arg ∈ Icc (slabAngle r (-3)) (slabAngle r 3)) : |(φ y).arg| ≤ T.width := by
  have hn := slabAngle_neg r 3
  exact abs_le.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩

end SheetTube

namespace BetweenData

variable {B : BetweenData h s φ}

omit [T2Space N] in
/-- A point of the side in the middle part has its angle between those of the slopes `±3`. -/
theorem arg_mem_of_mem_middle {r : ℝ} (hr : 0 < r) {x : N} (hx : 0 ≤ h x)
    (hm : x ∈ B.middle r) : (φ x).arg ∈ Icc (slabAngle r (-3)) (slabAngle r 3) := by
  obtain ⟨hre, hsl⟩ := hm
  set b := (φ x).arg
  have hb : |b| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
  have hφ : φ x = Complex.exp (b * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I (φ x)
    rw [(B.norm_eq_one x hx).self_of_nhds, Complex.ofReal_one, one_mul] at this
    exact this.symm
  set τ := 2 * Real.tan (b / 2) / r
  have hτ : slabAngle r τ = b := by
    rw [slabAngle, show r * τ / 2 = Real.tan (b / 2) by simp only [τ]; field_simp,
      Real.arctan_tan (by linarith [(abs_lt.1 hb).1, Real.pi_pos])
        (by linarith [(abs_lt.1 hb).2, Real.pi_pos])]
    ring
  rw [hφ, ← hτ, slope_exp τ hr.ne', abs_lt] at hsl
  rw [← hτ]
  exact ⟨((strictMono_slabAngle hr) hsl.1).le, ((strictMono_slabAngle hr) hsl.2).le⟩

namespace IsProduct

variable [CompactSpace N] {o : Manifold.Orientation (𝓡 3) N} {T : SheetTube h φ}
  {G : SheetFlow o h s φ} (hB : B.IsProduct T G.field) {r : ℝ} (hr : 0 < r) (hr3 : r ≤ 1 / 3)
  (hw : slabAngle r 3 < T.width) {F : SideFlow o h s}
  (hZ : ∀ y, 0 ≤ h y → (φ y).arg ∈ Icc (slabAngle r (-3)) (slabAngle r 3) →
    F.field y = B.field r y)
include hB hr hr3 hw hZ

/-- Over a time in which the orbit of the foot is in the open side the orbit of a point between
the outer slices is too, between them and over that of the foot. -/
theorem flow_between {ψ Θ : ℝ → N → N} (hψ : IsFlowOf ψ F.field) (hΘ : IsFlowOf Θ G.field) {y : N}
    (hy : 0 < h y) (ha : (φ y).arg ∈ Icc (slabAngle r (-3)) (slabAngle r 3)) {t : ℝ}
    (hfoot : ∀ u ∈ uIcc 0 t, 0 < h (Θ u (T.foot y))) :
    0 < h (ψ t y) ∧ (φ (ψ t y)).arg ∈ Icc (slabAngle r (-3)) (slabAngle r 3) ∧
      T.foot (ψ t y) = Θ t (T.foot y) := by
  obtain ⟨Φ, hΦ⟩ := exists_isFlowOf
    (show ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, B.field r x⟩ : TangentBundle (𝓡 3) N)
      from B.contMDiff_base.add_section (((SlabAngle.contDiff_speedShift hr.ne').contMDiff.comp
        B.contMDiff_map).smul_section B.contMDiff_across))
  have hn := slabAngle_neg r 3
  have hsmall : |r * 3 / 2| ≤ 1 / 2 := by rw [abs_of_pos (by positivity)]; linarith
  have hP := hB.isProductField G.contMDiff_field
    (show ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, B.field r x⟩ : TangentBundle (𝓡 3) N)
      from B.contMDiff_base.add_section (((SlabAngle.contDiff_speedShift hr.ne').contMDiff.comp
        B.contMDiff_map).smul_section B.contMDiff_across)) hr.ne' le_rfl (fun _ _ _ => rfl)
  have h := fun u (hu : u ∈ uIcc 0 t) => hP.orbit_of_foot hΦ hΘ (by linarith) hw
    (slabRate_slabAngle hr.ne' (by simpa [abs_div] using hsmall) (Or.inl rfl))
    (slabRate_slabAngle hr.ne' hsmall (Or.inr (Or.inr (Or.inr rfl))))
    hy ha (t := u) fun v hv => hfoot v (uIcc_subset_uIcc left_mem_uIcc hu hv)
  have he : Φ t y = ψ t y := flow_eq_of_field_eq F.contMDiff_field hΦ hψ fun u hu =>
    (hZ _ (h u hu).1.le (h u hu).2.1).symm
  simpa [he] using h t right_mem_uIcc

/-- If an orbit stays in the open side on one side of time and tends to a zero, then so does that
of the foot, to a saddle. -/
theorem exists_saddle_limit {ψ Θ : ℝ → N → N} (hψ : IsFlowOf ψ F.field) (hΘ : IsFlowOf Θ G.field)
    {y : N} (hy : 0 < h y) (ha : (φ y).arg ∈ Icc (slabAngle r (-3)) (slabAngle r 3)) (σ : ℝ)
    (hpos : ∀ v, 0 ≤ v → 0 < h (ψ (σ * v) y)) {p : N} (hp : 0 < h p) (hp0 : F.field p = 0)
    (hl : Tendsto (fun v => ψ (σ * v) y) atTop (𝓝 p)) :
    (∀ v, 0 ≤ v → 0 < h (Θ (σ * v) (T.foot y))) ∧
      ∃ z, Tendsto (fun v => Θ (σ * v) (T.foot y)) atTop (𝓝 (G.saddle z)) := by
  have hwid : ∀ {z : N}, (φ z).arg ∈ Icc (slabAngle r (-3)) (slabAngle r 3) →
      |(φ z).arg| ≤ T.width := fun {z} hz => T.abs_arg_le hw hz
  have hn := slabAngle_neg r 3
  have hfp : 0 < h (T.foot y) := (T.pos_foot_iff hy.le (hwid ha)).2 hy
  have hlim : ∀ {l : Filter ℝ} [l.NeBot] {q : N}, 0 < h q →
      Tendsto (fun v => ψ (σ * v) y) l (𝓝 q) →
      (∀ᶠ v in l, 0 ≤ h (ψ (σ * v) y) ∧
        (φ (ψ (σ * v) y)).arg ∈ Icc (slabAngle r (-3)) (slabAngle r 3) ∧
        T.foot (ψ (σ * v) y) = Θ (σ * v) (T.foot y)) →
      (φ q).arg ∈ Icc (slabAngle r (-3)) (slabAngle r 3) ∧ 0 < h (T.foot q) ∧
        Tendsto (fun v => Θ (σ * v) (T.foot y)) l (𝓝 (T.foot q)) := by
    intro l _ q hq hql hev
    have hqa := (T.mem_band_of_tendsto (by linarith) hw.le hql
      (hev.mono fun v hv => ⟨hv.1, hv.2.1⟩)).2
    have hft : Tendsto (fun v => Θ (σ * v) (T.foot y)) l (𝓝 (T.foot q)) :=
      (((T.contMDiffAt_foot hq.le (hwid hqa)).continuousAt.tendsto.comp hql).congr'
        (hev.mono fun v hv => hv.2.2))
    exact ⟨hqa, (T.pos_foot_iff hq.le (hwid hqa)).2 hq, hft⟩
  have hfl : ∀ v, 0 ≤ v → (∀ w ∈ Icc 0 v, 0 < h (Θ (σ * w) (T.foot y))) →
      0 ≤ h (ψ (σ * v) y) ∧
        (φ (ψ (σ * v) y)).arg ∈ Icc (slabAngle r (-3)) (slabAngle r 3) ∧
        T.foot (ψ (σ * v) y) = Θ (σ * v) (T.foot y) := fun v hv hw' => by
    obtain ⟨h1, h2, h3⟩ := hB.flow_between hr hr3 hw hZ hψ hΘ hy ha (t := σ * v) fun u hu => by
      obtain ⟨w, hwI, rfl⟩ : ∃ w ∈ Icc 0 v, σ * w = u := by
        have himg := intermediate_value_uIcc (a := (0 : ℝ)) (b := v) (f := fun w => σ * w)
          (by fun_prop) (by simpa using hu)
        rwa [uIcc_of_le hv] at himg
      exact hw' w hwI
    exact ⟨h1.le, h2, h3⟩
  have hfoot : ∀ v, 0 ≤ v → 0 < h (Θ (σ * v) (T.foot y)) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨b, hb, hbn⟩ := hcon
    have hc : Continuous fun v => Θ (σ * v) (T.foot y) :=
      hΘ.continuous.comp ((continuous_const.mul continuous_id).prodMk continuous_const)
    have hg : Continuous fun v => h (Θ (σ * v) (T.foot y)) :=
      B.contMDiff_height.continuous.comp hc
    have hb0 : 0 < b := hb.lt_of_ne fun e => by
      rw [← e, mul_zero, hΘ.map_zero] at hbn
      exact hbn.not_gt hfp
    obtain ⟨c, hc0, -, hcz, hbefore⟩ :=
      exists_first_zero hg (by simpa [hΘ.map_zero] using hfp) hb0 hbn
    have hev : ∀ᶠ v in 𝓝[<] c, 0 ≤ h (ψ (σ * v) y) ∧
        (φ (ψ (σ * v) y)).arg ∈ Icc (slabAngle r (-3)) (slabAngle r 3) ∧
        T.foot (ψ (σ * v) y) = Θ (σ * v) (T.foot y) := by
      filter_upwards [Ioo_mem_nhdsLT hc0] with v hv
      exact hfl v hv.1.le fun w hw' => hbefore w ⟨hw'.1, hw'.2.trans_lt hv.2⟩
    have hψc : Continuous fun v => ψ (σ * v) y :=
      hψ.continuous.comp ((continuous_const.mul continuous_id).prodMk continuous_const)
    obtain ⟨-, hq1, hq2⟩ := hlim (hpos c hc0.le)
      ((hψc.tendsto c).mono_left nhdsWithin_le_nhds) hev
    rw [tendsto_nhds_unique hq2 ((hc.tendsto c).mono_left nhdsWithin_le_nhds), hcz] at hq1
    exact hq1.false
  refine ⟨hfoot, ?_⟩
  obtain ⟨hpa, hp1, hft⟩ := hlim hp hl ((eventually_ge_atTop 0).mono fun v hv =>
    hfl v hv fun w hw' => hfoot w hw'.1)
  have hfd : G.field (T.foot p) = 0 := by
    rw [← (hB.rate_arg_foot (r := r) hp.le (hwid hpa)).2, ← hZ p hp.le hpa, hp0]
    exact (mfderiv (𝓡 3) (𝓡 3) T.foot p).map_zero
  have hrange : T.foot p ∈ range G.saddle := by
    by_contra hne
    have := G.increases _ hp1.le (T.foot_spec hp.le (hwid hpa)).2.1 hne
    rw [rateAlong, hfd] at this
    exact this.ne' (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G.height _).map_zero
  obtain ⟨z, hz⟩ := hrange
  exact ⟨z, hz ▸ hft⟩

variable (hh : Chartwise.IsCompactSide h) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
include hh hs

/-- Between the outer slices a point is regular exactly when its foot is. -/
theorem mem_regular_iff_foot {y : N} (hy : 0 < h y)
    (ha : (φ y).arg ∈ Icc (slabAngle r (-3)) (slabAngle r 3)) :
    y ∈ F.regular ↔ T.foot y ∈ G.regular := by
  obtain ⟨ψ, hψ⟩ := exists_isFlowOf F.contMDiff_field
  obtain ⟨Θ, hΘ⟩ := exists_isFlowOf G.contMDiff_field
  have hwid := T.abs_arg_le hw ha
  have hx1 : φ (T.foot y) = 1 := (T.foot_spec hy.le hwid).2.1
  constructor
  · intro hreg
    obtain ⟨a, b, ha0, hb0, hha, hhb⟩ := F.exists_exits hh hs hψ hreg
    refine ⟨⟨(T.pos_foot_iff hy.le hwid).2 hy, hx1⟩, fun hm => ?_⟩
    obtain ⟨z, hz | hz⟩ := mem_iUnion.1 hm
    · exact hha.not_gt (hB.flow_between hr hr3 hw hZ hψ hΘ hy ha fun u hu =>
        ((mem_unstableIn_iff G.contMDiff_field hΘ).1 hz).1 u
          (by rw [uIcc_of_ge ha0.le] at hu; exact hu.2)).1
    · exact hhb.not_gt (hB.flow_between hr hr3 hw hZ hψ hΘ hy ha fun u hu =>
        ((mem_stableIn_iff G.contMDiff_field hΘ).1 hz).1 u
          (by rw [uIcc_of_le hb0.le] at hu; exact hu.1)).1
  · intro hfoot
    have hno : ∀ p, 0 < h p → F.field p = 0 →
        y ∉ unstableIn h F.field p ∧ y ∉ stableIn h F.field p := fun p hp hp0 => by
      refine ⟨fun hm => ?_, fun hm => ?_⟩
      · obtain ⟨h1, h2⟩ := (mem_unstableIn_iff F.contMDiff_field hψ).1 hm
        obtain ⟨hpos, z, hz⟩ := hB.exists_saddle_limit hr hr3 hw hZ hψ hΘ hy ha (-1)
          (fun v hv => h1 _ (by linarith)) hp hp0
          (h2.comp (tendsto_neg_atTop_atBot.congr fun v => (neg_one_mul v).symm))
        refine hfoot.2 (mem_iUnion.2 ⟨z, Or.inl ((mem_unstableIn_iff G.contMDiff_field hΘ).2
          ⟨fun t ht => by simpa using hpos (-t) (neg_nonneg.2 ht), ?_⟩)⟩)
        simpa [Function.comp_def] using hz.comp tendsto_neg_atBot_atTop
      · obtain ⟨h1, h2⟩ := (mem_stableIn_iff F.contMDiff_field hψ).1 hm
        obtain ⟨hpos, z, hz⟩ := hB.exists_saddle_limit hr hr3 hw hZ hψ hΘ hy ha 1
          (fun v hv => h1 _ (by linarith)) hp hp0 (by simpa using h2)
        exact hfoot.2 (mem_iUnion.2 ⟨z, Or.inr ((mem_stableIn_iff G.contMDiff_field hΘ).2
          ⟨fun t ht => by simpa using hpos t ht, by simpa using hz⟩)⟩)
    have hzero : ∀ {p : N} {i : ℕ}, IsLinearZero F.field p i → F.field p = 0 := fun {p i} hp => by
      obtain ⟨χ, hc⟩ := hp.exists_chart
      have hd := hψ.isIntegralCurve p 0
      rw [show (fun t => ψ t p) = fun _ => p from
        funext fun t => hc.flow_center hψ F.contMDiff_field t] at hd
      have h1 := DFunLike.congr_fun
        (hasMFDerivAt_unique (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) p (0 : ℝ)) hd) (1 : ℝ)
      exact ((one_smul ℝ (F.field p)).symm.trans h1.symm)
    refine ⟨hy, ?_⟩
    rintro (hm | hm) <;> obtain ⟨k, hk | hk⟩ := mem_iUnion.1 hm
    · exact (hno _ (F.low_zero k).1 (hzero (F.low_zero k).2.1)).1 hk
    · exact (hno _ (F.low_zero k).1 (hzero (F.low_zero k).2.1)).2 hk
    · exact (hno _ (F.high_zero k).1 (hzero (F.high_zero k).2.1)).1 hk
    · exact (hno _ (F.high_zero k).1 (hzero (F.high_zero k).2.1)).2 hk

variable {S : Set N} (hS : ∀ x, 0 < h x → φ x = 1 → x ∈ S)
include hS

/-- A regular point between the outer slices is a forced zero. -/
theorem mem_forcedZero_of_arg {y : N} (hy : y ∈ F.regular)
    (ha : (φ y).arg ∈ Icc (slabAngle r (-3)) (slabAngle r 3)) : y ∈ F.forcedZero S := by
  have hwid : ∀ {z : N}, (φ z).arg ∈ Icc (slabAngle r (-3)) (slabAngle r 3) →
      |(φ z).arg| ≤ T.width := fun {z} hz => T.abs_arg_le hw hz
  have hxG := (hB.mem_regular_iff_foot hr hr3 hw hZ hh hs hy.1 ha).1 hy
  obtain ⟨⟨hx, hx1⟩, -⟩ := id hxG
  set x := T.foot y with hxdef
  have hfl : T.flow (φ y).arg x = y := (T.foot_spec hy.1.le (hwid ha)).2.2
  have hn := slabAngle_neg r 3
  have h3 : 0 ≤ slabAngle r 3 := by
    rw [slabAngle]
    exact mul_nonneg two_pos.le (Real.arctan_nonneg.2 (by positivity))
  have hsub : (fun v => T.flow v x) '' Icc (slabAngle r (-3)) (slabAngle r 3) ⊆ F.regular := by
    rintro _ ⟨v, hv, rfl⟩
    have hvw : |v| ≤ T.width := abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hva : (φ (T.flow v x)).arg = v := T.arg_flow hx.le hx1 hvw
    have hpos : 0 < h (T.flow v x) := by
      obtain ⟨-, h0, heq⟩ := T.segment x hx.le hx1 v hvw
      refine h0.lt_of_ne fun e => ?_
      exact hx.ne' ((heq (e ▸ T.depth_pos)).symm.trans e.symm)
    exact (hB.mem_regular_iff_foot hr hr3 hw hZ hh hs hpos (hva.symm ▸ hv)).2
      (by rw [T.foot_flow hx.le hx1 hvw]; exact hxG)
  refine ⟨hy, Or.inl ⟨x, ?_, hS x hx hx1⟩⟩
  exact (isPreconnected_Icc.image _
    (T.isFlow.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      ).subset_connectedComponentIn ⟨_, ha, hfl⟩ hsub
    ⟨0, ⟨by linarith, h3⟩, T.isFlow.map_zero x⟩

/-- The regular points of the middle part are forced zeros. -/
theorem middle_subset_forcedZero : B.middle r ∩ F.regular ⊆ F.forcedZero S := fun _ hy =>
  hB.mem_forcedZero_of_arg hr hr3 hw hZ hh hs hS hy.2 (arg_mem_of_mem_middle hr hy.2.1.le hy.1)

/-- An orbit from a zero of index one into one of index two that meets the middle part starts the
disc out of the first next to forced zeros. -/
theorem exists_outer_low {i j : Fin F.size}
    (hq : (F.connection i j ∩ B.middle r).Nonempty) :
    ∃ q ∈ unstableIn h F.field (F.low i), q ≠ F.low i ∧
      ∀ᶠ x in 𝓝[F.regular] q, x ∈ F.forcedZero S := by
  obtain ⟨ψ, hψ⟩ := exists_isFlowOf F.contMDiff_field
  obtain ⟨q, ⟨hu, hst⟩, hm⟩ := hq
  refine ⟨q, hu, fun e => ?_, ?_⟩
  · obtain ⟨-, hl⟩ := (mem_stableIn_iff F.contMDiff_field hψ).1 hst
    simp only [e, F.flow_low hψ i] at hl
    have := F.injective (a₁ := Sum.inl i) (a₂ := Sum.inr j)
      (tendsto_nhds_unique tendsto_const_nhds hl)
    simp at this
  · filter_upwards [nhdsWithin_le_nhds ((B.isOpen_middle hr.ne').mem_nhds hm),
      self_mem_nhdsWithin] with x h1 h2
    exact hB.middle_subset_forcedZero hr hr3 hw hZ hh hs hS ⟨h1, h2⟩

/-- An orbit from a zero of index one into one of index two that meets the middle part ends the
disc into the second next to forced zeros. -/
theorem exists_outer_high {i j : Fin F.size}
    (hq : (F.connection i j ∩ B.middle r).Nonempty) :
    ∃ q ∈ stableIn h F.field (F.high j), q ≠ F.high j ∧
      ∀ᶠ x in 𝓝[F.regular] q, x ∈ F.forcedZero S := by
  obtain ⟨ψ, hψ⟩ := exists_isFlowOf F.contMDiff_field
  obtain ⟨q, ⟨hu, hst⟩, hm⟩ := hq
  refine ⟨q, hst, fun e => ?_, ?_⟩
  · obtain ⟨-, hl⟩ := (mem_unstableIn_iff F.contMDiff_field hψ).1 hu
    simp only [e, F.flow_high hψ j] at hl
    have := F.injective (a₁ := Sum.inr j) (a₂ := Sum.inl i)
      (tendsto_nhds_unique tendsto_const_nhds hl)
    simp at this
  · filter_upwards [nhdsWithin_le_nhds ((B.isOpen_middle hr.ne').mem_nhds hm),
      self_mem_nhdsWithin] with x h1 h2
    exact hB.middle_subset_forcedZero hr hr3 hw hZ hh hs hS ⟨h1, h2⟩

end IsProduct

end BetweenData

end Canon.Sutured

end
