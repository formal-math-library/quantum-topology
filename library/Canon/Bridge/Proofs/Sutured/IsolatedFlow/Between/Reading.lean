/-
The readings of the slab in a side flow that is the product next to the sheet.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Band
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SlabReading

/-!
# The readings of the slab

A side flow that agrees with the field between the edges in a band past the outer zeros of the
slab, with its middle and outer zeros over the saddles and all others off the band, has the
readings of the slab at the middle angle: the discs of the middle zeros are bands over those of
the saddles of the sheet, which joins no two of them, and the angle increases between them.

## Main results

* `Canon.Sutured.BetweenData.IsProduct.isSlabReading`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff
open Sutured

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {h s : N → ℝ} {φ : N → ℂ}

/-- A curve of a field on a closed interval is the orbit of its start. -/
theorem eq_flow_Icc {X : N → EuclideanSpace ℝ (Fin 3)} {ψ : ℝ → N → N}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N))
    (hψ : IsFlowOf ψ X) {γ : ℝ → N} {t : ℝ} (ht : 0 < t)
    (hγ : IsMIntegralCurveOn (I := 𝓡 3) γ (fun y => X y) (Icc 0 t)) {u : ℝ} (hu : u ∈ Icc 0 t) :
    γ u = ψ u (γ 0) := by
  obtain ⟨m, hm⟩ : (Ioo (0 : ℝ) t).Nonempty := nonempty_Ioo.2 ht
  have heq : EqOn γ (fun v => ψ (v - m) (γ m)) (Icc 0 t) :=
    EqOn.of_subset_closure (fun v hv => eq_flow_Ioo hX hψ (hγ.mono Ioo_subset_Icc_self) hm hv)
      hγ.continuousOn (hψ.continuous.comp
        ((continuous_id.sub continuous_const).prodMk continuous_const)).continuousOn
      Ioo_subset_Icc_self (closure_Ioo ht.ne).ge
  rw [heq hu, heq (left_mem_Icc.2 ht.le)]
  show ψ (u - m) (γ m) = ψ u (ψ (0 - m) (γ m))
  rw [← hψ.map_add]
  ring_nf

namespace BetweenData.IsProduct

variable [CompactSpace N] {o : Manifold.Orientation (𝓡 3) N}

/-- **The readings of the slab.**  A side flow with the field between the edges in a band past
the slab, with the slab's zeros over the saddles and the others off the band, has the readings of
the slab at the middle angle. -/
theorem isSlabReading {B : BetweenData h s φ} {T : SheetTube h φ} {G : SheetFlow o h s φ}
    (hB : B.IsProduct T G.field) {F : SideFlow o h s} {d : ℕ}
    {lo hi : SideFlow.SlabIndex d G.size ≃ Fin F.size} {r b : ℝ} (hr : 0 < r) (hr3 : 3 * r ≤ 1)
    (hab : slabAngle r 3 < b) (hb : b ≤ T.width)
    (hZ : ∀ y, 0 ≤ h y → |(φ y).arg| ≤ b → F.field y = B.field r y)
    (hlm : ∀ z, F.low (lo (SideFlow.mid z)) = T.flow (slabAngle r (-1)) (G.saddle z))
    (hlo : ∀ z, F.low (lo (SideFlow.outer z)) = T.flow (slabAngle r 3) (G.saddle z))
    (hlc : ∀ i, b < |(φ (F.low (lo (.inl i)))).arg|)
    (hhm : ∀ z, F.high (hi (SideFlow.mid z)) = T.flow (slabAngle r 1) (G.saddle z))
    (hho : ∀ z, F.high (hi (SideFlow.outer z)) = T.flow (slabAngle r (-3)) (G.saddle z))
    (hhc : ∀ j, b < |(φ (F.high (hi (.inl j)))).arg|) :
    F.IsSlabReading G lo hi (slabAngle r 1) := by
  set c := slabAngle r 1 with hcdef
  have hmono := strictMono_slabAngle hr
  have hc0 : 0 < c := (slabAngle_zero r).symm.trans_lt (hmono one_pos)
  have hc3 : c < slabAngle r 3 := hmono (by norm_num)
  have hm1 : slabAngle r (-1) = -c := slabAngle_neg r 1
  have hm3 : slabAngle r (-3) = -slabAngle r 3 := slabAngle_neg r 3
  have hcb : c < b := hc3.trans hab
  have hbpi : b < Real.pi :=
    (hb.trans T.width_lt_one.le).trans_lt (by linarith [Real.two_le_pi])
  have hzero : ∀ τ, τ = -3 ∨ τ = -1 ∨ τ = 1 ∨ τ = 3 → slabRate r (slabAngle r τ) = 0 :=
    fun τ hτ => slabRate_slabAngle hr.ne' (by
      rw [abs_div, abs_mul, abs_of_pos hr, abs_two]
      rcases hτ with e | e | e | e <;> subst e <;> norm_num <;> linarith) hτ
  have hzm : slabRate r (-c) = 0 := hm1 ▸ hzero (-1) (by simp)
  have hzp : slabRate r c = 0 := hzero 1 (by simp)
  have hpos0 : 0 < slabRate r 0 :=
    slabRate_pos hr hr3 (hm1.symm ▸ ⟨by linarith, hc0⟩)
  have hP := hB.isProductField G.contMDiff_field F.contMDiff_field hr.ne' hb hZ
  have hN := hP.neg
  -- the points over the saddles
  have hwid : ∀ τ, τ = -3 ∨ τ = -1 ∨ τ = 1 ∨ τ = 3 → |slabAngle r τ| ≤ T.width := by
    intro τ hτ
    rcases hτ with e | e | e | e <;> subst e <;> rw [abs_le] <;> constructor <;> linarith
  have hpt : ∀ τ, (τ = -3 ∨ τ = -1 ∨ τ = 1 ∨ τ = 3) → ∀ z,
      (φ (T.flow (slabAngle r τ) (G.saddle z))).arg = slabAngle r τ ∧
        T.foot (T.flow (slabAngle r τ) (G.saddle z)) = G.saddle z := fun τ hτ z =>
    ⟨T.arg_flow (G.saddle_mem z).1.le (G.saddle_mem z).2.1 (hwid τ hτ),
      T.foot_flow (G.saddle_mem z).1.le (G.saddle_mem z).2.1 (hwid τ hτ)⟩
  -- the zeros of index one and two in the band between the middle zeros
  have hlow : ∀ k, (φ (F.low (lo k))).arg ∈ Icc (-c) c →
      ∃ z, k = SideFlow.mid z ∧ (φ (F.low (lo k))).arg = -c ∧
        T.foot (F.low (lo k)) = G.saddle z := by
    intro k hk
    rcases k with i | z | z
    · exact absurd (abs_le.2 hk) (by linarith [hlc i])
    · refine ⟨z, rfl, ?_, ?_⟩ <;> rw [hlm z]
      exacts [((hpt (-1) (by simp) z).1).trans hm1, (hpt (-1) (by simp) z).2]
    · rw [show F.low (lo (Sum.inr (Sum.inr z))) = _ from hlo z, (hpt 3 (by simp) z).1] at hk
      linarith [hk.2]
  have hhigh : ∀ k, (φ (F.high (hi k))).arg ∈ Icc (-c) c →
      ∃ z, k = SideFlow.mid z ∧ (φ (F.high (hi k))).arg = c ∧
        T.foot (F.high (hi k)) = G.saddle z := by
    intro k hk
    rcases k with i | z | z
    · exact absurd (abs_le.2 hk) (by linarith [hhc i])
    · refine ⟨z, rfl, ?_, ?_⟩ <;> rw [hhm z]
      exacts [(hpt 1 (by simp) z).1, (hpt 1 (by simp) z).2]
    · rw [show F.high (hi (Sum.inr (Sum.inr z))) = _ from hho z, (hpt (-3) (by simp) z).1] at hk
      linarith [hk.1]
  -- points of the band on the discs of the zeros
  have hback : ∀ k x, x ∈ unstableIn h F.field (F.low (lo k)) →
      (φ x).arg ∈ Icc (-c) c → ∃ z, k = SideFlow.mid z ∧
        T.foot x ∈ unstableIn h G.field (G.saddle z) := by
    intro k x hx hxa
    obtain ⟨-, hw, -, -, -, hxf⟩ :=
      hP.limit_of_mem_unstableIn (by linarith) hcb hzm.le hzp.ge hx hxa
    obtain ⟨z, hk, -, hfoot⟩ := hlow k hw
    exact ⟨z, hk, hfoot ▸ hxf⟩
  have hforth : ∀ k x, x ∈ stableIn h F.field (F.high (hi k)) →
      (φ x).arg ∈ Icc (-c) c → ∃ z, k = SideFlow.mid z ∧
        T.foot x ∈ stableIn h G.field (G.saddle z) := by
    intro k x hx hxa
    rw [← unstableIn_neg] at hx
    obtain ⟨-, hw, -, -, -, hxf⟩ := hN.limit_of_mem_unstableIn (α := -c) (β := c) (by linarith)
      hcb (by simp [hzm]) (by simp [hzp]) hx hxa
    obtain ⟨z, hk, -, hfoot⟩ := hhigh k hw
    rw [unstableIn_neg, hfoot] at hxf
    exact ⟨z, hk, hxf⟩
  have hU : ∀ z, unstableIn h F.field (F.low (lo (SideFlow.mid z))) =
      T.over (Ioo (slabAngle r (-3)) c) (unstableIn h G.field (G.saddle z)) := fun z => by
    rw [hlm z, hm1]
    exact hP.unstableIn_eq_of_repelling (G.saddle_mem z).1 (G.saddle_mem z).2.1 (by linarith) hcb
      (by linarith) (by linarith) (hzero (-3) (by simp)) hzp hzm
      (fun a ha => slabRate_neg hr hr3 (Or.inl (hm1.symm ▸ ha)))
      fun a ha => slabRate_pos hr hr3 (hm1.symm ▸ ha)
  have hS : ∀ z, stableIn h F.field (F.high (hi (SideFlow.mid z))) =
      T.over (Ioo (-c) (slabAngle r 3)) (stableIn h G.field (G.saddle z)) := fun z => by
    rw [hhm z, ← unstableIn_neg, ← unstableIn_neg h G.field]
    exact hN.unstableIn_eq_of_repelling (α := -c) (m := c) (G.saddle_mem z).1 (G.saddle_mem z).2.1
      (by linarith) hab (by linarith) hc3 (by simp [hzm]) (by simp [hzero 3 (by simp)])
      (by simp [hzp]) (fun a ha => neg_neg_of_pos (slabRate_pos hr hr3 (hm1.symm ▸ ha)))
      fun a ha => neg_pos.2 (slabRate_neg hr hr3 (Or.inr ha))
  have harg0 : ∀ {x : N}, φ x = 1 → (φ x).arg = 0 := fun hx1 => by rw [hx1, Complex.arg_one]
  have hmemU : ∀ x, 0 < h x → φ x = 1 → ∀ k, x ∈ unstableIn h F.field (F.low (lo k)) ↔
      ∃ z, k = SideFlow.mid z ∧ x ∈ unstableIn h G.field (G.saddle z) := by
    refine fun x hx hx1 k => ⟨fun hk => ?_, ?_⟩
    · obtain ⟨z, h1, h2⟩ := hback k x hk (by rw [harg0 hx1]; constructor <;> linarith)
      exact ⟨z, h1, T.foot_of_eq_one hx1 ▸ h2⟩
    · rintro ⟨z, rfl, hz⟩
      rw [hU z]
      exact ⟨hx, by rw [harg0 hx1]; constructor <;> linarith,
        (T.foot_of_eq_one hx1).symm ▸ hz⟩
  have hmemS : ∀ x, 0 < h x → φ x = 1 → ∀ k, x ∈ stableIn h F.field (F.high (hi k)) ↔
      ∃ z, k = SideFlow.mid z ∧ x ∈ stableIn h G.field (G.saddle z) := by
    refine fun x hx hx1 k => ⟨fun hk => ?_, ?_⟩
    · obtain ⟨z, h1, h2⟩ := hforth k x hk (by rw [harg0 hx1]; constructor <;> linarith)
      exact ⟨z, h1, T.foot_of_eq_one hx1 ▸ h2⟩
    · rintro ⟨z, rfl, hz⟩
      rw [hS z]
      exact ⟨hx, by rw [harg0 hx1]; constructor <;> linarith,
        (T.foot_of_eq_one hx1).symm ▸ hz⟩
  have hnS : ∀ x, 0 < h x → φ x = 1 → ∀ i, x ∉ stableIn h F.field (F.low i) := by
    intro x _ hx1 i hi'
    obtain ⟨k, rfl⟩ := lo.surjective i
    rw [← unstableIn_neg] at hi'
    obtain ⟨-, hw, -⟩ := hN.limit_of_mem_unstableIn (α := 0) (β := c) (by linarith) hcb
      (neg_nonpos.2 hpos0.le) (by simp [hzp]) hi' (by rw [harg0 hx1]; exact ⟨le_rfl, hc0.le⟩)
    obtain ⟨z, -, harg, -⟩ := hlow k ⟨by linarith [hw.1], hw.2⟩
    linarith [hw.1]
  have hnU : ∀ x, 0 < h x → φ x = 1 → ∀ j, x ∉ unstableIn h F.field (F.high j) := by
    intro x _ hx1 j hj
    obtain ⟨k, rfl⟩ := hi.surjective j
    obtain ⟨-, hw, -⟩ := hP.limit_of_mem_unstableIn (α := -c) (β := 0) (by linarith)
      (by linarith) hzm.le hpos0.le hj (by rw [harg0 hx1]; exact ⟨by linarith, le_rfl⟩)
    obtain ⟨z, -, harg, -⟩ := hhigh k ⟨hw.1, by linarith [hw.2]⟩
    linarith [hw.2]
  refine
    { angle_mem := ⟨hc0, hcb.trans hbpi⟩
      notMem_upper := fun x _ hxc i hi' => ?_
      notMem_lower := fun x _ hxc j hj => ?_
      middle_iff := fun i j x hx => ?_
      rise := fun x hx hx1 => ?_
      once := fun γ t ht hγ hpos h0 h1 => ?_
      notMem_stableIn_low := hnS
      notMem_unstableIn_high := hnU
      regular_eq := ?_
      mem_unstableIn := hmemU
      mem_stableIn := hmemS }
  · have hxa := SheetTube.arg_of_map_eq ⟨by linarith, by linarith⟩ hxc
    obtain ⟨k, rfl⟩ := lo.surjective i
    obtain ⟨-, hw, -⟩ := hP.limit_of_mem_unstableIn (α := c) (β := c) (by linarith) hcb
      hzp.le hzp.ge hi' ⟨hxa.ge, hxa.le⟩
    obtain ⟨z, -, harg, -⟩ := hlow k ⟨by linarith [hw.1], hw.2⟩
    linarith [hw.1]
  · have hxa := SheetTube.arg_of_map_eq (φ := φ) (y := x) (β := -c) ⟨by linarith, by linarith⟩
      (by rw [hxc, Complex.ofReal_neg])
    obtain ⟨k, rfl⟩ := hi.surjective j
    rw [← unstableIn_neg] at hj
    obtain ⟨-, hw, -⟩ := hN.limit_of_mem_unstableIn (α := -c) (β := -c) (by linarith)
      (by linarith) (by simp [hzm]) (by simp [hzm]) hj ⟨hxa.ge, hxa.le⟩
    obtain ⟨z, -, harg, -⟩ := hhigh k ⟨hw.1, by linarith [hw.2]⟩
    linarith [hw.2]
  · have hx0 : 0 < h x := by
      obtain ⟨γ, -, hp, rfl, -⟩ := hx.1
      exact hp 0 self_mem_Iic
    have hre : (φ x).re = Real.cos |(φ x).arg| := by
      conv_lhs => rw [T.map_eq_exp hx0.le]
      rw [Complex.exp_ofReal_mul_I_re, Real.cos_abs]
    rw [hre, Real.strictAntiOn_cos.lt_iff_gt ⟨hc0.le, by linarith⟩
      ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩]
    constructor
    · intro ha
      obtain ⟨k, rfl⟩ := lo.surjective i
      obtain ⟨k', rfl⟩ := hi.surjective j
      obtain ⟨z, hk, hz⟩ := hback k x hx.1 (abs_le.1 ha.le)
      obtain ⟨z', hk', hz'⟩ := hforth k' x hx.2 (abs_le.1 ha.le)
      have hfx : T.foot x = G.saddle z := G.no_connection z z' _ ⟨hz, hz'⟩
        (T.foot_spec hx0.le (ha.le.trans (hcb.le.trans hb))).2.1
      obtain ⟨Θ, hΘ⟩ := exists_isFlowOf G.contMDiff_field
      obtain ⟨-, hl⟩ := (mem_stableIn_iff G.contMDiff_field hΘ).1 hz'
      rw [hfx] at hl
      have hzz : z = z' := G.injective (tendsto_nhds_unique
        (tendsto_const_nhds.congr fun t => (hΘ.eq_self_of_field_eq_zero G.contMDiff_field
          (G.saddle_mem z).2.2 t).symm) hl)
      exact ⟨z, by rw [hk], by rw [hk', hzz]⟩
    · rintro ⟨z, rfl, rfl⟩
      have h1 := (hU z ▸ hx.1).2.1
      have h2 := (hS z ▸ hx.2).2.1
      exact abs_lt.2 ⟨h2.1, h1.2⟩
  · rw [← rateAlong_arg_of_eq_one ((T.contMDiff_map x).mdifferentiableAt (by simp)) hx1,
      hP.rate_arg x hx.le (by rw [harg0 hx1, abs_zero]; linarith), harg0 hx1]
    exact hpos0
  · obtain ⟨ψ, hψ⟩ := exists_isFlowOf F.contMDiff_field
    obtain ⟨Θ, hΘ⟩ := exists_isFlowOf G.contMDiff_field
    have hγu := fun {u : ℝ} (hu : u ∈ Icc 0 t) => eq_flow_Icc F.contMDiff_field hψ ht hγ hu
    have hin : ∀ u ∈ Icc 0 t, 0 < h (ψ u (γ 0)) ∧ (φ (ψ u (γ 0))).arg ∈ Icc (-c) c := fun u hu =>
      have h2 := hP.orbit_mem hψ hΘ (α := -c) (β := c) (by linarith) hcb hzm.ge hzp.le
        (hpos 0 (left_mem_Icc.2 ht.le)) (by rw [harg0 h0]; constructor <;> linarith) hu.1
        fun v hv _ _ _ => hγu ⟨hv.1, hv.2.trans hu.2⟩ ▸ hpos v ⟨hv.1, hv.2.trans hu.2⟩
      ⟨h2.1, h2.2.1⟩
    have hd : ∀ u ∈ Icc 0 t,
        HasDerivAt (fun v => (φ (ψ v (γ 0))).arg) (slabRate r (φ (ψ u (γ 0))).arg) u :=
      fun u hu => hP.hasDerivAt_arg hψ (hin u hu).1.le
        (hP.abs_le_of_mem (by linarith) hcb.le (hin u hu).2).1
    have hstrict : ∀ u ∈ Icc 0 t, (φ (ψ u (γ 0))).arg ∈ Ioo (-c) c := by
      intro u hu
      have key : ∀ v : ℝ, slabRate r v = 0 → (φ (ψ u (γ 0))).arg = v → 0 = v := fun v hv hev => by
        have := eq_const_of_hasDerivAt_comp (contDiff_slabRate hr.ne')
          (fun w hw => hd w ⟨hw.1, hw.2.trans hu.2⟩) hv (right_mem_Icc.2 hu.1) hev 0
          (left_mem_Icc.2 hu.1)
        simpa [hψ.map_zero, h0] using this
      exact ⟨(hin u hu).2.1.lt_of_ne fun e => by linarith [key _ hzm e.symm],
        (hin u hu).2.2.lt_of_ne fun e => by linarith [key _ hzp e]⟩
    have hsm := strictMonoOn_of_deriv_pos (convex_Icc 0 t)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt) fun u hu => by
        rw [(hd u (interior_subset hu)).deriv]
        exact slabRate_pos hr hr3 (hm1.symm ▸ hstrict u (interior_subset hu))
    have := hsm (left_mem_Icc.2 ht.le) (right_mem_Icc.2 ht.le) ht
    simp only [← hγu (right_mem_Icc.2 ht.le), hψ.map_zero, h0, h1, Complex.arg_one,
      lt_self_iff_false] at this
  · ext x
    simp only [SheetFlow.regular, SideFlow.regular, Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq,
      mem_union, mem_iUnion, not_or, not_exists]
    constructor
    · rintro ⟨⟨hx, hx1⟩, hz⟩
      refine ⟨⟨hx, fun i => ⟨fun hi' => ?_, hnS x hx hx1 i⟩, fun j => ⟨hnU x hx hx1 j,
        fun hj => ?_⟩⟩, hx1⟩
      · obtain ⟨k, rfl⟩ := lo.surjective i
        obtain ⟨z, -, hzz⟩ := (hmemU x hx hx1 k).1 hi'
        exact (hz z).1 hzz
      · obtain ⟨k, rfl⟩ := hi.surjective j
        obtain ⟨z, -, hzz⟩ := (hmemS x hx hx1 k).1 hj
        exact (hz z).2 hzz
    · rintro ⟨⟨hx, hl, hh⟩, hx1⟩
      exact ⟨⟨hx, hx1⟩, fun z => ⟨fun hz => (hl _).1 ((hmemU x hx hx1 _).2 ⟨z, rfl, hz⟩),
        fun hz => (hh _).2 ((hmemS x hx hx1 _).2 ⟨z, rfl, hz⟩)⟩⟩

end BetweenData.IsProduct

end Canon.Sutured

end
