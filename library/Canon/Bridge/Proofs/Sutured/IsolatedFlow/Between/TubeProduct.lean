/-
Fields that are products in a tube about a sheet, and their orbits there.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.ScalarOrbit
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Tube
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Orbits
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Reverse

/-!
# Products in a tube

In a tube about a sheet a field may move the angle by a speed of the angle alone and the foot by
a field of the sheet.  An orbit in the open side that starts in a band of angles at whose ends the
speed does not point out stays in the band, over the orbit of its foot.  So over a zero of the
sheet's field, where the speed points away from a zero of it, the set out of the point there is
the band between the neighbouring zeros over the set out of the zero of the
sheet, and where it points towards the zero it is the single angle over that set.

## Main definitions

* `Canon.Sutured.SheetTube.IsProductField`, `Canon.Sutured.SheetTube.over`

## Main results

* `Canon.Sutured.SheetTube.IsProductField.orbit_mem`,
  `Canon.Sutured.SheetTube.IsProductField.orbit_of_foot`
* `Canon.Sutured.SheetTube.IsProductField.mem_unstableIn_of_repelling`
* `Canon.Sutured.SheetTube.IsProductField.of_mem_unstableIn_repelling`
* `Canon.Sutured.SheetTube.IsProductField.unstableIn_eq_of_repelling`
* `Canon.Sutured.SheetTube.IsProductField.unstableIn_eq_of_attracting`
* `Canon.Sutured.SheetTube.IsProductField.limit_of_mem_unstableIn`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {h : N → ℝ} {φ : N → ℂ}

/-- Where a flow rests the field is zero. -/
theorem field_eq_zero_of_rest {X : N → EuclideanSpace ℝ (Fin 3)} {Φ : ℝ → N → N}
    (hΦ : IsFlowOf Φ X) {p : N} (hp : ∀ t, Φ t p = p) : X p = 0 := by
  have h0 := hΦ.isIntegralCurve p 0
  have e : (fun t => Φ t p) = fun _ => p := funext hp
  rw [e] at h0
  have h1 := DFunLike.congr_fun (hasMFDerivAt_unique h0 (hasMFDerivAt_const p (0 : ℝ))) (1 : ℝ)
  exact (one_smul ℝ (X p)).symm.trans h1

/-- A flow rests at the limit of an orbit. -/
theorem rest_of_tendsto [T2Space N] {X : N → EuclideanSpace ℝ (Fin 3)} {Φ : ℝ → N → N}
    (hΦ : IsFlowOf Φ X) {x w : N} (hw : Tendsto (fun t => Φ t x) atBot (𝓝 w)) (u : ℝ) :
    Φ u w = w := by
  refine tendsto_nhds_unique (((hΦ.continuous.comp (continuous_const.prodMk continuous_id)).tendsto
    w).comp hw) ((hw.comp (tendsto_atBot_add_const_left _ u tendsto_id)).congr fun t => ?_)
  exact hΦ.map_add u t x

namespace SheetTube

variable (T : SheetTube h φ)

/-- The points of the open side over `A` with angle in `I`. -/
def over (I : Set ℝ) (A : Set N) : Set N := {y | 0 < h y ∧ (φ y).arg ∈ I ∧ T.foot y ∈ A}

/-- Where `|arg| ≤ b` in the tube the field `Z` moves the angle by `F` and the foot by `X`. -/
structure IsProductField (Z X : N → EuclideanSpace ℝ (Fin 3)) (F : ℝ → ℝ) (b : ℝ) : Prop where
  contMDiff_field : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 3) N)
  contMDiff_sheet : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N)
  contDiff_speed : ContDiff ℝ ∞ F
  le_width : b ≤ T.width
  rate_arg : ∀ y, 0 ≤ h y → |(φ y).arg| ≤ b → rateAlong Z (fun z => (φ z).arg) y = F (φ y).arg
  mfderiv_foot : ∀ y, 0 ≤ h y → |(φ y).arg| ≤ b →
    mfderiv (𝓡 3) (𝓡 3) T.foot y (Z y) = X (T.foot y)

theorem contMDiffAt_arg {y : N} (hy : 0 ≤ h y) (ha : |(φ y).arg| ≤ T.width) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun z => (φ z).arg) y :=
  T.contMDiffOn_arg.contMDiffAt (T.isOpen_domain.mem_nhds (T.cover y hy ha).1)

theorem contMDiffAt_foot {y : N} (hy : 0 ≤ h y) (ha : |(φ y).arg| ≤ T.width) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ T.foot y :=
  (T.isFlow.contMDiff.comp_contMDiffOn
    (T.contMDiffOn_arg.neg.prodMk contMDiffOn_id)).contMDiffAt
      (T.isOpen_domain.mem_nhds (T.cover y hy ha).1)

/-- A point of the tube is in the open side exactly if its foot is. -/
theorem pos_foot_iff {y : N} (hy : 0 ≤ h y) (ha : |(φ y).arg| ≤ T.width) :
    0 < h (T.foot y) ↔ 0 < h y := by
  obtain ⟨hx, hx1, hfl⟩ := T.foot_spec hy ha
  refine ⟨fun hf => hy.lt_of_ne fun e => ?_, fun hp => hx.lt_of_ne fun e => ?_⟩
  · have h1 := (T.segment _ hx hx1 _ ha).2.2
    rw [hfl, ← e] at h1
    exact hf.ne (h1 T.depth_pos)
  · set m := min (h y) (T.depth / 2) with hm
    have hm0 : 0 < m := lt_min hp (half_pos T.depth_pos)
    have hc : Continuous fun t => h (T.flow t (T.foot y)) :=
      T.contMDiff_height.continuous.comp
        (T.isFlow.continuous.comp (continuous_id.prodMk continuous_const))
    obtain ⟨u, hu, hum⟩ := intermediate_value_uIcc hc.continuousOn (a := 0) (b := (φ y).arg)
      (show m ∈ uIcc (h (T.flow 0 (T.foot y))) (h (T.flow (φ y).arg (T.foot y))) by
        rw [T.isFlow.map_zero, hfl, ← e]
        exact mem_uIcc.2 (Or.inl ⟨hm0.le, min_le_left _ _⟩))
    have hu' : |u| ≤ T.width := by
      rcases mem_uIcc.1 hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact abs_le.2 ⟨by linarith [abs_le.1 ha], by linarith [abs_le.1 ha]⟩
    have hum' : h (T.flow u (T.foot y)) = m := hum
    have h2 := (T.segment _ hx hx1 u hu').2.2
      (hum' ▸ lt_of_le_of_lt (min_le_right _ _) (half_lt_self T.depth_pos))
    rw [hum', ← e] at h2
    exact hm0.ne' h2

/-- A limit of points of the side with angles in a band inside the tube has its angle there. -/
theorem mem_band_of_tendsto [T2Space N] {ι : Type*} {l : Filter ι} [l.NeBot] {c : ι → N} {w : N}
    {α β : ℝ} (hα : -T.width ≤ α) (hβ : β ≤ T.width) (hw : Tendsto c l (𝓝 w))
    (hc : ∀ᶠ t in l, 0 ≤ h (c t) ∧ (φ (c t)).arg ∈ Icc α β) :
    0 ≤ h w ∧ (φ w).arg ∈ Icc α β := by
  have hin : φ w ∈ (fun a : ℝ => Complex.exp (a * Complex.I)) '' Icc α β := by
    refine (isCompact_Icc.image (by fun_prop)).isClosed.mem_of_tendsto
      ((T.contMDiff_map.continuous.tendsto w).comp hw) (hc.mono fun t ht => ⟨_, ht.2, ?_⟩)
    have ha : |(φ (c t)).arg| ≤ T.width :=
      abs_le.2 ⟨hα.trans ht.2.1, ht.2.2.trans hβ⟩
    obtain ⟨hx, hx1, hfl⟩ := T.foot_spec ht.1 ha
    show Complex.exp _ = φ (c t)
    rw [← T.map_flow hx hx1 ha, hfl]
  obtain ⟨a, ha, hae⟩ := hin
  refine ⟨(isClosed_le continuous_const T.contMDiff_height.continuous).mem_of_tendsto hw
    (hc.mono fun t ht => ht.1), ?_⟩
  rw [← hae]
  show (Complex.exp (a * Complex.I)).arg ∈ Icc α β
  rw [Complex.arg_exp_mul_I, (toIocMod_eq_self _).2]
  · exact ha
  · constructor <;> linarith [ha.1, ha.2, T.width_lt_one, Real.two_le_pi]

namespace IsProductField

variable {T} {Z X : N → EuclideanSpace ℝ (Fin 3)} {F : ℝ → ℝ} {b : ℝ}
  (hP : T.IsProductField Z X F b)

include hP

theorem abs_le_of_mem {α β a : ℝ} (hα : -b ≤ α) (hβ : β ≤ b) (ha : a ∈ Icc α β) :
    |a| ≤ b ∧ |a| ≤ T.width :=
  have h1 : |a| ≤ b := abs_le.2 ⟨hα.trans ha.1, ha.2.trans hβ⟩
  ⟨h1, h1.trans hP.le_width⟩

/-- The opposite field is the product of the opposite speed and field. -/
theorem neg : T.IsProductField (fun y => -Z y) (fun y => -X y) (fun a => -F a) b where
  contMDiff_field := fun x => by
    have := (hP.contMDiff_field x).neg_section
    exact this
  contMDiff_sheet := fun x => (hP.contMDiff_sheet x).neg_section
  contDiff_speed := hP.contDiff_speed.neg
  le_width := hP.le_width
  rate_arg y hy ha := by
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z).arg) y
    show L (-Z y) = -F (φ y).arg
    rw [map_neg, ← hP.rate_arg y hy ha]
    rfl
  mfderiv_foot y hy ha := by
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) T.foot y
    show L (-Z y) = -X (T.foot y)
    rw [map_neg, ← hP.mfderiv_foot y hy ha]
    rfl

variable [T2Space N] {ψ Θ : ℝ → N → N} (hψ : IsFlowOf ψ Z) (hΘ : IsFlowOf Θ X)

include hψ

omit [T2Space N] in
/-- Along an orbit in the tube the angle solves the equation of the speed. -/
theorem hasDerivAt_arg {y : N} {t : ℝ} (hy : 0 ≤ h (ψ t y)) (ha : |(φ (ψ t y)).arg| ≤ b) :
    HasDerivAt (fun u => (φ (ψ u y)).arg) (F (φ (ψ t y)).arg) t :=
  hasDerivAt_map_curve (G := fun z => (φ z).arg) (hψ.isIntegralCurve y)
    ((T.contMDiffAt_arg hy (ha.trans hP.le_width)).mdifferentiableAt (by simp))
    (hP.rate_arg _ hy ha)

include hΘ

/-- Along an orbit in the tube the foot follows the field of the sheet. -/
theorem foot_orbit {y : N} {a c : ℝ}
    (hmem : ∀ t ∈ Icc a c, 0 ≤ h (ψ t y) ∧ |(φ (ψ t y)).arg| ≤ b) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a c) (ht : t ∈ Icc a c) :
    T.foot (ψ t y) = Θ (t - t₀) (T.foot (ψ t₀ y)) := by
  have hd : ∀ u ∈ Icc a c, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun u => T.foot (ψ u y)) u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X (T.foot (ψ u y)))) := fun u hu => by
    obtain ⟨hy0, ha0⟩ := hmem u hu
    refine (((T.contMDiffAt_foot hy0 (ha0.trans hP.le_width)).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp u (hψ.isIntegralCurve y u)).congr_mfderiv ?_
    ext
    show mfderiv (𝓡 3) (𝓡 3) T.foot (ψ u y) ((1 : ℝ) • Z (ψ u y)) =
      (1 : ℝ) • X (T.foot (ψ u y))
    rw [one_smul, one_smul, hP.mfderiv_foot _ hy0 ha0]
  rcases (ht₀.1.trans ht₀.2).eq_or_lt with hab | hab
  · have e1 : t₀ = t := by linarith [ht.1, ht.2, ht₀.1, ht₀.2]
    rw [e1, sub_self, hΘ.map_zero]
  set g := fun u => T.foot (ψ u y)
  have hcont : ContinuousOn g (Icc a c) := fun u hu => (hd u hu).continuousAt.continuousWithinAt
  obtain ⟨m, hm⟩ : (Ioo a c).Nonempty := nonempty_Ioo.2 hab
  have hΘc : ∀ z, Continuous fun u => Θ u z := fun z =>
    hΘ.continuous.comp (continuous_id.prodMk continuous_const)
  have heq : EqOn g (fun u => Θ (u - m) (g m)) (Icc a c) :=
    EqOn.of_subset_closure (fun u hu => eq_flow_Ioo hP.contMDiff_sheet hΘ
      (fun v hv => (hd v (Ioo_subset_Icc_self hv)).hasMFDerivWithinAt) hm hu) hcont
      ((hΘc _).comp (continuous_id.sub continuous_const)).continuousOn Ioo_subset_Icc_self
      (closure_Ioo hab.ne).ge
  show g t = Θ (t - t₀) (g t₀)
  rw [heq ht, heq ht₀]
  show Θ (t - m) (g m) = Θ (t - t₀) (Θ (t₀ - m) (g m))
  rw [← hΘ.map_add]
  congr 1
  ring

/-- An orbit that starts in a band at whose ends the speed does not point out stays there, over
the orbit of its foot, as long as this keeps it in the open side. -/
theorem orbit_mem {α β : ℝ} (hαb : -b < α) (hβb : β < b) (hα : 0 ≤ F α) (hβ : F β ≤ 0) {y : N}
    (hy : 0 < h y) (ha : (φ y).arg ∈ Icc α β) {t : ℝ} (ht : 0 ≤ t)
    (hside : ∀ u ∈ Icc 0 t, 0 ≤ h (ψ u y) → (φ (ψ u y)).arg ∈ Icc α β →
      T.foot (ψ u y) = Θ u (T.foot y) → 0 < h (ψ u y)) :
    0 < h (ψ t y) ∧ (φ (ψ t y)).arg ∈ Icc α β ∧ T.foot (ψ t y) = Θ t (T.foot y) := by
  have hcψ : Continuous fun u => ψ u y :=
    hψ.continuous.comp (continuous_id.prodMk continuous_const)
  set P : ℝ → Prop := fun u =>
    0 < h (ψ u y) ∧ (φ (ψ u y)).arg ∈ Icc α β ∧ T.foot (ψ u y) = Θ u (T.foot y) with hPdef
  set s := {u : ℝ | P u} with hs
  have hsub : Icc 0 t ⊆ s := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ?_ ?_
    · refine isClosed_of_closure_subset fun u hu => ?_
      have huI : u ∈ Icc (0 : ℝ) t :=
        isClosed_Icc.closure_subset (closure_mono inter_subset_right hu)
      have : (𝓝[s ∩ Icc 0 t] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hu
      have hev : ∀ᶠ v in 𝓝[s ∩ Icc 0 t] u, v ∈ s :=
        eventually_nhdsWithin_of_forall fun v hv => hv.1
      have hlimψ : Tendsto (fun v => ψ v y) (𝓝[s ∩ Icc 0 t] u) (𝓝 (ψ u y)) :=
        (hcψ.tendsto u).mono_left nhdsWithin_le_nhds
      obtain ⟨hge, hband⟩ := T.mem_band_of_tendsto (by linarith [hP.le_width])
        (hβb.le.trans hP.le_width) hlimψ (hev.mono fun v hv => ⟨hv.1.le, hv.2.1⟩)
      have hfu : T.foot (ψ u y) = Θ u (T.foot y) := by
        have hc1 : Tendsto (fun v => T.foot (ψ v y)) (𝓝[s ∩ Icc 0 t] u) (𝓝 (T.foot (ψ u y))) :=
          (T.contMDiffAt_foot hge
            (hP.abs_le_of_mem hαb.le hβb.le hband).2).continuousAt.tendsto.comp hlimψ
        have hc2 : Continuous fun v => Θ v (T.foot y) :=
          hΘ.continuous.comp (continuous_id.prodMk continuous_const)
        exact tendsto_nhds_unique hc1 (((hc2.tendsto u).mono_left nhdsWithin_le_nhds).congr'
          (hev.mono fun v hv => hv.2.2.symm))
      exact ⟨⟨hside u huI hge hband hfu, hband, hfu⟩, huI⟩
    · show P 0
      refine ⟨?_, ?_, ?_⟩ <;> rw [hψ.map_zero]
      exacts [hy, ha, (hΘ.map_zero _).symm]
    · rintro u ⟨⟨hu1, hu2, hu3⟩, huI⟩
      have hau := hP.abs_le_of_mem hαb.le hβb.le hu2
      have harg : ContinuousAt (fun v => (φ (ψ v y)).arg) u :=
        (hP.hasDerivAt_arg hψ hu1.le hau.1).continuousAt
      have h1 : ∀ᶠ v in 𝓝 u, 0 < h (ψ v y) :=
        (isOpen_lt continuous_const (T.contMDiff_height.continuous.comp hcψ)).mem_nhds hu1
      have hev : ∀ᶠ v in 𝓝 u, 0 < h (ψ v y) ∧ |(φ (ψ v y)).arg| < b :=
        h1.and (harg.abs.eventually_lt_const
          (abs_lt.2 ⟨by linarith [hu2.1], by linarith [hu2.2]⟩))
      obtain ⟨δ, hδ, hδP⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hev
      refine Filter.mem_of_superset (Icc_mem_nhdsGT (lt_add_of_pos_right u hδ)) fun v hv => ?_
      have hball : ∀ w ∈ Icc u (u + δ), w ∈ Metric.closedBall u δ := fun w hw => by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        constructor <;> linarith [hw.1, hw.2]
      have hseg : ∀ w ∈ Icc u (u + δ), 0 ≤ h (ψ w y) ∧ |(φ (ψ w y)).arg| ≤ b := fun w hw =>
        ⟨(hδP (hball w hw)).1.le, (hδP (hball w hw)).2.le⟩
      refine ⟨(hδP (hball v hv)).1, mem_Icc_of_hasDerivAt_comp hP.contDiff_speed
        (fun w hw => hP.hasDerivAt_arg hψ (hseg w hw).1 (hseg w hw).2) hα hβ hu2 v hv, ?_⟩
      rw [hP.foot_orbit hψ hΘ hseg (left_mem_Icc.2 (by linarith)) hv, hu3, ← hΘ.map_add,
        sub_add_cancel]
  exact hsub (right_mem_Icc.2 ht)

/-- Backwards an orbit stays over the backward orbit of its foot, if this stays in the open side
and at the ends of the band the speed points out or vanishes. -/
theorem past_of_foot {α β : ℝ} (hαb : -b < α) (hβb : β < b) (hα : F α ≤ 0) (hβ : 0 ≤ F β) {y : N}
    (hy : 0 < h y) (ha : (φ y).arg ∈ Icc α β) (hfoot : ∀ t ≤ 0, 0 < h (Θ t (T.foot y))) {t : ℝ}
    (ht : t ≤ 0) :
    0 < h (ψ t y) ∧ (φ (ψ t y)).arg ∈ Icc α β ∧ T.foot (ψ t y) = Θ t (T.foot y) := by
  simpa using hP.neg.orbit_mem hψ.reverse hΘ.reverse hαb hβb (neg_nonneg.2 hα) (neg_nonpos.2 hβ)
    hy ha (neg_nonneg.2 ht) fun u hu hge hband hf =>
      (T.pos_foot_iff hge (hP.abs_le_of_mem hαb.le hβb.le hband).2).1
        (hf ▸ hfoot (-u) (neg_nonpos.2 hu.1))

/-- Backwards an orbit in the open side stays in the band, over the backward orbit of its foot. -/
theorem past_of_pos {α β : ℝ} (hαb : -b < α) (hβb : β < b) (hα : F α ≤ 0) (hβ : 0 ≤ F β) {y : N}
    (hy : ∀ t ≤ 0, 0 < h (ψ t y)) (ha : (φ y).arg ∈ Icc α β) {t : ℝ} (ht : t ≤ 0) :
    (φ (ψ t y)).arg ∈ Icc α β ∧ T.foot (ψ t y) = Θ t (T.foot y) ∧ 0 < h (Θ t (T.foot y)) := by
  have h0 : 0 < h y := by simpa [hψ.map_zero] using hy 0 le_rfl
  obtain ⟨-, h2, h3⟩ : 0 < h (ψ t y) ∧ (φ (ψ t y)).arg ∈ Icc α β ∧
      T.foot (ψ t y) = Θ t (T.foot y) := by
    simpa using hP.neg.orbit_mem hψ.reverse hΘ.reverse hαb hβb (neg_nonneg.2 hα)
      (neg_nonpos.2 hβ) h0 ha (neg_nonneg.2 ht) fun u hu _ _ _ => hy (-u) (neg_nonpos.2 hu.1)
  exact ⟨h2, h3, h3 ▸ (T.pos_foot_iff (hy t ht).le (hP.abs_le_of_mem hαb.le hβb.le h2).2).2
    (hy t ht)⟩

/-- An orbit stays between two zeros of the speed, over the orbit of its foot, over a time in
which this is in the open side. -/
theorem orbit_of_foot {α β : ℝ} (hαb : -b < α) (hβb : β < b) (hα : F α = 0) (hβ : F β = 0) {y : N}
    (hy : 0 < h y) (ha : (φ y).arg ∈ Icc α β) {t : ℝ}
    (hfoot : ∀ u ∈ uIcc 0 t, 0 < h (Θ u (T.foot y))) :
    0 < h (ψ t y) ∧ (φ (ψ t y)).arg ∈ Icc α β ∧ T.foot (ψ t y) = Θ t (T.foot y) := by
  rcases le_total 0 t with ht | ht
  · exact hP.orbit_mem hψ hΘ hαb hβb hα.ge hβ.le hy ha ht fun u hu hge hband hf =>
      (T.pos_foot_iff hge (hP.abs_le_of_mem hαb.le hβb.le hband).2).1
        (hf ▸ hfoot u (uIcc_of_le ht ▸ hu))
  · simpa using hP.neg.orbit_mem hψ.reverse hΘ.reverse hαb hβb (neg_nonneg.2 hα.le)
      (neg_nonpos.2 hβ.ge) hy ha (neg_nonneg.2 ht) fun u hu hge hband hf =>
      (T.pos_foot_iff hge (hP.abs_le_of_mem hαb.le hβb.le hband).2).1
        (hf ▸ hfoot (-u) (by rw [uIcc_of_ge ht]; constructor <;> linarith [hu.1, hu.2]))

variable {x₀ : N} (hx₀ : 0 < h x₀) (hx₁ : φ x₀ = 1)

include hx₀ hx₁

omit hψ hΘ in
theorem flow_spec {m : ℝ} (hm : |m| ≤ b) :
    0 < h (T.flow m x₀) ∧ (φ (T.flow m x₀)).arg = m ∧ T.foot (T.flow m x₀) = x₀ := by
  have hm' := hm.trans hP.le_width
  refine ⟨(T.pos_foot_iff (T.segment x₀ hx₀.le hx₁ m hm').2.1 ?_).1 ?_,
    T.arg_flow hx₀.le hx₁ hm', T.foot_flow hx₀.le hx₁ hm'⟩
  · rwa [T.arg_flow hx₀.le hx₁ hm']
  · rwa [T.foot_flow hx₀.le hx₁ hm']

variable [CompactSpace N]

omit hψ hΘ hx₀ hx₁ in
/-- A point over the set out of `x₀` whose angle is in a band from which the speed points out,
on both sides of the zero `m`, is on the set out of the zero over `x₀` at `m`. -/
theorem mem_unstableIn_of_repelling {α m β : ℝ} (hαb : -b < α) (hβb : β < b) (hα : F α ≤ 0)
    (hβ : 0 ≤ F β) (hFm : F m = 0) (hneg : ∀ a ∈ Ioo α m, F a < 0) (hpos : ∀ a ∈ Ioo m β, 0 < F a)
    {y : N} (hy : y ∈ T.over (Ioo α β) (unstableIn h X x₀)) :
    y ∈ unstableIn h Z (T.flow m x₀) := by
  obtain ⟨ψ, hψ⟩ := exists_isFlowOf hP.contMDiff_field
  obtain ⟨Θ, hΘ⟩ := exists_isFlowOf hP.contMDiff_sheet
  obtain ⟨hy0, hya, hyf⟩ := hy
  obtain ⟨hΘ0, hΘl⟩ := (mem_unstableIn_iff hP.contMDiff_sheet hΘ).1 hyf
  have hpast := fun {t : ℝ} (ht : t ≤ 0) =>
    hP.past_of_foot hψ hΘ hαb hβb hα hβ hy0 (Ioo_subset_Icc_self hya) hΘ0 ht
  refine (mem_unstableIn_iff hP.contMDiff_field hψ).2 ⟨fun t ht => (hpast ht).1, ?_⟩
  have hd : ∀ t ≤ (0 : ℝ), HasDerivAt (fun u => (φ (ψ u y)).arg) (F (φ (ψ t y)).arg) t :=
    fun t ht => hP.hasDerivAt_arg hψ (hpast ht).1.le
      (hP.abs_le_of_mem hαb.le hβb.le (hpast ht).2.1).1
  have harg : Tendsto (fun t => (φ (ψ t y)).arg) atBot (𝓝 m) := by
    have e0 : (φ (ψ 0 y)).arg = (φ y).arg := by rw [hψ.map_zero]
    rcases lt_trichotomy (φ y).arg m with hlt | heq | hgt
    · have h1 := tendsto_atBot_of_hasDerivAt_comp (F := fun a => -F (-a))
        (f := fun t => -(φ (ψ t y)).arg) (a := -m) (b := -(φ y).arg) (T := 0)
        (hP.contDiff_speed.comp contDiff_neg).neg (fun t ht => by simpa using (hd t ht).fun_neg)
        (by simpa using hFm) (by simpa [e0] using hlt) fun a ha => neg_pos.2
          (hneg (-a) ⟨by linarith [ha.2, hya.1], by linarith [ha.1]⟩)
      simpa using h1.neg
    · refine tendsto_const_nhds.congr' ((eventually_le_atBot 0).mono fun t ht => ?_)
      exact (eq_const_of_hasDerivAt_comp hP.contDiff_speed (fun u hu => hd u hu.2) hFm
        (right_mem_Icc.2 ht) (e0.trans heq) t (left_mem_Icc.2 ht)).symm
    · exact tendsto_atBot_of_hasDerivAt_comp hP.contDiff_speed hd hFm (b := (φ y).arg)
        (by simpa [e0] using hgt) fun a ha => hpos a ⟨ha.1, ha.2.trans_lt hya.2⟩
  refine ((T.isFlow.continuous.tendsto (m, x₀)).comp (harg.prodMk_nhds hΘl)).congr'
    ((eventually_le_atBot 0).mono fun t ht => ?_)
  show T.flow (φ (ψ t y)).arg (Θ t (T.foot y)) = ψ t y
  rw [← (hpast ht).2.2]
  exact (T.foot_spec (hpast ht).1.le (hP.abs_le_of_mem hαb.le hβb.le (hpast ht).2.1).2).2.2

omit hψ hΘ in
/-- A point on the set out of the zero over `x₀` at `m` with angle in a band from which the speed
points out is over the set out of `x₀`, and its angle is no other zero of the speed. -/
theorem of_mem_unstableIn_repelling {α m β : ℝ} (hαb : -b < α) (hβb : β < b) (hα : F α ≤ 0)
    (hβ : 0 ≤ F β) (hm : |m| ≤ b) {y : N} (hy : y ∈ unstableIn h Z (T.flow m x₀))
    (ha : (φ y).arg ∈ Icc α β) :
    T.foot y ∈ unstableIn h X x₀ ∧ (F (φ y).arg = 0 → (φ y).arg = m) := by
  obtain ⟨ψ, hψ⟩ := exists_isFlowOf hP.contMDiff_field
  obtain ⟨Θ, hΘ⟩ := exists_isFlowOf hP.contMDiff_sheet
  obtain ⟨hy0, hyl⟩ := (mem_unstableIn_iff hP.contMDiff_field hψ).1 hy
  obtain ⟨hp0, hp1, hp2⟩ := hP.flow_spec hx₀ hx₁ hm
  have hpw : |(φ (T.flow m x₀)).arg| ≤ T.width := by rw [hp1]; exact hm.trans hP.le_width
  have hpast := fun {t : ℝ} (ht : t ≤ 0) => hP.past_of_pos hψ hΘ hαb hβb hα hβ hy0 ha ht
  refine ⟨(mem_unstableIn_iff hP.contMDiff_sheet hΘ).2 ⟨fun t ht => (hpast ht).2.2, ?_⟩,
    fun hz => ?_⟩
  · have h1 := (T.contMDiffAt_foot hp0.le hpw).continuousAt.tendsto.comp hyl
    rw [hp2] at h1
    exact h1.congr' ((eventually_le_atBot 0).mono fun t ht => (hpast ht).2.1)
  · have h1 := (T.contMDiffAt_arg hp0.le hpw).continuousAt.tendsto.comp hyl
    rw [hp1] at h1
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h1
    refine (eventually_le_atBot 0).mono fun t ht => (eq_const_of_hasDerivAt_comp hP.contDiff_speed
      (fun u hu => hP.hasDerivAt_arg hψ (hy0 u hu.2).le
        (hP.abs_le_of_mem hαb.le hβb.le (hpast hu.2).1).1) hz (right_mem_Icc.2 ht)
      (by rw [hψ.map_zero]) t (left_mem_Icc.2 ht)).symm

omit hψ hΘ [CompactSpace N] in
/-- Next to a zero the backward orbit of a point out of it is in a band around its angle. -/
theorem eventually_mem_band {α m β : ℝ} (hαm : α < m) (hmβ : m < β) (hm : |m| ≤ b)
    (hψ : IsFlowOf ψ Z) {y : N} (hy : y ∈ unstableIn h Z (T.flow m x₀)) :
    ∀ᶠ t in atBot, (φ (ψ t y)).arg ∈ Ioo α β := by
  obtain ⟨hp0, hp1, -⟩ := hP.flow_spec hx₀ hx₁ hm
  have h1 := (T.contMDiffAt_arg hp0.le (by rw [hp1]; exact hm.trans hP.le_width)).continuousAt
  exact ((h1.tendsto.comp ((mem_unstableIn_iff hP.contMDiff_field hψ).1 hy).2)).eventually
    (by rw [hp1]; exact Ioo_mem_nhds hαm hmβ)

omit hψ hΘ in
/-- The set out of a zero between two others from which the speed points away is their band over
the set out of `x₀`. -/
theorem unstableIn_eq_of_repelling {α m β : ℝ} (hαb : -b < α) (hβb : β < b) (hαm : α < m)
    (hmβ : m < β) (hα : F α = 0) (hβ : F β = 0) (hFm : F m = 0)
    (hneg : ∀ a ∈ Ioo α m, F a < 0) (hpos : ∀ a ∈ Ioo m β, 0 < F a) :
    unstableIn h Z (T.flow m x₀) = T.over (Ioo α β) (unstableIn h X x₀) := by
  refine Subset.antisymm (fun y hy => ?_) fun y hy =>
    hP.mem_unstableIn_of_repelling hαb hβb hα.le hβ.ge hFm hneg hpos hy
  obtain ⟨ψ, hψ⟩ := exists_isFlowOf hP.contMDiff_field
  obtain ⟨Θ, hΘ⟩ := exists_isFlowOf hP.contMDiff_sheet
  have hm : |m| ≤ b := abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨hy0, -⟩ := (mem_unstableIn_iff hP.contMDiff_field hψ).1 hy
  obtain ⟨t, htI, ht⟩ := ((hP.eventually_mem_band hx₀ hx₁ hαm hmβ hm hψ hy).and
    (eventually_le_atBot 0)).exists
  have hband : (φ y).arg ∈ Icc α β := by
    have h1 := hP.orbit_mem hψ hΘ hαb hβb hα.ge hβ.le (hy0 t ht)
      (Ioo_subset_Icc_self htI) (neg_nonneg.2 ht) fun u hu _ _ _ => by
        rw [← hψ.map_add]; exact hy0 _ (by linarith [hu.2])
    rw [← hψ.map_add, neg_add_cancel, hψ.map_zero] at h1
    exact h1.2.1
  obtain ⟨h1, h2⟩ := hP.of_mem_unstableIn_repelling hx₀ hx₁ hαb hβb hα.le hβ.ge hm hy hband
  refine ⟨by simpa [hψ.map_zero] using hy0 0 le_rfl,
    ⟨hband.1.lt_of_ne fun e => ?_, hband.2.lt_of_ne fun e => ?_⟩, h1⟩
  · exact hαm.ne (e.trans (h2 (e ▸ hα)))
  · exact hmβ.ne (h2 (e.symm ▸ hβ) ▸ e)

omit hψ hΘ in
/-- The set out of a zero towards which the speed points is its angle over the set out of
`x₀`. -/
theorem unstableIn_eq_of_attracting {α m β : ℝ} (hαb : -b < α) (hβb : β < b) (hαm : α < m)
    (hmβ : m < β) (hFm : F m = 0) (hneg : ∀ a ∈ Ioo α m, 0 < F a)
    (hpos : ∀ a ∈ Ioo m β, F a < 0) :
    unstableIn h Z (T.flow m x₀) = T.over {m} (unstableIn h X x₀) := by
  obtain ⟨ψ, hψ⟩ := exists_isFlowOf hP.contMDiff_field
  obtain ⟨Θ, hΘ⟩ := exists_isFlowOf hP.contMDiff_sheet
  have hm : |m| ≤ b := abs_le.2 ⟨by linarith, by linarith⟩
  have hmb : -b < m ∧ m < b := ⟨hαb.trans hαm, hmβ.trans hβb⟩
  ext y
  constructor
  · intro hy
    obtain ⟨hy0, hyl⟩ := (mem_unstableIn_iff hP.contMDiff_field hψ).1 hy
    obtain ⟨t₀, ht₀⟩ := eventually_atBot.1
      ((hP.eventually_mem_band hx₀ hx₁ hαm hmβ hm hψ hy).and (eventually_le_atBot 0))
    have hd : ∀ t ≤ t₀, HasDerivAt (fun u => (φ (ψ u y)).arg) (F (φ (ψ t y)).arg) t :=
      fun t ht => hP.hasDerivAt_arg hψ (hy0 t (ht₀ t ht).2).le
        (hP.abs_le_of_mem hαb.le hβb.le (Ioo_subset_Icc_self (ht₀ t ht).1)).1
    obtain ⟨hp0, hp1, -⟩ := hP.flow_spec hx₀ hx₁ hm
    have hlim := (T.contMDiffAt_arg hp0.le
      (by rw [hp1]; exact hm.trans hP.le_width)).continuousAt.tendsto.comp hyl
    rw [hp1] at hlim
    have heq : (φ (ψ t₀ y)).arg = m := by
      by_contra hne
      have hI := (ht₀ t₀ le_rfl).1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · -- backwards the angle moves away downwards
        have hle : ∀ t ≤ t₀, (φ (ψ t y)).arg ≤ (φ (ψ t₀ y)).arg := fun t ht => by
          simpa using le_of_hasDerivAt_comp hP.contDiff_speed.neg
            (f := fun u => (φ (ψ (-u) y)).arg) (x := -t₀) (y := -t) (b := (φ (ψ t₀ y)).arg)
            (fun u hu => ((hd (-u) (by linarith [hu.1])).comp u (hasDerivAt_neg u)).congr_deriv
              (by simp)) (neg_nonpos.2 (hneg _ ⟨hI.1, hlt⟩).le) (by simp) (-t)
            ⟨neg_le_neg ht, le_rfl⟩
        exact (le_of_tendsto hlim ((eventually_le_atBot t₀).mono hle)).not_gt hlt
      · have hge : ∀ t ≤ t₀, (φ (ψ t₀ y)).arg ≤ (φ (ψ t y)).arg := fun t ht => by
          simpa using le_of_hasDerivAt_comp (hP.contDiff_speed.comp contDiff_neg)
            (f := fun u => -(φ (ψ (-u) y)).arg) (x := -t₀) (y := -t)
            (b := -(φ (ψ t₀ y)).arg)
            (fun u hu => (((hd (-u) (by linarith [hu.1])).comp u (hasDerivAt_neg u)).fun_neg
              ).congr_deriv (by simp))
            (by simpa using (hpos _ ⟨hgt, hI.2⟩).le) (by simp) (-t) ⟨neg_le_neg ht, le_rfl⟩
        exact (ge_of_tendsto hlim ((eventually_le_atBot t₀).mono hge)).not_gt hgt
    have h1 := hP.orbit_mem hψ hΘ hmb.1 hmb.2 hFm.ge hFm.le (hy0 t₀ (ht₀ t₀ le_rfl).2)
      (by rw [heq]; exact ⟨le_rfl, le_rfl⟩) (neg_nonneg.2 (ht₀ t₀ le_rfl).2) fun u hu _ _ _ => by
        rw [← hψ.map_add]; exact hy0 _ (by linarith [hu.2])
    rw [← hψ.map_add, neg_add_cancel, hψ.map_zero] at h1
    exact ⟨h1.1, le_antisymm h1.2.1.2 h1.2.1.1,
      (hP.of_mem_unstableIn_repelling hx₀ hx₁ hmb.1 hmb.2 hFm.le hFm.ge hm hy h1.2.1).1⟩
  · rintro ⟨hy0, rfl : (φ y).arg = m, hyf⟩
    obtain ⟨hΘ0, hΘl⟩ := (mem_unstableIn_iff hP.contMDiff_sheet hΘ).1 hyf
    have hpast := fun {t : ℝ} (ht : t ≤ 0) =>
      hP.past_of_foot hψ hΘ hmb.1 hmb.2 hFm.le hFm.ge hy0 ⟨le_rfl, le_rfl⟩ hΘ0 ht
    refine (mem_unstableIn_iff hP.contMDiff_field hψ).2 ⟨fun t ht => (hpast ht).1, ?_⟩
    refine ((T.isFlow.continuous.tendsto ((φ y).arg, x₀)).comp
      (tendsto_const_nhds.prodMk_nhds hΘl)).congr' ((eventually_le_atBot 0).mono fun t ht => ?_)
    show T.flow (φ y).arg (Θ t (T.foot y)) = ψ t y
    have h4 := (T.foot_spec (hpast ht).1.le (hP.abs_le_of_mem hmb.1.le hmb.2.le (hpast ht).2.1).2)
    rw [(hpast ht).2.2, le_antisymm (hpast ht).2.1.2 (hpast ht).2.1.1] at h4
    exact h4.2.2

omit hψ hΘ hx₀ hx₁ in
/-- A point in a band from which the speed points out that is on the set out of some point is
over the set out of that point's foot, which is a zero of the sheet's field, and the point is
over it at a zero of the speed. -/
theorem limit_of_mem_unstableIn {α β : ℝ} (hαb : -b < α) (hβb : β < b) (hα : F α ≤ 0)
    (hβ : 0 ≤ F β) {y w : N} (hy : y ∈ unstableIn h Z w) (ha : (φ y).arg ∈ Icc α β) :
    0 ≤ h w ∧ (φ w).arg ∈ Icc α β ∧ F (φ w).arg = 0 ∧ X (T.foot w) = 0 ∧
      T.flow (φ w).arg (T.foot w) = w ∧ T.foot y ∈ unstableIn h X (T.foot w) := by
  obtain ⟨ψ, hψ⟩ := exists_isFlowOf hP.contMDiff_field
  obtain ⟨Θ, hΘ⟩ := exists_isFlowOf hP.contMDiff_sheet
  obtain ⟨hy0, hyl⟩ := (mem_unstableIn_iff hP.contMDiff_field hψ).1 hy
  have hpast := fun {t : ℝ} (ht : t ≤ 0) => hP.past_of_pos hψ hΘ hαb hβb hα hβ hy0 ha ht
  obtain ⟨hw0, hwa⟩ := T.mem_band_of_tendsto (by linarith [hP.le_width])
    (hβb.le.trans hP.le_width) hyl ((eventually_le_atBot 0).mono fun t ht =>
      ⟨(hy0 t ht).le, (hpast ht).1⟩)
  obtain ⟨hb, hbw⟩ := hP.abs_le_of_mem hαb.le hβb.le hwa
  have hZw : Z w = 0 := field_eq_zero_of_rest hψ (rest_of_tendsto hψ hyl)
  refine ⟨hw0, hwa, ?_, ?_, (T.foot_spec hw0 hbw).2.2,
    (mem_unstableIn_iff hP.contMDiff_sheet hΘ).2 ⟨fun t ht => (hpast ht).2.2, ?_⟩⟩
  · rw [← hP.rate_arg w hw0 hb]
    show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z).arg) w (Z w) = 0
    rw [hZw]
    exact (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z).arg) w).map_zero
  · rw [← hP.mfderiv_foot w hw0 hb, hZw]
    exact (mfderiv (𝓡 3) (𝓡 3) T.foot w).map_zero
  · exact ((T.contMDiffAt_foot hw0 hbw).continuousAt.tendsto.comp hyl).congr'
      ((eventually_le_atBot 0).mono fun t ht => (hpast ht).2.1)

end IsProductField

end SheetTube

end Canon.Sutured
