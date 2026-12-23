import Canon.Lemmas.ComplementaryLemmas.StateSurface.HalfPlaneChart
import Mathlib.Analysis.Complex.Basic

/-!
# Surfaces made of discs and bands

Closed discs in a space are joined by bands. A band is a strip `[-1, 1] × [0, 1]` whose two sides
over `-1` and `1` lie on the rims of the discs. The discs are disjoint, and so are the bands. The
set made of them is a surface with boundary, and its boundary consists of the free parts of the rims
and of the two other sides of the bands.

## Main definition

* `ComplementaryLemmas.StateSurface.DiscsAndBands F L`: the set `F` is made of discs and bands, with the
  free edge `L`.

## Main result

* `ComplementaryLemmas.StateSurface.DiscsAndBands.exists_edgeChart`: at each point of `F` there is a chart
  to the half plane which takes `L` to the edge of the half plane.
-/

open Set Filter Topology Metric
open scoped ComplexConjugate

noncomputable section

namespace ComplementaryLemmas.StateSurface

/-- The model of a band. -/
def strip : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc 0 1

/-- The set `F` is made of disjoint closed discs and of disjoint bands, which are glued to the rims
of the discs along their sides over `-1` and `1`. The closed set `L` is the free edge. -/
structure DiscsAndBands {X : Type*} [TopologicalSpace X] (F L : Set X) (m : ℕ) (ι : Type*) where
  /-- The discs. -/
  disc : Fin m → closedBall (0 : ℂ) 1 → X
  /-- The bands. -/
  band : ι → ℝ × ℝ → X
  /-- Each disc is parametrised continuously. -/
  continuous_disc : ∀ j, Continuous (disc j)
  /-- Each band is parametrised continuously. -/
  continuous_band : ∀ k, Continuous (band k)
  /-- The discs are embedded and disjoint. -/
  disc_inj : ∀ {i j z w}, disc i z = disc j w → i = j ∧ z = w
  /-- The bands are embedded and disjoint. -/
  band_inj : ∀ {k l p q}, p ∈ strip → q ∈ strip → band k p = band l q → k = l ∧ p = q
  /-- The set is the union of the discs and the bands. -/
  eq_union : F = (⋃ j, range (disc j)) ∪ ⋃ k, band k '' strip
  /-- The free edge is closed. -/
  isClosed : IsClosed L
  /-- A disc and a band meet in the rim of the disc and in the sides of the band. -/
  meet : ∀ {j z k p}, p ∈ strip → disc j z = band k p → ‖(z : ℂ)‖ = 1 ∧ (p.1 = 1 ∨ p.1 = -1)
  /-- The sides of a band over `-1` and `1` lie on discs. -/
  seam : ∀ k {p}, p ∈ strip → p.1 = 1 ∨ p.1 = -1 → ∃ j z, disc j z = band k p
  /-- The free edge meets the discs in their rims. -/
  norm_eq_one : ∀ {j} {z : closedBall (0 : ℂ) 1}, disc j z ∈ L → ‖(z : ℂ)‖ = 1
  /-- A point of a rim is on the free edge or on a band. -/
  rim : ∀ {j} {z : closedBall (0 : ℂ) 1}, ‖(z : ℂ)‖ = 1 →
    disc j z ∈ L ∨ ∃ k, ∃ p ∈ strip, disc j z = band k p
  /-- The free edge meets the bands in their other two sides. -/
  band_mem : ∀ {k p}, p ∈ strip → (band k p ∈ L ↔ p.2 = 0 ∨ p.2 = 1)

/-- At the point `p` the set `F` has a chart to the half plane with `L` for the edge. -/
def HasEdgeChart {X : Type*} [TopologicalSpace X] (F L : Set X) (p : X) : Prop :=
  ∃ (hp : p ∈ F) (e : OpenPartialHomeomorph F (EuclideanHalfSpace 2)), ⟨p, hp⟩ ∈ e.source ∧
    ∀ q ∈ e.source, (q : X) ∈ L ↔ (e q).1 0 = 0

/-- If a compact set of parameters contains a neighbourhood of all those of a point, then nearby
points have their parameters there. -/
theorem eventually_forall_mem {T X : Type*} [TopologicalSpace T] [TopologicalSpace X] [T2Space X]
    {τ : T → X} (hτ : Continuous τ) {S W : Set T} (hS : IsCompact S) {p₀ : X}
    (h : ∀ t ∈ S, τ t = p₀ → W ∈ 𝓝 t) : ∀ᶠ p in 𝓝 p₀, ∀ t ∈ S, τ t = p → t ∈ W := by
  have hc : IsClosed (τ '' (S \ interior W)) :=
    ((hS.diff isOpen_interior).image hτ).isClosed
  have h0 : p₀ ∉ τ '' (S \ interior W) := by
    rintro ⟨t, ⟨ht, hW⟩, e⟩
    exact hW (mem_interior_iff_mem_nhds.2 (h t ht e))
  filter_upwards [hc.isOpen_compl.mem_nhds h0] with p hp t ht e
  by_contra hW
  exact hp ⟨t, ⟨ht, fun h => hW (interior_subset h)⟩, e⟩

/-! ### Coordinates at the rim of a disc -/

/-- Coordinates of the disc near its boundary point `z₀`: the first one vanishes on the rim. -/
def rimCoord (z₀ z : ℂ) : ℝ × ℝ := (1 - ‖z‖ ^ 2, (z * conj z₀).im)

/-- The coordinates are continuous. -/
theorem continuous_rimCoord (z₀ : ℂ) : Continuous (rimCoord z₀) := by
  unfold rimCoord
  fun_prop

/-- The boundary point has the coordinates `(0, 0)`. -/
theorem rimCoord_self {z₀ : ℂ} (h : ‖z₀‖ = 1) : rimCoord z₀ z₀ = (0, 0) := by
  simp [rimCoord, Complex.mul_conj, h]

/-- Near the boundary point the coordinates determine the point. -/
theorem eq_of_rimCoord_eq {z₀ z w : ℂ} (h : ‖z₀‖ = 1) (hz : 1 / 2 ≤ (z * conj z₀).re)
    (hw : 1 / 2 ≤ (w * conj z₀).re) (he : rimCoord z₀ z = rimCoord z₀ w) : z = w := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
  simp only [rimCoord] at h1 h2
  have hn : ∀ x : ℂ, (x * conj z₀).re ^ 2 + (x * conj z₀).im ^ 2 = ‖x‖ ^ 2 := fun x => by
    rw [← mul_one (‖x‖), ← h, ← Complex.norm_conj z₀, ← norm_mul, Complex.sq_norm,
      Complex.normSq_apply]
    ring
  have h3 : (z * conj z₀).re = (w * conj z₀).re := by
    have := hn z
    have := hn w
    rw [← sq_eq_sq₀ (by linarith) (by linarith)]
    rw [h2] at *
    linarith
  have h0 : conj z₀ ≠ 0 := fun hc => by
    rw [← Complex.norm_conj, hc, norm_zero] at h
    exact zero_ne_one h
  exact mul_right_cancel₀ h0 (Complex.ext h3 h2)

/-- All small coordinates occur. -/
theorem eventually_exists_rimCoord {z₀ : ℂ} (h : ‖z₀‖ = 1) :
    ∀ᶠ v : ℝ × ℝ in 𝓝 (0, 0), 0 ≤ v.1 →
      ∃ z : ℂ, ‖z‖ ≤ 1 ∧ 1 / 2 ≤ (z * conj z₀).re ∧ rimCoord z₀ z = v := by
  have hc : Continuous fun v : ℝ × ℝ => v.1 + v.2 ^ 2 := by fun_prop
  filter_upwards [hc.continuousAt.eventually_lt continuousAt_const
    (show (0 : ℝ) + 0 ^ 2 < 3 / 4 by norm_num)] with v hv hv0
  set r := Real.sqrt (1 - v.1 - v.2 ^ 2) with hr
  have hr2 : r ^ 2 = 1 - v.1 - v.2 ^ 2 := Real.sq_sqrt (by linarith)
  have hz : (⟨r, v.2⟩ * z₀) * conj z₀ = (⟨r, v.2⟩ : ℂ) := by
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
    simp
  have hn : ‖(⟨r, v.2⟩ * z₀ : ℂ)‖ ^ 2 = 1 - v.1 := by
    rw [norm_mul, h, mul_one, Complex.sq_norm, Complex.normSq_mk]
    linarith
  refine ⟨⟨r, v.2⟩ * z₀, ?_, ?_, ?_⟩
  · rw [← sq_le_one_iff₀ (norm_nonneg _), hn]
    linarith
  · rw [hz]
    exact Real.le_sqrt_of_sq_le (by linarith)
  · rw [rimCoord, hn, hz]
    exact Prod.ext (by simp) rfl

/-! ### Functions on an interval and a corner of the plane -/

/-- An injective continuous function takes an interval round a point to a neighbourhood. -/
theorem image_mem_nhds_of_injOn {ψ : ℝ → ℝ} {a b u₀ : ℝ} (hψ : ContinuousOn ψ (Icc a b))
    (hi : InjOn ψ (Icc a b)) (h : u₀ ∈ Ioo a b) : ψ '' Icc a b ∈ 𝓝 (ψ u₀) := by
  have hab : a ≤ b := (h.1.trans h.2).le
  have h0 := Ioo_subset_Icc_self h
  rcases hψ.strictMonoOn_of_injOn_Icc' hab hi with hm | hm
  · exact mem_of_superset (Icc_mem_nhds (hm (left_mem_Icc.2 hab) h0 h.1)
      (hm h0 (right_mem_Icc.2 hab) h.2)) (intermediate_value_Icc hab hψ)
  · exact mem_of_superset (Icc_mem_nhds (hm h0 (right_mem_Icc.2 hab) h.2)
      (hm (left_mem_Icc.2 hab) h0 h.1)) (intermediate_value_Icc' hab hψ)

/-- An injective continuous function on an interval that vanishes at one end and is positive
somewhere is nonnegative. -/
theorem nonneg_of_injOn {ψ : ℝ → ℝ} {a b u₀ e : ℝ} (hψ : ContinuousOn ψ (Icc a b))
    (hi : InjOn ψ (Icc a b)) (hu₀ : u₀ ∈ Icc a b) (hend : u₀ = a ∨ u₀ = b) (h0 : ψ u₀ = 0)
    (he : e ∈ Icc a b) (hpos : 0 < ψ e) {u : ℝ} (hu : u ∈ Icc a b) : 0 ≤ ψ u := by
  by_contra hneg
  rw [not_le] at hneg
  have hsub : uIcc u e ⊆ Icc a b := uIcc_subset_Icc hu he
  obtain ⟨w, hw, hw0⟩ := intermediate_value_uIcc (hψ.mono hsub)
    (show (0 : ℝ) ∈ uIcc (ψ u) (ψ e) from mem_uIcc.2 (Or.inl ⟨hneg.le, hpos.le⟩))
  have hwu : w = u₀ := hi (hsub hw) hu₀ (hw0.trans h0.symm)
  have h1 : u ≠ u₀ := by rintro rfl; linarith
  have h2 : e ≠ u₀ := by rintro rfl; linarith
  rw [hwu, mem_uIcc] at hw
  rcases hend with rfl | rfl
  · rcases hw with hw | hw
    · exact h1 (le_antisymm hw.1 hu.1)
    · exact h2 (le_antisymm hw.1 he.1)
  · rcases hw with hw | hw
    · exact h2 (le_antisymm he.2 hw.2)
    · exact h1 (le_antisymm hu.2 hw.2)

/-- An injective continuous function on an interval that vanishes at one end has one sign, and
takes all small values of this sign. -/
theorem exists_sign {ψ : ℝ → ℝ} {a b u₀ : ℝ} (hab : a < b) (hψ : ContinuousOn ψ (Icc a b))
    (hi : InjOn ψ (Icc a b)) (hend : u₀ = a ∨ u₀ = b) (h0 : ψ u₀ = 0) :
    ∃ ε : ℝ, ε * ε = 1 ∧ (∀ u ∈ Icc a b, 0 ≤ ε * ψ u) ∧
      ∃ δ > 0, ∀ y, 0 ≤ ε * y → ε * y ≤ δ → y ∈ ψ '' Icc a b := by
  have hu₀ : u₀ ∈ Icc a b := by
    rcases hend with rfl | rfl
    exacts [left_mem_Icc.2 hab.le, right_mem_Icc.2 hab.le]
  obtain ⟨e, he, hne⟩ : ∃ e ∈ Icc a b, e ≠ u₀ := by
    rcases hend with rfl | rfl
    exacts [⟨b, right_mem_Icc.2 hab.le, hab.ne'⟩, ⟨a, left_mem_Icc.2 hab.le, hab.ne⟩]
  have hne0 : ψ e ≠ 0 := fun h => hne (hi he hu₀ (h.trans h0.symm))
  have hivt := intermediate_value_uIcc (hψ.mono (uIcc_subset_Icc hu₀ he))
  rw [h0] at hivt
  have hsub := image_mono (f := ψ) (uIcc_subset_Icc hu₀ he)
  rcases hne0.lt_or_gt with h | h
  · refine ⟨-1, by norm_num, fun u hu => ?_, -ψ e, neg_pos.2 h, fun y h1 h2 => hsub (hivt ?_)⟩
    · have := nonneg_of_injOn (ψ := fun u => -ψ u) hψ.neg
        (fun u hu v hv h => hi hu hv (neg_injective h)) hu₀ hend (by simp [h0]) he (neg_pos.2 h) hu
      linarith
    · exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
  · refine ⟨1, by norm_num, fun u hu => ?_, ψ e, h, fun y h1 h2 => hsub (hivt ?_)⟩
    · rw [one_mul]
      exact nonneg_of_injOn hψ hi hu₀ hend h0 he h hu
    · exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)

/-- A homeomorphism of the plane which takes three quadrants to a half plane. -/
def corner {ε : ℝ} (hε : ε * ε = 1) : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun w := (max w.1 (ε * w.2), w.1 - ε * w.2)
  invFun v := (v.1 + min v.2 0, ε * (v.1 - max v.2 0))
  left_inv w := by
    dsimp only
    rcases le_total w.1 (ε * w.2) with h | h
    · rw [max_eq_right h, min_eq_left (by linarith), max_eq_right (by linarith)]
      exact Prod.ext (by ring) (by linear_combination w.2 * hε)
    · rw [max_eq_left h, min_eq_right (by linarith), max_eq_left (by linarith)]
      exact Prod.ext (by ring) (by linear_combination w.2 * hε)
  right_inv v := by
    have h1 : ε * (ε * (v.1 - max v.2 0)) = v.1 - max v.2 0 := by
      rw [← mul_assoc, hε, one_mul]
    simp only [h1]
    rcases le_total v.2 0 with h | h
    · rw [min_eq_left h, max_eq_right h]
      exact Prod.ext (by rw [max_eq_right (by linarith)]; ring) (by ring)
    · rw [min_eq_right h, max_eq_left h]
      exact Prod.ext (by rw [max_eq_left (by linarith)]; ring) (by ring)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

namespace DiscsAndBands

variable {X ι : Type*} [TopologicalSpace X] {F L : Set X} {m : ℕ} (S : DiscsAndBands F L m ι)

/-- The strip is compact. -/
theorem isCompact_strip : IsCompact strip := isCompact_Icc.prod isCompact_Icc

include S

/-- The discs lie in the set. -/
theorem disc_mem_set (j : Fin m) (z : closedBall (0 : ℂ) 1) : S.disc j z ∈ F :=
  S.eq_union.ge (Or.inl (mem_iUnion.2 ⟨j, z, rfl⟩))

/-- The bands lie in the set. -/
theorem band_mem_set (k : ι) {p : ℝ × ℝ} (hp : p ∈ strip) : S.band k p ∈ F :=
  S.eq_union.ge (Or.inr (mem_iUnion.2 ⟨k, p, hp, rfl⟩))

variable [T2Space X]

/-- Nearby points have nearby parameters in the discs. -/
theorem eventually_disc {p₀ : X} (W : Fin m → Set (closedBall (0 : ℂ) 1))
    (h : ∀ j z, S.disc j z = p₀ → W j ∈ 𝓝 z) : ∀ᶠ p in 𝓝 p₀, ∀ j z, S.disc j z = p → z ∈ W j := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  rw [eventually_all]
  intro j
  filter_upwards [eventually_forall_mem (S.continuous_disc j) isCompact_univ
    fun z _ hz => h j z hz] with p hp z hz
  exact hp z (mem_univ z) hz

/-- Nearby points have nearby parameters in the bands. -/
theorem eventually_band [Finite ι] {p₀ : X} (W : ι → Set (ℝ × ℝ))
    (h : ∀ k, ∀ q ∈ strip, S.band k q = p₀ → W k ∈ 𝓝 q) :
    ∀ᶠ p in 𝓝 p₀, ∀ k, ∀ q ∈ strip, S.band k q = p → q ∈ W k := by
  rw [eventually_all]
  exact fun k => eventually_forall_mem (S.continuous_band k) isCompact_strip (h k)

/-- Inside a disc there are charts. -/
theorem hasEdgeChart_inner [Finite ι] (j : Fin m) {z₀ : closedBall (0 : ℂ) 1}
    (hz : ‖(z₀ : ℂ)‖ < 1) : HasEdgeChart F L (S.disc j z₀) := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine ⟨S.disc_mem_set j z₀, exists_halfPlane_chart (π := S.disc j)
    (γ := fun z => (2 + (z : ℂ).re, (z : ℂ).im)) (S.continuous_disc j) (by fun_prop)
    (S.disc_mem_set j) (fun z => ?_) (fun z w => ⟨fun h => ?_, fun h => ?_⟩) ?_ ?_ ?_⟩
  · have := (Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 z.2)
    show 0 ≤ 2 + (z : ℂ).re
    linarith [neg_le_of_abs_le this]
  · rw [(S.disc_inj h).2]
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    rw [Subtype.ext (Complex.ext (add_left_cancel h1) h2)]
  · filter_upwards [S.eventually_disc (p₀ := S.disc j z₀) (fun i => {_z | i = j})
      (fun i z h => by simp [(S.disc_inj h).1]), S.eventually_band (p₀ := S.disc j z₀) (fun _ => ∅)
      (fun k q hq h => absurd (S.meet hq h.symm).1 hz.ne)] with p hd hb hp
    rcases S.eq_union.le hp with h | h
    · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 h
      obtain rfl : i = j := hd i z rfl
      exact mem_range_self z
    · obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 h
      exact (hb k q hq rfl).elim
  · have hc : Continuous fun v : ℝ × ℝ => ‖(⟨v.1 - 2, v.2⟩ : ℂ)‖ := by
      have : Continuous fun v : ℝ × ℝ => ((v.1 - 2 : ℝ) : ℂ) + (v.2 : ℝ) * Complex.I := by fun_prop
      simpa only [← Complex.mk_eq_add_mul_I] using this.norm
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const
      (show ‖(⟨2 + (z₀ : ℂ).re - 2, (z₀ : ℂ).im⟩ : ℂ)‖ < 1 by simpa using hz)] with v hv _
    exact ⟨⟨_, mem_closedBall_zero_iff.2 hv.le⟩, Prod.ext (by simp) rfl⟩
  · have h0 : S.disc j z₀ ∉ L := fun h => hz.ne (S.norm_eq_one h)
    filter_upwards [S.isClosed.isOpen_compl.mem_nhds h0] with p hp z _
    refine iff_of_false hp ?_
    have := (Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 z.2)
    show 2 + (z : ℂ).re ≠ 0
    linarith [neg_le_of_abs_le this]

/-- At the free part of the rim of a disc there are charts. -/
theorem hasEdgeChart_rim [Finite ι] (j : Fin m) {z₀ : closedBall (0 : ℂ) 1}
    (hz : ‖(z₀ : ℂ)‖ = 1) (h0 : ∀ k, ∀ q ∈ strip, S.band k q ≠ S.disc j z₀) :
    HasEdgeChart F L (S.disc j z₀) := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  let Z : Set (closedBall (0 : ℂ) 1) := {z | 1 / 2 ≤ ((z : ℂ) * conj (z₀ : ℂ)).re}
  have hZ : IsClosed Z := isClosed_le continuous_const (by fun_prop)
  have : CompactSpace Z := isCompact_iff_compactSpace.1 hZ.isCompact
  have hre : 1 / 2 < ((z₀ : ℂ) * conj (z₀ : ℂ)).re := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hZ0 : Z ∈ 𝓝 z₀ := by
    filter_upwards [continuousAt_const.eventually_lt (Continuous.continuousAt (by fun_prop :
      Continuous fun z : closedBall (0 : ℂ) 1 => ((z : ℂ) * conj (z₀ : ℂ)).re)) hre] with z hz
    exact hz.le
  have hb := S.eventually_band (p₀ := S.disc j z₀) (fun _ => ∅) fun k q hq h => absurd h (h0 k q hq)
  have hle : ∀ z : closedBall (0 : ℂ) 1, 0 ≤ 1 - ‖(z : ℂ)‖ ^ 2 := fun z => by
    have := mem_closedBall_zero_iff.1 z.2
    nlinarith [norm_nonneg (z : ℂ)]
  refine ⟨S.disc_mem_set j z₀, exists_halfPlane_chart (π := fun z : Z => S.disc j z)
    (γ := fun z : Z => rimCoord z₀ (z : closedBall (0 : ℂ) 1))
    ((S.continuous_disc j).comp continuous_subtype_val)
    ((continuous_rimCoord _).comp (continuous_subtype_val.comp continuous_subtype_val))
    (fun z => S.disc_mem_set j z) (fun z => hle z)
    (fun z w => ⟨fun h => by rw [(S.disc_inj h).2], fun h => ?_⟩) (x₀ := ⟨z₀, hre.le⟩) ?_ ?_ ?_⟩
  · rw [Subtype.ext (eq_of_rimCoord_eq hz z.2 w.2 h)]
  · filter_upwards [S.eventually_disc (p₀ := S.disc j z₀) (fun i => {z | i = j ∧ z ∈ Z})
      (fun i z h => by
        obtain ⟨rfl, rfl⟩ := S.disc_inj h
        simpa using hZ0), hb] with p hd hb hp
    rcases S.eq_union.le hp with h | h
    · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 h
      obtain ⟨rfl, hz⟩ := hd i z rfl
      exact ⟨⟨z, hz⟩, rfl⟩
    · obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 h
      exact (hb k q hq rfl).elim
  · show ∀ᶠ v in 𝓝 (rimCoord z₀ z₀), _
    rw [rimCoord_self hz]
    filter_upwards [eventually_exists_rimCoord hz] with v hv hv0
    obtain ⟨z, h1, h2, h3⟩ := hv hv0
    exact ⟨⟨⟨z, mem_closedBall_zero_iff.2 h1⟩, h2⟩, h3⟩
  · filter_upwards [hb] with p hp z hpz
    have h1 : (rimCoord z₀ (z : closedBall (0 : ℂ) 1)).1 = 0 ↔
        ‖((z : closedBall (0 : ℂ) 1) : ℂ)‖ = 1 := by
      rw [rimCoord, sub_eq_zero, eq_comm, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
    rw [h1, ← hpz]
    refine ⟨S.norm_eq_one, fun h => (S.rim h).resolve_right ?_⟩
    rintro ⟨k, q, hq, h⟩
    exact hp k q hq (h.symm.trans hpz)

/-- Inside a band and at its free sides there are charts. -/
theorem hasEdgeChart_band [Finite ι] (k : ι) {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ strip)
    (h0 : ∀ j z, S.disc j z ≠ S.band k q₀) : HasEdgeChart F L (S.band k q₀) := by
  have : CompactSpace strip := isCompact_iff_compactSpace.1 isCompact_strip
  have hs : q₀.1 ∈ Ioo (-1 : ℝ) 1 := by
    refine ⟨hq₀.1.1.lt_of_ne fun h => ?_, hq₀.1.2.lt_of_ne fun h => ?_⟩
    · obtain ⟨j, z, h⟩ := S.seam k hq₀ (Or.inr h.symm)
      exact h0 j z h
    · obtain ⟨j, z, h⟩ := S.seam k hq₀ (Or.inl h)
      exact h0 j z h
  obtain ⟨f, hf, hinj, hmap, hsurj, h1, hzero⟩ : ∃ f : ℝ → ℝ, Continuous f ∧
      Function.Injective f ∧ (∀ u, f u ∈ Icc (0 : ℝ) 1 ↔ u ∈ Icc (0 : ℝ) 1) ∧
      Function.Surjective f ∧ f q₀.2 < 1 ∧ ∀ u, f u < 1 → (u = 0 ∨ u = 1 ↔ f u = 0) := by
    rcases hq₀.2.2.lt_or_eq with h | h
    · exact ⟨id, continuous_id, Function.injective_id, fun _ => Iff.rfl, Function.surjective_id, h,
        fun u hu => or_iff_left hu.ne⟩
    · refine ⟨fun u => 1 - u, by fun_prop, sub_right_injective, fun u => ?_,
        fun u => ⟨1 - u, by ring⟩, by rw [h]; norm_num, fun u hu => ?_⟩
      · constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      · rw [or_iff_right (by rintro rfl; norm_num at hu), sub_eq_zero, eq_comm]
  refine ⟨S.band_mem_set k hq₀, exists_halfPlane_chart (π := fun q : strip => S.band k q)
    (γ := fun q : strip => (f (q : ℝ × ℝ).2, (q : ℝ × ℝ).1))
    ((S.continuous_band k).comp continuous_subtype_val) (by fun_prop)
    (fun q => S.band_mem_set k q.2) (fun q => ((hmap _).2 q.2.2).1)
    (fun q r => ⟨fun h => by rw [(S.band_inj q.2 r.2 h).2], fun h => ?_⟩) (x₀ := ⟨q₀, hq₀⟩)
    ?_ ?_ ?_⟩
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h
    rw [Subtype.ext (Prod.ext e2 (hinj e1))]
  · filter_upwards [S.eventually_disc (p₀ := S.band k q₀) (fun _ => ∅)
      (fun j z h => absurd h (h0 j z)),
      S.eventually_band (p₀ := S.band k q₀) (fun l => {_q | l = k})
      (fun l q hq h => by simp [(S.band_inj hq hq₀ h).1])] with p hd hb hp
    rcases S.eq_union.le hp with h | h
    · obtain ⟨j, z, h⟩ := mem_iUnion.1 h
      exact (hd j z h).elim
    · obtain ⟨l, q, hq, rfl⟩ := mem_iUnion.1 h
      obtain rfl : l = k := hb l q hq rfl
      exact ⟨⟨q, hq⟩, rfl⟩
  · have hv1 : ∀ᶠ v : ℝ × ℝ in 𝓝 (f q₀.2, q₀.1), v.1 < 1 :=
      continuous_fst.continuousAt.eventually_lt continuousAt_const h1
    have hv2 : ∀ᶠ v : ℝ × ℝ in 𝓝 (f q₀.2, q₀.1), v.2 ∈ Ioo (-1 : ℝ) 1 :=
      continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hs)
    filter_upwards [hv1, hv2] with v hv1 hv2 hv0
    obtain ⟨u, hu⟩ := hsurj v.1
    exact ⟨⟨(v.2, u), Ioo_subset_Icc_self hv2, (hmap u).1 (hu ▸ ⟨hv0, hv1.le⟩)⟩, Prod.ext hu rfl⟩
  · filter_upwards [S.eventually_band (p₀ := S.band k q₀) (fun _ => {q | f q.2 < 1})
      (fun l q hq h => by
        obtain rfl := (S.band_inj hq hq₀ h).2
        exact (hf.comp continuous_snd).continuousAt.eventually_lt continuousAt_const h1)]
      with p hp q hq
    rw [← hq, S.band_mem q.2]
    exact hzero _ (hp k q q.2 hq)

/-- Near a point of a seam the seam is parametrised by an interval, and the rim of the disc has a
coordinate along it. -/
theorem exists_seamCoord (j : Fin m) {z₀ : closedBall (0 : ℂ) 1} (k : ι) {σ u₀ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) (h₀ : S.disc j z₀ = S.band k (σ, u₀)) :
    ∃ (a b : ℝ) (ψ : ℝ → ℝ), a < b ∧ u₀ ∈ Icc a b ∧ Icc a b ⊆ Icc 0 1 ∧
      (∀ u ∈ Icc a b, u = 0 ∨ u = 1 → u = u₀) ∧ (u₀ = a ∨ u₀ = b → u₀ = 0 ∨ u₀ = 1) ∧
      (∀ᶠ u in 𝓝 u₀, u ∈ Icc (0 : ℝ) 1 → u ∈ Icc a b) ∧ ContinuousOn ψ (Icc a b) ∧
      InjOn ψ (Icc a b) ∧ ψ u₀ = 0 ∧
      ∀ z : closedBall (0 : ℂ) 1, 1 / 2 ≤ ((z : ℂ) * conj (z₀ : ℂ)).re →
        ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ u ∈ Icc a b,
          (S.disc j z = S.band k (σ * (1 - t), u) ↔ rimCoord z₀ z = (-t, ψ u)) := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hσI : σ ∈ Icc (-1 : ℝ) 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hz₀ : ‖(z₀ : ℂ)‖ = 1 := (S.meet (p := (σ, u₀)) ⟨hσI, hu₀⟩ h₀).1
  have hre : 1 / 2 < ((z₀ : ℂ) * conj (z₀ : ℂ)).re := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz₀]
    norm_num
  have hev : ∀ᶠ p in 𝓝 (S.disc j z₀), ∀ i z, S.disc i z = p →
      i = j ∧ 1 / 2 ≤ ((z : ℂ) * conj (z₀ : ℂ)).re := by
    refine S.eventually_disc (fun i => {z | i = j ∧ 1 / 2 ≤ ((z : ℂ) * conj (z₀ : ℂ)).re})
      fun i z h => ?_
    obtain ⟨rfl, rfl⟩ := S.disc_inj h
    filter_upwards [continuousAt_const.eventually_lt (Continuous.continuousAt (by fun_prop :
      Continuous fun w : closedBall (0 : ℂ) 1 => ((w : ℂ) * conj (z : ℂ)).re)) hre] with w hw
    exact ⟨rfl, hw.le⟩
  have hcb : Continuous fun u => S.band k (σ, u) := (S.continuous_band k).comp (by fun_prop)
  have hz : ∀ᶠ u in 𝓝 u₀, (u ∈ Icc (0 : ℝ) 1 → ∃ z : closedBall (0 : ℂ) 1,
      S.disc j z = S.band k (σ, u) ∧ 1 / 2 ≤ ((z : ℂ) * conj (z₀ : ℂ)).re) ∧
      (u = 0 ∨ u = 1 → u = u₀) := by
    have h1 : ∀ c : ℝ, ∀ᶠ u in 𝓝 u₀, u = c → u = u₀ := fun c => by
      by_cases hc : c = u₀
      · exact Eventually.of_forall fun u hu => hu.trans hc
      · filter_upwards [isOpen_ne.mem_nhds (Ne.symm hc)] with u hu hu'
        exact absurd hu' hu
    filter_upwards [hcb.continuousAt.preimage_mem_nhds (h₀ ▸ hev), h1 0, h1 1] with u hu h0 h1
    refine ⟨fun hu1 => ?_, fun h => h.elim h0 h1⟩
    obtain ⟨i, z, hi⟩ := S.seam k (p := (σ, u)) ⟨hσI, hu1⟩ hσ
    obtain ⟨rfl, hz⟩ := hu i z hi
    exact ⟨z, hi, hz⟩
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hz
  set a := max 0 (u₀ - ε) with ha
  set b := min 1 (u₀ + ε) with hb
  have hmem : ∀ u ∈ Icc a b, u ∈ Icc (0 : ℝ) 1 ∧ u ∈ Metric.closedBall u₀ ε := fun u hu => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := And.intro (max_le_iff.1 hu.1) (le_min_iff.1 hu.2)
    exact ⟨⟨h1, h3⟩, by rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith⟩
  have : Nonempty (closedBall (0 : ℂ) 1) := ⟨z₀⟩
  choose! ζ hζ using fun u (hu : u ∈ Icc a b) => (hball (hmem u hu).2).1 (hmem u hu).1
  have hu0 : u₀ ∈ Icc a b := ⟨max_le hu₀.1 (by linarith), le_min hu₀.2 (by linarith)⟩
  have hζ1 : ∀ u ∈ Icc a b, rimCoord z₀ (ζ u) = (0, (rimCoord z₀ (ζ u)).2) := fun u hu => by
    have := (S.meet (p := (σ, u)) ⟨hσI, (hmem u hu).1⟩ (hζ u hu).1).1
    exact Prod.ext (by simp [rimCoord, this]) rfl
  have hζ0 : ζ u₀ = z₀ := (S.disc_inj ((hζ u₀ hu0).1.trans h₀.symm)).2
  have hζc : ContinuousOn ζ (Icc a b) := by
    have hemb : IsClosedEmbedding (S.disc j) :=
      (S.continuous_disc j).isClosedEmbedding fun z w h => (S.disc_inj h).2
    rw [hemb.isInducing.continuousOn_iff]
    exact hcb.continuousOn.congr fun u hu => (hζ u hu).1
  refine ⟨a, b, fun u => (rimCoord z₀ (ζ u)).2, ?_, hu0, fun u hu => (hmem u hu).1,
    fun u hu => (hball (hmem u hu).2).2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact max_lt (lt_min zero_lt_one (by linarith [hu₀.1]))
      (lt_min (by linarith [hu₀.2]) (by linarith))
  · rintro (h | h)
    · left
      rcases max_choice 0 (u₀ - ε) with h' | h' <;> rw [← ha, ← h] at h' <;> linarith
    · right
      rcases min_choice 1 (u₀ + ε) with h' | h' <;> rw [← hb, ← h] at h' <;> linarith
  · filter_upwards [Metric.closedBall_mem_nhds u₀ hε] with u hu hu1
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hu
    exact ⟨max_le hu1.1 (by linarith [hu.1]), le_min hu1.2 (by linarith [hu.2])⟩
  · exact (continuous_snd.comp (continuous_rimCoord _)).comp_continuousOn
      (continuous_subtype_val.comp_continuousOn hζc)
  · intro u hu v hv h
    have h1 := eq_of_rimCoord_eq hz₀ (hζ u hu).2 (hζ v hv).2
      ((hζ1 u hu).trans ((congrArg (Prod.mk (0 : ℝ)) h).trans (hζ1 v hv).symm))
    have h2 := (hζ u hu).1.symm.trans ((congrArg (S.disc j) (Subtype.ext h1)).trans (hζ v hv).1)
    exact (Prod.ext_iff.1 (S.band_inj (p := (σ, u)) (q := (σ, v)) ⟨hσI, (hmem u hu).1⟩
      ⟨hσI, (hmem v hv).1⟩ h2).2).2
  · show (rimCoord z₀ (ζ u₀)).2 = 0
    rw [hζ0, rimCoord_self hz₀]
  · intro z hz t ht u hu
    have hst : σ * (1 - t) ∈ Icc (-1 : ℝ) 1 := by
      rcases hσ with rfl | rfl <;> constructor <;> linarith [ht.1, ht.2]
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := S.meet (p := (σ * (1 - t), u)) ⟨hst, (hmem u hu).1⟩ h
      have ht0 : t = 0 := by
        rcases hσ with rfl | rfl <;> rcases h2 with h2 | h2 <;> linarith [ht.1, ht.2]
      subst ht0
      rw [sub_zero, mul_one, ← (hζ u hu).1] at h
      rw [(S.disc_inj h).2, neg_zero]
      exact hζ1 u hu
    · intro h
      have h1 : 1 - ‖(z : ℂ)‖ ^ 2 = -t := congrArg Prod.fst h
      have h2 := mem_closedBall_zero_iff.1 z.2
      have ht0 : t = 0 := by nlinarith [ht.1, norm_nonneg (z : ℂ)]
      subst ht0
      rw [neg_zero, ← hζ1 u hu] at h
      rw [sub_zero, mul_one, ← (hζ u hu).1, Subtype.ext (eq_of_rimCoord_eq hz₀ hz (hζ u hu).2 h)]

/-- The points near a point of a seam have parameters near the seam in the bands. -/
theorem eventually_band_near [Finite ι] (k : ι) {σ u₀ a b : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) (hnear : ∀ᶠ u in 𝓝 u₀, u ∈ Icc (0 : ℝ) 1 → u ∈ Icc a b) :
    ∀ᶠ p in 𝓝 (S.band k (σ, u₀)), ∀ l, ∀ q ∈ strip, S.band l q = p →
      l = k ∧ 1 / 2 < σ * q.1 ∧ q.2 ∈ Icc a b := by
  have hq₀ : (σ, u₀) ∈ strip := ⟨by rcases hσ with rfl | rfl <;> norm_num, hu₀⟩
  have h1 : 1 / 2 < σ * σ := by rcases hσ with rfl | rfl <;> norm_num
  have h := S.eventually_band (p₀ := S.band k (σ, u₀)) (fun l => {q | l = k ∧ 1 / 2 < σ * q.1 ∧
    (q.2 ∈ Icc (0 : ℝ) 1 → q.2 ∈ Icc a b)}) fun l q hq h => by
      obtain ⟨rfl, rfl⟩ := S.band_inj hq hq₀ h
      filter_upwards [continuousAt_const.eventually_lt (Continuous.continuousAt (by fun_prop :
        Continuous fun q : ℝ × ℝ => σ * q.1)) h1,
        continuous_snd.continuousAt.preimage_mem_nhds hnear] with q h1 h2
      exact ⟨rfl, h1, h2⟩
  filter_upwards [h] with p hp l q hq hqp
  obtain ⟨h1, h2, h3⟩ := hp l q hq hqp
  exact ⟨h1, h2, h3 hq.2⟩

/-- At a point of a seam the disc and the band together have coordinates in the plane, the disc over
`0 ≤ x` and the band over `x ≤ 0`. A homeomorphism `c` of the plane makes them a chart. -/
theorem hasEdgeChart_of_seamCoord [Finite ι] (j : Fin m) {z₀ : closedBall (0 : ℂ) 1} (k : ι)
    {σ u₀ a b : ℝ} {ψ : ℝ → ℝ} (hσ : σ = 1 ∨ σ = -1) (h₀ : S.disc j z₀ = S.band k (σ, u₀))
    (hu₀ : u₀ ∈ Icc a b) (hab : Icc a b ⊆ Icc 0 1)
    (hnear : ∀ᶠ u in 𝓝 u₀, u ∈ Icc (0 : ℝ) 1 → u ∈ Icc a b) (hψ : ContinuousOn ψ (Icc a b))
    (hψi : InjOn ψ (Icc a b))
    (hmeet : ∀ z : closedBall (0 : ℂ) 1, 1 / 2 ≤ ((z : ℂ) * conj (z₀ : ℂ)).re →
        ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ u ∈ Icc a b,
          (S.disc j z = S.band k (σ * (1 - t), u) ↔ rimCoord z₀ z = (-t, ψ u)))
    (c : ℝ × ℝ ≃ₜ ℝ × ℝ) (hcd : ∀ w : ℝ × ℝ, 0 ≤ w.1 → 0 ≤ (c w).1)
    (hcb : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ u ∈ Icc a b, 0 ≤ (c (-t, ψ u)).1)
    (hc : ∀ᶠ w : ℝ × ℝ in 𝓝 (0, 0), 0 ≤ (c w).1 → w.1 < 0 → w.2 ∈ ψ '' Icc a b)
    (hLd : ∀ᶠ p in 𝓝 (S.disc j z₀), ∀ z : closedBall (0 : ℂ) 1,
      1 / 2 ≤ ((z : ℂ) * conj (z₀ : ℂ)).re → S.disc j z = p →
        (p ∈ L ↔ (c (rimCoord z₀ z)).1 = 0))
    (hLb : ∀ᶠ p in 𝓝 (S.disc j z₀), ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ u ∈ Icc a b,
      S.band k (σ * (1 - t), u) = p → (p ∈ L ↔ (c (-t, ψ u)).1 = 0)) :
    HasEdgeChart F L (S.disc j z₀) := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσI : σ ∈ Icc (-1 : ℝ) 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hq₀ : (σ, u₀) ∈ strip := ⟨hσI, hab hu₀⟩
  have hz₀ : ‖(z₀ : ℂ)‖ = 1 := (S.meet hq₀ h₀).1
  have hre : 1 / 2 < ((z₀ : ℂ) * conj (z₀ : ℂ)).re := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz₀]
    norm_num
  let Z : Set (closedBall (0 : ℂ) 1) := {z | 1 / 2 ≤ ((z : ℂ) * conj (z₀ : ℂ)).re}
  have hZ : IsClosed Z := isClosed_le continuous_const (by fun_prop)
  have hZ0 : Z ∈ 𝓝 z₀ := by
    filter_upwards [continuousAt_const.eventually_lt (Continuous.continuousAt (by fun_prop :
      Continuous fun z : closedBall (0 : ℂ) 1 => ((z : ℂ) * conj (z₀ : ℂ)).re)) hre] with z hz
    exact hz.le
  have : CompactSpace Z := isCompact_iff_compactSpace.1 hZ.isCompact
  let Q : Set (ℝ × ℝ) := Icc 0 (1 / 2) ×ˢ Icc a b
  have : CompactSpace Q := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  have hQ : ∀ q ∈ Q, (σ * (1 - q.1), q.2) ∈ strip := fun q hq => by
    refine ⟨?_, hab hq.2⟩
    rcases hσ with rfl | rfl <;> constructor <;> linarith [hq.1.1, hq.1.2]
  refine ⟨S.disc_mem_set j z₀, exists_halfPlane_chart (K := Z ⊕ Q)
    (π := Sum.elim (fun z => S.disc j z) fun q => S.band k (σ * (1 - (q : ℝ × ℝ).1), (q : ℝ × ℝ).2))
    (γ := fun x => c (Sum.elim (fun z : Z => rimCoord z₀ (z : closedBall (0 : ℂ) 1))
      (fun q : Q => (-(q : ℝ × ℝ).1, ψ (q : ℝ × ℝ).2)) x))
    (((S.continuous_disc j).comp continuous_subtype_val).sumElim
      ((S.continuous_band k).comp (by fun_prop)))
    (c.continuous.comp (Continuous.sumElim
      ((continuous_rimCoord _).comp (continuous_subtype_val.comp continuous_subtype_val))
      (Continuous.prodMk (by fun_prop) (hψ.comp_continuous (by fun_prop) fun q => q.2.2))))
    ?_ ?_ ?_ (x₀ := Sum.inl ⟨z₀, hre.le⟩) ?_ ?_ ?_⟩
  · rintro (z | q)
    · exact S.disc_mem_set j z
    · exact S.band_mem_set k (hQ q q.2)
  · rintro (z | q)
    · have := mem_closedBall_zero_iff.1 (z : closedBall (0 : ℂ) 1).2
      exact hcd _ (show 0 ≤ 1 - ‖((z : closedBall (0 : ℂ) 1) : ℂ)‖ ^ 2 by
        nlinarith [norm_nonneg ((z : closedBall (0 : ℂ) 1) : ℂ)])
    · exact hcb _ q.2.1 _ q.2.2
  · rintro (z | q) (w | r) <;> rw [c.injective.eq_iff] <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · refine ⟨fun h => by rw [(S.disc_inj h).2], fun h => ?_⟩
      rw [Subtype.ext (eq_of_rimCoord_eq hz₀ z.2 w.2 h)]
    · exact hmeet z z.2 _ r.2.1 _ r.2.2
    · rw [eq_comm, hmeet w w.2 _ q.2.1 _ q.2.2, eq_comm]
    · constructor
      · intro h
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (S.band_inj (hQ q q.2) (hQ r r.2) h).2
        simp only at h1 h2
        have h3 : (q : ℝ × ℝ).1 = (r : ℝ × ℝ).1 := by
          linear_combination (-σ) * h1 - ((q : ℝ × ℝ).1 - (r : ℝ × ℝ).1) * hσσ
        rw [h2, h3]
      · intro h
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        rw [neg_injective h1, hψi q.2.2 r.2.2 h2]
  · show ∀ᶠ p in 𝓝 (S.disc j z₀), _
    have hb := S.eventually_band_near k hσ (hab hu₀) hnear
    rw [← h₀] at hb
    filter_upwards [S.eventually_disc (p₀ := S.disc j z₀) (fun i => {z | i = j ∧ z ∈ Z})
      (fun i z h => by
        obtain ⟨rfl, rfl⟩ := S.disc_inj h
        simpa using hZ0), hb] with p hd hb hp
    rcases S.eq_union.le hp with h | h
    · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 h
      obtain ⟨rfl, hz⟩ := hd i z rfl
      exact ⟨Sum.inl ⟨z, hz⟩, rfl⟩
    · obtain ⟨l, q, hq, rfl⟩ := mem_iUnion.1 h
      obtain ⟨rfl, h1, h2⟩ := hb l q hq rfl
      refine ⟨Sum.inr ⟨(1 - σ * q.1, q.2), ⟨?_, by linarith⟩, h2⟩, ?_⟩
      · rcases hσ with rfl | rfl <;> linarith [hq.1.1, hq.1.2]
      · show S.band l (σ * (1 - (1 - σ * q.1)), q.2) = _
        rw [sub_sub_cancel, ← mul_assoc, hσσ, one_mul]
  · show ∀ᶠ v in 𝓝 (c (rimCoord z₀ z₀)), _
    rw [rimCoord_self hz₀]
    have hc1 : ∀ᶠ w : ℝ × ℝ in 𝓝 (0, 0), -(1 / 2) < w.1 :=
      continuousAt_const.eventually_lt continuous_fst.continuousAt (by norm_num)
    have := (hc.and hc1).and (eventually_exists_rimCoord hz₀)
    rw [← c.symm_apply_apply (0, 0)] at this
    filter_upwards [c.symm.continuous.continuousAt.preimage_mem_nhds this] with v hv hv0
    obtain ⟨⟨h1, h2⟩, h3⟩ := hv
    rw [c.apply_symm_apply] at h1
    rcases le_or_gt 0 (c.symm v).1 with h | h
    · obtain ⟨z, hz1, hz2, hz3⟩ := h3 h
      exact ⟨Sum.inl ⟨⟨z, mem_closedBall_zero_iff.2 hz1⟩, hz2⟩,
        (congrArg c hz3).trans (c.apply_symm_apply v)⟩
    · obtain ⟨u, hu, hu'⟩ := h1 hv0 h
      refine ⟨Sum.inr ⟨(-(c.symm v).1, u), ⟨by linarith, by linarith⟩, hu⟩, ?_⟩
      exact (congrArg c (Prod.ext (neg_neg _) hu')).trans (c.apply_symm_apply v)
  · show ∀ᶠ p in 𝓝 (S.disc j z₀), _
    filter_upwards [hLd, hLb] with p hd hb
    rintro (z | q) hx
    · exact hd z z.2 hx
    · exact hb _ q.2.1 _ q.2.2 hx

/-- At each point of a seam there is a chart. -/
theorem hasEdgeChart_seam [Finite ι] (j : Fin m) {z₀ : closedBall (0 : ℂ) 1} (k : ι) {σ u₀ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) (h₀ : S.disc j z₀ = S.band k (σ, u₀)) :
    HasEdgeChart F L (S.disc j z₀) := by
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσI : σ ∈ Icc (-1 : ℝ) 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨a, b, ψ, hab, hmem, hsub, honly, hend, hnear, hψ, hψi, hψ0, hmeet⟩ :=
    S.exists_seamCoord j k hσ hu₀ h₀
  have hL0 : S.disc j z₀ ∈ L ↔ u₀ = 0 ∨ u₀ = 1 := by
    rw [h₀]
    exact S.band_mem (p := (σ, u₀)) ⟨hσI, hu₀⟩
  by_cases hu : u₀ = 0 ∨ u₀ = 1
  · have hend' : u₀ = a ∨ u₀ = b := by
      rcases hu with rfl | rfl
      · exact Or.inl (le_antisymm (hsub (left_mem_Icc.2 hab.le)).1 hmem.1)
      · exact Or.inr (le_antisymm hmem.2 (hsub (right_mem_Icc.2 hab.le)).2)
    obtain ⟨ε, hε, hsign, δ, hδ, hval⟩ := exists_sign hab hψ hψi hend' hψ0
    have hz₀ : ‖(z₀ : ℂ)‖ = 1 := (S.meet (p := (σ, u₀)) ⟨hσI, hu₀⟩ h₀).1
    refine S.hasEdgeChart_of_seamCoord j k hσ h₀ hmem hsub hnear hψ hψi hmeet (corner hε)
      (fun w hw => le_max_of_le_left hw) (fun t _ u hu => le_max_of_le_right (hsign u hu)) ?_ ?_ ?_
    · have hc : Continuous fun w : ℝ × ℝ => ε * w.2 := by fun_prop
      filter_upwards [hc.continuousAt.eventually_lt continuousAt_const
        (show ε * (0, (0 : ℝ)).2 < δ by simpa using hδ)] with w hw h1 h2
      exact hval _ ((le_max_iff.1 h1).resolve_left h2.not_ge) hw.le
    · have hd : ∀ᶠ p in 𝓝 (S.disc j z₀), ∀ i z, S.disc i z = p →
          ε * ((z : ℂ) * conj (z₀ : ℂ)).im < δ := by
        refine S.eventually_disc (fun i => {z | ε * ((z : ℂ) * conj (z₀ : ℂ)).im < δ})
          fun i z h => ?_
        obtain ⟨rfl, rfl⟩ := S.disc_inj h
        refine ContinuousAt.eventually_lt (Continuous.continuousAt (by fun_prop))
          continuousAt_const ?_
        simpa [Complex.mul_conj] using hδ
      have hb := S.eventually_band_near k hσ hu₀ hnear
      rw [← h₀] at hb
      filter_upwards [hd, hb] with p hd hb z hz hzp
      have hz1 := mem_closedBall_zero_iff.1 z.2
      have hd := hd j z hzp
      show p ∈ L ↔ max (1 - ‖(z : ℂ)‖ ^ 2) (ε * ((z : ℂ) * conj (z₀ : ℂ)).im) = 0
      have hcoord : ∀ u, ‖(z : ℂ)‖ = 1 → ((z : ℂ) * conj (z₀ : ℂ)).im = ψ u →
          rimCoord z₀ z = (-0, ψ u) := fun u h h' => Prod.ext (by simp [rimCoord, h]) h'
      have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := by norm_num
      constructor
      · intro hpL
        have hn := S.norm_eq_one (hzp.symm ▸ hpL)
        rw [hn, one_pow, sub_self]
        refine max_eq_left (not_lt.1 fun hpos => ?_)
        obtain ⟨u, hu', he⟩ := hval _ hpos.le hd.le
        have h1 := (hmeet z hz 0 hzero u hu').2 (hcoord u hn he.symm)
        rw [sub_zero, mul_one] at h1
        have h2 := (S.band_mem (p := (σ, u)) ⟨hσI, hsub hu'⟩).1 (h1 ▸ hzp.symm ▸ hpL)
        rw [← he, honly u hu' h2, hψ0, mul_zero] at hpos
        exact lt_irrefl _ hpos
      · intro hmax
        have h1 : 1 - ‖(z : ℂ)‖ ^ 2 ≤ 0 := (le_max_left _ _).trans hmax.le
        have h2 : ε * ((z : ℂ) * conj (z₀ : ℂ)).im ≤ 0 := (le_max_right _ _).trans hmax.le
        have hn : ‖(z : ℂ)‖ = 1 := by nlinarith [norm_nonneg (z : ℂ)]
        rcases S.rim hn with h | ⟨l, q, hq, h⟩
        · exact hzp ▸ h
        · obtain ⟨rfl, h3, h4⟩ := hb l q hq (h.symm.trans hzp)
          have h5 : q.1 = σ := by
            rcases hσ with rfl | rfl <;> rcases (S.meet hq h).2 with h' | h' <;> rw [h'] at h3 ⊢ <;>
              norm_num at h3
          have h6 := (hmeet z hz 0 hzero q.2 h4).1 (by
            rw [sub_zero, mul_one, ← h5]
            exact h)
          have h7 : ((z : ℂ) * conj (z₀ : ℂ)).im = ψ q.2 := congrArg Prod.snd h6
          rw [h7] at h2
          have h8 : ψ q.2 = 0 := (mul_eq_zero_iff_left (left_ne_zero_of_mul_eq_one hε)).1
            (le_antisymm h2 (hsign _ h4))
          have h9 : q.2 = u₀ := hψi h4 hmem (h8.trans hψ0.symm)
          rw [← hzp, h, S.band_mem hq, h9]
          exact hu
    · refine Eventually.of_forall fun p t ht u hu hp => ?_
      have hst : (σ * (1 - t), u) ∈ strip := by
        refine ⟨?_, hsub hu⟩
        rcases hσ with rfl | rfl <;> constructor <;> linarith [ht.1, ht.2]
      rw [← hp, S.band_mem hst]
      show u = 0 ∨ u = 1 ↔ max (-t) (ε * ψ u) = 0
      rw [max_eq_right ((neg_nonpos.2 ht.1).trans (hsign u hu)),
        mul_eq_zero_iff_left (left_ne_zero_of_mul_eq_one hε)]
      refine ⟨fun h => by rw [honly u hu h, hψ0], fun h => ?_⟩
      rwa [hψi hu hmem (h.trans hψ0.symm)]
  · have hIoo : u₀ ∈ Ioo a b := ⟨hmem.1.lt_of_ne fun h => hu (hend (Or.inl h.symm)),
      hmem.2.lt_of_ne fun h => hu (hend (Or.inr h))⟩
    have hL : ∀ᶠ p in 𝓝 (S.disc j z₀), p ∉ L :=
      S.isClosed.isOpen_compl.mem_nhds fun h => hu (hL0.1 h)
    refine S.hasEdgeChart_of_seamCoord j k hσ h₀ hmem hsub hnear hψ hψi hmeet
      (Homeomorph.addLeft ((1 : ℝ), (0 : ℝ))) (fun w hw => ?_) (fun t ht u _ => ?_) ?_ ?_ ?_
    · show 0 ≤ 1 + w.1
      linarith
    · show 0 ≤ 1 + -t
      linarith [ht.2]
    · have h1 := image_mem_nhds_of_injOn hψ hψi hIoo
      rw [hψ0] at h1
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds h1] with w hw _ _
      exact hw
    · filter_upwards [hL] with p hp z _ _
      refine iff_of_false hp ?_
      have := mem_closedBall_zero_iff.1 z.2
      show 1 + (1 - ‖(z : ℂ)‖ ^ 2) ≠ 0
      nlinarith [norm_nonneg (z : ℂ)]
    · filter_upwards [hL] with p hp t ht u _ _
      refine iff_of_false hp ?_
      show 1 + -t ≠ 0
      linarith [ht.2]

/-- **A set made of discs and bands is a surface with boundary**: at each of its points there is a
chart to the half plane which takes the free edge to the edge of the half plane. -/
theorem exists_edgeChart [Finite ι] (x : F) :
    ∃ e : OpenPartialHomeomorph F (EuclideanHalfSpace 2), x ∈ e.source ∧
      ∀ q ∈ e.source, (q : X) ∈ L ↔ (e q).1 0 = 0 := by
  suffices h : HasEdgeChart F L x by
    obtain ⟨_, e, he, hL⟩ := h
    exact ⟨e, he, hL⟩
  have hdisc : ∀ j z, HasEdgeChart F L (S.disc j z) := fun j z => by
    rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with hz | hz
    · exact S.hasEdgeChart_inner j hz
    · by_cases h : ∃ k, ∃ q ∈ strip, S.disc j z = S.band k q
      · obtain ⟨k, q, hq, h⟩ := h
        exact S.hasEdgeChart_seam j k (S.meet hq h).2 hq.2 h
      · exact S.hasEdgeChart_rim j hz fun k q hq h' => h ⟨k, q, hq, h'.symm⟩
  rcases S.eq_union.le x.2 with h | h
  · obtain ⟨j, z, h⟩ := mem_iUnion.1 h
    exact h ▸ hdisc j z
  · obtain ⟨k, q, hq, h⟩ := mem_iUnion.1 h
    rw [← h]
    by_cases h' : ∃ j z, S.disc j z = S.band k q
    · obtain ⟨j, z, h'⟩ := h'
      exact h' ▸ hdisc j z
    · exact S.hasEdgeChart_band k hq fun j z hz => h' ⟨j, z, hz⟩

end DiscsAndBands

end ComplementaryLemmas.StateSurface
