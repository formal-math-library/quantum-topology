import Canon.CobordismProgram.Wall.Proofs.Planar.KnotMaps
import Canon.HigherFusion.Ribbon.Proofs.Bead.StandardLines

/-!
# Motions of families of vertical lines to standard lines

A family of vertical lines moves, keeping its configurations with chains, in three steps: its
intervals of the last direction shrink until they are separated, then a change of times carries
them to the standard ones, and then the heights pass through their running maxima to the standard
heights.  Each step keeps what the next ones aim at and adds no bead to lines without beads.

## Main definitions

* `HigherFusion.Bead.IsSeparatedMember`, `IsStandardTimed`, `IsStandardMember`: the aims.

## Main results

* `HigherFusion.Bead.exists_separatingMotion`, `exists_timingMotion`, `exists_heightMotion`.
-/

open CategoryTheory Set Filter Canon.Bordism HigherBord HigherTangle
open CobordismLow (totalSet)
open TangleGeneral.Continuous
open TangleGeneral.Labels (PathSpace union_eq_part)
open CobordismProgram.Walls.Planar (knotMap knotMap_knot knotMap_self deriv_knotMap_pos
  isSmoothAlongFibres_knotMap)
open scoped Topology unitInterval

noncomputable section

namespace HigherFusion.Bead

namespace IsLineHeight

variable {c m : ℕ} {lo hi : Fin (m + 1) → ℝ} {n : Fin (m + 1) → Fin (c + 1)} {f : ℝ → ℝ}

/-- A height with one zone at the first and the last interval is at no middle. -/
theorem not_isMiddle_of_zone_eq (h : IsLineHeight c lo hi n f) (hlh : ∀ j, lo j < hi j)
    (hlo : Monotone lo) (hhi : Monotone hi) (hn : n 0 = n (Fin.last m)) {t : ℝ}
    (ht : t ∈ Ioo (lo 0) (hi (Fin.last m))) : ¬ IsMiddle c (f t) := fun hm ↦ by
  have h₀ : (lo 0 + hi 0) / 2 < t := not_le.1 fun hle ↦
    h.avoid t ht hm 0 ⟨ht.1.le, hle.trans (by linarith [hlh 0])⟩
  have h₁ : t < (lo (Fin.last m) + hi (Fin.last m)) / 2 := not_le.1 fun hle ↦
    h.avoid t ht hm _ ⟨le_trans (by linarith [hlh (Fin.last m)]) hle, ht.2.le⟩
  have hb := h.lt_of_le_middle hm (midpoint_mem_Ioo hlh hlo hhi 0) ht h₀ le_rfl
  have ha := h.lt_of_middle_le hm ht (midpoint_mem_Ioo hlh hlo hhi (Fin.last m)) h₁ le_rfl
  have := zoneOf_lt_of_middle hm hb.le ha
  rw [h.zone, h.zone, hn] at this
  exact this.false

end IsLineHeight

variable {S : Type} [TopologicalSpace S] [DiscreteTopology S] {c : ℕ} {K : Fin (2 + 1) → ℕ}

/-- Vertical, with intervals of the last direction one after the other. -/
def IsSeparatedMember (μ : TangMember (beadPlane S) K) : Prop :=
  IsVerticalMember μ ∧ ∀ i : Fin (K 2), μ.base.hi 2 i.castSucc < μ.base.lo 2 i.succ

/-- Vertical, with the standard intervals of the last direction. -/
def IsStandardTimed (μ : TangMember (beadPlane S) K) : Prop :=
  IsVerticalMember μ ∧ μ.base.lo 2 = standardLo (K 2) ∧ μ.base.hi 2 = standardHi (K 2)

/-- The standard lines over its configuration. -/
def IsStandardMember (c : ℕ) (μ : TangMember (beadPlane S) K) : Prop :=
  μ = standardLines (chainMember c μ)

omit [DiscreteTopology S] in
/-- Standard lines have the standard intervals. -/
theorem IsStandardMember.isStandardTimed {μ : TangMember (beadPlane S) K}
    (h : IsStandardMember c μ) : IsStandardTimed μ := by
  rw [show μ = standardLines (chainMember c μ) from h]
  exact ⟨isVerticalMember_standardLines _, lineMember_lo_last, lineMember_hi_last⟩

omit [DiscreteTopology S] in
/-- Standard intervals are separated. -/
theorem IsStandardTimed.isSeparatedMember {μ : TangMember (beadPlane S) K}
    (h : IsStandardTimed μ) : IsSeparatedMember μ :=
  ⟨h.1, fun i ↦ by rw [h.2.1, h.2.2]; exact standard_separated i⟩

omit [DiscreteTopology S] in
/-- Separated intervals have monotone ends. -/
theorem monotone_of_separated {m : ℕ} {lo hi : Fin (m + 1) → ℝ} (hlh : ∀ j, lo j < hi j)
    (hsep : ∀ i : Fin m, hi i.castSucc < lo i.succ) : Monotone lo ∧ Monotone hi :=
  ⟨Fin.monotone_iff_le_succ.2 fun i ↦ ((hlh _).trans (hsep i)).le,
    Fin.monotone_iff_le_succ.2 fun i ↦ ((hsep i).trans (hlh _)).le⟩

variable {P : Type} [TopologicalSpace P] {v : P → TangMember (beadPlane S) K}

omit [DiscreteTopology S] in
/-- The intervals of the last direction of a family. -/
theorem exists_lastEnds (h : IsTangFamily v) : ∃ lo hi : Fin (K 2 + 1) → C(P, ℝ),
    (∀ s, (v s).base.lo 2 = (lo · s)) ∧ (∀ s, (v s).base.hi 2 = (hi · s)) ∧
      (∀ j s, lo j s < hi j s) ∧ (∀ s, Monotone (lo · s)) ∧ ∀ s, Monotone (hi · s) := by
  obtain ⟨G, hG⟩ := h.isMemberFamily
  exact ⟨G.grid.lo 2, G.grid.hi 2, fun s ↦ funext fun j ↦ by rw [← congrFun hG s]; rfl,
    fun s ↦ funext fun j ↦ by rw [← congrFun hG s]; rfl, G.grid.lo_lt_hi 2, G.grid.monotone_lo 2,
    G.grid.monotone_hi 2⟩

variable (h : IsBeadFamily c v) (hvert : ∀ s, IsVerticalMember (v s))

include h hvert

omit [DiscreteTopology S] in
/-- A line without beads has one zone at the first and the last interval. -/
theorem chain_eq_of_isUnbeaded {a : P} {e : Canon.Bordism.Ambient (2 + 0)}
    {z : PathSpace (chainPlane S c (SimplexCategory.mk (K 2)))}
    (hz : (chainMember c (v a)).label e = some z) (hu : IsUnbeaded c (v a)) :
    z.1.1.2.1 0 = z.1.1.2.1 (Fin.last _) := by
  obtain ⟨he, hf⟩ := isLineHeight_of_label h hvert hz
  obtain ⟨l, r, hl, hr, hlr, hmlo, hmhi⟩ := exists_lastEnds h.isTangFamily
  rw [hl, hr] at hf
  obtain ⟨w, -, hwv⟩ := exists_lineLabel h hvert
  have hnot : ∀ t ∈ Ioo (l 0 a) (r (Fin.last _) a),
      ¬ IsMiddle c (lineHeight (v a) e t) := fun t ht' ↦ by
    have ht'' : (t, a) ∈ lastTimes v := by
      change t ∈ Ioo ((v a).base.lo 2 0) ((v a).base.hi 2 (Fin.last _))
      rw [hl, hr]
      exact ht'
    rw [lineHeight, hwv ⟨((e, a), t), he, ht''⟩, Option.elim_some]
    exact hu _ _ (hwv ⟨((e, a), t), he, ht''⟩)
  rw [← hf.zone 0, ← hf.zone (Fin.last _)]
  have hmid := midpoint_mem_Ioo (fun j ↦ hlr j a) (hmlo a) (hmhi a)
  exact isPreconnected_Ioo.constant (f := fun t ↦ zoneOf c (lineHeight (v a) e t))
    (fun t ht' ↦ ContinuousWithinAt.congr_of_eventuallyEq continuousWithinAt_const
      ((hf.continuousOn t ht').eventually (eventually_zoneOf_eq (hnot t ht'))) rfl)
    (hmid 0) (hmid (Fin.last _))

omit [DiscreteTopology S] in
/-- New lines over the configurations keep families without beads. -/
theorem isUnbeaded_lineMember {a : P} {lo hi : Fin (K 2 + 1) → ℝ} (hlh : ∀ j, lo j < hi j)
    (hlo : Monotone lo) (hhi : Monotone hi) {H : Canon.Bordism.Ambient (2 + 0) → ℝ → ℝ}
    (hline : ∀ e z, (chainMember c (v a)).label e = some z →
      IsLineHeight c lo hi z.1.1.2.1 (H e))
    (hu : IsUnbeaded c (v a)) :
    IsUnbeaded c (lineMember (chainMember c (v a)) lo hi H) := by
  intro p z hz
  obtain ⟨⟨-, ht⟩, z₀, hz₀, rfl⟩ := label_lineMember hz
  exact (hline _ z₀ hz₀).not_isMiddle_of_zone_eq hlh hlo hhi
    (chain_eq_of_isUnbeaded h hvert hz₀ hu) ht

omit [DiscreteTopology S] in
/-- The heights along a change of times are continuous. -/
theorem continuousOn_lineHeight_comp {LO HI : Fin (K 2 + 1) → C(I × P, ℝ)} {ψ : I × P → ℝ → ℝ}
    (hψ : Continuous fun x : (I × P) × ℝ ↦ ψ x.1 x.2)
    (hmaps : ∀ q t, t ∈ Ioo (LO 0 q) (HI (Fin.last _) q) → (ψ q t, q.2) ∈ lastTimes v) :
    ContinuousOn (fun a : (Canon.Bordism.Ambient (2 + 0) × (I × P)) × ℝ ↦
        lineHeight (v a.1.2.2) a.1.1 (ψ a.1.2 a.2))
      (lineDomain (fun q : I × P ↦ chainMember c (v q.2)) LO HI) := by
  refine (continuousOn_lineHeight h hvert).comp
    (f := fun a : (Canon.Bordism.Ambient (2 + 0) × (I × P)) × ℝ ↦
      (((a.1.1, a.1.2.2), ψ a.1.2 a.2) : (Canon.Bordism.Ambient (2 + 0) × P) × ℝ))
    (Continuous.continuousOn ?_) fun a ha ↦ ⟨ha.1, hmaps _ _ ha.2⟩
  exact (by fun_prop : Continuous fun a : (Canon.Bordism.Ambient (2 + 0) × (I × P)) × ℝ ↦
    (a.1.1, a.1.2.2)).prodMk (hψ.comp
      (f := fun a : (Canon.Bordism.Ambient (2 + 0) × (I × P)) × ℝ ↦ (a.1.2, a.2)) (by fun_prop))

/-- **Vertical lines move to lines with separated intervals.** -/
theorem exists_separatingMotion :
    ∃ Φ : I × P → TangMember (beadPlane S) K, IsBeadFamily c Φ ∧
      (∀ q, IsVerticalMember (Φ q)) ∧ (∀ a, Φ ((0 : I), a) = v a) ∧
      (∀ a, IsSeparatedMember (Φ ((1 : I), a))) ∧
      (∀ r a, IsSeparatedMember (v a) → IsSeparatedMember (Φ (r, a))) ∧
      ∀ q, IsUnbeaded c (v q.2) → IsUnbeaded c (Φ q) := by
  obtain ⟨l, u, hl, hu, hlu, hml, hmu⟩ := exists_lastEnds h.isTangFamily
  set d : ℝ := 2 * (K 2 : ℝ) + 4
  have hd : 0 < d := by positivity
  let α : I × P → Fin (K 2 + 1) → ℝ := fun q j ↦ (q.1 : ℝ) * ((2 * (j : ℝ) + 1) / d)
  let β : I × P → Fin (K 2 + 1) → ℝ := fun q j ↦
    1 - (q.1 : ℝ) + (q.1 : ℝ) * ((2 * (j : ℝ) + 2) / d)
  let LO : Fin (K 2 + 1) → C(I × P, ℝ) := fun j ↦
    ⟨fun q ↦ l j q.2 + α q j * (u j q.2 - l j q.2), by fun_prop⟩
  let HI : Fin (K 2 + 1) → C(I × P, ℝ) := fun j ↦
    ⟨fun q ↦ l j q.2 + β q j * (u j q.2 - l j q.2), by fun_prop⟩
  have hα : ∀ q j, α q j ∈ Icc (0 : ℝ) 1 := fun q j ↦ by
    have hj : (j : ℝ) ≤ K 2 := Nat.cast_le.2 (Fin.is_le j)
    refine ⟨mul_nonneg q.1.2.1 (by positivity), mul_le_one₀ q.1.2.2 (by positivity) ?_⟩
    rw [div_le_one hd]
    linarith
  have hβ : ∀ q j, β q j ∈ Icc (0 : ℝ) 1 := fun q j ↦ by
    have hj : (j : ℝ) ≤ K 2 := Nat.cast_le.2 (Fin.is_le j)
    have hw : (2 * (j : ℝ) + 2) / d ≤ 1 := by rw [div_le_one hd]; linarith
    have hw₀ : 0 ≤ (2 * (j : ℝ) + 2) / d := by positivity
    constructor <;> nlinarith [q.1.2.1, q.1.2.2]
  have hαβ : ∀ q j, α q j < β q j := fun q j ↦ by
    have hj : (j : ℝ) ≤ K 2 := Nat.cast_le.2 (Fin.is_le j)
    have hw : (2 * (j : ℝ) + 2) / d < 1 := by rw [div_lt_one hd]; linarith
    have hs : (2 * (j : ℝ) + 1) / d < (2 * (j : ℝ) + 2) / d :=
      (div_lt_div_iff_of_pos_right hd).2 (by linarith)
    simp only [α, β]
    rcases q.1.2.1.lt_or_eq with h0 | h0
    · nlinarith [q.1.2.2]
    · rw [← h0]
      norm_num
  have hmon : ∀ {w : Fin (K 2 + 1) → ℝ}, Monotone w → (∀ j, w j ∈ Icc (0 : ℝ) 1) → ∀ s,
      Monotone fun j ↦ l j s + w j * (u j s - l j s) := fun {w} hw hw' s i j hij ↦ by
    nlinarith [mul_nonneg (sub_nonneg.2 (hw' j).2) (sub_nonneg.2 (hml s hij)),
      mul_nonneg (hw' j).1 (sub_nonneg.2 (hmu s hij)),
      mul_nonneg (sub_nonneg.2 (hw hij)) (sub_nonneg.2 (hlu i s).le)]
  have hαm : ∀ q, Monotone (α q) := fun q i j hij ↦ by
    have : (i : ℝ) ≤ j := Nat.cast_le.2 hij
    exact mul_le_mul_of_nonneg_left (by gcongr) q.1.2.1
  have hβm : ∀ q, Monotone (β q) := fun q i j hij ↦ by
    have : (i : ℝ) ≤ j := Nat.cast_le.2 hij
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by gcongr) q.1.2.1)
  have hlh : ∀ j q, LO j q < HI j q := fun j q ↦
    add_lt_add_right (mul_lt_mul_of_pos_right (hαβ q j) (sub_pos.2 (hlu j q.2))) _
  have hLO : ∀ q, Monotone fun j ↦ LO j q := fun q ↦ hmon (hαm q) (hα q) q.2
  have hHI : ∀ q, Monotone fun j ↦ HI j q := fun q ↦ hmon (hβm q) (hβ q) q.2
  have hin : ∀ j q, l j q.2 ≤ LO j q ∧ HI j q ≤ u j q.2 := fun j q ↦
    ⟨le_add_of_nonneg_right (mul_nonneg (hα q j).1 (sub_pos.2 (hlu j q.2)).le), by
      change l j q.2 + β q j * (u j q.2 - l j q.2) ≤ _
      linarith [mul_le_of_le_one_left (sub_pos.2 (hlu j q.2)).le (hβ q j).2]⟩
  have hline : ∀ q e z, (chainMember c (v q.2)).label e = some z →
      IsLineHeight c (LO · q) (HI · q) z.1.1.2.1 (lineHeight (v q.2) e) := fun q e z hz ↦ by
    have hf := (isLineHeight_of_label h hvert hz).2
    rw [hl, hu] at hf
    exact hf.reparam (fun j ↦ hlu j q.2) (hml q.2) (hmu q.2) (hlh · q) (hLO q) (hHI q)
      continuous_id strictMono_id (fun j ↦ (hin j q).1) fun j ↦ (hin j q).2
  refine ⟨fun q ↦ lineMember (chainMember c (v q.2)) (LO · q) (HI · q) (lineHeight (v q.2)),
    isBeadFamily_lineMember ((isTangFamily_chainMember h hvert).comp ⟨Prod.snd, continuous_snd⟩)
      hlh hLO hHI (continuousOn_lineHeight_comp h hvert (ψ := fun _ t ↦ t) continuous_snd
        fun q t ht ↦ ?_) hline,
    fun _ ↦ isVerticalMember_lineMember, fun a ↦ ?_, fun a ↦ ⟨isVerticalMember_lineMember, ?_⟩,
    fun r a hsep ↦ ⟨isVerticalMember_lineMember, ?_⟩, fun q ↦
      isUnbeaded_lineMember h hvert (hlh · q) (hLO q) (hHI q) (hline q)⟩
  · change t ∈ Ioo ((v q.2).base.lo 2 0) ((v q.2).base.hi 2 (Fin.last _))
    rw [hl, hu]
    exact ⟨(hin 0 q).1.trans_lt ht.1, ht.2.trans_le (hin _ q).2⟩
  · refine (lineMember_congr (funext fun j ↦ ?_) (funext fun j ↦ ?_) fun _ _ _ _ ↦ rfl).trans
      (lineMember_chainMember h hvert a)
    · rw [hl]
      simp [LO, α]
    · rw [hu]
      simp [HI, β]
  · intro i
    simp only [lineMember_lo_last, lineMember_hi_last]
    have hx : β ((1 : I), a) i.castSucc < α ((1 : I), a) i.succ := by
      simp only [α, β, Set.Icc.coe_one, sub_self, zero_add, one_mul, Fin.val_castSucc,
        Fin.val_succ, Nat.cast_succ]
      exact (div_lt_div_iff_of_pos_right hd).2 (by linarith)
    change l i.castSucc a + β ((1 : I), a) i.castSucc * (u i.castSucc a - l i.castSucc a) <
      l i.succ a + α ((1 : I), a) i.succ * (u i.succ a - l i.succ a)
    nlinarith [mul_pos (sub_pos.2 hx) (sub_pos.2 (hlu i.castSucc a)),
      mul_nonneg (sub_nonneg.2 (hα ((1 : I), a) i.succ).2)
        (sub_nonneg.2 (hml a (Fin.castSucc_le_succ i))),
      mul_nonneg (hα ((1 : I), a) i.succ).1 (sub_nonneg.2 (hmu a (Fin.castSucc_le_succ i)))]
  · intro i
    simp only [lineMember_lo_last, lineMember_hi_last]
    have hs := hsep.2 i
    rw [hl, hu] at hs
    exact (hin _ (r, a)).2.trans_lt (hs.trans_le (hin _ (r, a)).1)

/-- **Lines with separated intervals move to lines with the standard intervals.** -/
theorem exists_timingMotion (hsep : ∀ s, IsSeparatedMember (v s)) :
    ∃ Φ : I × P → TangMember (beadPlane S) K, IsBeadFamily c Φ ∧
      (∀ q, IsSeparatedMember (Φ q)) ∧ (∀ a, Φ ((0 : I), a) = v a) ∧
      (∀ a, IsStandardTimed (Φ ((1 : I), a))) ∧
      (∀ r a, IsStandardTimed (v a) → IsStandardTimed (Φ (r, a))) ∧
      ∀ q, IsUnbeaded c (v q.2) → IsUnbeaded c (Φ q) := by
  obtain ⟨l, u, hl, hu, hlu, hml, hmu⟩ := exists_lastEnds h.isTangFamily
  have hls : ∀ s i, u (Fin.castSucc i) s < l i.succ s := fun s i ↦ by
    have := (hsep s).2 i
    rwa [hl, hu] at this
  let LO : Fin (K 2 + 1) → C(I × P, ℝ) := fun j ↦
    ⟨fun q ↦ (1 - (q.1 : ℝ)) * l j q.2 + (q.1 : ℝ) * standardLo (K 2) j, by fun_prop⟩
  let HI : Fin (K 2 + 1) → C(I × P, ℝ) := fun j ↦
    ⟨fun q ↦ (1 - (q.1 : ℝ)) * u j q.2 + (q.1 : ℝ) * standardHi (K 2) j, by fun_prop⟩
  have hcomb : ∀ (r : I) {x y x' y' : ℝ}, x < y → x' < y' →
      (1 - (r : ℝ)) * x + r * x' < (1 - (r : ℝ)) * y + r * y' := fun r x y x' y' h₁ h₂ ↦ by
    rcases r.2.1.lt_or_eq with h0 | h0
    · nlinarith [mul_nonneg (sub_nonneg.2 r.2.2) (sub_nonneg.2 h₁.le)]
    · rw [← h0]
      linarith
  have hlh : ∀ j q, LO j q < HI j q := fun j q ↦
    hcomb q.1 (hlu j q.2) (standardLo_lt_standardHi j)
  have hgap : ∀ q i, HI (Fin.castSucc i) q < LO i.succ q := fun q i ↦
    hcomb q.1 (hls q.2 i) (standard_separated i)
  have hLO : ∀ q, Monotone fun j ↦ LO j q := fun q ↦
    (monotone_of_separated (hlh · q) (hgap q)).1
  have hHI : ∀ q, Monotone fun j ↦ HI j q := fun q ↦
    (monotone_of_separated (hlh · q) (hgap q)).2
  let x : I × P → Fin (2 * K 2 + 1 + 1) → ℝ := fun q k ↦ intervalKnot (LO · q) (HI · q) k
  let y : I × P → Fin (2 * K 2 + 1 + 1) → ℝ := fun q k ↦ intervalKnot (l · q.2) (u · q.2) k
  have hx : ∀ q, StrictMono (x q) := fun q ↦ Fin.strictMono_iff_lt_succ.2 fun k ↦
    intervalKnot_lt (hlh · q) (hgap q) k k.2
  have hy : ∀ q, StrictMono (y q) := fun q ↦ Fin.strictMono_iff_lt_succ.2 fun k ↦
    intervalKnot_lt (hlu · q.2) (hls q.2) k k.2
  have hxc : Continuous x := continuous_pi fun k ↦ by
    simp only [x, intervalKnot]
    split_ifs <;> fun_prop
  have hyc : Continuous y := continuous_pi fun k ↦ by
    simp only [y, intervalKnot]
    split_ifs <;> fun_prop
  let ψ : I × P → ℝ → ℝ := fun q ↦ knotMap (x q) (y q)
  have hψc : Continuous fun a : (I × P) × ℝ ↦ ψ a.1 a.2 := by
    have h0 : ContinuousOn (fun a : ℝ × (I × P) ↦ knotMap (x a.2) (y a.2) a.1) univ :=
      ((continuousMultilinearCurryFin0 ℝ ℝ ℝ).continuous.comp_continuousOn
        ((isSmoothAlongFibres_knotMap hxc hyc hx).2 0)).congr fun a _ ↦ by
          simp [iteratedFDeriv_zero_eq_comp]
    exact h0.comp_continuous (f := fun a : (I × P) × ℝ ↦ (a.2, a.1)) (by fun_prop) fun _ ↦ trivial
  have hψm : ∀ q, StrictMono (ψ q) := fun q ↦
    strictMono_of_deriv_pos (deriv_knotMap_pos (hx q) (hy q))
  have hψl : ∀ q j, ψ q (LO j q) = l j q.2 := fun q j ↦ by
    have h' := knotMap_knot (a := y q) (hx q) ⟨2 * (j : ℕ), by omega⟩
    simp only [x, y, intervalKnot_two_mul] at h'
    exact h'
  have hψr : ∀ q j, ψ q (HI j q) = u j q.2 := fun q j ↦ by
    have h' := knotMap_knot (a := y q) (hx q) ⟨2 * (j : ℕ) + 1, by omega⟩
    simp only [x, y, intervalKnot_two_mul_add_one] at h'
    exact h'
  have hline : ∀ q e z, (chainMember c (v q.2)).label e = some z →
      IsLineHeight c (LO · q) (HI · q) z.1.1.2.1 (lineHeight (v q.2) e ∘ ψ q) := fun q e z hz ↦ by
    have hf := (isLineHeight_of_label h hvert hz).2
    rw [hl, hu] at hf
    exact hf.reparam (fun j ↦ hlu j q.2) (hml q.2) (hmu q.2) (hlh · q) (hLO q) (hHI q)
      (hψc.comp (f := fun t ↦ (q, t)) (by fun_prop)) (hψm q) (fun j ↦ (hψl q j).ge)
      fun j ↦ (hψr q j).le
  refine ⟨fun q ↦ lineMember (chainMember c (v q.2)) (LO · q) (HI · q)
      fun e ↦ lineHeight (v q.2) e ∘ ψ q,
    isBeadFamily_lineMember ((isTangFamily_chainMember h hvert).comp ⟨Prod.snd, continuous_snd⟩)
      hlh hLO hHI (continuousOn_lineHeight_comp h hvert hψc fun q t ht ↦ ?_) hline,
    fun q ↦ ⟨isVerticalMember_lineMember, fun i ↦ ?_⟩, fun a ↦ ?_,
    fun a ↦ ⟨isVerticalMember_lineMember, ?_, ?_⟩,
    fun r a hst ↦ ⟨isVerticalMember_lineMember, ?_, ?_⟩, fun q ↦
      isUnbeaded_lineMember h hvert (hlh · q) (hLO q) (hHI q) (hline q)⟩
  · change ψ q t ∈ Ioo ((v q.2).base.lo 2 0) ((v q.2).base.hi 2 (Fin.last _))
    rw [hl, hu]
    exact ⟨(hψl q 0).ge.trans_lt (hψm q ht.1), (hψm q ht.2).trans_le (hψr q _).le⟩
  · simp only [lineMember_lo_last, lineMember_hi_last]
    exact hgap q i
  · have hxy : x ((0 : I), a) = y ((0 : I), a) := funext fun k ↦ by simp [x, y, LO, HI]
    refine (lineMember_congr (funext fun j ↦ ?_) (funext fun j ↦ ?_) fun e _ t _ ↦ ?_).trans
      (lineMember_chainMember h hvert a)
    · rw [hl]
      simp [LO]
    · rw [hu]
      simp [HI]
    · simp only [Function.comp_apply, ψ, hxy, knotMap_self (hy _)]
  · rw [lineMember_lo_last]
    exact funext fun j ↦ by simp [LO]
  · rw [lineMember_hi_last]
    exact funext fun j ↦ by simp [HI]
  · rw [lineMember_lo_last]
    refine funext fun j ↦ ?_
    have : l j a = standardLo (K 2) j := congrFun ((hl a).symm.trans hst.2.1) j
    simp only [LO, ContinuousMap.coe_mk, this]
    ring
  · rw [lineMember_hi_last]
    refine funext fun j ↦ ?_
    have : u j a = standardHi (K 2) j := congrFun ((hu a).symm.trans hst.2.2) j
    simp only [HI, ContinuousMap.coe_mk, this]
    ring

omit hvert in
/-- **Lines with the standard intervals move to standard lines.** -/
theorem exists_heightMotion (hst : ∀ s, IsStandardTimed (v s)) :
    ∃ Φ : I × P → TangMember (beadPlane S) K, IsBeadFamily c Φ ∧
      (∀ q, IsStandardTimed (Φ q)) ∧ (∀ a, Φ ((0 : I), a) = v a) ∧
      (∀ a, IsStandardMember c (Φ ((1 : I), a))) ∧
      (∀ r a, IsStandardMember c (v a) → IsStandardMember c (Φ (r, a))) ∧
      ∀ q, IsUnbeaded c (v q.2) → IsUnbeaded c (Φ q) := by
  have hvert : ∀ s, IsVerticalMember (v s) := fun s ↦ (hst s).1
  have hμ := isTangFamily_chainMember h hvert
  have hμq := hμ.comp (⟨Prod.snd, continuous_snd⟩ : C(I × P, P))
  set m := K 2
  let LO : Fin (m + 1) → C(I × P, ℝ) := fun j ↦ ContinuousMap.const _ (standardLo m j)
  let HI : Fin (m + 1) → C(I × P, ℝ) := fun j ↦ ContinuousMap.const _ (standardHi m j)
  set J := Ioo (standardLo m 0) (standardHi m (Fin.last m))
  have ha : (1 / 2 : ℝ) ∈ J := by
    have := Nat.cast_nonneg (α := ℝ) m
    simp only [J, standardLo, standardHi, mem_Ioo, Fin.val_zero, Nat.cast_zero, Fin.val_last]
    constructor <;> linarith
  let A : I × P → ℝ := fun q ↦ min (2 * (q.1 : ℝ)) 1
  let B : I × P → ℝ := fun q ↦ max (2 * (q.1 : ℝ) - 1) 0
  let M : I × P → Canon.Bordism.Ambient (2 + 0) → ℝ → ℝ := fun q e ↦
    runningMax (1 / 2) (lineHeight (v q.2) e)
  let H : I × P → Canon.Bordism.Ambient (2 + 0) → ℝ → ℝ := fun q e t ↦
    (1 - B q) * ((1 - A q) * lineHeight (v q.2) e t + A q * M q e t) +
      B q * standardHeight (chainMember c (v q.2)) e t
  have hheight := continuousOn_lineHeight_comp h hvert (LO := LO) (HI := HI) (ψ := fun _ t ↦ t)
    continuous_snd fun q t ht ↦ by
      change t ∈ Ioo ((v q.2).base.lo 2 0) ((v q.2).base.hi 2 (Fin.last _))
      rw [(hst q.2).2.1, (hst q.2).2.2]
      exact ht
  have hM : ContinuousOn (fun a : (Canon.Bordism.Ambient (2 + 0) × (I × P)) × ℝ ↦
      M a.1.2 a.1.1 a.2) (lineDomain (fun q : I × P ↦ chainMember c (v q.2)) LO HI) :=
    continuousOn_runningMax (g := fun x : Canon.Bordism.Ambient (2 + 0) × (I × P) ↦
      lineHeight (v x.2.2) x.1) hheight fun a ha' u hu ↦
        ⟨ha'.1, IsLineHeight.Icc_min_subset (lo := standardLo m) (hi := standardHi m) ha ha'.2 hu⟩
  have hheightM : ∀ q e z, (chainMember c (v q.2)).label e = some z → ∀ r ∈ Icc (0 : ℝ) 1,
      IsLineHeight c (standardLo m) (standardHi m) z.1.1.2.1
        fun t ↦ (1 - r) * lineHeight (v q.2) e t + r * M q e t := fun q e z hz r hr ↦ by
    obtain ⟨he, hf⟩ := isLineHeight_of_label h hvert hz
    rw [(hst q.2).2.1, (hst q.2).2.2] at hf
    exact hf.toRunningMax standardLo_lt_standardHi monotone_standardLo monotone_standardHi ha
      (hM.comp (f := fun t : ℝ ↦ ((e, q), t)) (by fun_prop) fun t ht ↦ ⟨he, ht⟩) hr
  have hline : ∀ q e z, (chainMember c (v q.2)).label e = some z →
      IsLineHeight c (standardLo m) (standardHi m) z.1.1.2.1 (H q e) := fun q e z hz ↦ by
    rcases le_total (2 * (q.1 : ℝ)) 1 with hr | hr
    · have := hheightM q e z hz (2 * (q.1 : ℝ)) ⟨by linarith [q.1.2.1], hr⟩
      simpa [H, A, B, min_eq_left hr, max_eq_right (sub_nonpos.2 hr)] using this
    · have h₁ : IsLineHeight c (standardLo m) (standardHi m) z.1.1.2.1 (M q e) := by
        simpa using hheightM q e z hz 1 (right_mem_Icc.2 zero_le_one)
      obtain ⟨he, hf⟩ := isLineHeight_of_label h hvert hz
      rw [(hst q.2).2.1, (hst q.2).2.2] at hf
      have := h₁.convexCombo standardLo_lt_standardHi monotone_standardLo monotone_standardHi
        (isLineHeight_standardHeight hz) (fun i ↦ (hf.monotoneOn_runningMax ha).mono ?_)
        (fun i hne ↦ ?_) (r := 2 * (q.1 : ℝ) - 1) ⟨sub_nonneg.2 hr, by linarith [q.1.2.2]⟩
      · simpa [H, A, B, min_eq_right hr, max_eq_left (sub_nonneg.2 hr)] using this
      · rintro t ⟨ht, ht'⟩
        refine ⟨le_trans ?_ ht.1, ht'.2⟩
        have := Nat.cast_nonneg (α := ℝ) (i : ℕ)
        simp only [standardHi, Fin.val_castSucc]
        linarith
      · rw [standardHeight, hz, Option.elim_some]
        exact strictMonoOn_chainHeight z.1.1.2.2 hne
  have hAc : Continuous A := by fun_prop
  have hBc : Continuous B := by fun_prop
  have hH : ContinuousOn (fun a : (Canon.Bordism.Ambient (2 + 0) × (I × P)) × ℝ ↦
      H a.1.2 a.1.1 a.2) (lineDomain (fun q : I × P ↦ chainMember c (v q.2)) LO HI) := by
    have hq : Continuous fun a : (Canon.Bordism.Ambient (2 + 0) × (I × P)) × ℝ ↦ a.1.2 := by
      fun_prop
    exact ((continuousOn_const.sub (hBc.comp hq).continuousOn).mul
      (((continuousOn_const.sub (hAc.comp hq).continuousOn).mul hheight).add
        ((hAc.comp hq).continuousOn.mul hM))).add
      ((hBc.comp hq).continuousOn.mul (continuousOn_standardHeight hμq LO HI))
  refine ⟨fun q ↦ lineMember (chainMember c (v q.2)) (standardLo m) (standardHi m) (H q),
    isBeadFamily_lineMember hμq (fun j _ ↦ standardLo_lt_standardHi j) (fun _ ↦ monotone_standardLo)
      (fun _ ↦ monotone_standardHi) hH hline,
    fun q ↦ ⟨isVerticalMember_lineMember, lineMember_lo_last, lineMember_hi_last⟩, fun a ↦ ?_,
    fun a ↦ ?_, fun r a hstd ↦ ?_, fun q ↦
      isUnbeaded_lineMember h hvert standardLo_lt_standardHi monotone_standardLo
        monotone_standardHi (hline q)⟩
  · refine (lineMember_congr (hst a).2.1.symm (hst a).2.2.symm fun e _ t _ ↦ ?_).trans
      (lineMember_chainMember h hvert a)
    simp [H, A, B]
  · have heq : lineMember (chainMember c (v a)) (standardLo m) (standardHi m) (H ((1 : I), a)) =
        standardLines (chainMember c (v a)) :=
      lineMember_congr rfl rfl fun e _ t _ ↦ by norm_num [H, A, B]
    change IsStandardMember c (lineMember _ _ _ _)
    rw [heq, IsStandardMember, chainMember_standardLines hμ]
  · obtain ⟨w, -, hwv⟩ := hμ.exists_label
    have hval : ∀ e ∈ (chainMember c (v a)).base.union, ∀ t ∈ J,
        lineHeight (v a) e t = standardHeight (chainMember c (v a)) e t := fun e he t ht ↦ by
      conv_lhs => rw [show v a = standardLines (chainMember c (v a)) from hstd]
      have hin : linePoint e t ∈ lineSet (chainMember c (v a)) (standardLo (K 2))
          (standardHi (K 2)) := ⟨by rwa [lineFoot_linePoint], by rwa [linePoint_last]⟩
      simp only [lineHeight, standardLines, lineMember, if_pos hin, lineFoot_linePoint,
        (hwv ⟨(e, a), he⟩).1, linePoint_last, Option.map_some, Option.elim_some]
      rfl
    have heq : lineMember (chainMember c (v a)) (standardLo m) (standardHi m) (H (r, a)) =
        standardLines (chainMember c (v a)) := lineMember_congr rfl rfl fun e he t ht ↦ by
      have hmono : Monotone (standardHeight (chainMember c (v a)) e) := by
        rw [standardHeight, (hwv ⟨(e, a), he⟩).1, Option.elim_some]
        exact monotone_chainHeight (w ⟨(e, a), he⟩).1.1.2.2
      have hMh : M (r, a) e t = lineHeight (v a) e t :=
        runningMax_of_monotoneOn fun u₁ hu₁ u₂ hu₂ hle ↦ by
          rw [hval e he _ (IsLineHeight.Icc_min_subset ha ht hu₁),
            hval e he _ (IsLineHeight.Icc_min_subset ha ht hu₂)]
          exact hmono hle
      simp only [H, hMh, hval e he t ht]
      ring
    change IsStandardMember c (lineMember _ _ _ _)
    rw [heq, IsStandardMember, chainMember_standardLines hμ]

end HigherFusion.Bead

end
