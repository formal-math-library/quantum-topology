import Canon.HigherFusion.Ribbon.Proofs.Bead.ChainColours
import Canon.HigherFusion.Ribbon.Proofs.BeadUnbeaded
import Mathlib.Topology.Order.Compact

/-!
# Heights along one vertical line

Along a vertical line a height passes the middles upwards, away from the intervals.  So its zones
rise along the line and are constant on each interval: they form a chain.  Such a height moves,
with its chain, along changes of the times, to its running maximum and to convex combinations of
monotone heights of one chain.

## Main definitions

* `HigherFusion.Bead.zoneOf c x`: the number of middles below `x`.
* `HigherFusion.Bead.IsLineHeight c lo hi n f`: heights along a line with chain `n`.
* `HigherFusion.Bead.runningMax a f`: the largest value since time `a`, afterwards.

## Main results

* `HigherFusion.Bead.mem_beadZone_iff`: the zones are the fibres of `zoneOf` off the middles.
* `HigherFusion.Bead.IsLineHeight.monotone_zone`: the chain rises.
* `HigherFusion.Bead.IsLineHeight.reparam`, `IsLineHeight.toRunningMax`,
  `IsLineHeight.convexCombo`: the moves.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace HigherFusion.Bead

variable {c : ℕ}

/-- The number of middles below a height. -/
def zoneOf (c : ℕ) (x : ℝ) : Fin (c + 1) :=
  ⟨((Finset.univ : Finset (Fin c)).filter fun i : Fin c ↦ (i : ℝ) + 1 / 2 < x).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin c))⟩

/-- Its value. -/
theorem val_zoneOf (c : ℕ) (x : ℝ) : (zoneOf c x : ℕ) =
    ((Finset.univ : Finset (Fin c)).filter fun i : Fin c ↦ (i : ℝ) + 1 / 2 < x).card :=
  rfl

/-- Heights on the two sides of a middle have different numbers. -/
theorem zoneOf_lt_of_middle {x y z : ℝ} (hz : IsMiddle c z) (hx : x ≤ z) (hy : z < y) :
    zoneOf c x < zoneOf c y := by
  obtain ⟨j, hj, rfl⟩ := hz
  rw [Fin.lt_def, val_zoneOf, val_zoneOf]
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i hi ↦ ?_).2 ⟨⟨j, hj⟩, ?_, ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans_le (hx.trans hy.le)
  · simpa using hy
  · simpa using hx

/-- The middles below a height of the zone `j` are the first `j`. -/
theorem zoneOf_of_mem_beadZone {j : Fin (c + 1)} {x : ℝ} (h : x ∈ beadZone c j) :
    zoneOf c x = j := by
  have hiff : ∀ i : Fin c, (i : ℝ) + 1 / 2 < x ↔ (i : ℕ) < (j : ℕ) := fun i ↦ by
    have h' := mem_iInter.1 h i
    split at h' <;> rename_i hi
    · exact iff_of_true h' hi
    · exact iff_of_false (lt_asymm (mem_Iio.1 h')) hi
  refine Fin.ext ?_
  rw [val_zoneOf]
  rw [show ((Finset.univ : Finset (Fin c)).filter fun i : Fin c ↦ (i : ℝ) + 1 / 2 < x) =
    Finset.univ.filter fun i : Fin c ↦ (i : ℕ) < (j : ℕ) from Finset.filter_congr fun i _ ↦ hiff i]
  rw [Fin.card_filter_val_lt, min_eq_right (Nat.le_of_lt_succ j.2)]

/-- **The zones are the heights off the middles by their number of middles below.** -/
theorem mem_beadZone_iff {j : Fin (c + 1)} {x : ℝ} :
    x ∈ beadZone c j ↔ ¬ IsMiddle c x ∧ zoneOf c x = j := by
  refine ⟨fun h ↦ ⟨not_isMiddle_of_mem_beadZone h, zoneOf_of_mem_beadZone h⟩, ?_⟩
  rintro ⟨hx, rfl⟩
  obtain ⟨i, hi⟩ := exists_mem_beadZone hx
  rwa [zoneOf_of_mem_beadZone hi]

/-- Off the middles the number of middles below is locally constant. -/
theorem eventually_zoneOf_eq {x : ℝ} (hx : ¬ IsMiddle c x) :
    ∀ᶠ y in 𝓝 x, zoneOf c y = zoneOf c x := by
  filter_upwards [(isOpen_beadZone c (zoneOf c x)).mem_nhds (mem_beadZone_iff.2 ⟨hx, rfl⟩)]
    with y hy using zoneOf_of_mem_beadZone hy

/-- A height along a line: continuous, passing the middles upwards, at no middle in an interval,
with the given zone at the middle of each interval. -/
structure IsLineHeight {m : ℕ} (c : ℕ) (lo hi : Fin (m + 1) → ℝ) (n : Fin (m + 1) → Fin (c + 1))
    (f : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn f (Ioo (lo 0) (hi (Fin.last m)))
  crossing : ∀ t ∈ Ioo (lo 0) (hi (Fin.last m)), IsMiddle c (f t) →
    ∀ᶠ t' in 𝓝 t, (t' < t → f t' < f t) ∧ (t < t' → f t < f t')
  avoid : ∀ t ∈ Ioo (lo 0) (hi (Fin.last m)), IsMiddle c (f t) → ∀ j, t ∉ Icc (lo j) (hi j)
  zone : ∀ j, zoneOf c (f ((lo j + hi j) / 2)) = n j

variable {m : ℕ} {lo hi : Fin (m + 1) → ℝ} {n : Fin (m + 1) → Fin (c + 1)} {f : ℝ → ℝ}

/-- The middle of an interval is a time of the box. -/
theorem midpoint_mem_Ioo (hlh : ∀ j, lo j < hi j) (hlo : Monotone lo) (hhi : Monotone hi)
    (j : Fin (m + 1)) : (lo j + hi j) / 2 ∈ Ioo (lo 0) (hi (Fin.last m)) := by
  have h₁ := hlo (Fin.zero_le j)
  have h₂ := hhi (Fin.le_last j)
  have h₃ := hlh j
  constructor <;> linarith

namespace IsLineHeight

/-- Above a middle the height stays. -/
theorem lt_of_middle_le (h : IsLineHeight c lo hi n f) {y : ℝ} (hy : IsMiddle c y) {t₁ t₂ : ℝ}
    (h₁ : t₁ ∈ Ioo (lo 0) (hi (Fin.last m))) (h₂ : t₂ ∈ Ioo (lo 0) (hi (Fin.last m)))
    (hlt : t₁ < t₂) (hf : y ≤ f t₁) : y < f t₂ := by
  have hsub : Icc t₁ t₂ ⊆ Ioo (lo 0) (hi (Fin.last m)) :=
    fun t ht ↦ ⟨h₁.1.trans_le ht.1, ht.2.trans_lt h₂.2⟩
  -- just after the first time the height is above
  obtain ⟨a, hat₁, hat₂, ha⟩ : ∃ a, t₁ ≤ a ∧ a < t₂ ∧ y < f a := by
    rcases hf.lt_or_eq with hlt' | heq
    · exact ⟨t₁, le_rfl, hlt, hlt'⟩
    · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (h.crossing t₁ h₁ (heq ▸ hy))
      refine ⟨min (t₁ + ε / 2) ((t₁ + t₂) / 2), le_min (by linarith) (by linarith),
        (min_le_right _ _).trans_lt (by linarith), heq ▸ (hball ?_).2 (lt_min (by linarith)
          (by linarith))⟩
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 (lt_min (by linarith) (by linarith)))]
      linarith [min_le_left (t₁ + ε / 2) ((t₁ + t₂) / 2)]
  by_contra hle
  let Z : Set ℝ := {t ∈ Icc a t₂ | f t ≤ y}
  have hsub' : Icc a t₂ ⊆ Ioo (lo 0) (hi (Fin.last m)) :=
    (Icc_subset_Icc_left hat₁).trans hsub
  have hfc := h.continuousOn.mono hsub'
  have hZc : IsClosed Z := hfc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hZb : BddBelow Z := ⟨a, fun t ht ↦ ht.1.1⟩
  obtain ⟨hzI, hzy⟩ :=
    hZc.csInf_mem ⟨t₂, right_mem_Icc.2 hat₂.le, not_lt.1 hle⟩ hZb
  set z := sInf Z
  have haz : a < z := lt_of_le_of_ne hzI.1 fun e ↦ (ha.trans_le (e ▸ hzy)).false
  have hbefore : ∀ t ∈ Ico a z, y < f t := fun t ht ↦ not_le.1 fun hft ↦
    not_le.2 ht.2 (csInf_le hZb ⟨⟨ht.1, ht.2.le.trans hzI.2⟩, hft⟩)
  have hzy' : f z = y := by
    refine le_antisymm hzy ?_
    have : (𝓝[Ico a z] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
      rw [closure_Ico haz.ne]
      exact right_mem_Icc.2 haz.le)
    exact ge_of_tendsto ((hfc z hzI).mono fun t ht ↦ ⟨ht.1, ht.2.le.trans hzI.2⟩)
      (eventually_nhdsWithin_of_forall fun t ht ↦ (hbefore t ht).le)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (h.crossing z (hsub' hzI) (hzy' ▸ hy))
  have hmax : max a (z - ε / 2) < z := max_lt haz (by linarith)
  refine (hbefore _ ⟨le_max_left _ _, hmax⟩).not_gt (hzy' ▸ (hball ?_).1 hmax)
  rw [Real.dist_eq, abs_of_neg (sub_neg.2 hmax)]
  linarith [le_max_right a (z - ε / 2)]

/-- Below a middle the height was. -/
theorem lt_of_le_middle (h : IsLineHeight c lo hi n f) {y : ℝ} (hy : IsMiddle c y) {t₁ t₂ : ℝ}
    (h₁ : t₁ ∈ Ioo (lo 0) (hi (Fin.last m))) (h₂ : t₂ ∈ Ioo (lo 0) (hi (Fin.last m)))
    (hlt : t₁ < t₂) (hf : f t₂ ≤ y) : f t₁ < y :=
  not_le.1 fun h' ↦ (h.lt_of_middle_le hy h₁ h₂ hlt h').not_ge hf

/-- The zones rise along the line. -/
theorem zoneOf_le (h : IsLineHeight c lo hi n f) {t₁ t₂ : ℝ}
    (h₁ : t₁ ∈ Ioo (lo 0) (hi (Fin.last m))) (h₂ : t₂ ∈ Ioo (lo 0) (hi (Fin.last m)))
    (hle : t₁ ≤ t₂) : zoneOf c (f t₁) ≤ zoneOf c (f t₂) := by
  rcases hle.lt_or_eq with hlt | rfl
  · rw [Fin.le_def, val_zoneOf, val_zoneOf]
    refine Finset.card_le_card fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact h.lt_of_middle_le ⟨i, i.2, rfl⟩ h₁ h₂ hlt hi.le
  · exact le_rfl

/-- The zone is constant on an interval. -/
theorem zoneOf_eq_of_mem (h : IsLineHeight c lo hi n f) (hlh : ∀ j, lo j < hi j)
    (hlo : Monotone lo) (hhi : Monotone hi) {j : Fin (m + 1)} {t : ℝ}
    (ht : t ∈ Ioo (lo 0) (hi (Fin.last m))) (htj : t ∈ Icc (lo j) (hi j)) :
    ¬ IsMiddle c (f t) ∧ zoneOf c (f t) = n j := by
  refine ⟨fun hm ↦ h.avoid t ht hm j htj, ?_⟩
  rw [← h.zone j]
  set J := Icc (lo j) (hi j) ∩ Ioo (lo 0) (hi (Fin.last m))
  have hJ : IsPreconnected J :=
    ((convex_Icc (lo j) (hi j)).inter (convex_Ioo _ _)).isPreconnected
  have hmid : (lo j + hi j) / 2 ∈ J :=
    ⟨⟨by linarith [hlh j], by linarith [hlh j]⟩, midpoint_mem_Ioo hlh hlo hhi j⟩
  refine hJ.constant (f := fun t ↦ zoneOf c (f t)) (fun x hx ↦ ?_) ⟨htj, ht⟩ hmid
  refine continuousWithinAt_const.congr_of_eventuallyEq ?_ rfl (f := fun _ ↦ zoneOf c (f x))
  exact ((h.continuousOn x hx.2).mono inter_subset_right).eventually
    (eventually_zoneOf_eq fun hm ↦ h.avoid x hx.2 hm j hx.1)

/-- **The chain of a line rises.** -/
theorem monotone_zone (h : IsLineHeight c lo hi n f) (hlh : ∀ j, lo j < hi j)
    (hlo : Monotone lo) (hhi : Monotone hi) : Monotone n := fun i j hij ↦ by
  rw [← h.zone i, ← h.zone j]
  refine h.zoneOf_le (midpoint_mem_Ioo hlh hlo hhi i) (midpoint_mem_Ioo hlh hlo hhi j) ?_
  linarith [hlo hij, hhi hij]

/-- A height moved by a change of times which takes each new interval into the old one. -/
theorem reparam (h : IsLineHeight c lo hi n f) (hlh : ∀ j, lo j < hi j) (hlo : Monotone lo)
    (hhi : Monotone hi) {lo' hi' : Fin (m + 1) → ℝ} (hlh' : ∀ j, lo' j < hi' j)
    (hlo' : Monotone lo') (hhi' : Monotone hi') {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hψm : StrictMono ψ) (hl : ∀ j, lo j ≤ ψ (lo' j)) (hr : ∀ j, ψ (hi' j) ≤ hi j) :
    IsLineHeight c lo' hi' n (f ∘ ψ) := by
  have hmaps : MapsTo ψ (Ioo (lo' 0) (hi' (Fin.last m))) (Ioo (lo 0) (hi (Fin.last m))) :=
    fun t ht ↦ ⟨(hl 0).trans_lt (hψm ht.1), (hψm ht.2).trans_le (hr _)⟩
  have hint : ∀ {j t}, t ∈ Icc (lo' j) (hi' j) → ψ t ∈ Icc (lo j) (hi j) := fun {j t} ht ↦
    ⟨(hl j).trans (hψm.monotone ht.1), (hψm.monotone ht.2).trans (hr j)⟩
  refine ⟨h.continuousOn.comp hψ.continuousOn hmaps, fun t ht hm ↦ ?_,
    fun t ht hm j htj ↦ h.avoid _ (hmaps ht) hm j (hint htj), fun j ↦ ?_⟩
  · filter_upwards [(hψ.tendsto t).eventually (h.crossing _ (hmaps ht) hm)] with t' ht'
    exact ⟨fun hlt ↦ ht'.1 (hψm hlt), fun hlt ↦ ht'.2 (hψm hlt)⟩
  · exact (h.zoneOf_eq_of_mem hlh hlo hhi (hmaps (midpoint_mem_Ioo hlh' hlo' hhi' j))
      (hint ⟨by linarith [hlh' j], by linarith [hlh' j]⟩)).2

end IsLineHeight

/-- The largest value of a function from time `a`, or from the time itself if earlier, to a
time. -/
def runningMax (a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup (f '' Icc (min a t) t)

/-- It is attained. -/
theorem exists_runningMax_eq {a t : ℝ} (hf : ContinuousOn f (Icc (min a t) t)) :
    ∃ u ∈ Icc (min a t) t, runningMax a f t = f u ∧ ∀ u' ∈ Icc (min a t) t, f u' ≤ f u := by
  obtain ⟨u, hu, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (min_le_right a t)) hf
  refine ⟨u, hu, ?_, hmax⟩
  exact IsGreatest.csSup_eq ⟨mem_image_of_mem f hu, forall_mem_image.2 hmax⟩

/-- A function monotone from `a` on is its own running maximum. -/
theorem runningMax_of_monotoneOn {a t : ℝ} (hf : MonotoneOn f (Icc (min a t) t)) :
    runningMax a f t = f t :=
  IsGreatest.csSup_eq ⟨mem_image_of_mem f (right_mem_Icc.2 (min_le_right a t)),
    forall_mem_image.2 fun _ hu ↦ hf hu (right_mem_Icc.2 (min_le_right a t)) hu.2⟩

namespace IsLineHeight

/-- The times since `a`, or before it, are in the box. -/
theorem Icc_min_subset {a t : ℝ} (ha : a ∈ Ioo (lo 0) (hi (Fin.last m)))
    (ht : t ∈ Ioo (lo 0) (hi (Fin.last m))) :
    Icc (min a t) t ⊆ Ioo (lo 0) (hi (Fin.last m)) :=
  fun _ hu ↦ ⟨(lt_min ha.1 ht.1).trans_le hu.1, hu.2.trans_lt ht.2⟩

/-- The height and its running maximum lie on the same sides of the middles. -/
theorem runningMax_sign (h : IsLineHeight c lo hi n f) {a t : ℝ}
    (ha : a ∈ Ioo (lo 0) (hi (Fin.last m))) (ht : t ∈ Ioo (lo 0) (hi (Fin.last m))) {y : ℝ}
    (hy : IsMiddle c y) :
    (f t < y → runningMax a f t < y) ∧ (f t = y → runningMax a f t = y) ∧
      f t ≤ runningMax a f t := by
  have hsub := Icc_min_subset ha ht
  obtain ⟨u, hu, he, hmax⟩ := exists_runningMax_eq (h.continuousOn.mono hsub)
  refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, he ▸ hmax t (right_mem_Icc.2 (min_le_right a t))⟩
  · rw [he]
    rcases hu.2.lt_or_eq with hut | rfl
    · exact h.lt_of_le_middle hy (hsub hu) ht hut hlt.le
    · exact hlt
  · rw [he]
    rcases hu.2.lt_or_eq with hut | rfl
    · exact absurd (hmax t (right_mem_Icc.2 (min_le_right a t)))
        (not_le.2 (heq ▸ h.lt_of_le_middle hy (hsub hu) ht hut heq.le))
    · exact heq

/-- **The running maximum is monotone**, from `a` on. -/
theorem monotoneOn_runningMax (h : IsLineHeight c lo hi n f) {a : ℝ}
    (ha : a ∈ Ioo (lo 0) (hi (Fin.last m))) :
    MonotoneOn (runningMax a f) (Ico a (hi (Fin.last m))) := fun t₁ h₁ t₂ h₂ hle ↦ by
  have hm : ∀ {t}, t ∈ Ico a (hi (Fin.last m)) → t ∈ Ioo (lo 0) (hi (Fin.last m)) :=
    fun ht ↦ ⟨ha.1.trans_le ht.1, ht.2⟩
  obtain ⟨u₁, hu₁, he₁, -⟩ :=
    exists_runningMax_eq (h.continuousOn.mono (Icc_min_subset ha (hm h₁)))
  obtain ⟨u₂, hu₂, he₂, hmax⟩ :=
    exists_runningMax_eq (h.continuousOn.mono (Icc_min_subset ha (hm h₂)))
  rw [he₁, he₂]
  refine hmax u₁ ⟨?_, hu₁.2.trans hle⟩
  rw [min_eq_left h₂.1]
  rw [min_eq_left h₁.1] at hu₁
  exact hu₁.1

/-- A function on the same sides of the middles is such a height. -/
theorem of_sign (h : IsLineHeight c lo hi n f) (hlh : ∀ j, lo j < hi j) (hlo : Monotone lo)
    (hhi : Monotone hi) {g : ℝ → ℝ} (hg : ContinuousOn g (Ioo (lo 0) (hi (Fin.last m))))
    (hlt : ∀ t ∈ Ioo (lo 0) (hi (Fin.last m)), ∀ y, IsMiddle c y → f t < y → g t < y)
    (heq : ∀ t ∈ Ioo (lo 0) (hi (Fin.last m)), ∀ y, IsMiddle c y → f t = y → g t = y)
    (hgt : ∀ t ∈ Ioo (lo 0) (hi (Fin.last m)), ∀ y, IsMiddle c y → y < f t → y < g t) :
    IsLineHeight c lo hi n g := by
  have hback : ∀ t ∈ Ioo (lo 0) (hi (Fin.last m)), ∀ y, IsMiddle c y → g t = y → f t = y :=
    fun t ht y hy he ↦ (lt_trichotomy (f t) y).elim (fun h' ↦ absurd he (hlt t ht y hy h').ne)
      fun h' ↦ h'.elim id fun h' ↦ absurd he (hgt t ht y hy h').ne'
  refine ⟨hg, fun t ht hm ↦ ?_,
    fun t ht hm ↦ h.avoid t ht (hback t ht _ hm rfl ▸ hm : IsMiddle c (f t)), fun j ↦ ?_⟩
  · have hft : f t = g t := hback t ht _ hm rfl
    filter_upwards [h.crossing t ht (hft ▸ hm), isOpen_Ioo.mem_nhds ht] with t' ht' ht''
    exact ⟨fun hl ↦ hlt t' ht'' _ hm (hft ▸ ht'.1 hl), fun hl ↦ hgt t' ht'' _ hm (hft ▸ ht'.2 hl)⟩
  · rw [← h.zone j]
    have ht := midpoint_mem_Ioo hlh hlo hhi j
    refine Fin.ext ?_
    rw [val_zoneOf, val_zoneOf]
    refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
    refine ⟨fun h' ↦ ?_, hgt _ ht _ ⟨i, i.2, rfl⟩⟩
    exact not_le.1 fun hle ↦ hle.lt_or_eq.elim
      (fun hl ↦ (hlt _ ht _ ⟨i, i.2, rfl⟩ hl).not_gt h')
      fun he ↦ (heq _ ht _ ⟨i, i.2, rfl⟩ he ▸ h').false

/-- The heights on the way to the running maximum. -/
theorem toRunningMax (h : IsLineHeight c lo hi n f) (hlh : ∀ j, lo j < hi j) (hlo : Monotone lo)
    (hhi : Monotone hi) {a : ℝ} (ha : a ∈ Ioo (lo 0) (hi (Fin.last m)))
    (hc : ContinuousOn (Bead.runningMax a f) (Ioo (lo 0) (hi (Fin.last m)))) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    IsLineHeight c lo hi n fun t ↦ (1 - r) * f t + r * Bead.runningMax a f t := by
  refine h.of_sign hlh hlo hhi ((continuousOn_const.mul h.continuousOn).add
    (continuousOn_const.mul hc)) (fun t ht y hy hlt ↦ ?_) (fun t ht y hy heq ↦ ?_)
    fun t ht y hy hgt ↦ ?_
  · exact convex_Iio (𝕜 := ℝ) y hlt ((h.runningMax_sign ha ht hy).1 hlt) (sub_nonneg.2 hr.2)
      hr.1 (sub_add_cancel 1 r)
  · rw [(h.runningMax_sign ha ht hy).2.1 heq, heq]
    ring
  · exact convex_Ioi (𝕜 := ℝ) y hgt (hgt.trans_le (h.runningMax_sign ha ht hy).2.2)
      (sub_nonneg.2 hr.2) hr.1 (sub_add_cancel 1 r)

/-- **Monotone heights of one chain combine.**  The second is to rise strictly between intervals
of different zones. -/
theorem convexCombo (h : IsLineHeight c lo hi n f) (hlh : ∀ j, lo j < hi j) (hlo : Monotone lo)
    (hhi : Monotone hi) {g : ℝ → ℝ} (hg : IsLineHeight c lo hi n g)
    (hfm : ∀ i : Fin m, MonotoneOn f (Icc (hi i.castSucc) (lo i.succ) ∩
      Ioo (lo 0) (hi (Fin.last m))))
    (hgm : ∀ i : Fin m, n i.castSucc ≠ n i.succ →
      StrictMonoOn g (Icc (hi i.castSucc) (lo i.succ)))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    IsLineHeight c lo hi n fun t ↦ (1 - r) * f t + r * g t := by
  rcases hr.1.lt_or_eq with hr0 | rfl
  swap
  · simpa using h
  let φ : ℝ → ℝ := fun t ↦ (1 - r) * f t + r * g t
  have hmix : ∀ {t j}, t ∈ Ioo (lo 0) (hi (Fin.last m)) → ¬ IsMiddle c (f t) →
      zoneOf c (f t) = n j → ¬ IsMiddle c (g t) → zoneOf c (g t) = n j →
      ¬ IsMiddle c (φ t) ∧ zoneOf c (φ t) = n j := fun {t j} _ hf₁ hf₂ hg₁ hg₂ ↦
    mem_beadZone_iff.1 (convex_beadZone c (n j) (mem_beadZone_iff.2 ⟨hf₁, hf₂⟩)
      (mem_beadZone_iff.2 ⟨hg₁, hg₂⟩) (sub_nonneg.2 hr.2) hr.1 (sub_add_cancel 1 r))
  have hinside : ∀ {t j}, t ∈ Ioo (lo 0) (hi (Fin.last m)) → t ∈ Icc (lo j) (hi j) →
      ¬ IsMiddle c (φ t) ∧ zoneOf c (φ t) = n j := fun ht htj ↦
    hmix ht (h.zoneOf_eq_of_mem hlh hlo hhi ht htj).1 (h.zoneOf_eq_of_mem hlh hlo hhi ht htj).2
      (hg.zoneOf_eq_of_mem hlh hlo hhi ht htj).1 (hg.zoneOf_eq_of_mem hlh hlo hhi ht htj).2
  refine ⟨(continuousOn_const.mul h.continuousOn).add (continuousOn_const.mul hg.continuousOn),
    fun t ht hm ↦ ?_, fun t ht hm j htj ↦ (hinside ht htj).1 hm,
    fun j ↦ (hinside (midpoint_mem_Ioo hlh hlo hhi j)
      ⟨by linarith [hlh j], by linarith [hlh j]⟩).2⟩
  -- a middle is reached in a gap
  obtain ⟨i, hi₁, hi₂⟩ : ∃ i : Fin m, hi i.castSucc < t ∧ t < lo i.succ := by
    have hout : ∀ j, t < lo j ∨ hi j < t := fun j ↦
      or_iff_not_and_not.2 fun ⟨h₁, h₂⟩ ↦ (hinside ht ⟨not_lt.1 h₁, not_lt.1 h₂⟩).1 hm
    have hlast : t < lo (Fin.last m) := (hout _).resolve_right fun h' ↦ (h'.trans ht.2).false
    have h0 : hi 0 < t := (hout 0).resolve_left fun h' ↦ (h'.trans ht.1).false
    classical
    obtain ⟨j, hj, hmin⟩ : ∃ j, t < lo j ∧ ∀ j' < j, ¬ t < lo j' :=
      ⟨_, Fin.find_spec (p := fun j ↦ t < lo j) ⟨_, hlast⟩,
        fun j' hj' ↦ Fin.find_min (p := fun j ↦ t < lo j) ⟨_, hlast⟩ hj'⟩
    obtain ⟨i, rfl⟩ : ∃ i : Fin m, i.succ = j := Fin.exists_succ_eq.2 fun h' ↦ by
      subst h'
      linarith [hlh 0]
    exact ⟨i, (hout _).resolve_left (hmin _ Fin.castSucc_lt_succ), hj⟩
  have hgap : Icc (hi i.castSucc) (lo i.succ) ⊆ Ioo (lo 0) (hi (Fin.last m)) := fun u hu ↦
    ⟨((hlo (Fin.zero_le _)).trans_lt (hlh _)).trans_le hu.1,
      hu.2.trans_lt ((hlh _).trans_le (hhi (Fin.le_last _)))⟩
  have htI : t ∈ Icc (hi i.castSucc) (lo i.succ) := ⟨hi₁.le, hi₂.le⟩
  by_cases hne : n i.castSucc = n i.succ
  · refine absurd hm ?_
    have hle : hi i.castSucc ≤ lo i.succ := hi₁.le.trans hi₂.le
    have hsame : ∀ {k : ℝ → ℝ}, IsLineHeight c lo hi n k →
        ¬ IsMiddle c (k t) ∧ zoneOf c (k t) = n i.castSucc := fun {k} hk ↦ by
      have h₁ := hk.zoneOf_eq_of_mem hlh hlo hhi (hgap (left_mem_Icc.2 hle))
        ⟨(hlh _).le, le_rfl⟩
      have h₂ := hk.zoneOf_eq_of_mem hlh hlo hhi (hgap (right_mem_Icc.2 hle))
        ⟨le_rfl, (hlh _).le⟩
      refine ⟨fun hmk ↦ ?_, le_antisymm ?_ ?_⟩
      · have hb₁ := hk.lt_of_le_middle hmk (hgap (left_mem_Icc.2 hle)) ht hi₁ le_rfl
        have hb₂ := hk.lt_of_middle_le hmk ht (hgap (right_mem_Icc.2 hle)) hi₂ le_rfl
        have := zoneOf_lt_of_middle hmk hb₁.le hb₂
        rw [h₁.2, h₂.2, hne] at this
        exact this.false
      · rw [hne, ← h₂.2]
        exact hk.zoneOf_le ht (hgap (right_mem_Icc.2 hle)) hi₂.le
      · rw [← h₁.2]
        exact hk.zoneOf_le (hgap (left_mem_Icc.2 hle)) ht hi₁.le
    exact (hmix ht (hsame h).1 (hsame h).2 (hsame hg).1 (hsame hg).2).1
  · have hmono : StrictMonoOn φ (Icc (hi i.castSucc) (lo i.succ)) := fun u hu u' hu' huu ↦ by
      have h₁ := hfm i ⟨hu, hgap hu⟩ ⟨hu', hgap hu'⟩ huu.le
      exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 hr.2))
        (mul_lt_mul_of_pos_left (hgm i hne hu hu' huu) hr0)
    filter_upwards [Icc_mem_nhds hi₁ hi₂] with t' ht'
    exact ⟨fun hl ↦ hmono ht' htI hl, fun hl ↦ hmono htI ht' hl⟩

end IsLineHeight

end HigherFusion.Bead

end
