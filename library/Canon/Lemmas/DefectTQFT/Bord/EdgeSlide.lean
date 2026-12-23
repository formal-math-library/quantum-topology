/-
Isotopies of a labelled complex along an edge.
-/
import Canon.Lemmas.DefectTQFT.Bord.ConeIsotopy
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.EdgePath

/-!
# Sliding along an edge

An increasing map of an edge of a labelled complex onto itself is the end of an isotopy of the whole
complex, which keeps every open simplex and rests outside a neighbourhood of the open edge.

## Main definitions and results

* `DefectTQFT.StratifiedComplex.slide k τ`: the increasing map `k`, run up to the time `τ`.
* `DefectTQFT.StratifiedComplex.exists_isotopy_edge_near`: the isotopy, with small support.
* `DefectTQFT.StratifiedComplex.exists_isotopy_edge`: the isotopy.
-/

open Set DecompositionSpace
open scoped unitInterval

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {Q : StratifiedComplex L c} {a b : ℕ}

/-- The weights of two vertices may be distributed anew as long as none becomes zero. -/
theorem mem_points_of_add_eq (hab : a ≠ b) (y : Q.Space) {w : ℕ → ℝ}
    (hw : ∀ v, v ≠ a → v ≠ b → w v = y.1 v) (hs : w a + w b = y.1 a + y.1 b)
    (ha : 0 ≤ w a) (hb : 0 ≤ w b) (ha0 : w a = 0 ↔ y.1 a = 0) (hb0 : w b = 0 ↔ y.1 b = 0) :
    w ∈ Q.points ∧ Q.support w = Q.support y.1 := by
  have h0 : ∀ v, w v = 0 ↔ y.1 v = 0 := fun v => by
    by_cases h : v = a
    · rwa [h]
    · by_cases h' : v = b
      · rwa [h']
      · rw [hw v h h']
  have hsupp : Q.support w = Q.support y.1 := Finset.filter_congr fun v _ => not_congr (h0 v)
  refine ⟨⟨fun v => ?_, fun v hv => (h0 v).2 (y.2.2.1 v hv), hsupp ▸ y.2.2.2.1, ?_⟩, hsupp⟩
  · by_cases h : v = a
    · rwa [h]
    · by_cases h' : v = b
      · rwa [h']
      · exact (hw v h h').symm ▸ y.2.1 v
  · rw [← y.2.2.2.2, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    have h1 : ∀ v, v ∉ Q.vertexFinset → w v - y.1 v = 0 := fun v hv => by
      rw [(h0 v).2 (y.2.2.1 v hv), y.2.2.1 v hv, sub_zero]
    have h2 : ∀ v, v ∉ ({a, b} : Finset ℕ) → w v - y.1 v = 0 := fun v hv => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      rw [hw v hv.1 hv.2, sub_self]
    rw [Finset.sum_subset (Finset.subset_union_left (s₂ := {a, b})) fun v _ hv => h1 v hv,
      ← Finset.sum_subset (Finset.subset_union_right (s₁ := Q.vertexFinset)) fun v _ hv => h2 v hv,
      Finset.sum_pair hab]
    linarith

/-- Two barycentric coordinates have at most the sum one. -/
theorem add_le_one (hab : a ≠ b) (y : Q.Space) : y.1 a + y.1 b ≤ 1 := by
  rw [← y.2.2.2.2, ← Finset.sum_pair hab,
    Finset.sum_subset (Finset.subset_union_left (s₂ := {a, b})) fun v _ hv => y.2.2.1 v hv]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun v _ _ => y.2.1 v

/-- The increasing map `k` of the interval, run up to the time `τ`. -/
def slide (k : I → I) (τ : ℝ) (u : I) : ℝ := (1 - τ) * u + τ * k u

variable {k : I → I}

theorem strictMono_slide (hk : StrictMono k) {τ : ℝ} (hτ : τ ∈ I) : StrictMono (slide k τ) :=
  fun u v h => by
    have h1 : (k u : ℝ) < k v := hk h
    have h2 : (u : ℝ) < v := h
    unfold slide
    rcases hτ.1.eq_or_lt with rfl | h0
    · simpa using h2
    · nlinarith [mul_lt_mul_of_pos_left h1 h0, hτ.2]

theorem slide_zero (h0 : k 0 = 0) (τ : ℝ) : slide k τ 0 = 0 := by simp [slide, h0]

theorem slide_one (h1 : k 1 = 1) (τ : ℝ) : slide k τ 1 = 1 := by simp [slide, h1]

theorem slide_eq_zero_iff (hk : StrictMono k) (h0 : k 0 = 0) {τ : ℝ} (hτ : τ ∈ I) {u : I} :
    slide k τ u = 0 ↔ (u : ℝ) = 0 :=
  ⟨fun h => congrArg Subtype.val ((strictMono_slide hk hτ).injective (h.trans
    (slide_zero h0 τ).symm)), fun h => (Subtype.ext h : u = 0) ▸ slide_zero h0 τ⟩

theorem slide_eq_one_iff (hk : StrictMono k) (h1 : k 1 = 1) {τ : ℝ} (hτ : τ ∈ I) {u : I} :
    slide k τ u = 1 ↔ (u : ℝ) = 1 :=
  ⟨fun h => congrArg Subtype.val ((strictMono_slide hk hτ).injective (h.trans
    (slide_one h1 τ).symm)), fun h => (Subtype.ext h : u = 1) ▸ slide_one h1 τ⟩

theorem slide_mem (hk : StrictMono k) (h0 : k 0 = 0) (h1 : k 1 = 1) {τ : ℝ} (hτ : τ ∈ I) (u : I) :
    slide k τ u ∈ I :=
  ⟨(slide_zero h0 τ).symm.trans_le ((strictMono_slide hk hτ).monotone unitInterval.nonneg'),
    ((strictMono_slide hk hτ).monotone unitInterval.le_one').trans_eq (slide_one h1 τ)⟩

theorem exists_slide_eq (hk : Continuous k) (h0 : k 0 = 0) (h1 : k 1 = 1) (τ : ℝ) (v : I) :
    ∃ u : I, slide k τ u = v :=
  mem_range_of_exists_le_of_exists_ge (by unfold slide; fun_prop)
    ⟨0, (slide_zero h0 τ).trans_le v.2.1⟩ ⟨1, v.2.2.trans_eq (slide_one h1 τ).symm⟩

/-- **Sliding along an edge, nearby.**  An increasing map `k` of the interval is, on the edge of `a`
and `b`, the end of an isotopy of the complex, which keeps every open simplex and moves only points
near those of the edge that `k` moves. -/
theorem exists_isotopy_edge_near (hab : a ≠ b) (hQ : {a, b} ∈ Q.faces) (hkc : Continuous k)
    (h0 : k 0 = 0) (h1 : k 1 = 1) (hk : StrictMono k) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    ∃ H : SupportedIsotopy Q.Space {y | 1 - ε < y.1 a + y.1 b ∧
        ∃ u : I, y.1 b = (y.1 a + y.1 b) * u ∧ k u ≠ u},
      (∀ t y, Q.support (H.slice t y).1 = Q.support y.1) ∧
      ∀ u : I, H.slice 1 (edgePoint hab hQ u) = edgePoint hab hQ (k u) := by
  -- the total weight of the edge, the time and the place on the edge
  let s : Q.Space → ℝ := fun y => y.1 a + y.1 b
  let τ : I × Q.Space → ℝ := fun p => p.1 * max 0 (1 - (1 - s p.2) / ε)
  let u : Q.Space → I := fun y => projIcc 0 1 zero_le_one (y.1 b / max (s y) (1 / 2))
  let δ : I × Q.Space → ℝ := fun p => τ p * (s p.2 * k (u p.2) - p.2.1 b)
  let w : I × Q.Space → ℕ → ℝ := fun p => p.2.1 + δ p • (Pi.single b 1 - Pi.single a 1)
  have hwa : ∀ p, w p a = p.2.1 a - δ p := fun p => by simp [w, hab]; ring
  have hwb : ∀ p, w p b = p.2.1 b + δ p := fun p => by simp [w, hab.symm]
  have hwv : ∀ p v, v ≠ a → v ≠ b → w p v = p.2.1 v := fun p v h h' => by simp [w, h, h']
  have hδ0 : ∀ p, s p.2 ≤ 1 - ε → δ p = 0 := fun p hp => by
    have : max 0 (1 - (1 - s p.2) / ε) = 0 :=
      max_eq_left (sub_nonpos.2 ((one_le_div hε).2 (by linarith)))
    simp [δ, τ, this]
  have hτ : ∀ p, 0 ≤ τ p ∧ τ p ≤ 1 := fun p => by
    have : 0 ≤ (1 - s p.2) / ε := div_nonneg (sub_nonneg.2 (add_le_one hab p.2)) hε.le
    exact ⟨mul_nonneg p.1.2.1 (le_max_left _ _), mul_le_one₀ p.1.2.2 (le_max_left _ _)
      (max_le zero_le_one (by linarith))⟩
  have hu : ∀ y, 1 - ε < s y → s y * u y = y.1 b := fun y hy => by
    have hy' : 1 / 2 ≤ s y := by linarith
    have h1 : y.1 b / max (s y) (1 / 2) ∈ Icc (0 : ℝ) 1 := by
      rw [max_eq_left hy']
      exact ⟨div_nonneg (y.2.1 b) (by linarith), div_le_one_of_le₀
        (by linarith [y.2.1 a, show s y = y.1 a + y.1 b from rfl]) (by linarith)⟩
    simp only [u, projIcc_of_mem _ h1, max_eq_left hy']
    field_simp
  have hwb' : ∀ p, 1 - ε < s p.2 → w p b = s p.2 * slide k (τ p) (u p.2) := fun p h => by
    rw [hwb, ← hu p.2 h]
    simp only [δ, ← hu p.2 h, slide]
    ring
  have hrest : ∀ p, s p.2 ≤ 1 - ε → w p = p.2.1 := fun p h => by simp [w, hδ0 p h]
  have hws : ∀ p, w p a + w p b = s p.2 := fun p => by
    rw [hwa, hwb]
    ring
  have hw : ∀ p, w p ∈ Q.points ∧ Q.support (w p) = Q.support p.2.1 := fun p => by
    rcases le_or_gt (s p.2) (1 - ε) with h | h
    · exact (hrest p h).symm ▸ ⟨p.2.2, rfl⟩
    · have hB := hwb' p h
      have hs0 : 0 < s p.2 := by linarith
      have hy : p.2.1 a = s p.2 * (1 - u p.2) := by
        rw [mul_sub, hu p.2 h, mul_one]
        exact (add_sub_cancel_right _ _).symm
      have hA : w p a = s p.2 * (1 - slide k (τ p) (u p.2)) := by
        rw [mul_sub, ← hB, mul_one, ← hws, add_sub_cancel_right]
      have hm := slide_mem hk h0 h1 (hτ p) (u p.2)
      refine mem_points_of_add_eq hab p.2 (hwv p) (hws p) ?_ ?_ ?_ ?_
      · exact hA ▸ mul_nonneg hs0.le (sub_nonneg.2 hm.2)
      · exact hB ▸ mul_nonneg hs0.le hm.1
      · rw [hA, hy, mul_eq_zero_iff_left hs0.ne', mul_eq_zero_iff_left hs0.ne', sub_eq_zero,
          sub_eq_zero, eq_comm, slide_eq_one_iff hk h1 (hτ p), eq_comm]
      · rw [hB, ← hu p.2 h, mul_eq_zero_iff_left hs0.ne', mul_eq_zero_iff_left hs0.ne',
          slide_eq_zero_iff hk h0 (hτ p)]
  let T : I × Q.Space → I × Q.Space := fun p => (p.1, ⟨w p, (hw p).1⟩)
  have hTc : Continuous T := by
    have hv : ∀ v, Continuous fun y : Q.Space => y.1 v := fun v =>
      (continuous_apply v).comp continuous_subtype_val
    have hs : Continuous s := (hv a).add (hv b)
    have hu : Continuous u := continuous_projIcc.comp ((hv b).div (hs.max continuous_const)
      fun y => (lt_max_of_lt_right one_half_pos).ne')
    have hτ : Continuous τ := (continuous_subtype_val.comp continuous_fst).mul
      (continuous_const.max (continuous_const.sub
        ((continuous_const.sub (hs.comp continuous_snd)).div_const ε)))
    have hδ : Continuous δ := hτ.mul (((hs.comp continuous_snd).mul (continuous_subtype_val.comp
      (hkc.comp (hu.comp continuous_snd)))).sub ((hv b).comp continuous_snd))
    exact continuous_fst.prodMk (((continuous_subtype_val.comp continuous_snd).add
      (hδ.smul continuous_const)).subtype_mk _)
  have hext : ∀ {y z : Q.Space}, s y = s z → y.1 b = z.1 b →
      (∀ v, v ≠ a → v ≠ b → y.1 v = z.1 v) → y = z := fun {y z} hs hb hv =>
    Subtype.ext (funext fun v => by
      by_cases h : v = a
      · have : y.1 a + y.1 b = z.1 a + z.1 b := hs
        rw [h]
        linarith
      · by_cases h' : v = b
        · rwa [h']
        · exact hv v h h')
  have hTb : Function.Bijective T := by
    refine ⟨fun ⟨t, y⟩ ⟨t', z⟩ h => ?_, fun ⟨t, z⟩ => ?_⟩
    · obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
      have e : w (t, y) = w (t, z) := congrArg Subtype.val h
      have hs : s y = s z := by rw [← hws (t, y), ← hws (t, z), e]
      refine Prod.ext rfl ?_
      rcases le_or_gt (s y) (1 - ε) with h1 | h1
      · exact Subtype.ext ((hrest (t, y) h1).symm.trans (e.trans (hrest (t, z) (hs ▸ h1))))
      · have hτ' : τ (t, y) = τ (t, z) := by simp only [τ, hs]
        have h2 := congrFun e b
        rw [hwb' (t, y) h1, hwb' (t, z) (hs ▸ h1), ← hτ', ← hs, mul_right_inj' (by linarith)] at h2
        refine hext hs ?_ fun v hv hv' => ?_
        · rw [← hu y h1, ← hu z (hs ▸ h1), hs, (strictMono_slide hk (hτ (t, y))).injective h2]
        · rw [← hwv (t, y) v hv hv', ← hwv (t, z) v hv hv', e]
    · rcases le_or_gt (s z) (1 - ε) with h | h
      · exact ⟨(t, z), Prod.ext rfl (Subtype.ext (hrest (t, z) h))⟩
      · obtain ⟨v, hv⟩ := exists_slide_eq hkc h0 h1 (τ (t, z)) (u z)
        have hs0 : 0 < s z := by linarith
        let f : ℕ → ℝ := Function.update (Function.update z.1 a (s z * (1 - v))) b (s z * v)
        have hfa : f a = s z * (1 - v) := by simp [f, hab]
        have hfb : f b = s z * v := by simp [f]
        have hfs : f a + f b = s z := by
          rw [hfa, hfb]
          ring
        have hza : z.1 a = s z * (1 - u z) := by
          rw [mul_sub, hu z h, mul_one]
          exact (add_sub_cancel_right _ _).symm
        have hf : f ∈ Q.points := by
          refine (mem_points_of_add_eq hab z (fun i hi hi' => by simp [f, hi, hi']) hfs
            (hfa ▸ mul_nonneg hs0.le (sub_nonneg.2 v.2.2)) (hfb ▸ mul_nonneg hs0.le v.2.1)
            ?_ ?_).1
          · rw [hfa, hza, mul_eq_zero_iff_left hs0.ne', mul_eq_zero_iff_left hs0.ne', sub_eq_zero,
              sub_eq_zero, eq_comm, ← slide_eq_one_iff hk h1 (hτ (t, z)), hv, eq_comm]
          · rw [hfb, ← hu z h, mul_eq_zero_iff_left hs0.ne', mul_eq_zero_iff_left hs0.ne',
              ← slide_eq_zero_iff hk h0 (hτ (t, z)), hv]
        have hsf : s ⟨f, hf⟩ = s z := hfs
        have huf : u ⟨f, hf⟩ = v := Subtype.ext (mul_left_cancel₀ hs0.ne' (by
          rw [← hsf, hu _ (hsf ▸ h), hsf]
          exact hfb))
        have hτf : τ (t, ⟨f, hf⟩) = τ (t, z) := by simp only [τ, hsf]
        refine ⟨(t, ⟨f, hf⟩), Prod.ext rfl (hext ((hws _).trans hsf) ?_ fun i hi hi' => ?_)⟩
        · exact (hwb' _ (hsf ▸ h)).trans (by rw [huf, hτf, hv, hsf, hu z h])
        · exact (hwv _ i hi hi').trans (by simp [f, hi, hi'])
  let T' : I × Q.Space ≃ₜ I × Q.Space :=
    hTc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective T hTb)
  have hT' : ∀ p, T' p = (p.1, ⟨w p, (hw p).1⟩) := fun _ => rfl
  refine ⟨⟨T', fun p => by rw [hT'], fun y => ?_, fun t y hy => ?_⟩, fun t y => (hw (t, y)).2,
    fun v => ?_⟩
  · exact Prod.ext rfl (Subtype.ext (by simp [hT', w, δ, τ]))
  · refine Prod.ext rfl (hext (hws (t, y)) ?_ (hwv (t, y)))
    show w (t, y) b = y.1 b
    rcases le_or_gt (s y) (1 - ε) with h | h
    · rw [hrest (t, y) h]
    · have h2 : k (u y) = u y := by
        by_contra hn
        exact hy ⟨h, u y, (hu y h).symm, hn⟩
      rw [hwb' (t, y) h, slide, h2, ← add_mul, sub_add_cancel, one_mul, hu y h]
  · have hpt : ∀ v : I, (edgePoint hab hQ v).1 a = 1 - v ∧ (edgePoint hab hQ v).1 b = v :=
      fun v => by simp [edgePoint_val v.2.1 v.2.2, hab, hab.symm]
    set y := edgePoint hab hQ v
    have hs : s y = 1 := by
      simp only [s, y, hpt]
      ring
    have hτ1 : τ (1, y) = 1 := by
      simp [τ, hs]
    have huv : u y = v := Subtype.ext (by
      have := hu y (by linarith)
      rwa [hs, one_mul, (hpt v).2] at this)
    have hB : w (1, y) b = k v := by
      rw [hwb' (1, y) (by show 1 - ε < s y; linarith), hτ1, huv, hs]
      simp [slide]
    have hy : ∀ i, i ≠ a → i ≠ b → ∀ v : I, (edgePoint hab hQ v).1 i = 0 := fun i hi hi' v => by
      simp [edgePoint_val v.2.1 v.2.2, hi, hi']
    refine hext ((hws (1, y)).trans ?_) (hB.trans (hpt (k v)).2.symm) fun i hi hi' => ?_
    · rw [show s (1, y).2 = 1 from hs]
      simp only [s, hpt]
      ring
    · exact (hwv _ i hi hi').trans ((hy i hi hi' v).trans (hy i hi hi' (k v)).symm)

/-- **Sliding along an edge.**  An increasing map `k` of the interval is, on the edge of `a` and
`b`, the end of an isotopy of the complex, which keeps every open simplex and rests outside a
neighbourhood of the open edge. -/
theorem exists_isotopy_edge (hab : a ≠ b) (hQ : {a, b} ∈ Q.faces) (hkc : Continuous k)
    (h0 : k 0 = 0) (h1 : k 1 = 1) (hk : StrictMono k) :
    ∃ H : SupportedIsotopy Q.Space {y | 1 / 2 < y.1 a + y.1 b ∧ y.1 a ≠ 0 ∧ y.1 b ≠ 0},
      (∀ t y, Q.support (H.slice t y).1 = Q.support y.1) ∧
      ∀ u : I, H.slice 1 (edgePoint hab hQ u) = edgePoint hab hQ (k u) := by
  obtain ⟨H, hH, hHk⟩ := exists_isotopy_edge_near hab hQ hkc h0 h1 hk one_half_pos le_rfl
  refine ⟨⟨H.track, H.fst_track, H.track_zero, fun t y hy => H.track_of_notMem t y ?_⟩, hH, hHk⟩
  rintro ⟨hs, u, hu, hku⟩
  have hs' : y.1 a + y.1 b ≠ 0 := by linarith
  refine hy ⟨by linarith, fun ha => hku ?_, fun hb => hku ?_⟩
  · have : (u : ℝ) = 1 := mul_left_cancel₀ hs' (by rw [← hu, ha, zero_add, mul_one])
    rw [show u = 1 from Subtype.ext this, h1]
  · have : (u : ℝ) = 0 := (mul_eq_zero.1 (hu.symm.trans hb)).resolve_left hs'
    rw [show u = 0 from Subtype.ext this, h0]

end DefectTQFT.StratifiedComplex
