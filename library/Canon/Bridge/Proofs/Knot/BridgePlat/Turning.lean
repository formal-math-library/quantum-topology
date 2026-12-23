import Canon.Bridge.Proofs.Knot.BridgePlat.Crossing

/-!
# The turning points of a knot in sliced position

At a turning parameter two neighbouring branches meet. When no other special height is between
two levels, the slice between them is a cup below the two branches of a lower turning point, or a
cap above those of an upper one, beside the other strands.

## Main results

* `Canon.BridgePlat.IsSlicedPosition.exists_cup`
* `Canon.BridgePlat.IsSlicedPosition.exists_cap`
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon.BridgePlat

open SlicedTangle

variable {K : Knot} {t : ℤ → ℝ} {c : ℝ}

/-- The levels enclose the height of one turning parameter and no other special height. -/
def IsTurningBand (K : Knot) (t : ℤ → ℝ) (i : ℤ) (r r' : ℝ) : Prop :=
  level K (t i) ∈ Ioo r r' ∧ ∀ s, Special K s → level K s ∈ Icc r r' → level K s = level K (t i)

/-- The ends of neighbouring branches point oppositely. -/
theorem endAt_add_one (i : ℤ) : endAt (i + 1) = (endAt i).flip := by
  simp [endAt, TangleEnd.flip, parity_simps, ← Int.not_even_iff_odd]

/-- The ends repeat with period four. -/
theorem endAt_emod (i : ℤ) : endAt (i % 4) = endAt i := by
  simp only [endAt, Prod.mk.injEq, true_and, decide_eq_decide, Int.even_iff]
  omega

namespace IsSlicedPosition

variable (h : IsSlicedPosition K t c)
include h

/-- On a branch the height stays between its values at the ends. -/
theorem level_mem_uIcc {i : ℤ} {p q s : ℝ} (hp : p ∈ Icc (t i) (t (i + 1)))
    (hq : q ∈ Icc (t i) (t (i + 1))) (hs : s ∈ Icc p q) :
    level K s ∈ uIcc (level K p) (level K q) := by
  have hs' : s ∈ Icc (t i) (t (i + 1)) := ⟨hp.1.trans hs.1, hs.2.trans hq.2⟩
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' (h.peaked_level.lt_succ i).le
    contDiff_level.continuous.continuousOn (h.injOn_level i) with hm | hm
  · exact Icc_subset_uIcc ⟨hm.monotoneOn hp hs' hs.1, hm.monotoneOn hs' hq hs.2⟩
  · exact Icc_subset_uIcc' ⟨hm.antitoneOn hs' hq hs.2, hm.antitoneOn hp hs' hs.1⟩

/-- A turning parameter ends the branch before it. -/
theorem mem_Icc_pred (i : ℤ) : t i ∈ Icc (t (i - 1)) (t (i - 1 + 1)) := by
  have := (h.peaked_level.lt_succ (i - 1)).le
  rw [sub_add_cancel] at this ⊢
  exact right_mem_Icc.2 this

/-- The branches repeat with the numbers modulo four. -/
theorem levels_emod (i : ℤ) : levels K t (i % 4) = levels K t i := by
  conv_rhs => rw [show i = i % 4 + 4 * (i / 4) by omega, h.levels_add_four]

/-- The points repeat with the numbers modulo four. -/
theorem place_emod {i : ℤ} {r : ℝ} (hr : r ∈ levels K t i) :
    place K t (i % 4) r = place K t i r := by
  conv_rhs => rw [show i = i % 4 + 4 * (i / 4) by omega,
    h.place_add_four _ (show r ∈ levels K t (i % 4) by rwa [h.levels_emod])]

/-- A branch reaches down to a lower turning parameter and up to an upper one. -/
theorem level_le_of_even {i n : ℤ} (hi : Even i) (hn : n = i ∨ n = i - 1) {u : ℝ}
    (hu : u ∈ levels K t n) : level K (t i) ≤ u := by
  obtain ⟨s, hs, rfl⟩ := hu
  rcases hn with rfl | rfl
  · have hm : StrictMonoOn (level K) (Icc (t n) (t (n + 1))) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_level.continuous.continuousOn
        fun v hv => h.peaked_level.rises n hi v (by rwa [interior_Icc] at hv)
    exact hm.monotoneOn (left_mem_Icc.2 (h.peaked_level.lt_succ n).le) hs hs.1
  · have hm : StrictAntiOn (level K) (Icc (t (i - 1)) (t (i - 1 + 1))) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _) contDiff_level.continuous.continuousOn
        fun v hv => h.peaked_level.falls (i - 1) (by simp [parity_simps, hi]) v
          (by rwa [interior_Icc] at hv)
    have := hm.antitoneOn hs (right_mem_Icc.2 (h.peaked_level.lt_succ (i - 1)).le) hs.2
    rwa [sub_add_cancel] at this

/-- A branch reaches up to an upper turning parameter and down to a lower one. -/
theorem le_level_of_odd {i n : ℤ} (hi : ¬ Even i) (hn : n = i ∨ n = i - 1) {u : ℝ}
    (hu : u ∈ levels K t n) : u ≤ level K (t i) := by
  obtain ⟨s, hs, rfl⟩ := hu
  rcases hn with rfl | rfl
  · have hm : StrictAntiOn (level K) (Icc (t n) (t (n + 1))) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _) contDiff_level.continuous.continuousOn
        fun v hv => h.peaked_level.falls n hi v (by rwa [interior_Icc] at hv)
    exact hm.antitoneOn (left_mem_Icc.2 (h.peaked_level.lt_succ n).le) hs hs.1
  · have hm : StrictMonoOn (level K) (Icc (t (i - 1)) (t (i - 1 + 1))) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_level.continuous.continuousOn
        fun v hv => h.peaked_level.rises (i - 1) (by simpa [parity_simps] using hi) v
          (by rwa [interior_Icc] at hv)
    have := hm.monotoneOn hs (right_mem_Icc.2 (h.peaked_level.lt_succ (i - 1)).le) hs.2
    rwa [sub_add_cancel] at this

section Band

variable {i : ℤ} {r r' : ℝ} (hb : IsTurningBand K t i r r')
include hb

/-- The band holds no double point. -/
theorem not_isCrossed_of_band {s : ℝ} (hs : level K s ∈ Icc r r') : ¬ IsCrossed K s := fun hc => by
  obtain ⟨k, hk⟩ := h.eq_add_int_of_deriv_eq_zero (h.peaked_level.crit i) (.inl hc)
    (hb.2 s (.inl hc) hs)
  exact h.deriv_level_ne hc (by rw [← deriv_level_add_int s k, ← hk]; exact h.peaked_level.crit i)

/-- The band holds no crossing. -/
theorem covers_band : Covers K [] r r' :=
  ⟨fun _ hx => absurd hx List.not_mem_nil, List.nodup_nil,
    fun _ hs hl => absurd hs (h.not_isCrossed_of_band hb (Ioo_subset_Icc_self hl))⟩

/-- Branches pass through special points in the band only where they meet at the turning
parameter. -/
theorem eq_or_eq_of_special {n : ℤ} (hn : n ∈ Ico (0 : ℤ) 4) {u : ℝ} (hu : u ∈ Icc r r')
    (hun : u ∈ levels K t n) (hs : Special K (param K t n u)) :
    u = level K (t i) ∧ (n = i % 4 ∨ n = (i - 1) % 4) := by
  have hlu : level K (param K t n u) = u := level_param hun
  have e := hb.2 _ hs (hlu.symm ▸ hu)
  refine ⟨hlu.symm.trans e, ?_⟩
  obtain ⟨k, hk⟩ := h.eq_add_int_of_deriv_eq_zero (h.peaked_level.crit i) hs e
  have hmem := param_mem hun
  rw [show param K t n u = t (i + 4 * -k) by
    rw [h.peaked_level.add_four_mul]; push_cast; linarith] at hmem
  have h₁ := h.peaked_level.strictMono.le_iff_le.1 hmem.1
  have h₂ := h.peaked_level.strictMono.le_iff_le.1 hmem.2
  have := hn.1; have := hn.2
  omega

/-- The other branches meet the band throughout or not at all. -/
theorem mem_levels_iff_band {n : ℤ} (hn : n ∈ Ico (0 : ℤ) 4) (hne : n ≠ i % 4)
    (hne' : n ≠ (i - 1) % 4) {u v : ℝ} (hu : u ∈ Icc r r') (hv : v ∈ Icc r r') :
    u ∈ levels K t n ↔ v ∈ levels K t n := by
  have key : ∀ m, m = n ∨ m = n + 1 → level K (t m) ∉ uIcc u v := fun m hm hmem => by
    have hI := uIcc_subset_Icc hu hv hmem
    have hs : Special K (t m) := .inr (h.peaked_level.crit m)
    obtain ⟨k, hk⟩ := h.eq_add_int_of_deriv_eq_zero (h.peaked_level.crit i) hs (hb.2 _ hs hI)
    rw [← h.peaked_level.add_four_mul] at hk
    have := h.peaked_level.strictMono.injective hk
    have := hn.1; have := hn.2
    omega
  exact h.mem_levels_iff_of_band (key n (.inl rfl)) (key (n + 1) (.inr rfl))

/-- Different branches are at different places in the band unless they meet at the turning
parameter. -/
theorem place_ne_band {a b : ℤ} (ha : a ∈ Ico (0 : ℤ) 4) (hb' : b ∈ Ico (0 : ℤ) 4) (hab : a ≠ b)
    (hor : a ≠ i % 4 ∧ a ≠ (i - 1) % 4 ∨ b ≠ i % 4 ∧ b ≠ (i - 1) % 4) {u : ℝ}
    (hu : u ∈ Icc r r') (hua : u ∈ levels K t a) (hub : u ∈ levels K t b) :
    place K t a u 0 ≠ place K t b u 0 := fun he => by
  have h₁ := (h.eq_or_eq_of_special hb ha hu hua (h.special_of_place_eq ha hb' hab hua hub he)).2
  have h₂ := (h.eq_or_eq_of_special hb hb' hu hub
    (h.special_of_place_eq hb' ha hab.symm hub hua he.symm)).2
  tauto

omit hb in
/-- Two branches that nowhere meet between two heights keep their order. -/
theorem lt_iff_lt {a b : ℤ} {u v : ℝ} (hua : uIcc u v ⊆ levels K t a)
    (hub : uIcc u v ⊆ levels K t b)
    (hne : ∀ w ∈ uIcc u v, place K t a w 0 ≠ place K t b w 0) :
    place K t a u 0 < place K t b u 0 ↔ place K t a v 0 < place K t b v 0 := by
  rw [← sub_neg, ← sub_neg (a := place K t a v 0)]
  exact neg_iff_neg_of_ne_zero (g := fun w => place K t a w 0 - place K t b w 0)
    (((h.continuousOn_place a 0).mono hua).sub ((h.continuousOn_place b 0).mono hub))
    fun w hw => sub_ne_zero.2 (hne w hw)

omit hb in
/-- The turning parameter is the meeting of its two branches. -/
theorem place_turning (i : ℤ) :
    place K t i (level K (t i)) = K.curve (t i) ∧
      place K t (i - 1) (level K (t i)) = K.curve (t i) := by
  constructor <;> rw [place, h.param_level]
  · exact left_mem_Icc.2 (h.peaked_level.lt_succ i).le
  · exact h.mem_Icc_pred i

/-- The knot runs from the branch before the turning parameter to the one after it. -/
theorem leads_turning {u : ℝ} (hu : u ∈ Icc r r') (hne : u ≠ level K (t i))
    (h₁ : u ∈ levels K t (i - 1)) (h₂ : u ∈ levels K t i) :
    K.1.Leads (place K t (i - 1) u) (place K t i u) := by
  have m₁ := param_mem h₁
  have m₂ := param_mem h₂
  rw [sub_add_cancel] at m₁
  refine ⟨component K, param K t (i - 1) u, param K t i u, ?_, rfl, rfl, fun w hw hd => ?_⟩
  · refine (m₁.2.trans m₂.1).lt_of_ne fun e => hne ?_
    have e' : param K t i u = t i := le_antisymm (e ▸ m₁.2) m₂.1
    rw [← e', level_param h₂]
  · rw [isDoublePoint_iff] at hd
    refine h.not_isCrossed_of_band hb ?_ hd
    have hh : level K (t i) ∈ Icc r r' := Ioo_subset_Icc_self hb.1
    rcases le_total w (t i) with hle | hle
    · have := h.level_mem_uIcc (i := i - 1) (param_mem h₁)
        (show t i ∈ Icc (t (i - 1)) (t (i - 1 + 1)) by
          rw [sub_add_cancel]; exact right_mem_Icc.2 (m₁.1.trans m₁.2))
        ⟨hw.1.le, hle⟩
      rw [level_param h₁] at this
      exact uIcc_subset_Icc hu hh this
    · have := h.level_mem_uIcc (i := i) (left_mem_Icc.2 (h.peaked_level.lt_succ i).le)
        (param_mem h₂) ⟨hle, hw.2.le⟩
      rw [level_param h₂] at this
      exact uIcc_subset_Icc hh hu this

/-- At the level where the two branches of the turning parameter are, either order of them with
the third branch is the order with the first. -/
theorem lt_prev_iff_lt {n : ℤ} (hn : n ∈ Ico (0 : ℤ) 4) (hne : n ≠ i % 4)
    (hne' : n ≠ (i - 1) % 4) {u : ℝ} (hu : u ∈ Icc r r') (hun : u ∈ levels K t n)
    (h₁ : u ∈ levels K t (i - 1)) (h₂ : u ∈ levels K t i) :
    (place K t n u 0 < place K t (i % 4) u 0 ↔ place K t n u 0 < place K t ((i - 1) % 4) u 0) ∧
      (place K t (i % 4) u 0 < place K t n u 0 ↔
        place K t ((i - 1) % 4) u 0 < place K t n u 0) := by
  set a := i % 4
  set b := (i - 1) % 4
  set h₀ := level K (t i)
  have hh : h₀ ∈ Icc r r' := Ioo_subset_Icc_self hb.1
  have ha4 : a ∈ Ico (0 : ℤ) 4 := ⟨by omega, by omega⟩
  have hb4 : b ∈ Ico (0 : ℤ) 4 := ⟨by omega, by omega⟩
  have hha : h₀ ∈ levels K t a :=
    (h.levels_emod i).symm ▸ ⟨t i, left_mem_Icc.2 (h.peaked_level.lt_succ i).le, rfl⟩
  have hhb : h₀ ∈ levels K t b := (h.levels_emod (i - 1)).symm ▸
    ⟨t i, h.mem_Icc_pred i, rfl⟩
  have hua : u ∈ levels K t a := (h.levels_emod i).symm ▸ h₂
  have hub : u ∈ levels K t b := (h.levels_emod (i - 1)).symm ▸ h₁
  have sub : ∀ {m}, u ∈ levels K t m → h₀ ∈ levels K t m → uIcc u h₀ ⊆ levels K t m :=
    fun {m} x y => (uIcc_subset_uIcc left_mem_uIcc right_mem_uIcc).trans
      ((isPreconnected_Icc.image _
        contDiff_level.continuous.continuousOn).ordConnected.uIcc_subset x y)
  have hnh : h₀ ∈ levels K t n := (h.mem_levels_iff_band hb hn hne hne' hu hh).1 hun
  have band : ∀ {w}, w ∈ uIcc u h₀ → w ∈ Icc r r' := fun hw => uIcc_subset_Icc hu hh hw
  have e : place K t a h₀ = place K t b h₀ := by
    rw [h.place_emod (h.levels_emod i ▸ hha), h.place_emod (h.levels_emod (i - 1) ▸ hhb)]
    exact (h.place_turning i).1.trans (h.place_turning i).2.symm
  constructor
  · rw [h.lt_iff_lt (sub hun hnh) (sub hua hha) fun w hw => h.place_ne_band hb hn ha4 hne
      (.inl ⟨hne, hne'⟩) (band hw) (sub hun hnh hw) (sub hua hha hw),
      h.lt_iff_lt (sub hun hnh) (sub hub hhb) fun w hw => h.place_ne_band hb hn hb4 hne'
        (.inl ⟨hne, hne'⟩) (band hw) (sub hun hnh hw) (sub hub hhb hw), e]
  · rw [h.lt_iff_lt (sub hua hha) (sub hun hnh) fun w hw => (h.place_ne_band hb hn ha4 hne
      (.inl ⟨hne, hne'⟩) (band hw) (sub hun hnh hw) (sub hua hha hw)).symm,
      h.lt_iff_lt (sub hub hhb) (sub hun hnh) fun w hw => (h.place_ne_band hb hn hb4 hne'
        (.inl ⟨hne, hne'⟩) (band hw) (sub hun hnh hw) (sub hub hhb hw)).symm, e]

/-- The other strands of the band are traced. -/
theorem tracedStrands_band {l : List ℤ}
    (hl : ∀ n ∈ l, r ∈ levels K t n ∧ r' ∈ levels K t n) :
    TracedStrands K.1 (ends l) (points K t r l) (points K t r' l) :=
  h.tracedStrands_points (hb.1.1.trans hb.1.2) l fun n hn =>
    ⟨(hl n hn).1, (hl n hn).2, fun _ _ hs => h.not_isCrossed_of_band hb (Ioo_subset_Icc_self hs)⟩

/-- A lower turning point is a cup between two levels. -/
theorem exists_cup (hi : Even i) (hr : Regular K r) (hr' : Regular K r') {L : List ℤ}
    (hL : IsLine K t r L) :
    ∃ (l m : List ℤ) (a b : ℤ), L = l ++ m ∧ IsLine K t r' (l ++ a :: b :: m) ∧
      endAt b = (endAt a).flip ∧
      TracedSlice K.1 ⟨ends l, .cup (endAt a), ends m⟩ (points K t r L)
        (points K t r' (l ++ a :: b :: m)) [] := by
  have hrr : r < r' := hb.1.1.trans hb.1.2
  have e' : r' ∈ Icc r r' := ⟨hrr.le, le_rfl⟩
  have e : r ∈ Icc r r' := ⟨le_rfl, hrr.le⟩
  have hout : ∀ n, n = i ∨ n = i - 1 → r ∉ levels K t n := fun n hn hm =>
    (h.level_le_of_even hi hn hm).not_gt hb.1.1
  have hin : ∀ n, n = i ∨ n = i - 1 → r' ∈ levels K t n := fun n hn => by
    have hl : level K (t i) ∈ levels K t n := by
      rcases hn with rfl | rfl
      · exact ⟨_, left_mem_Icc.2 (h.peaked_level.lt_succ n).le, rfl⟩
      · exact ⟨_, h.mem_Icc_pred i, rfl⟩
    obtain ⟨m, hm, hmem⟩ : ∃ m, ¬ Even m ∧ level K (t m) ∈ levels K t n := by
      rcases hn with rfl | rfl
      · exact ⟨n + 1, by simp [parity_simps, hi],
          ⟨_, right_mem_Icc.2 (h.peaked_level.lt_succ n).le, rfl⟩⟩
      · exact ⟨i - 1, by simp [parity_simps, hi],
          ⟨_, left_mem_Icc.2 (h.peaked_level.lt_succ (i - 1)).le, rfl⟩⟩
    have hhi : r' ≤ level K (t m) := by
      by_contra hlt
      have := hb.2 (t m) (.inr (h.peaked_level.crit m))
        ⟨(hb.1.1.trans ((h.peaked_level.low i hi).trans (h.peaked_level.high m hm))).le,
          (not_le.1 hlt).le⟩
      linarith [h.peaked_level.low i hi, h.peaked_level.high m hm]
    exact Icc_subset_levels hl hmem ⟨hb.1.2.le, hhi⟩
  set p := i % 4
  set q := (i - 1) % 4
  have hp4 : p ∈ Ico (0 : ℤ) 4 := ⟨by omega, by omega⟩
  have hq4 : q ∈ Ico (0 : ℤ) 4 := ⟨by omega, by omega⟩
  have hrp : r ∉ levels K t p := h.levels_emod i ▸ hout i (.inl rfl)
  have hrq : r ∉ levels K t q := h.levels_emod (i - 1) ▸ hout _ (.inr rfl)
  have hp : r' ∈ levels K t p := (h.levels_emod i).symm ▸ hin i (.inl rfl)
  have hq : r' ∈ levels K t q := (h.levels_emod (i - 1)).symm ▸ hin _ (.inr rfl)
  have hold : ∀ n ∈ L, n ∈ Ico (0 : ℤ) 4 ∧ n ≠ p ∧ n ≠ q ∧ r ∈ levels K t n ∧
      r' ∈ levels K t n := fun n hn => by
    obtain ⟨h4, hr⟩ := (hL.mem_iff n).1 hn
    have h₁ : n ≠ p := fun x => hrp (x ▸ hr)
    have h₂ : n ≠ q := fun x => hrq (x ▸ hr)
    exact ⟨h4, h₁, h₂, hr, (h.mem_levels_iff_band hb h4 h₁ h₂ e e').1 hr⟩
  have hpair : L.Pairwise fun x y => place K t x r' 0 < place K t y r' 0 :=
    hL.pairwise.imp_of_mem fun {x y} hx hy hxy => by
      obtain ⟨x4, x1, x2, xr, -⟩ := hold x hx
      obtain ⟨y4, y1, y2, yr, -⟩ := hold y hy
      have hsub : ∀ {n}, n ∈ L → uIcc r r' ⊆ levels K t n := fun {n} hn => by
        rw [uIcc_of_le hrr.le]
        exact Icc_subset_levels (hold n hn).2.2.2.1 (hold n hn).2.2.2.2
      exact (h.lt_iff_lt (hsub hx) (hsub hy) fun w hw => h.place_ne_band hb x4 y4
        (fun exy => lt_irrefl _ (exy ▸ hxy)) (.inl ⟨x1, x2⟩) (by rwa [uIcc_of_le hrr.le] at hw)
        (hsub hx hw) (hsub hy hw)).1 hxy
  obtain ⟨l, m, rfl, hl, hm⟩ := exists_split_of_pairwise
    (p := fun n => place K t n r' 0 < place K t p r' 0)
    (hpair.imp fun {x y} hxy hy => hxy.trans hy)
  obtain ⟨a, b, hab, hor⟩ : ∃ a b, place K t a r' 0 < place K t b r' 0 ∧
      (a = p ∧ b = q ∨ a = q ∧ b = p) := by
    have hpq : p ≠ q := by omega
    rcases (h.place_ne hr' hp4 hq4 hpq hp hq).lt_or_gt with hh | hh
    exacts [⟨p, q, hh, .inl ⟨rfl, rfl⟩⟩, ⟨q, p, hh, .inr ⟨rfl, rfl⟩⟩]
  have hflip : endAt b = (endAt a).flip := by
    have := endAt_add_one (i - 1)
    rw [sub_add_cancel] at this
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [endAt_emod, endAt_emod, this]; simp [TangleEnd.flip]
    · rw [endAt_emod, endAt_emod, this]
  have hnew : IsLine K t r' (l ++ a :: b :: m) := by
    have left : ∀ x ∈ l, ∀ y, y = a ∨ y = b → place K t x r' 0 < place K t y r' 0 :=
      fun x hx y hy => by
      obtain ⟨x4, x1, x2, -, xr'⟩ := hold x (List.mem_append.2 (.inl hx))
      have := (h.lt_prev_iff_lt hb x4 x1 x2 e' xr' (hin _ (.inr rfl)) (hin i (.inl rfl))).1
      rcases hy with rfl | rfl <;> rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | exact hl x hx | exact this.1 (hl x hx)
    have right : ∀ x ∈ m, ∀ y, y = a ∨ y = b → place K t y r' 0 < place K t x r' 0 :=
      fun x hx y hy => by
      obtain ⟨x4, x1, x2, -, xr'⟩ := hold x (List.mem_append.2 (.inr hx))
      have := (h.lt_prev_iff_lt hb x4 x1 x2 e' xr' (hin _ (.inr rfl)) (hin i (.inl rfl))).2
      have hgt : place K t p r' 0 < place K t x r' 0 :=
        (h.place_ne hr' x4 hp4 x1 xr' hp).lt_or_gt.resolve_left (hm x hx)
      rcases hy with rfl | rfl <;> rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | exact hgt | exact this.1 hgt
    refine ⟨?_, fun n => ?_⟩
    · obtain ⟨hpl, hpm, hlm⟩ := List.pairwise_append.1 hpair
      simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons]
      refine ⟨hpl, ⟨?_, fun y hy => right y hy b (.inr rfl), hpm⟩, fun x hx y hy => ?_⟩
      · rintro y (rfl | hy)
        exacts [hab, right y hy a (.inl rfl)]
      · rcases hy with rfl | rfl | hy
        exacts [left x hx _ (.inl rfl), left x hx _ (.inr rfl), hlm x hx y hy]
    · have hmem : n ∈ l ++ a :: b :: m ↔ n ∈ l ++ m ∨ n = p ∨ n = q := by
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp only [List.mem_append, List.mem_cons] <;> tauto
      rw [hmem]
      refine ⟨?_, fun ⟨h4, hn⟩ => or_iff_not_imp_right.2 fun hne => ?_⟩
      · rintro (hn | rfl | rfl)
        exacts [⟨(hold n hn).1, (hold n hn).2.2.2.2⟩, ⟨hp4, hp⟩, ⟨hq4, hq⟩]
      · rw [not_or] at hne
        exact (hL.mem_iff n).2 ⟨h4, (h.mem_levels_iff_band hb h4 hne.1 hne.2 e e').2 hn⟩
  have hrun : K.1.Leads (place K t q r') (place K t p r') := by
    rw [h.place_emod (hin i (.inl rfl)), h.place_emod (hin _ (.inr rfl))]
    exact h.leads_turning hb e' hb.1.2.ne' (hin _ (.inr rfl)) (hin i (.inl rfl))
  refine ⟨l, m, a, b, rfl, hnew, hflip, fun x hx => ?_, points K t r l, [], points K t r m,
    points K t r' l, [place K t a r', place K t b r'], points K t r' m, by simp [points],
    by simp [points],
    h.tracedStrands_band hb fun n hn => (hold n (List.mem_append.2 (.inl hn))).2.2.2,
    h.tracedStrands_band hb fun n hn => (hold n (List.mem_append.2 (.inr hn))).2.2.2,
    _, _, rfl, rfl, rfl, fun he => hab.ne (by rw [he]), ?_⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact isSimplePoint_points hr (fun n hn => ((hL.mem_iff n).1 hn).2) x hx
    · exact isSimplePoint_points hr' (fun n hn => ((hnew.mem_iff n).1 hn).2) x hx
  · rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [endAt_emod]
      simpa [Link.DirLeads, endAt, hi] using hrun
    · rw [endAt_emod]
      simpa [Link.DirLeads, endAt, parity_simps, ← Int.not_even_iff_odd, hi] using hrun

/-- An upper turning point is a cap between two levels. -/
theorem exists_cap (hi : ¬ Even i) (hr : Regular K r) (hr' : Regular K r') {L : List ℤ}
    (hL : IsLine K t r L) :
    ∃ (l m : List ℤ) (a b : ℤ), L = l ++ a :: b :: m ∧ IsLine K t r' (l ++ m) ∧
      endAt b = (endAt a).flip ∧
      TracedSlice K.1 ⟨ends l, .cap (endAt a), ends m⟩ (points K t r L)
        (points K t r' (l ++ m)) [] := by
  have hrr : r < r' := hb.1.1.trans hb.1.2
  have e' : r' ∈ Icc r r' := ⟨hrr.le, le_rfl⟩
  have e : r ∈ Icc r r' := ⟨le_rfl, hrr.le⟩
  have hout : ∀ n, n = i ∨ n = i - 1 → r' ∉ levels K t n := fun n hn hm =>
    (h.le_level_of_odd hi hn hm).not_gt hb.1.2
  have hin : ∀ n, n = i ∨ n = i - 1 → r ∈ levels K t n := fun n hn => by
    have hl : level K (t i) ∈ levels K t n := by
      rcases hn with rfl | rfl
      · exact ⟨_, left_mem_Icc.2 (h.peaked_level.lt_succ n).le, rfl⟩
      · exact ⟨_, h.mem_Icc_pred i, rfl⟩
    obtain ⟨m, hm, hmem⟩ : ∃ m, Even m ∧ level K (t m) ∈ levels K t n := by
      rcases hn with rfl | rfl
      · exact ⟨n + 1, by simpa [parity_simps] using hi,
          ⟨_, right_mem_Icc.2 (h.peaked_level.lt_succ n).le, rfl⟩⟩
      · exact ⟨i - 1, by simpa [parity_simps] using hi,
          ⟨_, left_mem_Icc.2 (h.peaked_level.lt_succ (i - 1)).le, rfl⟩⟩
    have hlo : level K (t m) ≤ r := by
      by_contra hlt
      have := hb.2 (t m) (.inr (h.peaked_level.crit m))
        ⟨(not_le.1 hlt).le,
          (((h.peaked_level.low m hm).trans (h.peaked_level.high i hi)).trans hb.1.2).le⟩
      linarith [h.peaked_level.low m hm, h.peaked_level.high i hi]
    exact Icc_subset_levels hmem hl ⟨hlo, hb.1.1.le⟩
  set p := i % 4
  set q := (i - 1) % 4
  have hp4 : p ∈ Ico (0 : ℤ) 4 := ⟨by omega, by omega⟩
  have hq4 : q ∈ Ico (0 : ℤ) 4 := ⟨by omega, by omega⟩
  have hp : r ∈ levels K t p := (h.levels_emod i).symm ▸ hin i (.inl rfl)
  have hq : r ∈ levels K t q := (h.levels_emod (i - 1)).symm ▸ hin _ (.inr rfl)
  have hpL : p ∈ L := (hL.mem_iff p).2 ⟨hp4, hp⟩
  have hqL : q ∈ L := (hL.mem_iff q).2 ⟨hq4, hq⟩
  obtain ⟨a, b, haL, hbL, hab, hor⟩ : ∃ a b, a ∈ L ∧ b ∈ L ∧
      place K t a r 0 < place K t b r 0 ∧ (a = p ∧ b = q ∨ a = q ∧ b = p) := by
    have hpq : p ≠ q := by omega
    rcases (h.place_ne hr hp4 hq4 hpq hp hq).lt_or_gt with hh | hh
    exacts [⟨p, q, hpL, hqL, hh, .inl ⟨rfl, rfl⟩⟩, ⟨q, p, hqL, hpL, hh, .inr ⟨rfl, rfl⟩⟩]
  obtain ⟨l, m₀, rfl⟩ := List.mem_iff_append.1 haL
  obtain ⟨hpl, hpam, hlm⟩ := List.pairwise_append.1 hL.pairwise
  obtain ⟨ham, hpm₀⟩ := List.pairwise_cons.1 hpam
  have hbm : b ∈ m₀ := by
    rcases List.mem_append.1 hbL with hh | hh
    · exact absurd (hlm b hh a (by simp)) hab.not_gt
    · exact (List.mem_cons.1 hh).resolve_left fun x => hab.ne' (by rw [x])
  obtain ⟨n, m, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hbm)
  obtain rfl : n = b := by
    by_contra hnb
    have hbn : place K t n r 0 < place K t b r 0 :=
      (List.pairwise_cons.1 hpm₀).1 b ((List.mem_cons.1 hbm).resolve_left (Ne.symm hnb))
    have han := ham n (by simp)
    obtain ⟨n4, nr⟩ := (hL.mem_iff n).1 (by simp)
    have n1 : n ≠ p := by rintro rfl; rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
    have n2 : n ≠ q := by rintro rfl; rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
    have hiff := h.lt_prev_iff_lt hb n4 n1 n2 e nr (hin _ (.inr rfl)) (hin i (.inl rfl))
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith [hiff.1.2 hbn]
    · linarith [hiff.1.1 hbn]
  obtain ⟨hnm, hpm⟩ := List.pairwise_cons.1 hpm₀
  have hflip : endAt n = (endAt a).flip := by
    have := endAt_add_one (i - 1)
    rw [sub_add_cancel] at this
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [endAt_emod, endAt_emod, this]; simp [TangleEnd.flip]
    · rw [endAt_emod, endAt_emod, this]
  have hold : ∀ x ∈ l ++ m, x ∈ Ico (0 : ℤ) 4 ∧ x ≠ p ∧ x ≠ q ∧ r ∈ levels K t x ∧
      r' ∈ levels K t x := fun x hx => by
    have hxL : x ∈ l ++ a :: n :: m := by
      simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto
    obtain ⟨x4, xr⟩ := (hL.mem_iff x).1 hxL
    have hne : x ≠ a ∧ x ≠ n := by
      rcases List.mem_append.1 hx with hx | hx
      · exact ⟨fun v => lt_irrefl _ (v ▸ hlm x hx a (by simp)),
          fun v => lt_irrefl _ (v ▸ hlm x hx n (by simp))⟩
      · exact ⟨fun v => lt_irrefl _ (v ▸ ham x (by simp [hx])),
          fun v => lt_irrefl _ (v ▸ hnm x hx)⟩
    have hxpq : x ≠ p ∧ x ≠ q := by
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hne, hne.symm]
    exact ⟨x4, hxpq.1, hxpq.2, xr, (h.mem_levels_iff_band hb x4 hxpq.1 hxpq.2 e e').1 xr⟩
  have hnew : IsLine K t r' (l ++ m) := by
    have hsub : ∀ {x}, x ∈ l ++ m → uIcc r r' ⊆ levels K t x := fun {x} hx => by
      rw [uIcc_of_le hrr.le]
      exact Icc_subset_levels (hold x hx).2.2.2.1 (hold x hx).2.2.2.2
    refine ⟨?_, fun x => ⟨fun hx => ⟨(hold x hx).1, (hold x hx).2.2.2.2⟩, fun ⟨x4, xr'⟩ => ?_⟩⟩
    · have hpair : (l ++ m).Pairwise fun u v => place K t u r 0 < place K t v r 0 :=
        hL.pairwise.sublist (List.Sublist.append_left ((List.sublist_cons_self n m).cons a) l)
      refine hpair.imp_of_mem fun {u v} hu hv huv => ?_
      obtain ⟨u4, u1, u2, -, -⟩ := hold u hu
      exact (h.lt_iff_lt (hsub hu) (hsub hv) fun w hw => h.place_ne_band hb u4 (hold v hv).1
        (fun x => lt_irrefl _ (x ▸ huv)) (.inl ⟨u1, u2⟩) (by rwa [uIcc_of_le hrr.le] at hw)
        (hsub hu hw) (hsub hv hw)).1 huv
    · have x1 : x ≠ p := fun v => hout i (.inl rfl) (by
        rw [v] at xr'; rwa [← h.levels_emod i])
      have x2 : x ≠ q := fun v => hout _ (.inr rfl) (by
        rw [v] at xr'; rwa [← h.levels_emod (i - 1)])
      have := (hL.mem_iff x).2 ⟨x4, (h.mem_levels_iff_band hb x4 x1 x2 e e').2 xr'⟩
      simp only [List.mem_append, List.mem_cons] at this ⊢
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have hrun : K.1.Leads (place K t q r) (place K t p r) := by
    rw [h.place_emod (hin i (.inl rfl)), h.place_emod (hin _ (.inr rfl))]
    exact h.leads_turning hb e hb.1.1.ne (hin _ (.inr rfl)) (hin i (.inl rfl))
  refine ⟨l, m, a, n, rfl, hnew, hflip, fun x hx => ?_, points K t r l,
    [place K t a r, place K t n r], points K t r m,
    points K t r' l, [], points K t r' m, by simp [points], by simp [points],
    h.tracedStrands_band hb fun y hy => (hold y (List.mem_append.2 (.inl hy))).2.2.2,
    h.tracedStrands_band hb fun y hy => (hold y (List.mem_append.2 (.inr hy))).2.2.2,
    _, _, rfl, rfl, rfl, fun he => hab.ne (by rw [he]), ?_⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact isSimplePoint_points hr (fun y hy => ((hL.mem_iff y).1 hy).2) x hx
    · exact isSimplePoint_points hr' (fun y hy => ((hnew.mem_iff y).1 hy).2) x hx
  · rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [endAt_emod]
      simpa [Link.DirLeads, endAt, hi] using hrun
    · rw [endAt_emod]
      simpa [Link.DirLeads, endAt, parity_simps, ← Int.not_even_iff_odd, hi] using hrun

end Band

end IsSlicedPosition

end Canon.BridgePlat

end
