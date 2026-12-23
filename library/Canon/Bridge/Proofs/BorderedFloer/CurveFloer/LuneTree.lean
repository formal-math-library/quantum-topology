/-
Lune trees have planar models.
-/
import Canon.Bridge.Proofs.BorderedFloer.CurveFloer.LuneGluing
import Canon.Lemmas.BorderedFloer.CurveFloer.LuneFace
import Canon.Lemmas.BorderedFloer.CurveFloer.LuneSteps
import Mathlib.Data.Fintype.EquivFin

/-!
# Models of lune trees

The crossings of a transverse line with the axis, numbered in the order in which the line passes
them in either direction, form a walk on the axis.  A lune tree of the walk is a face, whose arcs
are the steps on the outer side, with smaller trees below its chords; by induction it has a model.

## Main definitions

* `BorderedFloer.CurveFloer.IsCrossingWalk`: a range of consecutive crossings with their sides.

## Main results

* `BorderedFloer.CurveFloer.IsLuneFace.of_steps`: the face of a lune tree.
* `BorderedFloer.CurveFloer.IsCrossingWalk.exists_model`: models of lune trees.
-/

open Complex Set
open scoped ContDiff

noncomputable section

namespace BorderedFloer.CurveFloer

/-- The times `T k`, for `k` from `lo` to `hi`, are consecutive crossings of the line `ℓ` with the
axis, in the order of the line or the opposite one; the step from `k` to `k + 1` is above the axis
if `side k` and below it otherwise. -/
structure IsCrossingWalk (ℓ : ℝ → ℂ) (T : ℕ → ℝ) (side : ℕ → Bool) (lo hi : ℕ) : Prop where
  im_eq : ∀ k ∈ Icc lo hi, (ℓ (T k)).im = 0
  monotone_times : StrictMonoOn T (Icc lo hi) ∨ StrictAntiOn T (Icc lo hi)
  arc_side : ∀ k, lo ≤ k → k < hi → ∀ τ ∈ uIoo (T k) (T (k + 1)),
    if side k then 0 < (ℓ τ).im else (ℓ τ).im < 0
  side_succ : ∀ k, lo ≤ k → k < hi → side (k + 1) = !side k

variable {ℓ : ℝ → ℂ} {T : ℕ → ℝ} {side : ℕ → Bool} {lo hi : ℕ}

/-- A part of a walk is a walk. -/
theorem IsCrossingWalk.mono (h : IsCrossingWalk ℓ T side lo hi) {lo' hi' : ℕ} (h₁ : lo ≤ lo')
    (h₂ : hi' ≤ hi) : IsCrossingWalk ℓ T side lo' hi' :=
  ⟨fun k hk => h.im_eq k ⟨h₁.trans hk.1, hk.2.trans h₂⟩,
    h.monotone_times.imp (fun m => m.mono (Icc_subset_Icc h₁ h₂))
      fun m => m.mono (Icc_subset_Icc h₁ h₂),
    fun k hk hk' => h.arc_side k (h₁.trans hk) (hk'.trans_le h₂),
    fun k hk hk' => h.side_succ k (h₁.trans hk) (hk'.trans_le h₂)⟩

/-- The mirrored line has the mirrored walk. -/
theorem IsCrossingWalk.neg (h : IsCrossingWalk ℓ T side lo hi) :
    IsCrossingWalk (fun τ => -ℓ τ) T (fun k => !side k) lo hi :=
  ⟨fun k hk => by simpa using h.im_eq k hk, h.monotone_times, fun k hk hk' τ hτ => by
    have := h.arc_side k hk hk' τ hτ
    cases hs : side k <;> simpa [hs] using this,
    fun k hk hk' => by simp [h.side_succ k hk hk']⟩

/-- The sides alternate. -/
theorem IsCrossingWalk.side_add (h : IsCrossingWalk ℓ T side lo hi) {k : ℕ} (hk : lo ≤ k) :
    ∀ d, k + d ≤ hi → side (k + d) = if d % 2 = 0 then side k else !side k := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    intro hd
    rw [← add_assoc, h.side_succ _ (by omega) (by omega), ih (by omega)]
    rcases Nat.mod_two_eq_zero_or_one d with e | e <;> simp [e, Nat.add_mod]

/-- Two ranges of crossings of which one ends before the other begins have disjoint times. -/
theorem IsCrossingWalk.disjoint_times (h : IsCrossingWalk ℓ T side lo hi) {p q p' q' : ℕ}
    (hp : lo ≤ p) (hpq : p ≤ q) (hqp : q < p') (hpq' : p' ≤ q') (hq : q' ≤ hi) :
    Disjoint (uIcc (T p) (T q)) (uIcc (T p') (T q')) := by
  have m : ∀ {k}, p ≤ k → k ≤ q' → k ∈ Icc lo hi := fun h₁ h₂ => ⟨hp.trans h₁, h₂.trans hq⟩
  rw [disjoint_left]
  rintro τ h₁ h₂
  rcases h.monotone_times with hT | hT
  · rw [uIcc_of_le (hT.monotoneOn (m le_rfl (by omega)) (m hpq (by omega)) hpq)] at h₁
    rw [uIcc_of_le (hT.monotoneOn (m (by omega) hpq') (m (by omega) le_rfl) hpq')] at h₂
    linarith [hT (m hpq (by omega)) (m (by omega) hpq') hqp, h₁.2, h₂.1]
  · rw [uIcc_of_ge (hT.antitoneOn (m le_rfl (by omega)) (m hpq (by omega)) hpq)] at h₁
    rw [uIcc_of_ge (hT.antitoneOn (m (by omega) hpq') (m (by omega) le_rfl) hpq')] at h₂
    linarith [hT (m hpq (by omega)) (m (by omega) hpq') hqp, h₁.1, h₂.2]

/-- The times inside a range of crossings are not the times of a range that ends or begins
there. -/
theorem IsCrossingWalk.disjoint_times_open (h : IsCrossingWalk ℓ T side lo hi) {p q p' q' : ℕ}
    (hp : lo ≤ p) (hpq : p ≤ q) (hqp : q ≤ p') (hpq' : p' ≤ q') (hq : q' ≤ hi) :
    Disjoint (uIoo (T p) (T q)) (uIcc (T p') (T q')) ∧
      Disjoint (uIoo (T p') (T q')) (uIcc (T p) (T q)) := by
  have m : ∀ {k}, p ≤ k → k ≤ q' → k ∈ Icc lo hi := fun h₁ h₂ => ⟨hp.trans h₁, h₂.trans hq⟩
  simp only [disjoint_left]
  rcases h.monotone_times with hT | hT
  · have e₁ := hT.monotoneOn (m le_rfl (by omega)) (m hpq (by omega)) hpq
    have e₂ := hT.monotoneOn (m (by omega) hpq') (m (by omega) le_rfl) hpq'
    have e₃ := hT.monotoneOn (m hpq (by omega)) (m (by omega) hpq') hqp
    simp only [uIcc_of_le e₁, uIcc_of_le e₂, uIoo_of_le e₁, uIoo_of_le e₂]
    exact ⟨fun τ h₁ h₂ => by linarith [h₁.2, h₂.1], fun τ h₁ h₂ => by linarith [h₁.1, h₂.2]⟩
  · have e₁ := hT.antitoneOn (m le_rfl (by omega)) (m hpq (by omega)) hpq
    have e₂ := hT.antitoneOn (m (by omega) hpq') (m (by omega) le_rfl) hpq'
    have e₃ := hT.antitoneOn (m hpq (by omega)) (m (by omega) hpq') hqp
    simp only [uIcc_of_ge e₁, uIcc_of_ge e₂, uIoo_of_ge e₁, uIoo_of_ge e₂]
    exact ⟨fun τ h₁ h₂ => by linarith [h₁.1, h₂.2], fun τ h₁ h₂ => by linarith [h₁.2, h₂.1]⟩

/-- The times of a part of a range lie in those of the range. -/
theorem IsCrossingWalk.times_subset (h : IsCrossingWalk ℓ T side lo hi) {p q : ℕ}
    (hp : lo ≤ p) (hpq : p ≤ q) (hq : q ≤ hi) : uIcc (T p) (T q) ⊆ uIcc (T lo) (T hi) := by
  have hlo : lo ∈ Icc lo hi := ⟨le_rfl, by omega⟩
  have hhi : hi ∈ Icc lo hi := ⟨by omega, le_rfl⟩
  have hpm : p ∈ Icc lo hi := ⟨hp, by omega⟩
  have hqm : q ∈ Icc lo hi := ⟨by omega, hq⟩
  refine uIcc_subset_uIcc ?_ ?_
  · rcases h.monotone_times with hT | hT
    · exact mem_uIcc.2 (.inl ⟨hT.monotoneOn hlo hpm hp, hT.monotoneOn hpm hhi hpm.2⟩)
    · exact mem_uIcc.2 (.inr ⟨hT.antitoneOn hpm hhi hpm.2, hT.antitoneOn hlo hpm hp⟩)
  · rcases h.monotone_times with hT | hT
    · exact mem_uIcc.2 (.inl ⟨hT.monotoneOn hlo hqm hqm.1, hT.monotoneOn hqm hhi hq⟩)
    · exact mem_uIcc.2 (.inr ⟨hT.antitoneOn hqm hhi hq, hT.antitoneOn hlo hqm hqm.1⟩)

/-- Intervals under the steps of a word with one peak: the interval of the peak, less the open
intervals of the other steps, consists of the base and the chords, and these are disjoint. -/
theorem steps_axis {n p : ℕ} (hp : p ≤ n) {x y : ℕ → ℝ}
    (hback : ∀ r ≤ n, r ≠ p → y r < x r) (hchild : ∀ r < n, x (r + 1) < y r) (hbase : x 0 < y n) :
    (x p < y p ∧
      Icc (x p) (y p) \ ⋃ r ∈ {r | r ≤ n ∧ r ≠ p}, Ioo (y r) (x r) =
        Icc (x 0) (y n) ∪ ⋃ r ∈ Iio n, Icc (x (r + 1)) (y r)) ∧
      (∀ r < n, Disjoint (Icc (x (r + 1)) (y r)) (Icc (x 0) (y n))) ∧
      ∀ r r', r < r' → r' < n → Disjoint (Icc (x (r + 1)) (y r)) (Icc (x (r' + 1)) (y r')) := by
  -- the two monotone halves
  have hx : ∀ r r', r ≤ r' → r' ≤ p → x r' ≤ x r := fun r r' h => by
    induction r', h using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k _ ih =>
      exact fun hk => ((hchild k (by omega)).trans (hback k (by omega) (by omega))).le.trans
        (ih (by omega))
  have hy : ∀ r r', r ≤ r' → p ≤ r → r' ≤ n → y r' ≤ y r := fun r r' h => by
    induction r', h using Nat.le_induction with
    | base => exact fun _ _ => le_rfl
    | succ k _ ih =>
      exact fun hk hkn => ((hback (k + 1) hkn (by omega)).trans (hchild k (by omega))).le.trans
        (ih hk (by omega))
  have hxy : ∀ r r', r < r' → r' ≤ n → r' ≤ p ∨ p ≤ r → x r' < y r := by
    rintro r r' h hn (hr | hr)
    · exact (hx (r + 1) r' (by omega) hr).trans_lt (hchild r (by omega))
    · obtain ⟨k, rfl⟩ : ∃ k, r' = k + 1 := ⟨r' - 1, by omega⟩
      exact (hchild k (by omega)).trans_le (hy r k (by omega) hr (by omega))
  have hleft : ∀ r < p, y r < x 0 := fun r hr =>
    (hback r (by omega) (by omega)).trans_le (hx 0 r (Nat.zero_le _) hr.le)
  have hright : ∀ r, p < r → r ≤ n → y n < x r := fun r hr hn =>
    (hy r n hn hr.le le_rfl).trans_lt (hback r hn (by omega))
  have hxpeak : x p ≤ x 0 := hx 0 p (Nat.zero_le _) le_rfl
  have hypeak : y n ≤ y p := hy p n hp le_rfl le_rfl
  refine ⟨⟨by linarith, Subset.antisymm ?_ ?_⟩, fun r hr => ?_, fun r r' h hr' => ?_⟩
  · set U := (⋃ r ∈ {r | r ≤ n ∧ r ≠ p}, Ioo (y r) (x r)) ∪
      (Icc (x 0) (y n) ∪ ⋃ r ∈ Iio n, Icc (x (r + 1)) (y r)) with hU
    have hstep : ∀ r ≤ n, r ≠ p → x r ∈ U → y r ∈ U → Icc (y r) (x r) ⊆ U := fun r hr hne h₁ h₂ => by
      intro z hz
      rcases hz.1.eq_or_lt with e | e
      · exact e ▸ h₂
      · rcases hz.2.eq_or_lt with e' | e'
        · exact e' ▸ h₁
        · exact .inl (mem_iUnion₂.2 ⟨r, ⟨hr, hne⟩, e, e'⟩)
    have hchordU : ∀ r < n, Icc (x (r + 1)) (y r) ⊆ U := fun r hr z hz =>
      .inr (.inr (mem_iUnion₂.2 ⟨r, hr, hz⟩))
    have hbaseU : Icc (x 0) (y n) ⊆ U := fun z hz => .inr (.inl hz)
    have hl : ∀ r ≤ p, Icc (x r) (x 0) ⊆ U := fun r => by
      induction r with
      | zero => exact fun _ => (Icc_subset_Icc_right hbase.le).trans hbaseU
      | succ r ih =>
        intro hr
        have h₁ := ih (by omega)
        refine Icc_subset_Icc_union_Icc.trans (union_subset (hchordU r (by omega))
          (Icc_subset_Icc_union_Icc.trans (union_subset (hstep r (by omega) (by omega) ?_ ?_) h₁)))
        · exact h₁ (left_mem_Icc.2 (hx 0 r (Nat.zero_le _) (by omega)))
        · exact hchordU r (by omega) (right_mem_Icc.2 (hchild r (by omega)).le)
    have hr' : ∀ d, p + d ≤ n → Icc (y n) (y (n - d)) ⊆ U := fun d => by
      induction d with
      | zero => exact fun _ => (Icc_subset_Icc_left hbase.le).trans hbaseU
      | succ d ih =>
        intro hd
        have h₁ := ih (by omega)
        have hc := hchordU (n - (d + 1)) (by omega)
        have hlt := hchild (n - (d + 1)) (by omega)
        rw [show n - (d + 1) + 1 = n - d by omega] at hc hlt
        refine Icc_subset_Icc_union_Icc.trans (union_subset h₁ (Icc_subset_Icc_union_Icc.trans
          (union_subset (hstep (n - d) (by omega) (by omega) ?_ ?_) hc)))
        · exact hc (left_mem_Icc.2 hlt.le)
        · exact h₁ (right_mem_Icc.2 (hy _ _ (by omega) (by omega) le_rfl))
    rintro z ⟨hz, hzU⟩
    have hall : Icc (x p) (y p) ⊆ U := by
      refine Icc_subset_Icc_union_Icc.trans (union_subset (hl p le_rfl)
        (Icc_subset_Icc_union_Icc.trans (union_subset hbaseU ?_)))
      simpa [show n - (n - p) = p by omega] using hr' (n - p) (by omega)
    exact (hall hz).resolve_left hzU
  · rintro z (hz | hz)
    · refine ⟨⟨hxpeak.trans hz.1, hz.2.trans hypeak⟩, fun hU => ?_⟩
      obtain ⟨r, ⟨hr, hne⟩, hzr⟩ := mem_iUnion₂.1 hU
      rcases lt_or_gt_of_ne hne with h | h
      · linarith [hx 0 r (Nat.zero_le _) h.le, hzr.2, hz.1]
      · linarith [hy r n hr h.le le_rfl, hzr.1, hz.2]
    · obtain ⟨j, hj : j < n, hzj⟩ := mem_iUnion₂.1 hz
      refine ⟨?_, fun hU => ?_⟩
      · rcases lt_or_ge j p with h | h
        · exact ⟨(hx (j + 1) p h le_rfl).trans hzj.1, by linarith [hleft j h, hzj.2]⟩
        · exact ⟨by linarith [hright (j + 1) (by omega) hj, hzj.1], hzj.2.trans (hy p j h le_rfl hj.le)⟩
      · obtain ⟨r, ⟨hr, hne⟩, hzr⟩ := mem_iUnion₂.1 hU
        rcases lt_or_gt_of_ne hne with h | h <;> rcases lt_or_ge j p with h' | h'
        · rcases lt_trichotomy r j with hrj | rfl | hrj
          · linarith [hxy r j hrj hj.le (.inl h'.le), hback j hj.le h'.ne, hzr.1, hzj.2]
          · linarith [hzr.1, hzj.2]
          · linarith [hx (j + 1) r hrj h.le, hzr.2, hzj.1]
        · linarith [hright (j + 1) (by omega) hj, hx 0 r (Nat.zero_le _) h.le, hzr.2, hzj.1]
        · linarith [hleft j h', hy r n hr h.le le_rfl, hzr.1, hzj.2]
        · rcases lt_trichotomy (j + 1) r with hrj | hrj | hrj
          · linarith [hxy (j + 1) r hrj hr (.inr (by omega)),
              hback (j + 1) (by omega) (by omega), hzr.2, hzj.1]
          · rw [← hrj] at hzr
            linarith [hzr.2, hzj.1]
          · linarith [hy r j (by omega) h.le hj.le, hzr.1, hzj.2]
  · rw [disjoint_left]
    rintro z h₁ h₂
    rcases lt_or_ge r p with h | h
    · linarith [hleft r h, h₁.2, h₂.1]
    · linarith [hright (r + 1) (by omega) hr, h₁.1, h₂.2]
  · rw [disjoint_left]
    rintro z h₁ h₂
    rcases lt_or_ge r' p with hp' | hp'
    · linarith [hback r' (by omega) hp'.ne, hx (r + 1) r' h hp'.le, h₁.1, h₂.2]
    · rcases lt_or_ge r p with hrp | hrp
      · linarith [hleft r hrp, hright (r' + 1) (by omega) hr', h₁.2, h₂.1]
      · linarith [hxy r (r' + 1) (by omega) hr' (.inr hrp), hback (r + 1) (by omega) (by omega),
          hy (r + 1) r' h (by omega) hr'.le, h₁.1, h₂.2]

/-- The steps above the axis of a word with one peak, with chords below the lunes between them,
form a face. -/
theorem IsLuneFace.of_steps {n p : ℕ} {a : ℕ → ℕ} {i j : ℕ}
    (hW : IsCrossingWalk ℓ T side i j) (hp : p ≤ n) (ha : a 0 = i) (hn : a n + 1 = j)
    (hlt : ∀ r < n, a r + 1 < a (r + 1)) (hside : ∀ r ≤ n, side (a r) = true)
    (hchild : ∀ r < n, (ℓ (T (a (r + 1)))).re < (ℓ (T (a r + 1))).re)
    (hback : ∀ r ≤ n, r ≠ p → (ℓ (T (a r + 1))).re < (ℓ (T (a r))).re)
    (hij : (ℓ (T i)).re < (ℓ (T j)).re) :
    IsLuneFace ℓ (T i) (T j) (fun r : Fin n => T (a r + 1)) (fun r : Fin n => T (a (r + 1)))
      (fun o : Option {r : ℕ // r ≤ n ∧ r ≠ p} => T (a (o.elim p Subtype.val)))
      (fun o : Option {r : ℕ // r ≤ n ∧ r ≠ p} => T (a (o.elim p Subtype.val) + 1)) := by
  have hmono : ∀ r r', r < r' → r' ≤ n → a r + 1 < a r' := fun r r' h => by
    induction r', Nat.succ_le_of_lt h using Nat.le_induction with
    | base => exact fun hr => hlt r hr
    | succ k hk ih =>
      intro hk'
      have := ih hk (by omega)
      have := hlt k hk'
      omega
  have hle : ∀ r ≤ n, i ≤ a r ∧ a r + 1 ≤ j := fun r hr => by
    constructor
    · rcases r with - | r
      · omega
      · have := hmono 0 (r + 1) (by omega) hr; omega
    · rcases hr.eq_or_lt with rfl | h
      · omega
      · have := hmono r n h le_rfl; omega
  have hidx : ∀ o : Option {r : ℕ // r ≤ n ∧ r ≠ p}, o.elim p Subtype.val ≤ n := by
    rintro (- | ⟨r, hr⟩)
    exacts [hp, hr.1]
  have hinj : ∀ o o' : Option {r : ℕ // r ≤ n ∧ r ≠ p},
      o.elim p Subtype.val = o'.elim p Subtype.val → o = o' := by
    rintro (- | ⟨r, hr⟩) (- | ⟨r', hr'⟩) h <;> simp only [Option.elim] at h
    exacts [rfl, absurd h.symm hr'.2, absurd h hr.2, by subst h; rfl]
  have hex : ∀ r ≤ n, ∃ o : Option {r : ℕ // r ≤ n ∧ r ≠ p}, o.elim p Subtype.val = r := fun r hr => by
    rcases eq_or_ne r p with h | h
    exacts [⟨none, h.symm⟩, ⟨some ⟨r, hr, h⟩, rfl⟩]
  obtain ⟨⟨hpeak, haxis⟩, hdbase, hdchord⟩ := steps_axis hp (x := fun r => (ℓ (T (a r))).re)
    (y := fun r => (ℓ (T (a r + 1))).re) hback hchild (by simpa [ha, hn] using hij)
  refine
    { start_im := hW.im_eq i ⟨le_rfl, (hle 0 (Nat.zero_le n)).1.trans (by
        have := (hle 0 (Nat.zero_le n)).2; omega)⟩
      end_im := hW.im_eq j ⟨(hle n le_rfl).1.trans (by omega), le_rfl⟩
      re_lt := hij
      arc_im := fun o => ⟨hW.im_eq _ ⟨(hle _ (hidx o)).1, by have := (hle _ (hidx o)).2; omega⟩,
        hW.im_eq _ ⟨by have := (hle _ (hidx o)).1; omega, (hle _ (hidx o)).2⟩⟩
      arc_ne := fun o h => ?_
      arc_pos := fun o τ hτ => ?_
      arc_ends := fun o τ hτ => ?_
      arc_disjoint := fun o o' h => ?_
      face_axis := ?_
      chord_le := fun r => (hchild r r.2).le
      chord_disjoint := fun r r' h => ?_
      chord_base := fun r => ?_
      cover := ?_
      child_disjoint := fun r r' h => ?_
      child_arc := fun r o => ?_
      child_ends := fun r => ?_ }
  · obtain ⟨h₁, h₂⟩ := hle _ (hidx o)
    have := hW.monotone_times.elim (fun m => m.injOn) (fun m => m.injOn)
      ⟨h₁, by omega⟩ ⟨by omega, h₂⟩ h
    omega
  · obtain ⟨h₁, h₂⟩ := hle _ (hidx o)
    simpa [hside _ (hidx o)] using hW.arc_side _ h₁ (by omega) τ hτ
  · have hr := hidx o
    set r := o.elim p Subtype.val
    rcases hτ with rfl | rfl
    · rcases r with - | r
      · exact .inl (by rw [ha])
      · exact .inr (.inr ⟨⟨r, hr⟩, .inr rfl⟩)
    · rcases hr.eq_or_lt with e | e
      · exact .inr (.inl (by rw [e, hn]))
      · exact .inr (.inr ⟨⟨r, e⟩, .inl rfl⟩)
  · have hne : o.elim p Subtype.val ≠ o'.elim p Subtype.val := fun e => h (hinj o o' e)
    rcases lt_or_gt_of_ne hne with e | e
    · exact hW.disjoint_times (hle _ (hidx o)).1 (by omega) (hmono _ _ e (hidx o')) (by omega)
        (hle _ (hidx o')).2
    · exact (hW.disjoint_times (hle _ (hidx o')).1 (by omega) (hmono _ _ e (hidx o)) (by omega)
        (hle _ (hidx o)).2).symm
  · simp only [ha, hn] at haxis
    refine Eq.trans ?_ (haxis.trans ?_)
    · rw [Option.elim_none, uIcc_of_le hpeak.le, iUnion_subtype]
      congr 1
      refine iUnion_congr fun r => iUnion_congr fun hr => ?_
      rw [Option.elim_some, uIoo_of_ge (hback r hr.1 hr.2).le]
    · congr 1
      ext z
      simp [Fin.exists_iff]
  · rcases lt_or_gt_of_ne (fun e => h (Fin.ext e)) with e | e
    exacts [hdchord _ _ e r'.2, (hdchord _ _ e r.2).symm]
  · simpa [ha, hn] using hdbase r r.2
  · refine Subset.antisymm ?_ (union_subset (iUnion_subset fun o => ?_) (iUnion_subset fun r => ?_))
    · set V := (⋃ o : Option {r : ℕ // r ≤ n ∧ r ≠ p}, uIcc (T (a (o.elim p Subtype.val)))
        (T (a (o.elim p Subtype.val) + 1))) ∪ ⋃ r : Fin n, uIcc (T (a r + 1)) (T (a (r + 1)))
      have harc : ∀ r ≤ n, uIcc (T (a r)) (T (a r + 1)) ⊆ V := fun r hr z hz => by
        obtain ⟨o, ho⟩ := hex r hr
        exact .inl (mem_iUnion.2 ⟨o, by rwa [ho]⟩)
      suffices H : ∀ r ≤ n, uIcc (T (a 0)) (T (a r + 1)) ⊆ V by simpa [ha, hn] using H n le_rfl
      intro r
      induction r with
      | zero => exact harc 0
      | succ r ih =>
        intro hr
        refine uIcc_subset_uIcc_union_uIcc.trans (union_subset (ih (by omega)) ?_)
        refine uIcc_subset_uIcc_union_uIcc.trans (union_subset ?_ (harc (r + 1) hr))
        exact fun z hz => .inr (mem_iUnion.2 ⟨⟨r, hr⟩, hz⟩)
    · exact hW.times_subset (hle _ (hidx o)).1 (by omega) (hle _ (hidx o)).2
    · have := hle r r.2.le
      have := hle (r + 1) r.2
      have := hlt r r.2
      exact hW.times_subset (by omega) (by omega) (by omega)
  · have key : ∀ r r' : ℕ, r < r' → r' < n →
        Disjoint (uIcc (T (a r + 1)) (T (a (r + 1)))) (uIcc (T (a r' + 1)) (T (a (r' + 1)))) := by
      intro r r' e hr'
      have := hle r (by omega)
      have := hle (r' + 1) hr'
      have := hlt r' hr'
      have := hlt r (by omega)
      have h : a (r + 1) ≤ a r' := by
        rcases (Nat.succ_le_of_lt e).eq_or_lt with e' | e'
        · exact (congrArg a e').le
        · have := hmono (r + 1) r' e' hr'.le; omega
      exact hW.disjoint_times (by omega) (by omega) (by omega) (by omega) (by omega)
    rcases lt_or_gt_of_ne (fun e => h (Fin.ext e)) with e | e
    exacts [key _ _ e r'.2, (key _ _ e r.2).symm]
  · have := hle r r.2.le
    have := hle (r + 1) r.2
    have := hlt r r.2
    have := hidx o
    have := hle _ (hidx o)
    rcases le_or_gt (o.elim p Subtype.val) r with e | e
    · have : a (o.elim p Subtype.val) ≤ a r := by
        rcases e.eq_or_lt with e' | e'
        · rw [e']
        · have := hmono _ _ e' r.2.le; omega
      exact (hW.disjoint_times_open (by omega) (Nat.le_succ _) (by omega) (by omega) (by omega)).2
    · have : a (r + 1) ≤ a (o.elim p Subtype.val) := by
        rcases (show (r : ℕ) + 1 ≤ o.elim p Subtype.val from e).eq_or_lt with e' | e'
        · exact (congrArg a e').le
        · have := hmono _ _ e' (hidx o); omega
      exact (hW.disjoint_times_open (by omega) (by omega) (by omega) (Nat.le_succ _) (by omega)).1
  · have := hle r r.2.le
    have := hle (r + 1) r.2
    have := hlt r r.2
    constructor
    · exact fun hmem => disjoint_left.1
        (hW.disjoint_times le_rfl le_rfl (by omega) (by omega) (by omega)) left_mem_uIcc hmem
    · exact fun hmem => disjoint_left.1
        (hW.disjoint_times (by omega) (by omega) (by omega) le_rfl le_rfl) hmem left_mem_uIcc

/-- A lune tree above the axis has a model. -/
theorem IsCrossingWalk.exists_model_above {i j : ℕ} (hℓ : IsTransverseLine ℓ)
    (hW : IsCrossingWalk ℓ T side i j) (hs : side i = true)
    (hT : IsLune (fun k => (ℓ (T k)).re) true i j) :
    ∃ (u : ℝ → ℂ) (f : ℂ → ℂ) (R : Set ℂ), IsLuneModel ℓ (T i) (T j) u f R := by
  induction hd : j - i using Nat.strong_induction_on generalizing ℓ side i j with
  | _ d ih =>
    obtain ⟨hword, hij⟩ := hT
    obtain ⟨n, a, ha, hn, hc, hsteps⟩ := hword.exists_steps
    obtain ⟨p, hp, -, hback⟩ := hsteps
    have hlt : ∀ r < n, a r + 1 < a (r + 1) := fun r hr => (hc r hr).1.odd.1
    have hmono : ∀ r r', r ≤ r' → r' ≤ n → a r ≤ a r' := fun r r' h => by
      induction r', h using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ k _ ih' => intro hk; have := ih' (by omega); have := hlt k hk; omega
    have hside : ∀ r ≤ n, side (a r) = true := fun r => by
      induction r with
      | zero => exact fun _ => ha ▸ hs
      | succ r ih' =>
        intro hr
        have := hmono 0 r (Nat.zero_le _) (by omega)
        have := hmono (r + 1) n hr le_rfl
        have hodd := (hc r hr).1.odd
        rw [Nat.odd_iff] at hodd
        have e := hW.side_add (k := a r) (by omega) (a (r + 1) - a r) (by omega)
        rw [show a r + (a (r + 1) - a r) = a (r + 1) by omega, if_pos (by omega)] at e
        rw [e, ih' (by omega)]
    have hF := IsLuneFace.of_steps (ℓ := ℓ) hW hp ha hn hlt hside
      (fun r hr => by simpa [Forward] using (hc r hr).2)
      (fun r hr hne => by simpa [Forward] using hback r hr hne) (by simpa [Forward] using hij)
    have hmod : ∀ r : Fin n, ∃ (u : ℝ → ℂ) (f : ℂ → ℂ) (R : Set ℂ),
        IsLuneModel (fun τ => -ℓ τ) (T (a r + 1)) (T (a (r + 1))) u f R := fun r => by
      have := hmono 0 r (Nat.zero_le _) r.2.le
      have := hmono (r + 1) n r.2 le_rfl
      have := hlt r r.2
      refine ih (a (r + 1) - (a r + 1)) (by omega) hℓ.neg
        (hW.neg.mono (lo' := a r + 1) (hi' := a (r + 1)) (by omega) (by omega)) ?_
        ⟨by simpa [Pi.neg_def] using (hc r r.2).1.neg, ?_⟩ rfl
      · simp [hW.side_succ (a r) (by omega) (by omega), hside r r.2.le]
      · simpa [Forward] using (hc r r.2).2
    choose u f R hM using hmod
    have : Finite {r : ℕ // r ≤ n ∧ r ≠ p} :=
      ((finite_le_nat n).subset fun r hr => hr.1).to_subtype
    exact hF.exists_model hℓ hM

/-- A lune tree has a model, of the line or of the mirrored line as it lies above or below. -/
theorem IsCrossingWalk.exists_model {i j : ℕ} (hℓ : IsTransverseLine ℓ)
    (hW : IsCrossingWalk ℓ T side i j) (hT : IsLune (fun k => (ℓ (T k)).re) (side i) i j) :
    ∃ (u : ℝ → ℂ) (f : ℂ → ℂ) (R : Set ℂ),
      IsLuneModel (if side i then ℓ else fun τ => -ℓ τ) (T i) (T j) u f R := by
  cases hs : side i
  · rw [hs] at hT
    simpa using hW.neg.exists_model_above hℓ.neg (by simp [hs])
      (by simpa [Pi.neg_def] using hT.neg)
  · rw [hs] at hT
    simpa using hW.exists_model_above hℓ hs hT

end BorderedFloer.CurveFloer
