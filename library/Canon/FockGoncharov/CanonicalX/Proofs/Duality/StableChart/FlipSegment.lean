import Canon.FockGoncharov.CanonicalX.Proofs.Duality.AtomicA.Segments
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXFlip.Leaves

/-!
# Segments entered left and left right, under a flip

Let `x` and `v` be `X`-points, `0 < x k` and `0 ≤ v k`. A segment of a leaf of `x` that is
entered by a left turn and left by a right turn, other than the single piece along `k`, gives in
the flipped chart such a segment with at most the same sum of the coordinates of `v`, which runs
along edges other than `k` exactly as often (`exists_segment_flip`).
-/

namespace ConjectureProofs.FGDuality.StableChart

open FockGoncharov FockGoncharov.TrivalentRibbonGraph Function IXFlip

variable {E : Type*} [DecidableEq E] {Γ : TrivalentRibbonGraph E} {k : E}

omit [DecidableEq E] in
/-- The oriented edges after an oriented edge that arrives away from a flip do not start at the
flip. -/
theorem not_isAtFlip_of_turn {d e : E × Bool} (hd : d.1 ≠ k)
    (hy : ¬ IsAtFlip Γ k (otherEnd d)) (he : e = Γ.left d ∨ e = Γ.right d) :
    ¬ IsAtFlip Γ k e := by
  intro hb
  obtain ⟨u, hu, hc⟩ : ∃ u : E × Bool, u.1 = k ∧ (e = Γ.rot u ∨ e = Γ.rot (Γ.rot u)) := by
    rcases hb with h | h | h | h
    exacts [⟨_, rfl, Or.inl h⟩, ⟨_, rfl, Or.inl h⟩, ⟨_, rfl, Or.inr h⟩, ⟨_, rfl, Or.inr h⟩]
  have hyu : ∀ {w : E × Bool}, w.1 = k → (otherEnd d = Γ.rot w ∨ otherEnd d = Γ.rot (Γ.rot w)) →
      False := by
    rintro ⟨e', b⟩ rfl h
    apply hy
    rcases h with h | h <;> rw [h] <;> cases b <;> simp [IsAtFlip]
  rcases he with rfl | rfl
  · have hl := rot_left Γ d
    rcases hc with h | h
    · rw [h] at hl
      exact hyu hu (Or.inr hl.symm)
    · rw [h, Γ.rot_rot_rot] at hl
      exact hd ((congrArg Prod.fst hl).symm.trans hu)
  · rw [right_apply] at hc
    rcases hc with h | h
    · exact hd ((congrArg Prod.fst (Γ.rot.injective h)).trans hu)
    · exact hyu hu (Or.inl (Γ.rot.injective h))

/-- An end either comes after an end of `k`, or has shift zero for every point with a
coordinate at `k` that is not negative. -/
theorem endShift_cases (y : E × Bool) :
    (∃ u : E × Bool, u.1 = k ∧ y = Γ.rot u) ∨
      ∀ v : E → ℤ, 0 ≤ v k → endShift Γ k v y = 0 := by
  by_cases h1 : Γ.rot (k, false) = y
  · exact Or.inl ⟨_, rfl, h1.symm⟩
  by_cases h2 : Γ.rot (k, true) = y
  · exact Or.inl ⟨_, rfl, h2.symm⟩
  refine Or.inr fun v hv => ?_
  simp [endShift, h1, h2, max_eq_left (show -v k ≤ 0 by omega)]

/-- With a coordinate at `k` that is not negative the shifts lie between zero and that
coordinate. -/
theorem endShift_mem (hk : ¬ Γ.IsLoop k) {v : E → ℤ} (hv : 0 ≤ v k) (y : E × Bool) :
    0 ≤ endShift Γ k v y ∧ endShift Γ k v y ≤ v k := by
  rcases endShift_cases (Γ := Γ) y with ⟨u, hu, rfl⟩ | h
  · rw [(endShift_at Γ k hu hk).1]
    omega
  · rw [h v hv]
    omega

variable [Fintype E] {x v : E → ℤ}

/-- Two segments in succession share their middle piece. -/
theorem segmentSum_glue (w : E → ℤ) (s : (E × Bool) × ℤ) (i n : ℕ) :
    segmentSum Γ x w s (i + n) = segmentSum Γ x w s i +
      segmentSum Γ x w ((leafNext Γ x)^[i] s) n - w ((leafNext Γ x)^[i] s).1.1 := by
  induction n with
  | zero => rw [segmentSum_zero, Nat.add_zero]; ring
  | succ n ih =>
    rw [← Nat.add_assoc, segmentSum_succ, ih, segmentSum_succ, ← iterate_add_apply,
      show n + 1 + i = i + n + 1 by omega]
    ring

/-- The sum along a pass is the sum over its oriented edges. -/
theorem segmentSum_step_eq (w : E → ℤ) (s : (E × Bool) × ℤ) :
    segmentSum Γ x w s (step (XTropicalPoint.ofCoord x : XTropicalPoint Γ) k s) =
      ((passDarts k (XTropicalPoint.ofCoord x : XTropicalPoint Γ) s).map fun d => w d.1).sum := by
  have e : ∀ t, leafNext Γ x t = (XTropicalPoint.ofCoord x : XTropicalPoint Γ).next t :=
    fun _ => rfl
  unfold step passDarts
  split_ifs
  · rw [segmentSum_succ, segmentSum_succ, segmentSum_zero]
    simp only [iterate_succ_apply', iterate_zero, id, e, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    ring
  · rw [segmentSum_succ, segmentSum_zero]
    rw [iterate_one, e]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring

/-- The sums along corresponding passes differ by the shifts at their two outer ends. -/
theorem segmentSum_pass (hk : ¬ Γ.IsLoop k) (hp : 0 < x k → 0 ≤ v k) (hn : x k < 0 → v k ≤ 0)
    {s : (E × Bool) × ℤ} (hs : s.1.1 ≠ k) :
    segmentSum (Γ.flip k) (tropXFlip Γ k x) (tropXFlip Γ k v)
        (shiftPiece k (.ofCoord x : XTropicalPoint Γ) s)
        (step (flipPoint k (.ofCoord x : XTropicalPoint Γ)) k
          (shiftPiece k (.ofCoord x : XTropicalPoint Γ) s)) =
      segmentSum Γ x v s (step (.ofCoord x : XTropicalPoint Γ) k s) + endShift Γ k v s.1 +
        endShift Γ k v (otherEnd (nextOff k (.ofCoord x : XTropicalPoint Γ) s).1) ∧
    ∀ c : E → ℤ, c k = 0 →
      segmentSum (Γ.flip k) (tropXFlip Γ k x) c (shiftPiece k (.ofCoord x : XTropicalPoint Γ) s)
          (step (flipPoint k (.ofCoord x : XTropicalPoint Γ)) k
            (shiftPiece k (.ofCoord x : XTropicalPoint Γ) s)) =
        segmentSum Γ x c s (step (.ofCoord x : XTropicalPoint Γ) k s) := by
  set l : XTropicalPoint Γ := .ofCoord x with hl
  have hnew : ∀ (w : E → ℤ) t, segmentSum (Γ.flip k) (tropXFlip Γ k x) w t
      (step (flipPoint k l) k t) =
      ((passDarts k (flipPoint k l) t).map fun d => w d.1).sum :=
    fun w t => segmentSum_step_eq (Γ := Γ.flip k) (x := tropXFlip Γ k x) w t
  simp only [hnew]
  simp only [hl, segmentSum_step_eq]
  simp only [← hl]
  -- a turn to the right and then to the left through `k` needs a negative coordinate
  have hqt : ∀ u : E × Bool, u.1 = k → passDarts k l s =
      [otherEnd (Γ.rot (Γ.rot u)), u, Γ.rot (Γ.rot (otherEnd u))] → x k < 0 := by
    intro u hu he
    unfold passDarts at he
    split_ifs at he with h
    · simp only [List.cons.injEq, and_true] at he
      obtain ⟨h1, h2, h3⟩ := he
      obtain ⟨-, hR⟩ := turns_of_rot Γ (rfl : Γ.rot (Γ.rot u) = _) (Γ.rot_rot_rot u)
      have hs0 : ¬ s.2 < 0 := fun hneg => by
        have h4 := (lt_zero_iff_left l s).1 hneg
        rw [h2, h1] at h4
        exact left_ne_right Γ _ (h4.symm.trans hR.symm)
      have h5 : (l.next s).2 < 0 := by
        rw [lt_zero_iff_left, h2, h3, ← rot_left Γ u, Γ.rot_rot_rot]
      have h6 : (l.next s).2 = s.2 + x (l.next s).1.1 := leafNext_snd Γ x s
      rw [h2, hu] at h6
      omega
    · simp at he
  -- a turn to the left and then to the right through `k` needs a positive coordinate
  have hpr : ∀ u : E × Bool, u.1 = k → passDarts k l s =
      [otherEnd (Γ.rot u), u, Γ.rot (otherEnd u)] → 0 < x k := by
    intro u hu he
    unfold passDarts at he
    split_ifs at he with h
    · simp only [List.cons.injEq, and_true] at he
      obtain ⟨h1, h2, h3⟩ := he
      obtain ⟨hL, -⟩ := turns_of_rot Γ (rfl : Γ.rot u = _) (rfl : Γ.rot (Γ.rot u) = _)
      have hs0 : s.2 < 0 := by rw [lt_zero_iff_left, h2, h1, hL]
      have h5 : ¬ (l.next s).2 < 0 := fun hlt => by
        rw [lt_zero_iff_left, h2, h3] at hlt
        exact left_ne_right Γ u hlt.symm
      have h6 : (l.next s).2 = s.2 + x (l.next s).1.1 := leafNext_snd Γ x s
      rw [h2, hu] at h6
      omega
    · simp at he
  have hA : ∀ b : E × Bool, b.1 ≠ k → tropXFlip Γ k v b.1 =
      v b.1 + endShift Γ k v b + endShift Γ k v (otherEnd b) :=
    fun b hb => tropXFlip_fst Γ k hk b hb
  have hpass := (pass_shiftPiece k l hk s hs).1
  generalize passDarts k l s = ρ at hpass hqt hpr ⊢
  generalize passDarts k (flipPoint k l) (shiftPiece k l s) = ρ' at hpass ⊢
  generalize (nextOff k l s).1 = e at hpass ⊢
  generalize s.1 = d at hpass hs ⊢
  cases hpass with
  | away _ _ hd hy he =>
    have he1 : e.1 ≠ k := by
      obtain ⟨-, -, kl, kr⟩ := turns_away Γ k hd hy
      rcases he with rfl | rfl <;> assumption
    have s0 := endShift_away (x := v) Γ k hy
    have s1 := endShift_away (x := v) Γ k (not_isAtFlip_of_turn hd hy he)
    refine ⟨?_, fun c hc => rfl⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hA d hd, hA e he1, s0, s1]
    ring
  | pt u hu | pr u hu | pq u hu | qp u hu | qt u hu | qr u hu =>
    obtain ⟨-, kp, kq, kr, kt⟩ := IXFlip.ends_ne Γ k hu hk
    have hv' : (otherEnd u).1 = k := hu
    obtain ⟨sp, sq⟩ := endShift_at (x := v) Γ k hu hk
    obtain ⟨sr, st⟩ := endShift_at (x := v) Γ k hv' hk
    have hneg := tropXFlip_self (x := v) Γ k hk u hu
    have hneg' := tropXFlip_self (x := v) Γ k hk (otherEnd u) hv'
    have ho : ∀ b : E × Bool, (otherEnd b).1 = b.1 := fun _ => rfl
    try have hvk := hn (hqt u hu rfl)
    try have hvk := hp (hpr u hu rfl)
    refine ⟨?_, fun c hc => ?_⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ho, hA _ kp,
        hA _ kq, hA _ kr, hA _ kt, sp, sq, sr, st, hu] at *
      omega
    · simp [hu, hv', hc]

/-- The sums along corresponding runs of passes differ by the shifts at their two outer ends. -/
theorem segmentSum_offTime (hk : ¬ Γ.IsLoop k) (hp : 0 < x k → 0 ≤ v k) (hn : x k < 0 → v k ≤ 0)
    {s : (E × Bool) × ℤ} (hs : s.1.1 ≠ k) (j : ℕ) :
    segmentSum (Γ.flip k) (tropXFlip Γ k x) (tropXFlip Γ k v)
        (shiftPiece k (.ofCoord x : XTropicalPoint Γ) s)
        (offTime (flipPoint k (.ofCoord x : XTropicalPoint Γ)) k
          (shiftPiece k (.ofCoord x : XTropicalPoint Γ) s) j) =
      segmentSum Γ x v s (offTime (.ofCoord x : XTropicalPoint Γ) k s j) + endShift Γ k v s.1 +
        endShift Γ k v (otherEnd ((nextOff k (.ofCoord x : XTropicalPoint Γ))^[j] s).1) ∧
    ∀ c : E → ℤ, c k = 0 →
      segmentSum (Γ.flip k) (tropXFlip Γ k x) c (shiftPiece k (.ofCoord x : XTropicalPoint Γ) s)
          (offTime (flipPoint k (.ofCoord x : XTropicalPoint Γ)) k
            (shiftPiece k (.ofCoord x : XTropicalPoint Γ) s) j) =
        segmentSum Γ x c s (offTime (.ofCoord x : XTropicalPoint Γ) k s j) := by
  set l : XTropicalPoint Γ := .ofCoord x with hl
  induction j with
  | zero =>
    simp only [offTime, segmentSum_zero, iterate_zero, id]
    exact ⟨tropXFlip_fst Γ k hk s.1 hs, fun c _ => rfl⟩
  | succ j ih =>
    obtain ⟨ih1, ih2⟩ := ih
    obtain ⟨hp1, hp2⟩ := segmentSum_pass hk hp hn (fst_nextOff_iterate_ne (l := l) hk hs j)
    simp only [← hl] at hp1 hp2
    have hm : (leafNext (Γ.flip k) (tropXFlip Γ k x))^[offTime (flipPoint k l) k
        (shiftPiece k l s) j] (shiftPiece k l s) = shiftPiece k l ((nextOff k l)^[j] s) :=
      (iterate_offTime (l := flipPoint k l) (shiftPiece k l s) j).trans
        (nextOff_iterate_shiftPiece hk hs j)
    have hm' : (leafNext Γ x)^[offTime l k s j] s = (nextOff k l)^[j] s :=
      iterate_offTime (l := l) s j
    have hmk := fst_nextOff_iterate_ne (l := l) hk hs j
    simp only [offTime, segmentSum_glue, hm, hm', nextOff_iterate_shiftPiece hk hs]
    refine ⟨?_, fun c hc => ?_⟩
    · rw [ih1, hp1, iterate_succ_apply',
        show tropXFlip Γ k v (shiftPiece k l ((nextOff k l)^[j] s)).1.1 = _ from
          tropXFlip_fst Γ k hk _ hmk]
      simp only [shiftPiece]
      ring
    · rw [ih2 c hc, hp2 c hc]
      rfl

/-- A beginning of a segment in the flipped chart, for a piece off `k` whose position before it is
negative: the corresponding piece, or the piece before that along `k`. -/
theorem exists_start (hk : ¬ Γ.IsLoop k) (hx : 0 < x k) (hv : 0 ≤ v k) {s : (E × Bool) × ℤ}
    (hs : s.1.1 ≠ k) (hneg : s.2 < x s.1.1) :
    ∃ (t : (E × Bool) × ℤ) (p : ℕ) (δ : ℤ), t.2 < tropXFlip Γ k x t.1.1 ∧
      (leafNext (Γ.flip k) (tropXFlip Γ k x))^[p] t =
        shiftPiece k (.ofCoord x : XTropicalPoint Γ) s ∧
      (∀ (w : E → ℤ) n, segmentSum (Γ.flip k) (tropXFlip Γ k x) w t (p + n) = δ * w k +
        segmentSum (Γ.flip k) (tropXFlip Γ k x) w
          (shiftPiece k (.ofCoord x : XTropicalPoint Γ) s) n) ∧
      δ * -v k + endShift Γ k v s.1 ≤ 0 := by
  set l : XTropicalPoint Γ := .ofCoord x
  have hx' := tropXFlip_fst Γ k hk (x := x) s.1 hs
  rcases endShift_cases (Γ := Γ) (k := k) s.1 with ⟨u, hu, he⟩ | h0
  · obtain ⟨-, f4, f5, f6⟩ := flip_vertices Γ k hu hk
    obtain ⟨sp, -⟩ := endShift_at (x := x) Γ k hu hk
    obtain ⟨sp', -⟩ := endShift_at (x := v) Γ k hu hk
    have hn : leafNext (Γ.flip k) (tropXFlip Γ k x) (u, s.2 - x s.1.1 - x k) =
        shiftPiece k l s := by
      have e := next_of_rot (flipPoint k l) f6 f4 (s.2 - x s.1.1 - x k)
      rw [otherEnd_otherEnd_eq, if_pos (by omega)] at e
      refine e.trans (Prod.ext he.symm ?_)
      show s.2 - x s.1.1 - x k + tropXFlip Γ k x (Γ.rot u).1 =
        s.2 + endShift Γ k x (otherEnd s.1)
      rw [← he, hx', he, sp, max_eq_right hx.le]
      ring
    refine ⟨(u, s.2 - x s.1.1 - x k), 1, 1, ?_, by rw [iterate_one, hn], fun w n => ?_, ?_⟩
    · simp only [tropXFlip_self (x := x) Γ k hk u hu]
      omega
    · rw [Nat.add_comm 1 n, segmentSum_succ_left, hn, one_mul, hu]
    · rw [he, sp', max_eq_right hv]
      omega
  · refine ⟨shiftPiece k l s, 0, 0, ?_, rfl, fun w n => by simp,
      by rw [h0 v hv]; omega⟩
    show s.2 + endShift Γ k x (otherEnd s.1) < tropXFlip Γ k x s.1.1
    rw [hx', h0 x hx.le]
    omega

/-- An end of a segment in the flipped chart, for a piece off `k` after which the leaf turns
right: the corresponding piece, or the piece after that along `k`. -/
theorem exists_finish (hk : ¬ Γ.IsLoop k) (hx : 0 < x k) (hv : 0 ≤ v k) {s : (E × Bool) × ℤ}
    (hpos : 0 ≤ s.2) :
    ∃ (q : ℕ) (δ : ℤ),
      0 ≤ ((leafNext (Γ.flip k) (tropXFlip Γ k x))^[q]
        (shiftPiece k (.ofCoord x : XTropicalPoint Γ) s)).2 ∧
      (∀ (w : E → ℤ) t n, (leafNext (Γ.flip k) (tropXFlip Γ k x))^[n] t =
          shiftPiece k (.ofCoord x : XTropicalPoint Γ) s →
        segmentSum (Γ.flip k) (tropXFlip Γ k x) w t (n + q) =
          segmentSum (Γ.flip k) (tropXFlip Γ k x) w t n + δ * w k) ∧
      δ * -v k + endShift Γ k v (otherEnd s.1) ≤ 0 := by
  set l : XTropicalPoint Γ := .ofCoord x
  rcases endShift_cases (Γ := Γ) (k := k) (otherEnd s.1) with ⟨u, hu, he⟩ | h0
  · obtain ⟨-, -, f5, f6⟩ := flip_vertices Γ k hu hk
    obtain ⟨sp, -⟩ := endShift_at (x := x) Γ k hu hk
    obtain ⟨sp', -⟩ := endShift_at (x := v) Γ k hu hk
    have hs1 : s.1 = otherEnd (Γ.rot u) := by rw [← he, otherEnd_otherEnd_eq]
    have hn : leafNext (Γ.flip k) (tropXFlip Γ k x) (shiftPiece k l s) = (otherEnd u, s.2) := by
      have e := next_of_rot (flipPoint k l) f5 f6 (s.2 + endShift Γ k x (otherEnd s.1))
      rw [he, sp, max_eq_right hx.le, if_neg (by omega)] at e
      have e1 : shiftPiece k l s = (otherEnd (Γ.rot u), s.2 + x k) := by
        refine Prod.ext hs1 ?_
        show s.2 + endShift Γ k x (otherEnd s.1) = _
        rw [he, sp, max_eq_right hx.le]
      rw [e1]
      refine e.trans (Prod.ext rfl ?_)
      show s.2 + x k + tropXFlip Γ k x (otherEnd u).1 = s.2
      rw [tropXFlip_self (x := x) Γ k hk (otherEnd u) hu]
      ring
    refine ⟨1, 1, by rw [iterate_one, hn]; exact hpos, fun w t n ht => ?_, ?_⟩
    · rw [segmentSum_succ, iterate_succ_apply', ht, hn, one_mul]
      exact congrArg (fun e => _ + w e) hu
    · rw [he, sp', max_eq_right hv]
      omega
  · refine ⟨0, 0, ?_, fun w t n _ => by simp, by rw [h0 v hv]; omega⟩
    show 0 ≤ s.2 + endShift Γ k x (otherEnd s.1)
    rw [h0 x hx.le]
    omega

/-- **A segment under a flip.** For `0 < x k` and `0 ≤ v k` a segment entered by a left turn and
left by a right turn, other than a single piece along `k`, gives such a segment in the flipped
chart with at most the same sum of `v` and the same number of pieces along each other edge. -/
theorem exists_segment_flip (hk : ¬ Γ.IsLoop k) (hx : 0 < x k) (hv : 0 ≤ v k)
    {s : (E × Bool) × ℤ} {n : ℕ} (hs : s.2 < x s.1.1) (hn : 0 ≤ ((leafNext Γ x)^[n] s).2)
    (h0 : n ≠ 0 ∨ s.1.1 ≠ k) :
    ∃ (t : (E × Bool) × ℤ) (m : ℕ), t.2 < tropXFlip Γ k x t.1.1 ∧
      0 ≤ ((leafNext (Γ.flip k) (tropXFlip Γ k x))^[m] t).2 ∧
      segmentSum (Γ.flip k) (tropXFlip Γ k x) (tropXFlip Γ k v) t m ≤ segmentSum Γ x v s n ∧
      ∀ c : E → ℤ, c k = 0 →
        segmentSum (Γ.flip k) (tropXFlip Γ k x) c t m = segmentSum Γ x c s n := by
  set l : XTropicalPoint Γ := .ofCoord x with hl
  have hnext : ∀ t, leafNext Γ x t = l.next t := fun _ => rfl
  -- the part of the segment after a possible first piece along `k`
  obtain ⟨s1, n1, hs1, hn1, hcs, t, p, δ, ht, htp, htsum, hδ⟩ :
      ∃ (s1 : (E × Bool) × ℤ) (n1 : ℕ), s1.1.1 ≠ k ∧
        (leafNext Γ x)^[n1] s1 = (leafNext Γ x)^[n] s ∧
        (∀ c : E → ℤ, c k = 0 → segmentSum Γ x c s n = segmentSum Γ x c s1 n1) ∧
        ∃ (t : (E × Bool) × ℤ) (p : ℕ) (δ : ℤ), t.2 < tropXFlip Γ k x t.1.1 ∧
          (leafNext (Γ.flip k) (tropXFlip Γ k x))^[p] t = shiftPiece k l s1 ∧
          (∀ (w : E → ℤ) m, segmentSum (Γ.flip k) (tropXFlip Γ k x) w t (p + m) = δ * w k +
            segmentSum (Γ.flip k) (tropXFlip Γ k x) w (shiftPiece k l s1) m) ∧
          δ * -v k + endShift Γ k v s1.1 + segmentSum Γ x v s1 n1 ≤ segmentSum Γ x v s n := by
    by_cases hsk : s.1.1 = k
    · obtain ⟨n1, rfl⟩ : ∃ n1, n = n1 + 1 :=
        Nat.exists_eq_succ_of_ne_zero (h0.resolve_right fun h => h hsk)
      have hoff : (leafNext Γ x s).1.1 ≠ k := fst_next_ne (l := l) hk hsk
      refine ⟨leafNext Γ x s, n1, hoff, by rw [iterate_succ_apply], fun c hc => ?_,
        shiftPiece k l (leafNext Γ x s), 0, 0, ?_, rfl, fun w m => by simp, ?_⟩
      · rw [segmentSum_succ_left, hsk, hc, zero_add]
      · show (leafNext Γ x s).2 + endShift Γ k x (otherEnd (leafNext Γ x s).1) <
          tropXFlip Γ k x (leafNext Γ x s).1.1
        rw [tropXFlip_fst Γ k hk _ hoff, leafNext_snd]
        suffices s.2 < endShift Γ k x (leafNext Γ x s).1 by omega
        rcases lt_or_ge s.2 0 with h | h
        · exact h.trans_le (endShift_mem hk hx.le _).1
        · rw [leafNext_of_nonneg Γ x h, right_apply,
            (endShift_at (x := x) Γ k (u := otherEnd s.1) hsk hk).1, max_eq_right hx.le]
          rw [hsk] at hs
          exact hs
      · rw [segmentSum_succ_left, hsk]
        have := (endShift_mem hk hv (leafNext Γ x s).1).2
        omega
    · obtain ⟨t, p, δ, ht, htp, htsum, hδ⟩ := exists_start hk hx hv hsk hs
      exact ⟨s, n, hsk, rfl, fun c _ => rfl, t, p, δ, ht, htp, htsum,
        by omega⟩
  -- the part before a possible last piece along `k`
  obtain ⟨n2, hoff2, hv2, q, η, hq, hqsum, hη⟩ :
      ∃ n2 : ℕ, ((leafNext Γ x)^[n2] s1).1.1 ≠ k ∧
        (∀ c : E → ℤ, c k = 0 → segmentSum Γ x c s1 n1 = segmentSum Γ x c s1 n2) ∧
        ∃ (q : ℕ) (η : ℤ),
          0 ≤ ((leafNext (Γ.flip k) (tropXFlip Γ k x))^[q]
            (shiftPiece k l ((leafNext Γ x)^[n2] s1))).2 ∧
          (∀ (w : E → ℤ) u m, (leafNext (Γ.flip k) (tropXFlip Γ k x))^[m] u =
              shiftPiece k l ((leafNext Γ x)^[n2] s1) →
            segmentSum (Γ.flip k) (tropXFlip Γ k x) w u (m + q) =
              segmentSum (Γ.flip k) (tropXFlip Γ k x) w u m + η * w k) ∧
          η * -v k + endShift Γ k v (otherEnd ((leafNext Γ x)^[n2] s1).1) +
            segmentSum Γ x v s1 n2 ≤ segmentSum Γ x v s1 n1 := by
    rw [← hn1] at hn
    by_cases he : ((leafNext Γ x)^[n1] s1).1.1 = k
    · obtain ⟨n2, rfl⟩ : ∃ n2, n1 = n2 + 1 :=
        Nat.exists_eq_succ_of_ne_zero fun h => hs1 (by subst h; exact he)
      rw [iterate_succ_apply'] at he hn
      have hoff : ((leafNext Γ x)^[n2] s1).1.1 ≠ k := fun h =>
        fst_next_ne (l := l) hk h he
      refine ⟨n2, hoff, fun c hc => ?_, 0, 0, ?_,
        fun w u m _ => by simp, ?_⟩
      · rw [segmentSum_succ, iterate_succ_apply', he, hc, add_zero]
      · show 0 ≤ ((leafNext Γ x)^[n2] s1).2 +
          endShift Γ k x (otherEnd ((leafNext Γ x)^[n2] s1).1)
        generalize (leafNext Γ x)^[n2] s1 = e at hn he hoff
        rcases lt_or_ge e.2 0 with h | h
        · rw [leafNext_of_neg Γ x h] at hn he
          rw [← rot_left Γ e.1, (endShift_at (x := x) Γ k he hk).1, max_eq_right hx.le]
          simp only at hn he
          rw [he] at hn
          exact hn
        · exact add_nonneg h (endShift_mem hk hx.le _).1
      · rw [segmentSum_succ, iterate_succ_apply', he]
        have := (endShift_mem hk hv (otherEnd ((leafNext Γ x)^[n2] s1).1)).2
        omega
    · obtain ⟨q, η, hq, hqsum, hη⟩ := exists_finish hk hx hv hn
      exact ⟨n1, he, fun c _ => rfl, q, η, hq, hqsum, by omega⟩
  obtain ⟨j, hj⟩ := exists_offTime_eq (l := l) (k := k) (s := s1) (n := n2) hoff2
  obtain ⟨hsum, hsumc⟩ := segmentSum_offTime hk (fun _ => hv) (fun h => absurd h hx.not_gt) hs1 j
  have he : (nextOff k l)^[j] s1 = (leafNext Γ x)^[n2] s1 := by
    rw [← iterate_offTime, hj]
    rfl
  rw [← hl, hj, he] at hsum
  have hend : (leafNext (Γ.flip k) (tropXFlip Γ k x))^[p + offTime (flipPoint k l) k
      (shiftPiece k l s1) j] t = shiftPiece k l ((leafNext Γ x)^[n2] s1) := by
    rw [Nat.add_comm, iterate_add_apply, htp, ← he, ← nextOff_iterate_shiftPiece hk hs1]
    exact iterate_offTime _ j
  refine ⟨t, p + offTime (flipPoint k l) k (shiftPiece k l s1) j + q, ht, ?_, ?_, fun c hc => ?_⟩
  · rw [Nat.add_comm, iterate_add_apply, hend]
    exact hq
  · rw [hqsum _ _ _ hend, htsum, hsum]
    have hneg : tropXFlip Γ k v k = -v k := tropXFlip_self (x := v) Γ k hk (k, false) rfl
    rw [hneg]
    omega
  · have h2 := hsumc c hc
    rw [← hl, hj] at h2
    rw [hqsum _ _ _ hend, htsum, hc, h2, hcs c hc, hv2 c hc]
    ring

end ConjectureProofs.FGDuality.StableChart
