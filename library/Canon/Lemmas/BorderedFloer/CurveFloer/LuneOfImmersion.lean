/-
An immersed bigon between a straight and an embedded curve gives a lune tree.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.LuneCut
import Canon.Lemmas.BorderedFloer.CurveFloer.LunePairing
import Mathlib.Data.Finset.Sort

/-!
# The lune tree of an immersed bigon

The lower side of an immersed bigon lies on the axis and the upper side is embedded and transverse
to it. The crossings of the upper side, in its order, form a lune tree. The inner crossings are
paired by the chords, which are the pieces of the preimage of the axis; chords do not cross, and
the angle of the upper side drops by one half turn over each chord and from end to end, which
forces one forward step on each side of a face.

## Main results

* `BorderedFloer.CurveFloer.IsAxisLens.exists_isLune`: the crossings form a lune tree.
-/

noncomputable section

open Set Filter Real
open scoped Topology

namespace BorderedFloer.CurveFloer

/-- A finite set of reals with a least element and a larger greatest one is enumerated in
order. -/
theorem exists_enumeration {S : Set ℝ} (hS : S.Finite) {a b : ℝ} (ha : IsLeast S a)
    (hb : IsGreatest S b) (hab : a < b) :
    ∃ (m : ℕ) (u : ℕ → ℝ), 0 < m ∧ u 0 = a ∧ u m = b ∧ StrictMonoOn u (Iic m) ∧
      u '' Iic m = S := by
  classical
  set s := hS.toFinset with hs
  have hmem : ∀ x, x ∈ s ↔ x ∈ S := fun x => hS.mem_toFinset
  set e := s.orderEmbOfFin rfl
  have hpos : 0 < s.card := Finset.card_pos.2 ⟨a, (hmem a).2 ha.1⟩
  refine ⟨s.card - 1, fun k => if h : k < s.card then e ⟨k, h⟩ else b, ?_⟩
  set u : ℕ → ℝ := fun k => if h : k < s.card then e ⟨k, h⟩ else b
  have hu : ∀ k (h : k < s.card), u k = e ⟨k, h⟩ := fun k h => by simp only [u, dif_pos h]
  have hlt : ∀ k ∈ Iic (s.card - 1), k < s.card := fun k hk => by
    have : k ≤ s.card - 1 := hk
    omega
  have himg : u '' Iic (s.card - 1) = S := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨k, hk, rfl⟩
      rw [hu k (hlt k hk), ← hmem]
      exact Finset.orderEmbOfFin_mem s rfl _
    · obtain ⟨i, rfl⟩ : x ∈ range e := by
        rw [Finset.range_orderEmbOfFin]
        exact (hmem x).2 hx
      exact ⟨i, Nat.le_sub_one_of_lt i.2, hu i i.2⟩
  have hmono : StrictMonoOn u (Iic (s.card - 1)) := fun i hi j hj hij => by
    rw [hu i (hlt i hi), hu j (hlt j hj)]
    exact e.strictMono hij
  have h0 : u 0 = a := by
    obtain ⟨k, hk, hka⟩ := himg.symm ▸ ha.1
    refine le_antisymm ?_ (ha.2 (himg ▸ mem_image_of_mem u (mem_Iic.2 (Nat.zero_le _))))
    exact hka ▸ hmono.monotoneOn (mem_Iic.2 (Nat.zero_le _)) hk (Nat.zero_le k)
  have hm : u (s.card - 1) = b := by
    obtain ⟨k, hk, hkb⟩ := himg.symm ▸ hb.1
    refine le_antisymm (hb.2 (himg ▸ mem_image_of_mem u (mem_Iic.2 le_rfl))) ?_
    exact hkb ▸ hmono.monotoneOn hk (mem_Iic.2 le_rfl) hk
  refine ⟨?_, h0, hm, hmono, himg⟩
  by_contra h
  rw [Nat.eq_zero_of_not_pos h] at hm
  exact hab.ne (h0.symm.trans hm)

/-- A chord is embedded. -/
theorem IsChord.injOn {f : ℝ × ℝ → ℝ × ℝ} {a b : ℝ} {g : ℝ → ℝ × ℝ} (h : IsChord f a b g) :
    InjOn g (Icc a b) := fun s hs t ht he => by
  have := (h.lift.2 s hs).2
  rw [he, (h.lift.2 t ht).2] at this
  exact (congrArg Prod.fst this).symm

/-- The two parameters are the ends on the upper side of one chord. -/
def IsChordPair (f : ℝ × ℝ → ℝ × ℝ) (u v : ℝ) : Prop :=
  ∃ a b g, IsChord f a b g ∧
    (g a = upperPoint u ∧ g b = upperPoint v ∨ g b = upperPoint u ∧ g a = upperPoint v)

namespace IsChordPair

variable {f : ℝ × ℝ → ℝ × ℝ} {u v : ℝ}

/-- The ends of a chord may be exchanged. -/
theorem symm (h : IsChordPair f u v) : IsChordPair f v u := by
  obtain ⟨a, b, g, hg, he⟩ := h
  refine ⟨a, b, g, hg, ?_⟩
  tauto

/-- The ends of a chord differ. -/
theorem ne (h : IsChordPair f u v) : u ≠ v := by
  rintro rfl
  obtain ⟨a, b, g, hg, he⟩ := h
  have hab : g a = g b := by rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  exact hg.lt.ne (hg.injOn ⟨le_rfl, hg.lt.le⟩ ⟨hg.lt.le, le_rfl⟩ hab)

/-- The ends of a chord are crossings away from the corners. -/
theorem mem_left (h : IsChordPair f u v) : u ∈ Ioo (-1 : ℝ) 1 ∧ u ∈ crossTimes f := by
  obtain ⟨a, b, g, hg, he⟩ := h
  have key : ∀ {x : ℝ}, x ∈ Icc a b → g x = upperPoint u → (∃ p ∈ Ioo (-1 : ℝ) 1,
      g x = upperPoint p) → u ∈ Ioo (-1 : ℝ) 1 ∧ u ∈ crossTimes f := fun {x} hx hxu ⟨p, hp, hxp⟩ =>
    have hpu : p = u := congrArg Prod.fst (hxp.symm.trans hxu)
    ⟨hpu ▸ hp, Ioo_subset_Icc_self (hpu ▸ hp), by rw [← hxu, (hg.lift.2 x hx).2]⟩
  rcases he with ⟨he, -⟩ | ⟨he, -⟩
  · exact key ⟨le_rfl, hg.lt.le⟩ he hg.left
  · exact key ⟨hg.lt.le, le_rfl⟩ he hg.right

/-- The chord gives a path in the bigon from the one end to the other. -/
theorem exists_path (h : IsChordPair f u v) :
    ∃ (a b : ℝ) (c : ℝ → ℝ × ℝ), a ≤ b ∧ ContinuousOn c (Icc a b) ∧ (∀ t ∈ Icc a b, c t ∈ lens) ∧
      c a = upperPoint u ∧ c b = upperPoint v ∧
      ∀ t ∈ Icc a b, ∃ a' b' g, IsChord f a' b' g ∧
        (g a' = upperPoint u ∧ g b' = upperPoint v ∨ g b' = upperPoint u ∧ g a' = upperPoint v) ∧
        ∃ s ∈ Icc a' b', g s = c t := by
  obtain ⟨a, b, g, hg, he⟩ := h
  have hflip : MapsTo (fun t => a + b - t) (Icc a b) (Icc a b) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨a, b, g, hg.lt.le, hg.lift.1, fun t ht => (hg.lift.2 t ht).1, h1, h2,
      fun t ht => ⟨a, b, g, hg, Or.inl ⟨h1, h2⟩, t, ht, rfl⟩⟩
  · exact ⟨a, b, fun t => g (a + b - t), hg.lt.le,
      hg.lift.1.comp (continuousOn_const.sub continuousOn_id) hflip,
      fun t ht => (hg.lift.2 _ (hflip ht)).1, by simpa using h1, by simpa using h2,
      fun t ht => ⟨a, b, g, hg, Or.inr ⟨h1, h2⟩, _, hflip ht, rfl⟩⟩

/-- A parameter is the end of at most one chord. -/
theorem eq_of_left (hf : IsAxisLens f) {v' : ℝ} (h : IsChordPair f u v)
    (h' : IsChordPair f u v') : v = v' := by
  obtain ⟨a, b, g, hg, he⟩ := h
  obtain ⟨a', b', g', hg', he'⟩ := h'
  have ha : a ∈ Icc a b := ⟨le_rfl, hg.lt.le⟩
  have hb : b ∈ Icc a b := ⟨hg.lt.le, le_rfl⟩
  have ha' : a' ∈ Icc a' b' := ⟨le_rfl, hg'.lt.le⟩
  have hb' : b' ∈ Icc a' b' := ⟨hg'.lt.le, le_rfl⟩
  obtain ⟨s, hs, hgs⟩ : ∃ s ∈ Icc a b, g s = upperPoint u := by
    rcases he with ⟨h1, -⟩ | ⟨h1, -⟩
    exacts [⟨a, ha, h1⟩, ⟨b, hb, h1⟩]
  obtain ⟨s', hs', hgs'⟩ : ∃ s ∈ Icc a' b', g' s = upperPoint u := by
    rcases he' with ⟨h1, -⟩ | ⟨h1, -⟩
    exacts [⟨a', ha', h1⟩, ⟨b', hb', h1⟩]
  obtain ⟨rfl, rfl, hEq⟩ := hg.eq_of_meet hf hg' hs hs' (hgs.trans hgs'.symm)
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
  · exact congrArg Prod.fst (h2.symm.trans ((hEq hb).trans h2'))
  · exact absurd (hg.injOn ha hb (h1.trans ((hEq hb).trans h1').symm)) hg.lt.ne
  · exact absurd (hg.injOn ha hb (((hEq ha).trans h1').trans h1.symm)) hg.lt.ne
  · exact congrArg Prod.fst (h2.symm.trans ((hEq ha).trans h2'))

/-- Chords do not cross. -/
theorem not_interleaved (hf : IsAxisLens f) {u' v' : ℝ} (h : IsChordPair f u v)
    (h' : IsChordPair f u' v') (h1 : u < u') (h2 : u' < v) (h3 : v < v') : False := by
  obtain ⟨a, b, c, hab, hc, hcl, hca, hcb, hcg⟩ := h.exists_path
  obtain ⟨a', b', d, hab', hd, hdl, hda, hdb, hdg⟩ := h'.exists_path
  obtain ⟨s, hs, t, ht, hst⟩ :=
    exists_mem_crossCuts hab hab' h1 h2 h3 hc hd hcl hdl hca hcb hda hdb
  obtain ⟨p, q, g, hg, he, x, hx, hgx⟩ := hcg s hs
  obtain ⟨p', q', g', hg', he', y, hy, hgy⟩ := hdg t ht
  obtain ⟨rfl, rfl, hEq⟩ := hg.eq_of_meet hf hg' hx hy (hgx.trans (hst.trans hgy.symm))
  have hp : g p = g' p := hEq ⟨le_rfl, hg.lt.le⟩
  rcases he with ⟨e1, e2⟩ | ⟨e2, e1⟩ <;> rcases he' with ⟨f1, f2⟩ | ⟨f2, f1⟩ <;>
    · have := congrArg Prod.fst (e1.symm.trans (hp.trans f1))
      simp only [upperPoint] at this
      linarith

end IsChordPair

/-- The crossings of the upper side of an immersed bigon whose lower side lies on the axis and
whose upper side is embedded form a lune tree: they are enumerated in the order of the upper side,
each step runs on one side of the axis, and their places on the axis make a lune from the first
corner to the last. -/
theorem IsAxisLens.exists_isLune {f : ℝ × ℝ → ℝ × ℝ} (hf : IsAxisLens f)
    (hinj : InjOn (fun u => f (upperPoint u)) (Icc (-1) 1)) :
    ∃ (m : ℕ) (u : ℕ → ℝ) (up : ℕ → Bool), 0 < m ∧ u 0 = -1 ∧ u m = 1 ∧
      StrictMonoOn u (Iic m) ∧ u '' Iic m = crossTimes f ∧
      (∀ k < m, up (k + 1) = !up k ∧ ∀ t ∈ Ioo (u k) (u (k + 1)),
        (f (upperPoint t)).2 ≠ 0 ∧ (0 < (f (upperPoint t)).2 ↔ up k = true)) ∧
      IsLune (fun k => (f (upperPoint (u k))).1) (up 0) 0 m := by
  have hends : (-1 : ℝ) ∈ crossTimes f ∧ (1 : ℝ) ∈ crossTimes f := by
    refine ⟨⟨by norm_num, ?_⟩, by norm_num, ?_⟩
    · simpa [upperPoint, lensHeight] using hf.lower (-1) (by norm_num)
    · simpa [upperPoint, lensHeight] using hf.lower 1 (by norm_num)
  obtain ⟨m, u, hm, hu0, hum, hmono, himg⟩ := exists_enumeration hf.finite_crossTimes
    ⟨hends.1, fun x hx => hx.1.1⟩ ⟨hends.2, fun x hx => hx.1.2⟩ (by norm_num)
  have humem : ∀ k ≤ m, u k ∈ crossTimes f := fun k hk => himg ▸ mem_image_of_mem u hk
  have hlt : ∀ i j, i ≤ m → j ≤ m → (u i < u j ↔ i < j) := fun i j hi hj =>
    hmono.lt_iff_lt hi hj
  obtain ⟨θ, hθ, hθa⟩ := hf.exists_sideAngle
  set up : ℕ → Bool := fun k => decide (0 < riseRate f (u k)) with hup_def
  set w : ℕ → ℝ := fun k => (f (upperPoint (u k))).1 with hw
  set n : ℕ → ℤ := fun k => halfTurns (θ (upperPoint (u k)))
  have harc : ∀ k < m, riseRate f (u k) * riseRate f (u (k + 1)) < 0 ∧
      (∀ t ∈ Ioo (u k) (u (k + 1)), 0 < riseRate f (u k) * (f (upperPoint t)).2) ∧
      w k ≠ w (k + 1) ∧
      n (k + 1) - n k = if (0 < riseRate f (u k) ↔ w k < w (k + 1)) then -1 else 1 := fun k hk =>
    hf.turning_of_arc hinj ((hlt _ _ hk.le hk).2 k.lt_succ_self) (humem k hk.le) (humem _ hk)
      (fun t ht htc => by
        obtain ⟨l, hl, rfl⟩ := himg.symm ▸ htc
        have h1 := (hlt _ _ hk.le hl).1 ht.1
        have h2 := (hlt _ _ hl hk).1 ht.2
        omega) hθ hθa
  have hup : ∀ k < m, up (k + 1) = !up k := fun k hk => by
    rcases mul_neg_iff.1 (harc k hk).1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [hup_def, h1, h2.le.not_gt]
    · simp [hup_def, h1.le.not_gt, h2]
  have hstep : ∀ k < m, Forward w (up k) k (k + 1) ∧ n (k + 1) - n k = -1 ∨
      Forward w (up k) (k + 1) k ∧ n (k + 1) - n k = 1 := fun k hk => by
    obtain ⟨-, -, hne, hn⟩ := harc k hk
    rcases lt_or_gt_of_ne hne with h | h <;> by_cases hd : 0 < riseRate f (u k) <;>
      simp [Forward, hup_def, h, h.not_gt, hd] at hn ⊢ <;> tauto
  have hside : ∀ i j, (w i < w j ∧ 0 < riseRate f (u i) ∨ w j < w i ∧ riseRate f (u i) < 0) →
      Forward w (up i) i j := fun i j h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [Forward, hup_def, h1, h2]
    · simp [Forward, hup_def, h1, h2.le.not_gt]
  set Q : ℕ → ℕ → Prop := fun i j => i ≤ m ∧ j ≤ m ∧ IsChordPair f (u i) (u j)
  have hQin : ∀ i j, Q i j → 0 < i ∧ i < m := fun i j ⟨hi, _, h⟩ => by
    obtain ⟨⟨h1, h2⟩, -⟩ := h.mem_left
    rw [← hu0] at h1
    rw [← hum] at h2
    exact ⟨(hlt _ _ (Nat.zero_le m) hi).1 h1, (hlt _ _ hi le_rfl).1 h2⟩
  have hpair : ∀ i j, Q i j → i < j → j < m →
      up j = !up i ∧ Forward w (up i) i j ∧ n j - n i = -1 := fun i j ⟨hi, hj, h⟩ hij _ => by
    obtain ⟨a, b, g, hg, he⟩ := h
    obtain ⟨hd, hn⟩ := hf.turning_of_chord ((hlt _ _ hi hj).2 hij) (humem i hi) (humem j hj) hg he
      hθ hθa
    rcases hd with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨by simp [hup_def, h2, h3.le.not_gt], hside i j (Or.inl ⟨h1, h2⟩), hn⟩
    · exact ⟨by simp [hup_def, h2.le.not_gt, h3], hside i j (Or.inr ⟨h1, h2⟩), hn⟩
  have htotal : ∀ x, 0 < x → x < m → ∃ y, 0 < y ∧ y < m ∧ Q x y := fun x hx hxm => by
    have hxI : u x ∈ Ioo (-1 : ℝ) 1 :=
      ⟨hu0 ▸ (hlt _ _ (Nat.zero_le m) hxm.le).2 hx, hum ▸ (hlt _ _ hxm.le le_rfl).2 hxm⟩
    obtain ⟨a, b, g, hg, he⟩ := hf.exists_chord (humem x hxm.le) hxI
    obtain ⟨p, hp⟩ : ∃ p, IsChordPair f (u x) p := by
      rcases he with h | h
      · obtain ⟨q, -, hq⟩ := hg.right
        exact ⟨q, a, b, g, hg, Or.inl ⟨h, hq⟩⟩
      · obtain ⟨q, -, hq⟩ := hg.left
        exact ⟨q, a, b, g, hg, Or.inr ⟨h, hq⟩⟩
    obtain ⟨y, hy, rfl⟩ := himg.symm ▸ hp.symm.mem_left.2
    have hQ : Q y x := ⟨hy, hxm.le, hp.symm⟩
    exact ⟨y, (hQin y x hQ).1, (hQin y x hQ).2, hxm.le, hy, hp⟩
  obtain ⟨hd, hn⟩ := hf.turning_of_lower hθ hθa
  refine ⟨m, u, up, hm, hu0, hum, hmono, himg, fun k hk => ⟨hup k hk, fun t ht => ?_⟩,
    isLune_of_pairing hm hup hstep (fun x y ⟨hx, hy, h⟩ => ⟨hy, hx, h.symm⟩)
      (fun x y y' ⟨_, hy, h⟩ ⟨_, hy', h'⟩ => hmono.injOn hy hy' (h.eq_of_left hf h'))
      (fun x ⟨_, _, h⟩ => h.ne rfl)
      (fun i j k l ⟨hi, hj, h⟩ ⟨hk, hl, h'⟩ h1 h2 h3 => h.not_interleaved hf h'
        ((hlt _ _ hi hk).2 h1) ((hlt _ _ hk hj).2 h2) ((hlt _ _ hj hl).2 h3))
      hpair htotal (hside 0 m ?_) ?_⟩
  · have h := (harc k hk).2.1 t ht
    refine ⟨fun h0 => by simp [h0] at h, ?_⟩
    rcases mul_pos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [hup_def, h1, h2]
    · simp [hup_def, h1.le.not_gt, h2.le.not_gt]
  · simpa [hw, hu0, hum] using hd
  · simpa [n, hu0, hum] using hn

end BorderedFloer.CurveFloer

end
