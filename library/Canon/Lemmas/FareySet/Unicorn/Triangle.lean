/-
Triangles of unicorn paths are slim and have centres.
-/
import Canon.Lemmas.FareySet.Unicorn.Crossing

/-!
# Slim triangles of unicorn paths

A third arc `d`, followed from its first end, first meets a unicorn arc of `a` and `b` in one of
its two halves; cutting there gives a unicorn arc of `d` with that side, disjoint from the first.
Following the unicorn lifts from `b` to `a` until the half changes gives a centre.

* `FareySet.Placement.exists_miss_onPath`: triangles are one-slim.
* `FareySet.Placement.exists_centre`: every triangle has a centre.
-/

namespace FareySet

variable {G C : Type*} [Group G] [CircularOrder C] [MulAction G C]

namespace Placement

variable (P : Placement G C)

/-- The translate `m • a` is met by `d` on the half of the unicorn arc at `h`. -/
def AHit (a b : C × C) (h : G) (d : C × C) (m : G) : Prop :=
  Cr d (m • a) ∧ P.pos (m • a) d ≤ P.pos (m • a) ((m * h) • b)

/-- The half on `a` is met first. -/
def IsAFirst (a b : C × C) (h : G) (d : C × C) (m : G) : Prop :=
  P.AHit a b h d m ∧ (∀ k, P.AHit a b h d k → P.pos d (m • a) ≤ P.pos d (k • a)) ∧
    ∀ k, P.AHit b a h⁻¹ d k → P.pos d (m • a) ≤ P.pos d (k • b)

variable [IsFareyAction G C] {P} {a b d : C × C} {h j p : G}

/-- The crossings with `d` up to a given point, taken the nearest to the first end of `a`. -/
theorem exists_nearest (hfin : {g : G | Cr d (g • a)}.Finite) {τ : ℝ}
    (hne : ∃ m : G, Cr d (m • a) ∧ P.pos d (m • a) ≤ τ) :
    ∃ Q : G, Cr d (Q • a) ∧ P.pos d (Q • a) ≤ τ ∧ P.Unicorn a d Q⁻¹ ∧
      ∀ k : G, Cr d (k • a) → P.pos d (k • a) ≤ τ →
        P.pos a (Q⁻¹ • d) ≤ P.pos a (k⁻¹ • d) := by
  obtain ⟨m, hm⟩ := hne
  obtain ⟨Q, hQ, hmin⟩ := (hfin.subset fun k hk => hk.1 :
    {k : G | Cr d (k • a) ∧ P.pos d (k • a) ≤ τ}.Finite).exists_minimalFor
      (fun k => P.pos a (k⁻¹ • d)) _ ⟨m, hm⟩
  have hmin' : ∀ k : G, Cr d (k • a) → P.pos d (k • a) ≤ τ →
      P.pos a (Q⁻¹ • d) ≤ P.pos a (k⁻¹ • d) :=
    fun k h1 h2 => le_of_not_gt fun hlt => (hmin ⟨h1, h2⟩ hlt.le).not_gt hlt
  refine ⟨Q, hQ.1, hQ.2, P.unicorn_iff.2 ⟨cr_smul_left_iff.1 hQ.1.symm, fun k hk hlt hlt' => ?_⟩,
    hmin'⟩
  simp only [along', inv_inv] at hlt'
  have := hmin' k⁻¹ (cr_smul_left_iff.1 hk.symm) (hlt'.le.trans hQ.2)
  rw [inv_inv] at this
  exact this.not_gt hlt

omit [IsFareyAction G C] in
/-- The hit on the translate in terms of the crossings carried back. -/
theorem aHit_iff {m : G} : P.AHit a b h d m ↔
    Cr d (m • a) ∧ P.pos a (m⁻¹ • d) ≤ P.pos a (h • b) := by
  refine and_congr_right fun _ => ?_
  rw [← P.pos_le_pos_smul_iff m (t := m⁻¹ • d), smul_inv_smul, smul_smul]

/-- An arc which meets neither half misses the unicorn arc. -/
theorem miss_of_no_hit (hu : Cr a (h • b)) (hA : ∀ m, ¬ P.AHit a b h d m)
    (hB : ∀ n, ¬ P.AHit b a h⁻¹ d n) : Miss G (corner a (h • b)) d := by
  intro g hg
  rcases P.cr_of_cr_corner hu hg with ⟨k, k'⟩ | ⟨k, k'⟩
  · refine hA g⁻¹ (aHit_iff.2 ⟨cr_smul_left_iff.1 k.symm, ?_⟩)
    simpa using k'
  · refine hB (g⁻¹ * h) (aHit_iff.2 ⟨?_, ?_⟩)
    · rw [mul_smul]
      exact cr_smul_left_iff.1 k.symm
    · rw [← P.pos_le_pos_smul_iff h]
      simpa [smul_smul] using k'

/-- If the half on `a` is met first, cutting there gives an arc disjoint from the unicorn arc. -/
theorem IsAFirst.triangle {m : G} (hm : P.IsAFirst a b h d m) (hu : P.Unicorn a b h)
    (ha : IsSimplePair G s(a.1, a.2)) (hb : IsSimplePair G s(b.1, b.2))
    (hdb : ∀ n : G, ¬ SamePair d (n • b)) :
    P.Unicorn a d m⁻¹ ∧ Miss G (corner a (m⁻¹ • d)) (corner a (h • b)) := by
  obtain ⟨hmA, hminA, hminB⟩ := hm
  obtain ⟨hdm, hπ⟩ := aHit_iff.1 hmA
  have hD : Cr a (m⁻¹ • d) := cr_smul_left_iff.1 hdm.symm
  refine ⟨P.unicorn_iff.2 ⟨hD, fun k hk hlt hlt' => ?_⟩, fun g hg => ?_⟩
  · simp only [along', inv_inv] at hlt'
    refine (hminA k⁻¹ (aHit_iff.2 ⟨cr_smul_left_iff.1 hk.symm, ?_⟩)).not_gt hlt'
    rw [inv_inv]
    exact hlt.le.trans hπ
  · rw [smul_corner, smul_smul] at hg
    have hg1 : g ≠ 1 := by
      rintro rfl
      exact not_crosses_of_mem (Sym2.mem_mk_left _ _) (by simp) hg
    have hga : Cr (g • a) ((g * h) • b) := by
      rw [mul_smul]; exact (cr_smul_iff g).2 hu.1
    -- a translate of the second half of the unicorn arc on the first half of `a`
    have back : Cr a ((g * h) • b) → P.pos a ((g * h) • b) ≤ P.pos a (m⁻¹ • d) →
        P.pos ((g * h) • b) a ≤ P.pos ((g * h) • b) (g • a) → False := by
      intro k k1 k2
      have k1' : P.along a b (g * h) < P.along a b h := lt_of_le_of_ne (k1.trans hπ) fun e => hg1
        (mul_eq_right.1 (P.eq_of_pos_eq hb k hu.1 e))
      have k2' : P.along' a b (g * h) ≤ P.along' a b h := by
        rw [← P.pos_le_pos_smul_iff (g * h)⁻¹] at k2
        simpa [along', smul_smul, mul_assoc] using k2
      rcases k2'.lt_or_eq with e | e
      · exact (P.unicorn_iff.1 hu).2 _ k k1' e
      · exact k1'.ne (by rw [inv_injective (P.eq_of_pos_eq ha (cr_smul_left_iff.1 k.symm)
          (cr_smul_left_iff.1 hu.1.symm) e)])
    rcases P.exists_hit_of_crosses hD hga hg with k | k | k | k
    · rcases k with e | ⟨k, -⟩
      · exact hg1 (eq_one_of_samePair ha e)
      · exact not_cr_smul_right ha g k
    · rcases k with e | ⟨k, k1, k2⟩
      · refine not_cr_smul_right ha g ?_
        show Crosses _ s((g • a).1, (g • a).2)
        rw [← (e : s((m⁻¹ • d).1, (m⁻¹ • d).2) = _)]
        exact hD
      · have hA : P.AHit a b h d (m * g) := by
          refine ⟨?_, ?_⟩
          · rw [mul_smul]
            exact (cr_smul_left_iff (g := m) (t := d)).2 k.symm |>.symm
          · rw [← P.pos_le_pos_smul_iff m] at k2
            simpa [smul_smul, mul_assoc] using k2
        have e : P.pos (m⁻¹ • d) (g • a) = P.pos (m⁻¹ • d) a := by
          refine le_antisymm k1 ?_
          rw [← P.pos_le_pos_smul_iff m]
          simpa [smul_smul] using hminA _ hA
        exact hg1 (P.eq_of_pos_eq ha k (k := 1) (by rw [one_smul]; exact hD.symm)
          (by simpa using e))
    · rcases k with e | ⟨k, k1, k2⟩
      · refine not_cr_smul hb h (g * h) ?_
        show Crosses _ s(((g * h) • b).1, ((g * h) • b).2)
        rw [← (e : s(a.1, a.2) = _)]
        exact hu.1.symm
      · exact back k k1 k2
    · rcases k with e | ⟨k, k1, k2⟩
      · refine hdb (m * (g * h)) ?_
        have := samePair_smul m e
        simpa [SamePair, smul_smul] using this
      · have hB : P.AHit b a h⁻¹ d (m * (g * h)) := by
          refine ⟨?_, ?_⟩
          · rw [mul_smul]
            exact (cr_smul_left_iff (g := m) (t := d)).2 k.symm |>.symm
          · rw [← P.pos_le_pos_smul_iff m] at k2
            simpa [smul_smul, mul_assoc] using k2
        have e : P.pos (m⁻¹ • d) ((g * h) • b) = P.pos (m⁻¹ • d) a := by
          refine le_antisymm k1 ?_
          rw [← P.pos_le_pos_smul_iff m]
          simpa [smul_smul] using hminB _ hB
        rcases P.concurrent k hD.symm e with e' | ⟨k', e'⟩
        · refine not_cr_smul hb h (g * h) ?_
          show Crosses _ s(((g * h) • b).1, ((g * h) • b).2)
          rw [(e' : s(((g * h) • b).1, ((g * h) • b).2) = _)]
          exact hu.1.symm
        · refine back k'.symm ?_ (e'.le.trans k2)
          rcases P.concurrent hD.symm k e.symm with q | ⟨-, q⟩
          · exact absurd k'.symm (by
              show ¬ Crosses s(a.1, a.2) _
              rw [(q : s(a.1, a.2) = _)]
              exact not_crosses_self _)
          · exact q.le

omit [IsFareyAction G C] in
/-- An extremal first crossing of `d` with the two halves, or none at all. -/
theorem trichotomy_hit (hfa : {g : G | Cr d (g • a)}.Finite) (hfb : {g : G | Cr d (g • b)}.Finite) :
    (∃ m, P.IsAFirst a b h d m) ∨
      (∃ n, P.AHit b a h⁻¹ d n ∧ (∀ k, P.AHit b a h⁻¹ d k → P.pos d (n • b) ≤ P.pos d (k • b)) ∧
        ∀ k, P.AHit a b h d k → P.pos d (n • b) < P.pos d (k • a)) ∨
      ((∀ m, ¬ P.AHit a b h d m) ∧ ∀ n, ¬ P.AHit b a h⁻¹ d n) := by
  by_cases hA : ∃ m, P.AHit a b h d m
  · obtain ⟨m, hm, hmin⟩ := (hfa.subset fun k hk => hk.1 :
      {k : G | P.AHit a b h d k}.Finite).exists_minimalFor (fun k => P.pos d (k • a)) _ hA
    have hmin' : ∀ k, P.AHit a b h d k → P.pos d (m • a) ≤ P.pos d (k • a) :=
      fun k hk => le_of_not_gt fun hlt => (hmin hk hlt.le).not_gt hlt
    by_cases hB : ∃ n, P.AHit b a h⁻¹ d n
    · obtain ⟨n, hn, hmn⟩ := (hfb.subset fun k hk => hk.1 :
        {k : G | P.AHit b a h⁻¹ d k}.Finite).exists_minimalFor (fun k => P.pos d (k • b)) _ hB
      have hmn' : ∀ k, P.AHit b a h⁻¹ d k → P.pos d (n • b) ≤ P.pos d (k • b) :=
        fun k hk => le_of_not_gt fun hlt => (hmn hk hlt.le).not_gt hlt
      rcases le_or_gt (P.pos d (m • a)) (P.pos d (n • b)) with hle | hgt
      · exact Or.inl ⟨m, hm, hmin', fun k hk => hle.trans (hmn' k hk)⟩
      · exact Or.inr (Or.inl ⟨n, hn, hmn', fun k hk => hgt.trans_le (hmin' k hk)⟩)
    · exact Or.inl ⟨m, hm, hmin', fun k hk => absurd ⟨k, hk⟩ hB⟩
  · by_cases hB : ∃ n, P.AHit b a h⁻¹ d n
    · obtain ⟨n, hn, hmn⟩ := (hfb.subset fun k hk => hk.1 :
        {k : G | P.AHit b a h⁻¹ d k}.Finite).exists_minimalFor (fun k => P.pos d (k • b)) _ hB
      exact Or.inr (Or.inl ⟨n, hn, fun k hk => le_of_not_gt fun hlt => (hmn hk hlt.le).not_gt hlt,
        fun k hk => absurd ⟨k, hk⟩ hA⟩)
    · exact Or.inr (Or.inr ⟨fun k hk => hA ⟨k, hk⟩, fun k hk => hB ⟨k, hk⟩⟩)

variable (ha : IsSimplePair G s(a.1, a.2)) (hb : IsSimplePair G s(b.1, b.2))
  (hdb : ∀ n : G, ¬ SamePair d (n • b)) (hda : ∀ n : G, ¬ SamePair d (n • a))
  (hfa : {g : G | Cr d (g • a)}.Finite) (hfb : {g : G | Cr d (g • b)}.Finite)
include ha hb hdb hda hfa hfb

/-- **Triangles of unicorn paths are one-slim**, at a unicorn arc. -/
theorem exists_miss_onPath (hu : P.Unicorn a b h) :
    ∃ y, (P.OnPath a d y ∨ P.OnPath d b y) ∧ Miss G (corner a (h • b)) y := by
  rcases trichotomy_hit (P := P) (h := h) hfa hfb with ⟨m, hm⟩ | ⟨n, hn, h1, h2⟩ | ⟨hA, hB⟩
  · obtain ⟨k1, k2⟩ := hm.triangle hu ha hb hdb
    exact ⟨_, Or.inl k1.onPath, k2.symm⟩
  · have hn' : P.IsAFirst b a h⁻¹ d n := ⟨hn, h1, fun k hk => (h2 k (by simpa using hk)).le⟩
    obtain ⟨k1, k2⟩ := hn'.triangle hu.symm hb ha hda
    refine ⟨_, Or.inr k1.onPath.symm, ?_⟩
    refine (miss_congr ?_).1 ((miss_smul_left h).2 k2.symm)
    rw [smul_corner, smul_inv_smul]
    exact Sym2.eq_swap
  · exact ⟨d, Or.inl (onPath_right _ _), miss_of_no_hit hu.1 hA hB⟩

omit hfa in
/-- A centre, at a unicorn arc met first on its half on `a` which has, before that point, a
crossing of `d` with `b` near the end of `b`. -/
theorem exists_centre_of_isAFirst {m k₀ : G} (hu : P.Unicorn a b h) (hm : P.IsAFirst a b h d m)
    {Bd : ℝ → Prop} (hBd : ∀ r s, r ≤ s → Bd s → Bd r) (hk₀ : Cr d (k₀ • b))
    (hle : P.pos d (k₀ • b) ≤ P.pos d (m • a)) (hk₀' : Bd (P.pos b (k₀⁻¹ • d)))
    (hfree : ∀ k : G, Cr a (k • b) → P.along a b k ≤ P.along a b h → Bd (P.along' a b k) → k = h) :
    ∃ y z, P.OnPath a d y ∧ P.OnPath b d z ∧ Miss G (corner a (h • b)) y ∧
      Miss G (corner a (h • b)) z := by
  obtain ⟨t1, t2⟩ := hm.triangle hu ha hb hdb
  obtain ⟨Q, hQ, hQτ, hQu, hQmin⟩ := exists_nearest (P := P) hfb ⟨k₀, hk₀, hle⟩
  refine ⟨_, _, t1.onPath, hQu.onPath, t2.symm, Miss.symm fun g hg => ?_⟩
  rw [smul_corner, smul_smul] at hg
  have hD : Cr b (Q⁻¹ • d) := cr_smul_left_iff.1 hQ.symm
  have hga : Cr (g • a) ((g * h) • b) := by
    rw [mul_smul]; exact (cr_smul_iff g).2 hu.1
  have hgh : g * h ≠ 1 := fun e => by
    rw [e, one_smul] at hg
    exact not_crosses_of_mem (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _) hg
  -- the point where `g • a` meets `b` before `d` would be the corner
  have corner_pt : Cr b (g • a) → P.pos b (g • a) ≤ P.pos b (Q⁻¹ • d) →
      P.pos (g • a) b ≤ P.pos (g • a) ((g * h) • b) → False := by
    intro k k1 k2
    refine hgh ?_
    rw [← P.pos_le_pos_smul_iff g⁻¹] at k2
    have := hfree g⁻¹ (cr_smul_left_iff.1 k.symm) (by simpa [along, smul_smul] using k2)
      (by
        rw [along', inv_inv]
        exact hBd _ _ (k1.trans (hQmin k₀ hk₀ hle)) hk₀')
    rw [← this, mul_inv_cancel]
  rcases P.exists_hit_of_crosses hD hga hg with k | k | k | k
  · rcases k with e | ⟨k, k1, k2⟩
    · refine not_cr_smul_right hb (g * h) ?_
      show Crosses s(b.1, b.2) _
      rw [(e : s(b.1, b.2) = _)]
      exact hga
    · exact corner_pt k k1 k2
  · rcases k with e | ⟨k, k1, k2⟩
    · refine hda (Q * g) ?_
      simpa [SamePair, smul_smul] using samePair_smul Q e
    · have hA : P.AHit a b h d (Q * g) := by
        refine ⟨?_, ?_⟩
        · rw [mul_smul]
          exact (cr_smul_left_iff (g := Q) (t := d)).2 k.symm |>.symm
        · rw [← P.pos_le_pos_smul_iff Q] at k2
          simpa [smul_smul, mul_assoc] using k2
      have e : P.pos (Q⁻¹ • d) (g • a) = P.pos (Q⁻¹ • d) b := by
        refine le_antisymm k1 ?_
        rw [← P.pos_le_pos_smul_iff Q]
        simpa [smul_smul] using hQτ.trans (hm.2.1 _ hA)
      rcases P.concurrent k hD.symm e with q | ⟨k', q⟩
      · refine not_cr_smul_right hb (g * h) ?_
        show Crosses s(b.1, b.2) _
        rw [← (q : s((g • a).1, (g • a).2) = _)]
        exact hga
      · rcases P.concurrent hD.symm k e.symm with q' | ⟨-, q'⟩
        · exact absurd k'.symm (by
            show ¬ Crosses s(b.1, b.2) _
            rw [(q' : s(b.1, b.2) = _)]
            exact not_crosses_self _)
        · exact corner_pt k'.symm q'.le (q.le.trans k2)
  · rcases k with e | ⟨k, -⟩
    · exact hgh (eq_one_of_samePair hb e)
    · exact not_cr_smul_right hb _ k
  · rcases k with e | ⟨k, k1, k2⟩
    · refine hdb (Q * (g * h)) ?_
      simpa [SamePair, smul_smul] using samePair_smul Q e
    · have hB : P.AHit b a h⁻¹ d (Q * (g * h)) := by
        refine ⟨?_, ?_⟩
        · rw [mul_smul]
          exact (cr_smul_left_iff (g := Q) (t := d)).2 k.symm |>.symm
        · rw [← P.pos_le_pos_smul_iff Q] at k2
          simpa [smul_smul, mul_assoc] using k2
      have e : P.pos (Q⁻¹ • d) ((g * h) • b) = P.pos (Q⁻¹ • d) b := by
        refine le_antisymm k1 ?_
        rw [← P.pos_le_pos_smul_iff Q]
        simpa [smul_smul] using hQτ.trans (hm.2.2 _ hB)
      exact hgh (P.eq_of_pos_eq hb k (k := 1) (by rw [one_smul]; exact hD.symm)
        (by simpa using e))

end Placement

end FareySet
