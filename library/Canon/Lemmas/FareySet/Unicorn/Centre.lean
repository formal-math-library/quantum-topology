/-
Every triangle of unicorn paths has a centre.
-/
import Canon.Lemmas.FareySet.Unicorn.Triangle

/-!
# Centres of triangles of unicorn paths

* `FareySet.Placement.exists_centre`: for three arcs with chosen first ends there are arcs on the
  three unicorn paths, the first disjoint from the two others.
-/

namespace FareySet

variable {G C : Type*} [Group G] [CircularOrder C] [MulAction G C] [IsFareyAction G C]

/-- Two crossing simple arcs are different arcs. -/
theorem not_samePair_of_not_miss {a b : C × C} (hb : IsSimplePair G s(b.1, b.2))
    (h : ¬ Miss G a b) (n : G) : ¬ SamePair a (n • b) := fun e =>
  h fun g hg => not_cr_smul hb n g (by
    rw [Cr, (e : s(a.1, a.2) = _)] at hg
    exact hg)

namespace Placement

variable {P : Placement G C} {a b d : C × C} (ha : IsSimplePair G s(a.1, a.2))
  (hb : IsSimplePair G s(b.1, b.2)) (hdb : ∀ n : G, ¬ SamePair d (n • b))
  (hda : ∀ n : G, ¬ SamePair d (n • a)) (hfa : {g : G | Cr d (g • a)}.Finite)
  (hfb : {g : G | Cr d (g • b)}.Finite)
include ha hb hdb hda hfa hfb

/-- A centre at the first crossing, when it is met first on its half on `a`. -/
private theorem exists_centre_first {h m : G} (hf : P.IsFirst a b h)
    (hm : P.IsAFirst a b h d m) (hne : ∃ g : G, Cr d (g • b)) :
    ∃ x y z, P.OnPath a b x ∧ P.OnPath a d y ∧ P.OnPath b d z ∧ Miss G x y ∧ Miss G x z := by
  obtain ⟨n, hn⟩ := P.exists_isFirst hfb hne
  rcases le_or_gt (P.pos d (n • b)) (P.pos d (m • a)) with hle | hgt
  · obtain ⟨y, z, hy, hz, q1, q2⟩ := exists_centre_of_isAFirst ha hb hdb hda hfb hf.unicorn hm
      (Bd := fun _ => True) (fun _ _ _ h => h) hn.1 hle trivial
      (fun k hk h1 _ => P.eq_of_pos_eq hb hk hf.1 (le_antisymm h1 (hf.2 k hk)))
    exact ⟨_, y, z, hf.unicorn.onPath, hy, hz, q1, q2⟩
  · refine ⟨b, ?_⟩
    obtain ⟨Q, hQ, hQτ, hQu, hQmin⟩ :=
      exists_nearest (P := P) hfa ⟨m, hm.1.1, hgt.le⟩
    refine ⟨_, _, onPath_right a b, hQu.onPath, hn.unicorn.onPath.symm, ?_,
      Miss.symm fun k => hn.not_cr hb k⟩
    obtain ⟨hdm, hπ⟩ := aHit_iff.1 hm.1
    have hD : Cr a (Q⁻¹ • d) := cr_smul_left_iff.1 hQ.symm
    have hD' : Cr a (m⁻¹ • d) := cr_smul_left_iff.1 hdm.symm
    -- the nearest crossing lies strictly before the corner
    have hlt : P.pos a (Q⁻¹ • d) < P.pos a (h • b) := by
      refine lt_of_le_of_lt (hQmin m hdm hgt.le) (lt_of_le_of_ne hπ fun e => ?_)
      rcases P.concurrent hD' hf.1 e with q | ⟨q, q'⟩
      · refine hdb (m * h) ?_
        simpa [SamePair, smul_smul] using samePair_smul m q
      · have hc : Cr d ((m * h) • b) := by
          rw [mul_smul]
          exact (cr_smul_left_iff (g := m) (t := d)).2 q.symm |>.symm
        refine (hn.2 _ hc).not_gt (lt_of_le_of_lt (le_of_eq ?_) hgt)
        rw [← P.pos_eq_pos_smul_iff m⁻¹]
        simpa [smul_smul] using q'
    refine Miss.symm fun g hg => ?_
    rcases P.cr_of_cr_corner hD hg with ⟨k, k'⟩ | ⟨k, k'⟩
    · exact (hf.2 g k).not_gt (k'.trans_lt hlt)
    · have hc : Cr d ((Q * g) • b) := by
        rw [mul_smul]
        exact (cr_smul_left_iff (g := Q) (t := d)).2 k.symm |>.symm
      have e : P.pos (Q⁻¹ • d) (g • b) = P.pos (Q⁻¹ • d) a := by
        refine le_antisymm k' ?_
        rw [← P.pos_le_pos_smul_iff Q]
        simpa [smul_smul] using hQτ.trans (hn.2 _ hc)
      rcases P.concurrent hD.symm k e.symm with q | ⟨q, q'⟩
      · refine not_cr_smul hb h g ?_
        show Crosses _ s((g • b).1, (g • b).2)
        rw [← (q : s(a.1, a.2) = _)]
        exact hf.1.symm
      · exact (hf.2 g q).not_gt (q'.trans_lt hlt)

/-- The induction along the unicorn lifts, from the end of `b`. -/
private theorem exists_centre_step (hab : {g : G | Cr a (g • b)}.Finite)
    (hna : ∃ g : G, Cr d (g • a)) : ∀ (N : ℕ) (j : G), P.Unicorn a b j →
      {k : G | Cr a (k • b) ∧ P.along a b j < P.along a b k}.ncard ≤ N →
      (¬ ∃ m, P.IsAFirst a b j d m) →
      ∃ x y z, P.OnPath a b x ∧ P.OnPath a d y ∧ P.OnPath b d z ∧ Miss G x y ∧ Miss G x z := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro j hu hN hA
  rcases trichotomy_hit (P := P) (h := j) hfa hfb with hm | ⟨n, hn, n1, n2⟩ | ⟨hA', hB'⟩
  · exact absurd hm hA
  · have hnA : P.IsAFirst b a j⁻¹ d n := ⟨hn, n1, fun k hk => (n2 k (by simpa using hk)).le⟩
    rcases P.exists_next hb hu hab with ⟨p, hp⟩ | hfirst
    · have hup := hp.unicorn hb hu
      by_cases hpA : ∃ m, P.IsAFirst a b p d m
      · obtain ⟨m, hm⟩ := hpA
        obtain ⟨hdm, hπ⟩ := aHit_iff.1 hm.1
        rcases le_or_gt (P.pos d (n • b)) (P.pos d (m • a)) with hle | hgt
        · -- the corner before is the centre
          obtain ⟨hdn, hσ⟩ := aHit_iff.1 hn
          have hσ' : P.pos b (n⁻¹ • d) < P.along' a b j := by
            refine lt_of_le_of_ne hσ fun e => ?_
            rcases P.concurrent (cr_smul_left_iff.1 hdn.symm) hu.symm.1 e with q | ⟨q, q'⟩
            · refine hda (n * j⁻¹) ?_
              simpa [SamePair, smul_smul] using samePair_smul n q
            · rcases P.concurrent hu.symm.1 (cr_smul_left_iff.1 hdn.symm) e.symm with r | ⟨-, r⟩
              · exact absurd q (by
                  show ¬ Crosses s((n⁻¹ • d).1, (n⁻¹ • d).2) _
                  rw [(r : s((j⁻¹ • a).1, (j⁻¹ • a).2) = _)]
                  exact not_crosses_self _)
              · have hh : P.AHit a b j d (n * j⁻¹) := by
                  refine ⟨?_, ?_⟩
                  · rw [mul_smul]
                    have := (cr_smul_iff n).2 q
                    rwa [smul_inv_smul] at this
                  · rw [← P.pos_le_pos_smul_iff n⁻¹]
                    simpa [smul_smul] using r.le
                refine (n2 _ hh).ne ?_
                rw [← P.pos_eq_pos_smul_iff n⁻¹]
                simpa [smul_smul] using q'.symm
          obtain ⟨y, z, hy, hz, q1, q2⟩ := exists_centre_of_isAFirst ha hb hdb hda hfb hup hm
            (Bd := fun r => r < P.along' a b j) (fun r s hrs hs => hrs.trans_lt hs) hdn hle hσ'
            (fun k hk h1 h2 => hp.free hb hu hk h1 h2)
          exact ⟨_, y, z, hup.onPath, hy, hz, q1, q2⟩
        · -- the corner after is the centre, with the two ends exchanged
          have hπ' : P.pos a (m⁻¹ • d) < P.along a b p := by
            refine lt_of_le_of_ne hπ fun e => ?_
            rcases P.concurrent (cr_smul_left_iff.1 hdm.symm) hp.1 e with q | ⟨q, q'⟩
            · refine hdb (m * p) ?_
              simpa [SamePair, smul_smul] using samePair_smul m q
            · rcases P.concurrent hp.1 (cr_smul_left_iff.1 hdm.symm) e.symm with r | ⟨-, r⟩
              · exact absurd q (by
                  show ¬ Crosses s((m⁻¹ • d).1, (m⁻¹ • d).2) _
                  rw [(r : s((p • b).1, (p • b).2) = _)]
                  exact not_crosses_self _)
              · have hh : P.AHit b a j⁻¹ d (m * p) := by
                  refine aHit_iff.2 ⟨?_, ?_⟩
                  · rw [mul_smul]
                    have := (cr_smul_iff m).2 q
                    rwa [smul_inv_smul] at this
                  · have r' : P.pos b ((m * p)⁻¹ • d) = P.along' a b p := by
                      rw [along', ← P.pos_eq_pos_smul_iff p]
                      simpa [smul_smul] using r
                    exact r'.le.trans hp.2.2.1.le
                refine ((n1 _ hh).trans_lt' ?_).false
                refine lt_of_eq_of_lt ?_ hgt
                rw [← P.pos_eq_pos_smul_iff m⁻¹]
                simpa [smul_smul] using q'
          obtain ⟨y, z, hy, hz, q1, q2⟩ := exists_centre_of_isAFirst hb ha hda hdb hfa hu.symm hnA
            (Bd := fun r => r < P.along a b p) (fun r s hrs hs => hrs.trans_lt hs) hdm hgt.le hπ'
            (fun k hk h1 h2 => inv_injective (by
              rw [inv_inv]
              exact hp.free' ha hb hu (cr_smul_left_iff.1 hk.symm) h2
                (by simpa [along, along'] using h1)))
          exact ⟨_, z, y, hu.symm.onPath.symm, hz, hy, q2, q1⟩
      · refine ih _ (lt_of_lt_of_le ?_ hN) p hup le_rfl hpA
        refine Set.ncard_lt_ncard ⟨fun k hk => ⟨hk.1, hp.2.1.trans hk.2⟩, fun hsub => ?_⟩
          (hab.subset fun k hk => hk.1)
        exact (hsub ⟨hp.1, hp.2.1⟩).2.false
    · obtain ⟨x, y, z, hx, hy, hz, q1, q2⟩ :=
        exists_centre_first hb ha hda hdb hfb hfa hfirst hnA hna
      exact ⟨x, z, y, hx.symm, hz, hy, q2, q1⟩
  · exact ⟨_, d, d, hu.onPath, onPath_right _ _, onPath_right _ _, miss_of_no_hit hu.1 hA' hB',
      miss_of_no_hit hu.1 hA' hB'⟩

omit hdb hda in
/-- **Every triangle of unicorn paths has a centre.** -/
theorem exists_centre (hab : {g : G | Cr a (g • b)}.Finite) :
    ∃ x y z, P.OnPath a b x ∧ P.OnPath a d y ∧ P.OnPath b d z ∧ Miss G x y ∧ Miss G x z := by
  by_cases hMab : Miss G a b
  · exact ⟨a, a, b, onPath_left _ _, onPath_left _ _, onPath_left _ _, miss_self ha, hMab⟩
  by_cases hMad : Miss G a d
  · exact ⟨a, a, d, onPath_left _ _, onPath_left _ _, onPath_right _ _, miss_self ha, hMad⟩
  by_cases hMbd : Miss G b d
  · exact ⟨b, d, b, onPath_right _ _, onPath_right _ _, onPath_left _ _, hMbd, miss_self hb⟩
  have hne : ∀ {s t : C × C}, ¬ Miss G s t → ∃ g : G, Cr s (g • t) := fun h => by
    simpa [Miss, not_forall] using h
  have hdb : ∀ n : G, ¬ SamePair d (n • b) :=
    not_samePair_of_not_miss hb fun h => hMbd h.symm
  have hda : ∀ n : G, ¬ SamePair d (n • a) :=
    not_samePair_of_not_miss ha fun h => hMad h.symm
  obtain ⟨h, hf⟩ := P.exists_isFirst hab (hne hMab)
  by_cases hA : ∃ m, P.IsAFirst a b h d m
  · obtain ⟨m, hm⟩ := hA
    exact exists_centre_first ha hb hdb hda hfa hfb hf hm (hne fun k => hMbd k.symm)
  · exact exists_centre_step ha hb hdb hda hfa hfb hab (hne fun k => hMad k.symm) _ h
      hf.unicorn le_rfl hA

end Placement

end FareySet
