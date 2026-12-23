import Canon.Bordism.Higher.Interval
import Canon.HigherCat.SegalFunctor

/-!
# The gaps between the intervals of a family

A point of the box spanned by a family of ordered intervals that lies in none of them lies in
exactly one gap, between an interval and the next.  Selecting intervals by a monotone map joins
gaps as Segal's functor joins the cells of a simplex.

## Main definitions and results

* `HigherBord.IntSimplex.InGap I c s t`: `t` lies in the gap `c` over the parameter `s`.
* `HigherBord.IntSimplex.existsUnique_inGap`, `HigherBord.IntSimplex.inGap_reindex_iff`.
-/

namespace HigherBord

namespace IntSimplex

variable {k k' l : ℕ}

/-- The point `t` lies between the intervals `c` and `c + 1` over the parameter `s`. -/
def InGap (I : IntSimplex k l) (c : Fin k) (s : ExtSimplex l) (t : ℝ) : Prop :=
  I.b c.castSucc s < t ∧ t < I.a c.succ s

/-- A point of the box that lies in no interval lies in exactly one gap. -/
theorem existsUnique_inGap (I : IntSimplex k l) {s : ExtSimplex l} {t : ℝ}
    (ha : I.a 0 s < t) (hb : t < I.b (Fin.last k) s)
    (h : ∀ j, ¬ (I.a j s ≤ t ∧ t ≤ I.b j s)) : ∃! c, I.InGap c s t := by
  have hne : (Finset.univ.filter fun j => I.b j s < t).Nonempty :=
    ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 fun h0 => h 0 ⟨ha.le, h0⟩⟩⟩
  set j := (Finset.univ.filter fun j => I.b j s < t).max' hne with hj
  have hjt : I.b j s < t := (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
  have hjl : j ≠ Fin.last k := fun e => absurd hjt (e ▸ hb.le.not_gt)
  obtain ⟨c, hc⟩ := Fin.exists_castSucc_eq.2 hjl
  refine ⟨c, ⟨hc ▸ hjt, ?_⟩, fun d hd => ?_⟩
  · refine not_le.1 fun h1 => h c.succ ⟨h1, not_lt.1 fun h2 => ?_⟩
    have h3 : c.succ ≤ j := Finset.le_max' (Finset.univ.filter fun j => I.b j s < t) _
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩)
    rw [← hc] at h3
    exact h3.not_gt (Fin.castSucc_lt_succ)
  · rcases lt_trichotomy d c with hlt | heq | hgt
    · refine absurd hd.2 (not_lt.2 (((I.a_mono _ c.castSucc ?_ s).trans (I.lt _ s).le).trans
        (hc ▸ hjt).le))
      exact Fin.succ_le_castSucc_iff.2 hlt
    · exact heq
    · have h3 : d.castSucc ≤ j :=
        Finset.le_max' (Finset.univ.filter fun j => I.b j s < t) _
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hd.1⟩)
      rw [← hc] at h3
      exact absurd h3 (not_le.2 (Fin.castSucc_lt_castSucc_iff.2 hgt))

/-- A point in the gap `c` is in the gap `d` of the selected intervals exactly when Segal's
functor sends `c + 1` to `d + 1`. -/
theorem inGap_reindex_iff (I : IntSimplex k l) (g : Fin (k' + 1) →o Fin (k + 1)) {c : Fin k}
    {s : ExtSimplex l} {t : ℝ} (h : I.InGap c s t) (d : Fin k') :
    (I.reindex g).InGap d s t ↔ HigherCat.cutIndex g c.succ = d.succ := by
  have hb : ∀ j, I.b j s < t ↔ j < c.succ := fun j => by
    refine ⟨fun hj => not_le.1 fun hle => ?_, fun hj => ?_⟩
    · linarith [I.a_mono _ _ hle s, I.lt j s, h.2]
    · exact (I.b_mono _ _ (Fin.le_castSucc_iff.2 hj) s).trans_lt h.1
  have ha : ∀ j, t < I.a j s ↔ c.succ ≤ j := fun j => by
    refine ⟨fun hj => not_lt.1 fun hlt => ?_, fun hle => h.2.trans_le (I.a_mono _ _ hle s)⟩
    linarith [(hb j).2 hlt, I.lt j s]
  change I.b (g d.castSucc) s < t ∧ t < I.a (g d.succ) s ↔ _
  rw [hb, ha, ← not_lt, HigherCat.lt_iff_val_lt_card, HigherCat.lt_iff_val_lt_card,
    HigherCat.cutIndex, Fin.ext_iff]
  have hle : (Finset.univ.filter fun i => g i < c.succ).card ≤ k' + 1 := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (k' + 1))) fun i => g i < c.succ
  simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_ofNat]
  constructor
  · intro ⟨h1, h2⟩
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · intro h1
    rcases hle.lt_or_eq with h2 | h2
    · rw [Nat.mod_eq_of_lt h2] at h1
      omega
    · rw [h2, Nat.mod_self] at h1
      omega

end IntSimplex

end HigherBord
