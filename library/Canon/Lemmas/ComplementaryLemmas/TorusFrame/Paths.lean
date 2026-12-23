/-
Paths in the torus without `n` open discs.
-/
import Canon.Lemmas.ComplementaryLemmas.TorusFrame.Carrier

/-!
# Paths in the torus without discs

Every point of the torus without the `n` open discs is joined to the circle of height `0` by a path
on which the first coordinate is constant.  So the surface is path connected, and off two upright
circles two points are joined exactly when their first coordinates are not separated.

## Main results

* `ComplementaryLemmas.TorusFrame.joinedIn_upright`
* `ComplementaryLemmas.TorusFrame.joinedIn_iff`
-/

open Set Topology TorusWinding unitInterval

noncomputable section

namespace ComplementaryLemmas.TorusFrame

variable {n : ℕ}

/-- The circle of height `0` misses the discs. -/
theorem zero_mem (x : UnitAddCircle) : (x, (0 : UnitAddCircle)) ∈ (holes n)ᶜ := by
  rintro ⟨z, -, hz⟩
  have h := squeeze_mem z.im
  have h1 : squeeze z.im = 0 := eq_of_coe_eq ((congrArg Prod.snd hz).trans
    (AddCircle.coe_zero 1).symm)
    (by linarith [h.2]) (by linarith [h.1])
  linarith [h.1]

/-- The point of height `0` over a point of the circle. -/
def ground (x : UnitAddCircle) : Holed n := ⟨(x, 0), zero_mem x⟩

/-- Moving a point away from the height `1/2` does not bring it into a disc. -/
theorem mem_compl_of_far {x : UnitAddCircle} {y y' : ℝ}
    (h : (x, (y : UnitAddCircle)) ∈ (holes n)ᶜ) (h0 : 0 ≤ y') (h1 : y' ≤ 1)
    (hy : 1 / 2 ≤ y ∧ y ≤ y' ∨ y' ≤ y ∧ y ≤ 1 / 2) : (x, (y' : UnitAddCircle)) ∈ (holes n)ᶜ := by
  rintro ⟨z, ⟨k, hk⟩, hz⟩
  have hz1 : (squeeze z.re : UnitAddCircle) = x := congrArg Prod.fst hz
  have hs := squeeze_mem z.im
  have hz2 : squeeze z.im = y' := eq_of_coe_eq (congrArg Prod.snd hz) (by linarith [hs.2])
    (by linarith [hs.1])
  obtain ⟨b, hb⟩ := exists_squeeze (y := y) (by
    rcases hy with hy | hy
    · exact ⟨by linarith, by linarith [hs.2]⟩
    · exact ⟨by linarith [hs.1], by linarith⟩)
  have hb' : b ^ 2 ≤ z.im ^ 2 := by
    rcases hy with hy | hy
    · have h2 : 0 ≤ b := strictMono_squeeze.le_iff_le.1 (by rw [squeeze_zero, hb]; exact hy.1)
      have h3 : b ≤ z.im := strictMono_squeeze.le_iff_le.1 (by rw [hb, hz2]; exact hy.2)
      gcongr
    · have h2 : b ≤ 0 := strictMono_squeeze.le_iff_le.1 (by rw [squeeze_zero, hb]; exact hy.2)
      have h3 : z.im ≤ b := strictMono_squeeze.le_iff_le.1 (by rw [hb, hz2]; exact hy.1)
      nlinarith
  refine h ⟨⟨z.re, b⟩, ⟨k, lt_of_le_of_lt ?_ hk⟩, ?_⟩
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp
    nlinarith
  · exact Prod.ext hz1 (congrArg (fun r : ℝ => (r : UnitAddCircle)) hb)

/-- Every point of the circle is the class of a number in `[0, 1)`. -/
theorem exists_coe_eq (x : UnitAddCircle) : ∃ y : ℝ, 0 ≤ y ∧ y < 1 ∧ (y : UnitAddCircle) = x := by
  obtain ⟨y, hy, rfl⟩ := (AddCircle.coe_image_Ico_eq (1 : ℝ) 0).symm.subset (mem_univ x)
  exact ⟨y, hy.1, by simpa using hy.2, rfl⟩

/-- Every point is joined to the point of height `0` with the same first coordinate, by a path on
which the first coordinate is constant. -/
theorem joinedIn_upright (p : Holed n) {F : Set (Holed n)}
    (hF : ∀ q : Holed n, q.1.1 = p.1.1 → q ∈ F) : JoinedIn F p (ground p.1.1) := by
  obtain ⟨y, hy0, hy1, hy⟩ := exists_coe_eq p.1.2
  have hp : (p.1.1, (y : UnitAddCircle)) ∈ (holes n)ᶜ := by rw [hy]; exact p.2
  obtain ⟨m, hm, hm0, hside⟩ : ∃ m : ℝ, (m : UnitAddCircle) = 0 ∧ (0 ≤ m ∧ m ≤ 1) ∧
      (1 / 2 ≤ y ∧ y ≤ m ∨ m ≤ y ∧ y ≤ 1 / 2) := by
    rcases le_total (1 / 2) y with h | h
    · exact ⟨1, AddCircle.coe_period 1, by norm_num, .inl ⟨h, hy1.le⟩⟩
    · exact ⟨0, AddCircle.coe_zero 1, by norm_num, .inr ⟨hy0, h⟩⟩
  have hmem (t : I) : (p.1.1, ((y + t * (m - y) : ℝ) : UnitAddCircle)) ∈ (holes n)ᶜ := by
    have ht0 := t.2.1
    have ht1 := t.2.2
    refine mem_compl_of_far hp ?_ ?_ ?_
    · nlinarith
    · nlinarith
    · rcases hside with h | h
      · exact .inl ⟨h.1, by nlinarith⟩
      · exact .inr ⟨by nlinarith, h.2⟩
  let γ : Path p (ground p.1.1) :=
    { toFun t := ⟨(p.1.1, ((y + t * (m - y) : ℝ) : UnitAddCircle)), hmem t⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (Prod.ext rfl (by simp [hy]))
      target' := Subtype.ext (Prod.ext rfl (by simp [hm, ground])) }
  exact ⟨γ, fun t => hF _ rfl⟩

/-- Two points of height `0` are joined along the circle of height `0`. -/
theorem joinedIn_ground {a b : ℝ} {F : Set (Holed n)}
    (hF : ∀ t ∈ uIcc a b, ground (t : UnitAddCircle) ∈ F) :
    JoinedIn F (ground (a : UnitAddCircle)) (ground (b : UnitAddCircle)) := by
  let γ : Path (ground (n := n) (a : UnitAddCircle)) (ground (b : UnitAddCircle)) :=
    { toFun t := ground ((a + t * (b - a) : ℝ) : UnitAddCircle)
      continuous_toFun := by
        unfold ground
        fun_prop
      source' := by simp
      target' := by simp }
  refine ⟨γ, fun t => hF _ ?_⟩
  have ht0 := t.2.1
  have ht1 := t.2.2
  rcases le_total a b with h | h
  · rw [uIcc_of_le h]
    constructor <;> nlinarith
  · rw [uIcc_of_ge h]
    constructor <;> nlinarith

/-- The torus without `n` open discs is path connected. -/
instance : PathConnectedSpace (Holed n) where
  nonempty := ⟨ground 0⟩
  joined p q := by
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective p.1.1
    obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective q.1.1
    have h1 := (joinedIn_upright p (F := univ) fun _ _ => mem_univ _).joined
    have h2 := (joinedIn_upright q (F := univ) fun _ _ => mem_univ _).joined
    rw [← ha] at h1
    rw [← hb] at h2
    exact h1.trans ((joinedIn_ground (F := univ) fun _ _ => mem_univ _).joined.trans h2.symm)

/-- Two numbers in `(0, 1)` are equal when they agree in the circle. -/
theorem eq_of_coe_eq_of_mem {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (h : (a : UnitAddCircle) = b) : a = b :=
  eq_of_coe_eq h (by linarith [ha.2, hb.1]) (by linarith [ha.1, hb.2])

/-- A number in `(0, 1)` is not zero in the circle. -/
theorem coe_ne_zero {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) : (a : UnitAddCircle) ≠ 0 := fun h =>
  ha.1.ne' (eq_of_coe_eq (h.trans (AddCircle.coe_zero 1).symm) (by linarith [ha.2])
    (by linarith [ha.1]))

/-- Off the upright circles with first coordinates `0` and `c`, two points are joined exactly when
their first coordinates lie on the same side of `c` in `(0, 1)`. -/
theorem joinedIn_iff {a b c : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hc : c ∈ Ioo (0 : ℝ) 1) (hac : a ≠ c) (hbc : b ≠ c) {p q : Holed n}
    (hp : (a : UnitAddCircle) = p.1.1) (hq : (b : UnitAddCircle) = q.1.1) {F : Set (Holed n)}
    (hF : ∀ r : Holed n, r ∈ F ↔ r.1.1 ≠ 0 ∧ r.1.1 ≠ (c : UnitAddCircle)) :
    JoinedIn F p q ↔ (a < c ↔ b < c) := by
  constructor
  · rintro ⟨γ, hγ⟩
    let A : Set UnitAddCircle := (fun r : ℝ => (r : UnitAddCircle)) '' Ioo 0 c
    let B : Set UnitAddCircle := (fun r : ℝ => (r : UnitAddCircle)) '' Ioo c 1
    have hA : IsOpen A := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
    have hB : IsOpen B := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
    have hAB : A ∩ B = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨⟨s, hs, rfl⟩, ⟨t, ht, h⟩⟩
      have := eq_of_coe_eq_of_mem ⟨by linarith [hc.1, ht.1], ht.2⟩
        ⟨hs.1, by linarith [hc.2, hs.2]⟩ h
      linarith [hs.2, ht.1]
    have hpre : IsPreconnected (range fun t => (γ t).1.1) := isPreconnected_range (by fun_prop)
    have hsub : (range fun t => (γ t).1.1) ⊆ A ∪ B := by
      rintro _ ⟨t, rfl⟩
      obtain ⟨h0, h1⟩ := (hF _).1 (hγ t)
      obtain ⟨y, hy0, hy1, hy⟩ := exists_coe_eq (γ t).1.1
      have hy0' : 0 < y := hy0.lt_of_ne fun h => h0 (by rw [← hy, ← h]; exact AddCircle.coe_zero 1)
      rcases lt_trichotomy y c with h | h | h
      · exact .inl ⟨y, ⟨hy0', h⟩, hy⟩
      · exact absurd (by rw [← hy, h]) h1
      · exact .inr ⟨y, ⟨h, hy1⟩, hy⟩
    have hp' : p.1.1 ∈ range fun t => (γ t).1.1 := ⟨0, by simp⟩
    have hq' : q.1.1 ∈ range fun t => (γ t).1.1 := ⟨1, by simp⟩
    have key : ¬ (((range fun t => (γ t).1.1) ∩ A).Nonempty ∧
        ((range fun t => (γ t).1.1) ∩ B).Nonempty) := fun h => by
      obtain ⟨x, -, hx⟩ := hpre A B hA hB hsub h.1 h.2
      exact (hAB ▸ hx : x ∈ (∅ : Set UnitAddCircle))
    by_contra h
    rcases hac.lt_or_gt with h1 | h1 <;> rcases hbc.lt_or_gt with h2 | h2
    · exact h (iff_of_true h1 h2)
    · exact key ⟨⟨_, hp', a, ⟨ha.1, h1⟩, hp⟩, ⟨_, hq', b, ⟨h2, hb.2⟩, hq⟩⟩
    · exact key ⟨⟨_, hq', b, ⟨hb.1, h2⟩, hq⟩, ⟨_, hp', a, ⟨h1, ha.2⟩, hp⟩⟩
    · exact h (iff_of_false h1.not_gt h2.not_gt)
  · intro h
    have ha' := coe_ne_zero ha
    have hb' := coe_ne_zero hb
    have hac' : (a : UnitAddCircle) ≠ c := fun e => hac (eq_of_coe_eq_of_mem ha hc e)
    have hbc' : (b : UnitAddCircle) ≠ c := fun e => hbc (eq_of_coe_eq_of_mem hb hc e)
    have h1 := joinedIn_upright p (F := F) fun r hr => (hF r).2 <| by
      rw [hr, ← hp]
      exact ⟨ha', hac'⟩
    have h2 := joinedIn_upright q (F := F) fun r hr => (hF r).2 <| by
      rw [hr, ← hq]
      exact ⟨hb', hbc'⟩
    rw [← hp] at h1
    rw [← hq] at h2
    refine h1.trans ((joinedIn_ground fun t ht => (hF _).2 ?_).trans h2.symm)
    have ht' : t ∈ Ioo (0 : ℝ) 1 ∧ t ≠ c := by
      rcases le_total a b with hab | hab
      · rw [uIcc_of_le hab] at ht
        refine ⟨⟨by linarith [ha.1, ht.1], by linarith [hb.2, ht.2]⟩, fun e => ?_⟩
        subst e
        have h3 : a < t := lt_of_le_of_ne ht.1 hac
        exact absurd (h.1 h3) ht.2.not_gt
      · rw [uIcc_of_ge hab] at ht
        refine ⟨⟨by linarith [hb.1, ht.1], by linarith [ha.2, ht.2]⟩, fun e => ?_⟩
        subst e
        have h3 : b < t := lt_of_le_of_ne ht.1 hbc
        exact absurd (h.2 h3) ht.2.not_gt
    exact ⟨coe_ne_zero ht'.1, fun e => ht'.2 (eq_of_coe_eq_of_mem ht'.1 hc e)⟩

end ComplementaryLemmas.TorusFrame
