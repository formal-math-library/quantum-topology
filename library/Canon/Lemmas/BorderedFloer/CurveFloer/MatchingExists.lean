/-
The matching of a noncrossing involution.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.Matching

/-!
# The matching of a noncrossing involution

An involution of a finite set of points of a line under whose arcs lie only arcs, neither crossing
them nor ending in rays, gives a noncrossing matching whose unmatched points are the fixed points.

## Main definitions

* `BorderedFloer.CurveFloer.arcMatrix`: the matrix with one from the left to the right foot.

## Main results

* `BorderedFloer.CurveFloer.exists_isMatching`
-/

namespace BorderedFloer.CurveFloer

variable {ι k : Type*} [Fintype ι] [LinearOrder ι] [CommRing k]

/-- The matrix with one from the left foot to the right foot of each arc of `σ` on `S`. -/
def arcMatrix (k : Type*) [CommRing k] (σ : ι → ι) (S : Finset ι) : Matrix ι ι k :=
  Matrix.of fun x y => if x ∈ S ∧ x < σ x ∧ y = σ x then 1 else 0

omit [Fintype ι] in
/-- An involution without crossings and without rays under arcs gives a noncrossing matching. -/
theorem exists_isMatching {σ : ι → ι} (hinv : ∀ x, σ (σ x) = x) (s : Finset ι)
    (hmap : ∀ x ∈ s, σ x ∈ s)
    (hnc : ∀ x ∈ s, ∀ y ∈ s, x < y → y < σ x → σ y ≠ y ∧ x < σ y ∧ σ y < σ x) :
    ∃ a b : Finset ι, IsMatching a b (s.filter fun x => σ x = x) (arcMatrix k σ s) ∧
      a ∪ b ∪ s.filter (fun x => σ x = x) = s := by
  induction hc : s.card using Nat.strong_induction_on generalizing s with
  | _ n IH =>
  subst hc
  rcases s.eq_empty_or_nonempty with rfl | hne
  · refine ⟨∅, ∅, ?_, by simp⟩
    rw [show arcMatrix k σ ∅ = 0 by ext; simp [arcMatrix], Finset.filter_empty]
    exact .empty
  obtain ⟨x, hx, hmin⟩ := s.exists_min_image id hne
  simp only [id] at hmin
  have sub : ∀ t : Finset ι, t ⊆ s → x ∉ t → (∀ y ∈ t, σ y ∈ t) →
      ∃ a b : Finset ι, IsMatching a b (t.filter fun y => σ y = y) (arcMatrix k σ t) ∧
        a ∪ b ∪ t.filter (fun y => σ y = y) = t := fun t ht hxt htmap =>
    IH t.card (Finset.card_lt_card ((Finset.ssubset_iff_of_subset ht).2 ⟨x, hx, hxt⟩)) t htmap
      (fun p hp q hq => hnc p (ht hp) q (ht hq)) rfl
  by_cases hfix : σ x = x
  · obtain ⟨a, b, hM, hab⟩ := sub (s.erase x) (s.erase_subset x) (Finset.notMem_erase x s)
      fun y hy => by
        rw [Finset.mem_erase] at hy ⊢
        exact ⟨fun h => hy.1 (by rw [← hinv y, h, hfix]), hmap y hy.2⟩
    refine ⟨∅ ∪ a, ∅ ∪ b, ?_, ?_⟩
    · have hu : s.filter (fun y => σ y = y) = {x} ∪ (s.erase x).filter (fun y => σ y = y) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_erase]
        constructor
        · intro h; by_cases hy : y = x <;> simp_all
        · rintro (rfl | h) <;> simp_all
      have hR : arcMatrix k σ s = 0 + arcMatrix k σ (s.erase x) := by
        ext p q
        rw [zero_add]
        simp only [arcMatrix, Matrix.of_apply, Finset.mem_erase]
        refine if_congr ⟨fun h => ⟨⟨fun e => ?_, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩ rfl rfl
        rw [e, hfix] at h
        exact h.2.1.false
      rw [hu, hR]
      refine (IsMatching.point x).append hM fun i hi j hj => ?_
      simp only [Finset.empty_union, Finset.mem_singleton] at hi
      rw [hab, Finset.mem_erase] at hj
      exact hi ▸ (hmin j hj.2).lt_of_ne hj.1.symm
    · ext y
      have := Finset.ext_iff.1 hab y
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_filter, Finset.notMem_empty,
        false_or] at this ⊢
      constructor
      · rintro (h | h)
        · exact (this.1 (Or.inl h)).2
        · exact h.1
      · intro hy
        by_cases hyx : y = x
        · exact Or.inr ⟨hy, hyx ▸ hfix⟩
        · rcases this.2 ⟨hyx, hy⟩ with h | h
          · exact Or.inl h
          · exact Or.inr ⟨hy, h.2⟩
  have hlt : x < σ x := (hmin _ (hmap x hx)).lt_of_ne (Ne.symm hfix)
  set t := s.filter fun y => x < y ∧ y < σ x
  set r := s.filter fun y => σ x < y
  obtain ⟨a, b, hM, hab⟩ := sub t (s.filter_subset _) (by simp [t]) fun y hy => by
    simp only [t, Finset.mem_filter] at hy ⊢
    exact ⟨hmap y hy.1, (hnc x hx y hy.1 hy.2.1 hy.2.2).2⟩
  obtain ⟨a', b', hM', hab'⟩ := sub r (s.filter_subset _) (by simp [r, hlt.le]) fun y hy => by
    simp only [r, Finset.mem_filter] at hy ⊢
    refine ⟨hmap y hy.1, ?_⟩
    by_contra hle
    rcases (not_lt.1 hle).eq_or_lt with h | h
    · have := congrArg σ h
      rw [hinv, hinv] at this
      exact (hlt.trans hy.2).ne this.symm
    rcases (hmin _ (hmap y hy.1)).eq_or_lt with h' | h'
    · rw [h', hinv] at hy
      exact hy.2.false
    · have := (hnc x hx _ (hmap y hy.1) h' h).2.2
      rw [hinv] at this
      exact lt_asymm this hy.2
  have htu : t.filter (fun y => σ y = y) = ∅ := Finset.filter_eq_empty_iff.2 fun y hy => by
    simp only [t, Finset.mem_filter] at hy
    exact (hnc x hx y hy.1 hy.2.1 hy.2.2).1
  rw [htu] at hM hab
  have hin : ∀ i ∈ a ∪ b, x < i ∧ i < σ x := fun i hi => by
    have : i ∈ t := hab ▸ Finset.mem_union_left _ hi
    exact (Finset.mem_filter.1 this).2
  have hu : s.filter (fun y => σ y = y) = ∅ ∪ r.filter (fun y => σ y = y) := by
    ext y
    simp only [r, Finset.mem_filter, Finset.empty_union]
    refine ⟨fun h => ⟨⟨h.1, ?_⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    by_contra hle
    rcases (not_lt.1 hle).eq_or_lt with e | e
    · rw [e, hinv] at h; exact hfix h.2.symm
    rcases (hmin y h.1).eq_or_lt with e' | e'
    · exact hfix (e'.symm ▸ h.2)
    · exact (hnc x hx y h.1 e' e).1 h.2
  have hR : arcMatrix k σ s =
      (arcMatrix k σ t + Matrix.single x (σ x) 1) + arcMatrix k σ r := by
    ext p q
    simp only [arcMatrix, t, r, Matrix.add_apply, Matrix.of_apply, Matrix.single_apply,
      Finset.mem_filter]
    by_cases hp : p ∈ s ∧ p < σ p ∧ q = σ p
    · obtain ⟨hp, hpq, rfl⟩ := hp
      rcases eq_or_ne p x with rfl | hpx
      · simp [hp, hpq, hlt.not_gt]
      have h1 : x < p := (hmin p hp).lt_of_ne hpx.symm
      have h2 : p ≠ σ x := fun e => by
        rw [e, hinv] at hpq
        exact lt_asymm hlt hpq
      rcases lt_or_gt_of_ne h2 with h | h <;> simp [hp, hpq, h1, h, h.not_gt, Ne.symm hpx]
    · have hs : ¬ (x = p ∧ σ x = q) := fun h =>
        hp ⟨h.1 ▸ hx, h.1 ▸ hlt, h.1 ▸ h.2.symm⟩
      have ht : ∀ c : Prop, ¬ ((p ∈ s ∧ c) ∧ p < σ p ∧ q = σ p) := fun c h => hp ⟨h.1.1, h.2⟩
      simp only [hp, hs, ht, if_false, add_zero]
  refine ⟨insert x a ∪ a', insert (σ x) b ∪ b', ?_, ?_⟩
  · rw [hu, hR]
    refine (hM.wrap hlt hin).append hM' fun i hi j hj => ?_
    rw [hab', Finset.mem_filter] at hj
    simp only [Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] at hi hin
    rcases hi with (rfl | hi) | (rfl | hi)
    · exact hlt.trans hj.2
    · exact (hin i (Or.inl hi)).2.trans hj.2
    · exact hj.2
    · exact (hin i (Or.inr hi)).2.trans hj.2
  · rw [hu]
    ext y
    have h1 := Finset.ext_iff.1 hab y
    have h2 := Finset.ext_iff.1 hab' y
    simp only [t, r, Finset.mem_union, Finset.mem_insert, Finset.mem_filter, Finset.notMem_empty,
      or_false, false_or] at h1 h2 ⊢
    constructor
    · rintro ((((rfl | h) | h) | ((rfl | h) | h)) | h)
      · exact hx
      · exact (h1.1 (Or.inl h)).1
      · exact (h2.1 (Or.inl (Or.inl h))).1
      · exact hmap x hx
      · exact (h1.1 (Or.inr h)).1
      · exact (h2.1 (Or.inl (Or.inr h))).1
      · exact h.1.1
    · intro hy
      rcases eq_or_ne y x with h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      rcases eq_or_ne y (σ x) with h' | h'
      · exact Or.inl (Or.inr (Or.inl (Or.inl h')))
      have h3 : x < y := (hmin y hy).lt_of_ne h.symm
      rcases lt_or_gt_of_ne h' with h'' | h''
      · rcases h1.2 ⟨hy, h3, h''⟩ with e | e
        · exact Or.inl (Or.inl (Or.inl (Or.inr e)))
        · exact Or.inl (Or.inr (Or.inl (Or.inr e)))
      · rcases h2.2 ⟨hy, h''⟩ with (e | e) | e
        · exact Or.inl (Or.inl (Or.inr e))
        · exact Or.inl (Or.inr (Or.inr e))
        · exact Or.inr e

end BorderedFloer.CurveFloer
