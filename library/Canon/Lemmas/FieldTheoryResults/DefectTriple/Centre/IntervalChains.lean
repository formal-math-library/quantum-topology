/-
Chains of intervals in a finite linear order.
-/
import Canon.Lemmas.InfinityCat.CatElements.NerveToggle

/-!
# Chains of intervals

In the nerve of the intervals of `Fin (n + 1)` a chain is separated if all left ends lie below all
right ends, so that it comes from a square.  The separated chains and those that avoid a point
include into all chains by an inner anodyne extension: a chain that is neither toggles the
interval from its least right end to the least right end of its intervals beginning later.

## Main results

* `FieldTheoryResults.DefectTriple.Interval.innerAnodyneExtensions_boundary`.
-/

universe u

open CategoryTheory SSet

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- The intervals of `Fin (n + 1)`. -/
@[ext]
structure Interval (n : ℕ) : Type u where
  /-- The left end. -/
  left : Fin (n + 1)
  /-- The right end. -/
  right : Fin (n + 1)
  /-- The left end is not above the right end. -/
  left_le_right : left ≤ right

namespace Interval

variable {n : ℕ}

instance : PartialOrder (Interval.{u} n) :=
  PartialOrder.lift (fun x => (x.left, x.right)) fun _ _ h =>
    Interval.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Intervals are compared by their ends. -/
theorem le_iff {x y : Interval.{u} n} : x ≤ y ↔ x.left ≤ y.left ∧ x.right ≤ y.right := Iff.rfl

/-- All left ends lie below all right ends. -/
def IsSeparated (s : Set (Interval.{u} n)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a.left ≤ b.right

/-- Some point is no end. -/
def MissesPoint (s : Set (Interval.{u} n)) : Prop :=
  ∃ k : Fin (n + 1), ∀ a ∈ s, a.left ≠ k ∧ a.right ≠ k

/-- The chains given beforehand: separated, or missing a point. -/
def IsGiven (s : Set (Interval.{u} n)) : Prop :=
  IsSeparated s ∨ MissesPoint s

theorem isGiven_anti ⦃A B : Set (Interval.{u} n)⦄ (h : A ⊆ B) (hB : IsGiven B) : IsGiven A :=
  hB.imp (fun hs a ha b hb => hs a (h ha) b (h hb))
    fun ⟨k, hk⟩ => ⟨k, fun a ha => hk a (h ha)⟩

/-- The least right end. -/
def leastRight (s : Finset (Interval.{u} n)) : Fin (n + 1) := s.inf right

/-- The least right end of the intervals beginning after the least right end. -/
def laterRight (s : Finset (Interval.{u} n)) : Fin (n + 1) :=
  (s.filter fun a => leastRight s < a.left).inf right

/-- The toggled interval. -/
def pivot (s : Finset (Interval.{u} n)) : Interval.{u} n :=
  ⟨leastRight s, max (leastRight s) (laterRight s), le_max_left _ _⟩

theorem leastRight_le {s : Finset (Interval.{u} n)} {y : Interval.{u} n} (hy : y ∈ s) :
    leastRight s ≤ y.right :=
  Finset.inf_le hy

theorem laterRight_le {s : Finset (Interval.{u} n)} {y : Interval.{u} n} (hy : y ∈ s)
    (h : leastRight s < y.left) : laterRight s ≤ y.right :=
  Finset.inf_le (Finset.mem_filter.2 ⟨hy, h⟩)

/-- A chain that is not separated has an interval at the least right end and one later. -/
theorem exists_ends {s : Finset (Interval.{u} n)} (h : ¬IsGiven (↑s : Set (Interval.{u} n))) :
    ∃ b ∈ s, ∃ c ∈ s, b.right = leastRight s ∧ leastRight s < c.left ∧
      c.right = laterRight s ∧ leastRight s < laterRight s := by
  obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ s, ∃ b ∈ s, b.right < a.left := by
    by_contra! h'
    exact h (Or.inl fun a ha b hb => h' a ha b hb)
  obtain ⟨b₀, hb₀, e₀⟩ := Finset.exists_mem_eq_inf s ⟨b, hb⟩ right
  obtain ⟨c, hc, e⟩ := Finset.exists_mem_eq_inf (s.filter fun a => leastRight s < a.left)
    ⟨a, Finset.mem_filter.2 ⟨ha, (leastRight_le hb).trans_lt hab⟩⟩ right
  obtain ⟨hcs, hcl⟩ := Finset.mem_filter.1 hc
  exact ⟨b₀, hb₀, c, hcs, e₀.symm, hcl, e.symm, lt_of_lt_of_le hcl
    (c.left_le_right.trans_eq e.symm)⟩

theorem right_pivot {s : Finset (Interval.{u} n)} (h : ¬IsGiven (↑s : Set (Interval.{u} n))) :
    (pivot s).right = laterRight s := by
  obtain ⟨_, _, _, _, _, _, _, hlt⟩ := exists_ends h
  exact max_eq_right hlt.le

theorem pivot_eq {s t : Finset (Interval.{u} n)} (h₁ : leastRight s = leastRight t)
    (h₂ : laterRight s = laterRight t) : pivot s = pivot t := by
  simp only [pivot, h₁, h₂]

open scoped Classical in
/-- The toggle of the chains that are not given. -/
def toggle (n : ℕ) :
    SSet.NerveToggle (IsGiven (n := n)) (fun _ : Set (Interval.{u} n) => True) where
  pivot := pivot
  rank s := (n - (leastRight s : ℕ)) * (n + 2) + (n - ((pivot s).right : ℕ))
  comparable {s} hs _ h y hy := by
    obtain ⟨b, hb, c, hc, hbr, hcl, hcr, hlt⟩ := exists_ends h
    rcases le_or_gt y.left (leastRight s) with hy' | hy'
    · refine Or.inl (le_iff.2 ⟨hy', ?_⟩)
      rw [right_pivot h, ← hcr]
      exact ((hs.total hy hc).resolve_right fun hcy =>
        absurd ((le_iff.1 hcy).1.trans hy') hcl.not_ge).2
    · exact Or.inr (le_iff.2 ⟨hy'.le, (right_pivot h).trans_le (laterRight_le hy hy')⟩)
  exists_lt {s} hs _ h := by
    obtain ⟨b, hb, c, hc, hbr, hcl, hcr, hlt⟩ := exists_ends h
    refine ⟨b, hb, lt_of_le_of_ne (le_iff.2 ⟨b.left_le_right.trans_eq hbr, ?_⟩) fun e => ?_⟩
    · exact hbr.trans_le (le_max_left _ _)
    · exact hlt.ne ((hbr.symm.trans (congrArg right e)).trans (right_pivot h))
  exists_gt {s} hs _ h := by
    obtain ⟨b, hb, c, hc, hbr, hcl, hcr, hlt⟩ := exists_ends h
    refine ⟨c, hc, lt_of_le_of_ne (le_iff.2 ⟨hcl.le, ?_⟩) fun e => ?_⟩
    · exact (right_pivot h).trans_le hcr.ge
    · exact hcl.ne (congrArg left e)
  insert_mem {s} hs _ h hv := by
    obtain ⟨b, hb, c, hc, hbr, hcl, hcr, hlt⟩ := exists_ends h
    have h₁ : leastRight (insert (pivot s) s) = leastRight s := by
      simp only [leastRight, Finset.inf_insert]
      exact inf_eq_right.2 (le_max_left _ _)
    refine ⟨trivial, pivot_eq h₁ ?_⟩
    rw [laterRight, h₁, Finset.filter_insert,
      if_neg (show ¬leastRight s < (pivot s).left from lt_irrefl (leastRight s))]
    rfl
  erase_mem {s} hs _ h hv := by
    obtain ⟨b, hb, c, hc, hbr, hcl, hcr, hlt⟩ := exists_ends h
    have hbv : b ≠ pivot s := fun e =>
      hlt.ne ((hbr.symm.trans (congrArg right e)).trans (right_pivot h))
    have hcv : c ≠ pivot s := fun e => hcl.ne (congrArg left e).symm
    have hb' := Finset.mem_erase.2 ⟨hbv, hb⟩
    have hc' := Finset.mem_erase.2 ⟨hcv, hc⟩
    have h₁ : leastRight (s.erase (pivot s)) = leastRight s :=
      le_antisymm ((leastRight_le hb').trans_eq hbr) (Finset.inf_mono (Finset.erase_subset _ _))
    refine ⟨?_, pivot_eq h₁ ?_⟩
    · rintro (hsep | ⟨k, hk⟩)
      · exact (hsep c (Finset.mem_coe.2 hc') b (Finset.mem_coe.2 hb')).not_gt (hbr.trans_lt hcl)
      · refine h (Or.inr ⟨k, fun a ha => ?_⟩)
        by_cases hav : a = pivot s
        · subst hav
          exact ⟨fun e => (hk b (Finset.mem_coe.2 hb')).2 (hbr.trans e),
            fun e => (hk c (Finset.mem_coe.2 hc')).2 (hcr.trans ((right_pivot h).symm.trans e))⟩
        · exact hk a (Finset.mem_erase.2 ⟨hav, ha⟩)
    · rw [laterRight, h₁, Finset.filter_erase, Finset.erase_eq_of_notMem
        (a := pivot s) fun hm => lt_irrefl (leastRight s) (Finset.mem_filter.1 hm).2]
      rfl
  rank_lt {s t} ht _ htQ hvt hs _ hsQ hvs hmem hsub := by
    obtain ⟨b, hb, c, hc, hbr, hcl, hcr, hlt⟩ := exists_ends hsQ
    obtain ⟨bt, hbt, ct, hct, hbtr, hctl, hctr, htlt⟩ := exists_ends htQ
    have h₁ : leastRight t ≤ leastRight s := by
      rw [← hbr]
      rcases Finset.mem_insert.1 (hsub hb) with e | e
      · rw [e]
        exact le_max_left _ _
      · exact leastRight_le e
    have hn : ∀ x : Fin (n + 1), (x : ℕ) ≤ n := fun x => Nat.lt_succ_iff.1 x.2
    rcases h₁.lt_or_eq with h₁ | h₁
    · have h' : (leastRight t : ℕ) < leastRight s := h₁
      have := hn (leastRight s)
      calc (n - (leastRight s : ℕ)) * (n + 2) + (n - ((pivot s).right : ℕ))
          < (n - (leastRight s : ℕ) + 1) * (n + 2) := by rw [Nat.succ_mul]; omega
        _ ≤ (n - (leastRight t : ℕ)) * (n + 2) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := Nat.le_add_right _ _
    · have h₂ : (pivot t).right < (pivot s).right := by
        refine lt_of_le_of_ne ?_ fun e => hvs ?_
        · rw [right_pivot hsQ, right_pivot htQ, ← hcr]
          rcases Finset.mem_insert.1 (hsub hc) with e | e
          · rw [e, right_pivot htQ]
          · exact laterRight_le e (h₁ ▸ hcl)
        · rw [show pivot s = pivot t from Interval.ext h₁.symm e.symm]
          exact hmem
      have h' : ((pivot t).right : ℕ) < (pivot s).right := h₂
      have := hn (pivot s).right
      rw [h₁]
      omega

/-- The chains given beforehand. -/
abbrev boundary (n : ℕ) : (nerve (Interval.{u} n)).Subcomplex :=
  chainsWith IsGiven isGiven_anti

/-- **The given chains include into all chains by an inner anodyne extension.** -/
theorem innerAnodyneExtensions_boundary (n : ℕ) :
    SSet.innerAnodyneExtensions (boundary.{u} n).ι := by
  have h := (toggle.{u} n).innerAnodyneExtensions (hQ := isGiven_anti)
    (hR := fun _ _ _ h => h)
  let T := chainsWith (U := Interval.{u} n) (fun _ => True) fun _ _ _ h => h
  let e : (boundary.{u} n : SSet.{u}) ⟶ (NerveToggle.base (U := Interval.{u} n) isGiven_anti
      (fun (_ _ : Set (Interval.{u} n)) _ (h : True) => h) : SSet.{u}) :=
    Subcomplex.lift (Subcomplex.lift (boundary.{u} n).ι (B := T)
      (fun _ _ _ => trivial)) (by
        rintro _ _ ⟨x, rfl⟩
        exact x.2)
  let f : (NerveToggle.base (U := Interval.{u} n) isGiven_anti
      (fun (_ _ : Set (Interval.{u} n)) _ (h : True) => h) : SSet.{u}) ⟶ boundary.{u} n :=
    Subcomplex.lift ((NerveToggle.base _ _).ι ≫ T.ι) (by
      rintro _ _ ⟨x, rfl⟩
      exact x.2)
  exact (MorphismProperty.arrow_mk_iso_iff _ (Arrow.isoMk
    ⟨f, e, SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl,
      SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl⟩
    ⟨T.ι, Subcomplex.lift (𝟙 _) (fun _ _ _ => trivial), rfl, rfl⟩ rfl)).1 h

end Interval

end FieldTheoryResults.DefectTriple

end
