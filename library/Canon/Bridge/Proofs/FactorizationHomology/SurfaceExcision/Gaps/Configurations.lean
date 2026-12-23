/-
Spaces of separated intervals in prescribed containers.
-/
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.OrderTotal
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Separated intervals in prescribed containers

Given order connected sets `C i` and sets `G i`, for `i` among `k` indices, the families of
nondegenerate closed intervals `[a i, b i] ⊆ C i` that contain `G i` and are separated, in
increasing order, form a partially ordered set by inclusion of the intervals. Its nerve is weakly
contractible when it is not empty: the last interval runs through a set that is closed under
hulls, and the families with a given last interval are families of one interval fewer.

## Main results

* `FactorizationHomology.Bridge.GapIntervals.isWeakEquivalence_terminalFrom_nerve`
-/

open CategoryTheory Limits Canon Set

namespace FactorizationHomology.Bridge

/-- A family of separated nondegenerate closed intervals, the `i`-th between the set `G i` and the
set `C i`. -/
@[ext]
structure GapIntervals {k : ℕ} (C G : Fin k → Set ℝ) : Type where
  /-- The left ends. -/
  left : Fin k → ℝ
  /-- The right ends. -/
  right : Fin k → ℝ
  left_lt_right : ∀ i, left i < right i
  subset : ∀ i, Icc (left i) (right i) ⊆ C i
  superset : ∀ i, G i ⊆ Icc (left i) (right i)
  separated : ∀ ⦃i j⦄, i < j → right i < left j

namespace GapIntervals

variable {k : ℕ} {C G : Fin k → Set ℝ}

instance : PartialOrder (GapIntervals C G) where
  le X Y := ∀ i, Y.left i ≤ X.left i ∧ X.right i ≤ Y.right i
  le_refl _ _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h h' i := ⟨(h' i).1.trans (h i).1, (h i).2.trans (h' i).2⟩
  le_antisymm _ _ h h' := GapIntervals.ext (funext fun i ↦ le_antisymm (h' i).1 (h i).1)
    (funext fun i ↦ le_antisymm (h i).2 (h' i).2)

end GapIntervals

variable {k : ℕ} {C G : Fin (k + 1) → Set ℝ}

/-- The possible last intervals of the families of separated intervals. -/
def LastInterval (C G : Fin (k + 1) → Set ℝ) : Type :=
  {p : ℝ × ℝ // ∃ X : GapIntervals C G, X.left (Fin.last k) = p.1 ∧ X.right (Fin.last k) = p.2}

namespace LastInterval

instance : PartialOrder (LastInterval C G) where
  le p q := q.1.1 ≤ p.1.1 ∧ p.1.2 ≤ q.1.2
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h'.1.trans h.1, h.2.trans h'.2⟩
  le_antisymm _ _ h h' := Subtype.ext (Prod.ext (le_antisymm h'.1 h.1) (le_antisymm h.2 h'.2))

theorem le_def {p q : LastInterval C G} : p ≤ q ↔ q.1.1 ≤ p.1.1 ∧ p.1.2 ≤ q.1.2 :=
  Iff.rfl

end LastInterval

namespace GapIntervals

/-- A family with its last interval replaced by one that starts after the others end. -/
def setLast (X : GapIntervals C G) (a b : ℝ) (hab : a < b)
    (hC : Icc a b ⊆ C (Fin.last k)) (hG : G (Fin.last k) ⊆ Icc a b)
    (hsep : ∀ i : Fin k, X.right i.castSucc < a) : GapIntervals C G where
  left := Fin.snoc (fun i ↦ X.left i.castSucc) a
  right := Fin.snoc (fun i ↦ X.right i.castSucc) b
  left_lt_right i := Fin.lastCases (by simpa using hab)
    (fun i ↦ by simpa using X.left_lt_right i.castSucc) i
  subset i := Fin.lastCases (by simpa using hC) (fun i ↦ by simpa using X.subset i.castSucc) i
  superset i := Fin.lastCases (by simpa using hG)
    (fun i ↦ by simpa using X.superset i.castSucc) i
  separated i j h := by
    obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (h.trans_le (Fin.le_last j)).ne
    induction j using Fin.lastCases with
    | last => simpa using hsep i
    | cast j => simpa using X.separated h

/-- The map that takes a family to its last interval. -/
def last : GapIntervals C G →o LastInterval C G where
  toFun X := ⟨(X.left (Fin.last k), X.right (Fin.last k)), X, rfl, rfl⟩
  monotone' _ _ h := h (Fin.last k)

theorem le_last_iff {p : LastInterval C G} {X : GapIntervals C G} :
    p ≤ last X ↔ X.left (Fin.last k) ≤ p.1.1 ∧ p.1.2 ≤ X.right (Fin.last k) :=
  Iff.rfl

/-- The containers of the intervals before a last interval that starts at `a`. -/
abbrev before (C : Fin (k + 1) → Set ℝ) (a : ℝ) : Fin k → Set ℝ :=
  fun i ↦ C i.castSucc ∩ Iio a

/-- A family whose last interval contains `p`, without it. -/
def toBefore (p : LastInterval C G) (X : {X : GapIntervals C G // p ≤ last X}) :
    GapIntervals (before C p.1.1) (fun i ↦ G i.castSucc) where
  left i := X.1.left i.castSucc
  right i := X.1.right i.castSucc
  left_lt_right i := X.1.left_lt_right _
  subset i x hx := ⟨X.1.subset _ hx,
    (hx.2.trans_lt (X.1.separated (Fin.castSucc_lt_last i))).trans_le X.2.1⟩
  superset i := X.1.superset _
  separated _ _ h := X.1.separated (Fin.castSucc_lt_castSucc_iff.2 h)

/-- A family of intervals before `p`, completed by `p`. -/
def ofBefore (p : LastInterval C G) (Y : GapIntervals (before C p.1.1) (fun i ↦ G i.castSucc)) :
    {X : GapIntervals C G // p ≤ last X} :=
  ⟨{ left := Fin.snoc Y.left p.1.1
     right := Fin.snoc Y.right p.1.2
     left_lt_right := fun i ↦ Fin.lastCases
      (by obtain ⟨X, h₁, h₂⟩ := p.2; simpa [← h₁, ← h₂] using X.left_lt_right _)
      (fun i ↦ by simpa using Y.left_lt_right i) i
     subset := fun i ↦ Fin.lastCases
      (by obtain ⟨X, h₁, h₂⟩ := p.2; simpa [← h₁, ← h₂] using X.subset (Fin.last k))
      (fun i ↦ by simpa using (Y.subset i).trans inter_subset_left) i
     superset := fun i ↦ Fin.lastCases
      (by obtain ⟨X, h₁, h₂⟩ := p.2; simpa [← h₁, ← h₂] using X.superset (Fin.last k))
      (fun i ↦ by simpa using Y.superset i) i
     separated := fun i j h ↦ by
      obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (h.trans_le (Fin.le_last j)).ne
      induction j using Fin.lastCases with
      | last => simpa using (Y.subset i (right_mem_Icc.2 (Y.left_lt_right i).le)).2
      | cast j => simpa using Y.separated (Fin.castSucc_lt_castSucc_iff.1 h) },
    le_last_iff.2 (by simp)⟩

theorem toBefore_ofBefore (p : LastInterval C G)
    (Y : GapIntervals (before C p.1.1) (fun i ↦ G i.castSucc)) :
    toBefore p (ofBefore p Y) = Y :=
  GapIntervals.ext (funext fun i ↦ by simp [toBefore, ofBefore])
    (funext fun i ↦ by simp [toBefore, ofBefore])

theorem ofBefore_toBefore_le (p : LastInterval C G) (X : {X : GapIntervals C G // p ≤ last X}) :
    ofBefore p (toBefore p X) ≤ X := fun i ↦ by
  induction i using Fin.lastCases with
  | last => simpa [ofBefore] using le_last_iff.1 X.2
  | cast i => simp [ofBefore, toBefore]

theorem monotone_toBefore (p : LastInterval C G) : Monotone (toBefore p) :=
  fun _ _ h i ↦ h i.castSucc

theorem monotone_ofBefore (p : LastInterval C G) : Monotone (ofBefore p) := fun Y Y' h i ↦ by
  induction i using Fin.lastCases with
  | last => simp [ofBefore]
  | cast i => simpa [ofBefore] using h i

/-- Two possible last intervals have a possible one containing both: their hull. -/
theorem exists_le_le (hC : (C (Fin.last k)).OrdConnected) (p q : LastInterval C G) :
    ∃ r : LastInterval C G, r.1 = (min p.1.1 q.1.1, max p.1.2 q.1.2) := by
  obtain ⟨X, hX₁, hX₂⟩ := p.2
  obtain ⟨Y, hY₁, hY₂⟩ := q.2
  wlog h : p.1.1 ≤ q.1.1 generalizing p q X Y
  · obtain ⟨r, hr⟩ := this q p Y hY₁ hY₂ X hX₁ hX₂ (le_of_not_ge h)
    exact ⟨r, by rw [hr, min_comm, max_comm]⟩
  have hp : p.1.1 < p.1.2 := hX₁ ▸ hX₂ ▸ X.left_lt_right _
  have hm : p.1.2 ≤ max p.1.2 q.1.2 := le_max_left _ _
  have hl : p.1.1 ∈ C (Fin.last k) :=
    X.subset _ (by rw [hX₁, hX₂]; exact left_mem_Icc.2 hp.le)
  have hr : max p.1.2 q.1.2 ∈ C (Fin.last k) := by
    rcases max_cases p.1.2 q.1.2 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · exact X.subset _ (by rw [hX₁, hX₂]; exact right_mem_Icc.2 hp.le)
    · exact Y.subset _ (by rw [← hY₂]; exact right_mem_Icc.2 (Y.left_lt_right _).le)
  have hG : G (Fin.last k) ⊆ Icc p.1.1 (max p.1.2 q.1.2) := fun x hx ↦ by
    have := X.superset _ hx
    rw [hX₁, hX₂] at this
    exact ⟨this.1, this.2.trans hm⟩
  refine ⟨⟨(min p.1.1 q.1.1, max p.1.2 q.1.2), X.setLast p.1.1 (max p.1.2 q.1.2)
    (hp.trans_le hm) (hC.out hl hr) hG (fun i ↦ hX₁ ▸ X.separated (Fin.castSucc_lt_last i)),
    ?_, ?_⟩, rfl⟩
  · simp [setLast, min_eq_left h]
  · simp [setLast]

/-- The possible last intervals have a weakly contractible nerve. -/
theorem isWeakEquivalence_terminalFrom_nerve_lastInterval (hC : (C (Fin.last k)).OrdConnected)
    (p₀ : LastInterval C G) :
    IsWeakEquivalence (terminal.from (nerve (LastInterval C G))) := by
  choose hull hhull using exists_le_le (G := G) hC
  let H : LastInterval C G →o LastInterval C G :=
    { toFun := fun p ↦ hull p p₀
      monotone' := fun p q h ↦ by
        rw [LastInterval.le_def, hhull, hhull]
        exact ⟨min_le_min_right _ h.1, max_le_max_right _ h.2⟩ }
  refine isWeakEquivalence_terminalFrom_nerve_of_eqvGen p₀ (.trans _ H.monotone.functor _
    (.rel _ _ (hasNatTrans_of_le fun p ↦ ?_)) (.symm _ _ (.rel _ _ (hasNatTrans_of_le fun p ↦ ?_))))
  · show p ≤ hull p p₀
    rw [LastInterval.le_def, hhull]
    exact ⟨min_le_left _ _, le_max_left _ _⟩
  · show p₀ ≤ hull p p₀
    rw [LastInterval.le_def, hhull]
    exact ⟨min_le_right _ _, le_max_right _ _⟩

/-- The separated intervals in order connected containers around given sets have a weakly
contractible nerve, if there are any. -/
theorem isWeakEquivalence_terminalFrom_nerve :
    ∀ {k : ℕ} (C G : Fin k → Set ℝ), (∀ i, (C i).OrdConnected) → Nonempty (GapIntervals C G) →
      IsWeakEquivalence (terminal.from (nerve (GapIntervals C G)))
  | 0, C, G, _, ⟨X₀⟩ =>
    isWeakEquivalence_terminalFrom_nerve_of_eqvGen X₀
      (.rel _ _ (hasNatTrans_of_le fun _ i ↦ i.elim0))
  | k + 1, C, G, hC, ⟨X₀⟩ => by
    refine isWeakEquivalence_terminalFrom_nerve_of_monotone (last (C := C) (G := G)) (fun p ↦ ?_)
      (isWeakEquivalence_terminalFrom_nerve_lastInterval (hC _) (last X₀))
    obtain ⟨X, hX₁, hX₂⟩ := p.2
    have hp : p ≤ last X := le_last_iff.2 ⟨hX₁.le, hX₂.ge⟩
    have hY := isWeakEquivalence_terminalFrom_nerve (before C p.1.1) (fun i ↦ G i.castSucc)
      (fun i ↦ (hC _).inter ordConnected_Iio) ⟨toBefore p ⟨X, hp⟩⟩
    have := (isWeakEquivalence_nerveMap_of_eqvGen (monotone_toBefore p).functor
      (monotone_ofBefore p).functor
      (.rel _ _ (hasNatTrans_of_le (ofBefore_toBefore_le p)))
      (.rel _ _ (hasNatTrans_of_le fun Y ↦ (toBefore_ofBefore p Y).le))).comp hY
    rwa [terminal.comp_from] at this

end GapIntervals

end FactorizationHomology.Bridge
