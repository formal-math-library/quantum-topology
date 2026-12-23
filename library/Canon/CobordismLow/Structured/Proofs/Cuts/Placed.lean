import Canon.Other.Proofs.HigherCategory.Bordism.Interval
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Cuts placed among the intervals of a family

A cut is placed in a family of intervals when each interval, at all parameters alike, either comes
after the cut (both ends of the cut lie under those of the interval), or begins before the cut
begins and ends no later than the cut, or is a constant interval strictly before the cut.  A cut
is at no parameter both before and after an interval.  When at every parameter the cut comes first
or the interval ends before it begins, one of the two holds at all parameters, the parameter
simplex being connected.  The third case is needed when cuts which overlap have become intervals.

## Main definitions

* `CobordismLow.Cuts.IsPlaced I c`, `CobordismLow.Cuts.First I c j`, `After I c j`.
* `CobordismLow.Cuts.IsPullback`: pullbacks of families along maps of parameters and indices.
-/

open Set Canon.Bordism

namespace CobordismLow.Cuts

variable {k k' l l' : ℕ} {I : IntervalFamily k l} {c d : ℚ × ℚ} {j j' : Fin (k + 1)}

/-- The cut comes before the interval `j` at all parameters. -/
def First (I : IntervalFamily k l) (c : ℚ × ℚ) (j : Fin (k + 1)) : Prop :=
  ∀ s, (c.1 : ℝ) ≤ I.lo j s ∧ (c.2 : ℝ) ≤ I.hi j s

/-- The interval `j` begins before the cut begins and ends no later, or is a constant
interval strictly before it. -/
def After (I : IntervalFamily k l) (c : ℚ × ℚ) (j : Fin (k + 1)) : Prop :=
  (∀ s, I.lo j s < c.1 ∧ I.hi j s ≤ c.2) ∨
    ∃ d : ℚ × ℚ, (∀ s, I.lo j s = (d.1 : ℝ) ∧ I.hi j s = (d.2 : ℝ)) ∧ d ≤ c ∧ d ≠ c

/-- For each interval the cut comes before it or after it. -/
def IsPlaced (I : IntervalFamily k l) (c : ℚ × ℚ) : Prop :=
  ∀ j, First I c j ∨ After I c j

/-- A cut before an interval is before the later ones. -/
theorem First.mono (h : First I c j) (hj : j ≤ j') : First I c j' := fun s =>
  ⟨(h s).1.trans (I.monotone_lo s hj), (h s).2.trans (I.monotone_hi s hj)⟩

/-- A cut under one before an interval is before it. -/
theorem First.of_le (h : First I d j) (hcd : c ≤ d) : First I c j := fun s =>
  ⟨(Rat.cast_le.2 hcd.1).trans (h s).1, (Rat.cast_le.2 hcd.2).trans (h s).2⟩

/-- An interval before a cut lies under it. -/
theorem After.le (h : After I c j) (s : Canon.TopologicalSimplex l) :
    I.lo j s ≤ c.1 ∧ I.hi j s ≤ c.2 := by
  rcases h with h | ⟨d, hd, hle, -⟩
  · exact ⟨(h s).1.le, (h s).2⟩
  · rw [(hd s).1, (hd s).2]
    exact ⟨Rat.cast_le.2 hle.1, Rat.cast_le.2 hle.2⟩

/-- A cut after an interval is at no parameter before it. -/
theorem After.not_first (h : After I c j) (s : Canon.TopologicalSimplex l) :
    ¬((c.1 : ℝ) ≤ I.lo j s ∧ (c.2 : ℝ) ≤ I.hi j s) := by
  rintro ⟨h₁, h₂⟩
  rcases h with h | ⟨d, hd, hle, hne⟩
  · exact absurd h₁ (not_le.2 (h s).1)
  · rw [(hd s).1] at h₁
    rw [(hd s).2] at h₂
    exact hne (le_antisymm hle ⟨Rat.cast_le.1 h₁, Rat.cast_le.1 h₂⟩)

/-- A cut which at every parameter and for each interval is disjoint after it or before it is
placed: by connectedness the choice does not depend on the parameter. -/
theorem IsPlaced.of_pointwise (hc : c.1 < c.2)
    (h : ∀ j s, I.hi j s ≤ c.1 ∨ ((c.1 : ℝ) ≤ I.lo j s ∧ (c.2 : ℝ) ≤ I.hi j s)) :
    IsPlaced I c := by
  intro j
  have : PreconnectedSpace (Canon.TopologicalSimplex l) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
  let A : Set (Canon.TopologicalSimplex l) :=
    {s | (c.1 : ℝ) ≤ I.lo j s} ∩ {s | (c.2 : ℝ) ≤ I.hi j s}
  let B : Set (Canon.TopologicalSimplex l) := {s | I.hi j s ≤ c.1}
  have hd : Disjoint A B := Set.disjoint_left.2 fun s hs hs' => by
    have h₁ : (c.2 : ℝ) ≤ c.1 :=
      le_trans (show (c.2 : ℝ) ≤ I.hi j s from hs.2) (show I.hi j s ≤ c.1 from hs')
    exact absurd (Rat.cast_le.1 h₁) (not_le.2 hc)
  have hu : A ∪ B = univ := eq_univ_of_forall fun s => (h j s).symm
  have hA : IsClosed A := (isClosed_le continuous_const (I.continuous_lo j)).inter
    (isClosed_le continuous_const (I.continuous_hi j))
  have hB : IsClosed B := isClosed_le (I.continuous_hi j) continuous_const
  have hAo : IsOpen A := by
    rw [← (IsCompl.of_eq hd.eq_bot hu).symm.compl_eq]
    exact hB.isOpen_compl
  rcases isClopen_iff.1 ⟨hA, hAo⟩ with e | e
  · refine Or.inr (Or.inl fun s => ?_)
    have hs : I.hi j s ≤ c.1 :=
      (Set.eq_univ_iff_forall.1 hu s).resolve_left fun hs => e.subset hs
    exact ⟨(I.lo_lt_hi j s).trans_le hs, hs.trans (Rat.cast_le.2 hc.le)⟩
  · exact Or.inl fun s => Set.eq_univ_iff_forall.1 e s

/-- A placed cut is first as soon as it is so at one parameter. -/
theorem IsPlaced.first_of_le (h : IsPlaced I c)
    {s : Canon.TopologicalSimplex l} (h₁ : (c.1 : ℝ) ≤ I.lo j s) (h₂ : (c.2 : ℝ) ≤ I.hi j s) :
    First I c j :=
  (h j).resolve_right fun h' => h'.not_first s ⟨h₁, h₂⟩

/-- A placed cut which is not first lies above the interval. -/
theorem IsPlaced.le_of_not_first (h : IsPlaced I c) (hj : ¬First I c j)
    (s : Canon.TopologicalSimplex l) : I.lo j s ≤ c.1 ∧ I.hi j s ≤ c.2 :=
  ((h j).resolve_left hj).le s

/-- Of two placed cuts the one with the smaller left end, cut off at the smaller right end, is
placed. -/
theorem IsPlaced.cutOff (hc : IsPlaced I c) (hd : IsPlaced I d)
    (hcd : c.1 < d.1) : IsPlaced I (c.1, min d.2 c.2) := by
  intro j
  rcases hc j with h | h | ⟨e, he, hle, -⟩
  · exact Or.inl fun s =>
      ⟨(h s).1, (Rat.cast_le.2 (min_le_right d.2 c.2)).trans (h s).2⟩
  · refine Or.inr (Or.inl fun s => ⟨(h s).1, ?_⟩)
    rw [Rat.cast_min]
    refine le_min ((hd.le_of_not_first (fun hf => ?_) s).2) (h s).2
    exact absurd ((hf s).1.trans (h s).1.le) (not_le.2 (Rat.cast_lt.2 hcd))
  rcases eq_or_ne e (c.1, min d.2 c.2) with rfl | hne
  · exact Or.inl fun s => ⟨(he s).1.ge, (he s).2.ge⟩
  refine Or.inr (Or.inr ⟨e, he, ⟨hle.1, le_min ?_ hle.2⟩, hne⟩)
  have s₀ : Canon.TopologicalSimplex l := stdSimplex.vertex 0
  have hnd : ¬First I d j := fun h => by
    have h₁ := (h s₀).1
    rw [(he s₀).1] at h₁
    exact absurd ((Rat.cast_le.1 h₁).trans hle.1) (not_le.2 hcd)
  have h₂ := (hd.le_of_not_first hnd s₀).2
  rw [(he s₀).2] at h₂
  exact Rat.cast_le.1 h₂

open Classical in
/-- The number of intervals after which a cut comes. -/
noncomputable def position (I : IntervalFamily k l) (c : ℚ × ℚ) : ℕ :=
  (Finset.univ.filter fun j => ¬First I c j).card

/-- The position is compared with an index by being first. -/
theorem position_le_iff : position I c ≤ (j : ℕ) ↔ First I c j := by
  classical
  refine ⟨fun h => by_contra fun hj => ?_, fun h => ?_⟩
  · have hsub : Finset.Iic j ⊆ Finset.univ.filter fun i => ¬First I c i := fun i hi =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hf => hj (hf.mono (Finset.mem_Iic.1 hi))⟩
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    unfold position at h
    omega
  · have hsub : (Finset.univ.filter fun i => ¬First I c i) ⊆ Finset.Iio j := fun i hi =>
      Finset.mem_Iio.2 (lt_of_not_ge fun hji => (Finset.mem_filter.1 hi).2 (h.mono hji))
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    exact this

/-- The position is monotone in the cut. -/
theorem position_mono (hcd : c ≤ d) : position I c ≤ position I d := by
  classical
  exact Finset.card_le_card fun i hi => Finset.mem_filter.2
    ⟨Finset.mem_univ _, fun hf => (Finset.mem_filter.1 hi).2 (hf.of_le hcd)⟩

variable {I' : IntervalFamily k' l'}
  {u : Canon.TopologicalSimplex l' → Canon.TopologicalSimplex l}
  {θ : Fin (k' + 1) →o Fin (k + 1)}

variable (I I') (u θ) in
/-- A family is the pullback of another along a map of parameters and one of indices. -/
def IsPullback : Prop := ∀ j s, I'.lo j s = I.lo (θ j) (u s) ∧ I'.hi j s = I.hi (θ j) (u s)

/-- The pullback along a simplicial operator is a pullback. -/
theorem isPullback_reindex {a b : SimplexCategory} (I : IntervalFamily k b.len)
    (θ : Fin (k' + 1) →o Fin (k + 1)) (f : a ⟶ b) :
    IsPullback I (I.reindex θ f) (Canon.TopologicalSimplex.map f) θ :=
  fun _ _ => ⟨rfl, rfl⟩

/-- A family is its own pullback. -/
theorem isPullback_id (I : IntervalFamily k l) : IsPullback I I id OrderHom.id :=
  fun _ _ => ⟨rfl, rfl⟩

/-- Pullbacks compose. -/
theorem IsPullback.comp (h : IsPullback I I' u θ) {k'' l'' : ℕ} {I'' : IntervalFamily k'' l''}
    {u' : Canon.TopologicalSimplex l'' → Canon.TopologicalSimplex l'}
    {θ' : Fin (k'' + 1) →o Fin (k' + 1)} (h' : IsPullback I' I'' u' θ') :
    IsPullback I I'' (u ∘ u') (θ.comp θ') :=
  fun j s => ⟨(h' j s).1.trans (h _ _).1, (h' j s).2.trans (h _ _).2⟩

/-- A placed cut is placed in a pullback. -/
theorem IsPullback.isPlaced (h : IsPullback I I' u θ) (hc : IsPlaced I c) : IsPlaced I' c := by
  intro j
  rcases hc (θ j) with hf | hf | ⟨d, hd, hle, hne⟩
  · exact Or.inl fun s => by
      rw [(h j s).1, (h j s).2]
      exact hf (u s)
  · exact Or.inr (Or.inl fun s => by
      rw [(h j s).1, (h j s).2]
      exact hf (u s))
  · exact Or.inr (Or.inr ⟨d, fun s =>
      ⟨(h j s).1.trans (hd (u s)).1, (h j s).2.trans (hd (u s)).2⟩, hle, hne⟩)

/-- Being first is kept and reflected by pullbacks of placed cuts. -/
theorem IsPullback.first_iff (h : IsPullback I I' u θ) (hc : IsPlaced I c)
    {j : Fin (k' + 1)} : First I' c j ↔ First I c (θ j) := by
  refine ⟨fun hf => ?_, fun hf s => ?_⟩
  · obtain ⟨h₁, h₂⟩ := hf (stdSimplex.vertex 0)
    rw [(h j _).1] at h₁
    rw [(h j _).2] at h₂
    exact hc.first_of_le h₁ h₂
  · rw [(h j s).1, (h j s).2]
    exact hf (u s)

end CobordismLow.Cuts
