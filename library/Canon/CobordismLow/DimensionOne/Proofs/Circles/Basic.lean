import Canon.CobordismLow.DimensionOne.Proofs.Setting

/-!
# Sets of cuts

A compact piece of a bordism is removed from sight by cutting at a time which it meets.  A cut set
is a finite set of pairwise disjoint closed intervals of times; it is valid on a family when each
of its intervals is regular and is one of the intervals of the grid or misses it, and when every
compact piece of a member meets a time in one of them.  The empty cut set is valid exactly on the
families without compact pieces.

## Main definitions

* `CobordismLow.DimensionOne.CutSet`: finite sets of disjoint closed intervals with rational
  ends, ordered by reverse inclusion.
* `CobordismLow.DimensionOne.IsValid`: validity of a cut set on a family.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Canon.Bordism

namespace CobordismLow.DimensionOne

/-- A finite set of pairwise disjoint closed intervals, given by their end points, which are
rational, so that there are countably many. -/
@[ext]
structure CutSet where
  /-- The pairs of end points. -/
  cuts : Finset (ℝ × ℝ)
  lt : ∀ J ∈ cuts, J.1 < J.2
  disjoint : (cuts : Set (ℝ × ℝ)).PairwiseDisjoint fun J => Set.Icc J.1 J.2
  rational : ∀ J ∈ cuts, J.1 ∈ Set.range ((↑) : ℚ → ℝ) ∧ J.2 ∈ Set.range ((↑) : ℚ → ℝ)

/-- Cut sets are ordered by reverse inclusion: `S ≤ S'` when `S` has all cuts of `S'`. -/
instance : PartialOrder CutSet where
  le S S' := S'.cuts ⊆ S.cuts
  le_refl _ := subset_rfl
  le_trans _ _ _ h h' := h'.trans h
  le_antisymm _ _ h h' := CutSet.ext (h'.antisymm h)

/-- The empty cut set. -/
def CutSet.empty : CutSet := ⟨∅, by simp, by simp, by simp⟩

/-- The member of a family at a parameter is submersive over the time `t`. -/
def IsRegularTime {m l : ℕ} {k : Fin 1 → ℕ} (σ : BordismFamily 1 m k l)
    (s : Canon.TopologicalSimplex l) (t : ℝ) : Prop :=
  ∀ e ∈ memberAt σ s, e.2 0 = t → SurjectsOntoTimesFrom (verticalTangent σ.total (e, s)) 0

/-- A regular time of the family is a regular time of a reindexed family. -/
theorem IsRegularTime.reindex {m m' : ℕ} {k k' : Fin 1 → ℕ} {a b : SimplexCategory}
    {σ : BordismFamily 1 m k b.len} (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) {s : Canon.TopologicalSimplex a.len}
    {t : ℝ} (h : IsRegularTime σ (Canon.TopologicalSimplex.map f s) t) :
    IsRegularTime (σ.reindex φ g f) s t := by
  intro e he ht
  rw [(σ.isOpenPullback_reindex φ g f).verticalTangent_eq he]
  exact h e (memberAt_reindex_subset σ φ g f s he) ht

/-- A cut set is valid on a family when at every parameter each cut is one of the intervals of
the grid or misses it, each cut is regular, and every nonempty compact piece of the member meets
a cut. -/
structure IsValid {m l : ℕ} {k : Fin 1 → ℕ} (S : CutSet) (σ : BordismFamily 1 m k l) : Prop where
  eq_or_disjoint : ∀ J ∈ S.cuts, ∀ s j, J = ((σ.intervals 0).lo j s, (σ.intervals 0).hi j s) ∨
    Disjoint (Set.Icc J.1 J.2) (Set.Icc ((σ.intervals 0).lo j s) ((σ.intervals 0).hi j s))
  regular : ∀ J ∈ S.cuts, ∀ s, ∀ t ∈ Set.Icc J.1 J.2, IsRegularTime σ s t
  meets : ∀ s, ∀ U : Set (Canon.Bordism.Ambient 1), IsOpen U → IsCompact (U ∩ memberAt σ s) →
    (U ∩ memberAt σ s).Nonempty → ∃ J ∈ S.cuts, ∃ e ∈ U ∩ memberAt σ s, e.2 0 ∈ Set.Icc J.1 J.2

/-- The empty cut set is valid exactly on the families without compact pieces. -/
theorem isValid_empty_iff {m l : ℕ} {k : Fin 1 → ℕ} (σ : BordismFamily 1 m k l) :
    IsValid CutSet.empty σ ↔ HasNoCompactPiece σ := by
  refine ⟨fun h s U hU hc => Set.not_nonempty_iff_eq_empty.1 fun hne => ?_, fun h =>
    ⟨fun J hJ => by simp [CutSet.empty] at hJ, fun J hJ => by simp [CutSet.empty] at hJ,
      fun s U hU hc hne => absurd (h s U hU hc) hne.ne_empty⟩⟩
  obtain ⟨J, hJ, -⟩ := h.meets s U hU hc hne
  simp [CutSet.empty] at hJ

/-- Reindexing keeps a cut set valid. -/
theorem IsValid.reindex {m m' : ℕ} {k k' : Fin 1 → ℕ} {a b : SimplexCategory} {S : CutSet}
    {σ : BordismFamily 1 m k b.len} (h : IsValid S σ) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    IsValid S (σ.reindex φ g f) where
  eq_or_disjoint J hJ s j := h.eq_or_disjoint J hJ (Canon.TopologicalSimplex.map f s) (g 0 j)
  regular J hJ _ t ht := (h.regular J hJ _ t ht).reindex φ g f
  meets s U hU hc hne := by
    obtain ⟨V, hV, hVU⟩ := exists_isOpen_inter_memberAt_reindex σ φ g f s hU
    rw [← hVU] at hc hne ⊢
    exact h.meets _ V hV hc hne

end CobordismLow.DimensionOne
