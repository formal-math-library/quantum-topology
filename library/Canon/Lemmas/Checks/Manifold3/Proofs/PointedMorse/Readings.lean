/-
Two families of circles read off from one function.
-/
import Canon.Lemmas.Checks.Manifold3.Proofs.PointedMorse.Reading

/-!
# Two families of circles read off from one function

The level of a function splits a manifold into two parts.  One family of circles on the level is
read off from the saddles of index one below, another one from the saddles of index two above.  If
this holds for some circles of the two families it holds, for another function, for all of them.

## Main definition

* `Checks.MorseDiagrams.HasReadings g r H₁ H₂ α β s t`: there is such a function.

## Main result

* `Checks.MorseDiagrams.HasReadings.univ`: all circles are read off.
-/

noncomputable section

open Set Function Filter Canon
open Manifold (IsSmoothEmbedding)
open scoped Manifold ContDiff Topology

namespace Checks.MorseDiagrams

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ι : Type*} {α β : ι → Circle → M} {s t : Finset ι} {g : ℕ} {r : ℝ}
  {H₁ H₂ : Set M}

/-- There is a function, with a gradient-like field, whose level `r` splits the manifold into `H₁`,
below, and `H₂`, above, such that the circles `α i`, for `i` in `s`, are read off from the saddles
of index one and the circles `β i`, for `i` in `t`, from those of index two. -/
def HasReadings (g : ℕ) (r : ℝ) (H₁ H₂ : Set M) (α β : ι → Circle → M) (s t : Finset ι) : Prop :=
  ∃ (f : M → ℝ) (X : M → EuclideanSpace ℝ (Fin 3)) (φ : ℝ → M → M),
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ IsGradientLike f X ∧ IsFlowOf φ X ∧
      (∀ x, (x ∈ H₁ ↔ f x ≤ r) ∧ (x ∈ H₂ ↔ r ≤ f x)) ∧ IsReading g r f φ α s ∧
      IsReading g (-r) (fun x => -f x) (fun t => φ (-t)) β t

/-- The opposite function exchanges the two families. -/
theorem HasReadings.symm (h : HasReadings g r H₁ H₂ α β s t) :
    HasReadings g (-r) H₂ H₁ β α t s := by
  obtain ⟨f, X, φ, hf, hX, hφ, hH, h₁, h₂⟩ := h
  refine ⟨fun x => -f x, fun x => -X x, fun t => φ (-t), hf.neg, hX.neg, hφ.reverse, fun x => ?_,
    h₂, by simpa only [neg_neg] using h₁⟩
  rw [neg_le_neg_iff, neg_le_neg_iff]
  exact (hH x).symm

variable [T2Space M] [CompactSpace M]

/-- One more circle of the first family is read off. -/
theorem HasReadings.insert [DecidableEq ι] (h : HasReadings g r H₁ H₂ α β s t) {j : ι}
    (hα : IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (α j)) (hαH : range (α j) ⊆ H₁ ∩ H₂)
    (hd : Pairwise fun i i' => Disjoint (range (α i)) (range (α i'))) :
    HasReadings g r H₁ H₂ α β (insert j s) t := by
  by_cases hj : j ∈ s
  · rwa [Finset.insert_eq_of_mem hj]
  obtain ⟨f, X, φ, hf, hX, hφ, hH, h₁, h₂⟩ := h
  have hup : ∀ p i, HasMorseIndex 3 f p i → 2 ≤ i → r < f p := fun p i hi h => by
    have := h₂.lt p (3 - i) hi.neg (by omega)
    linarith
  obtain ⟨f', X', φ', hf', hX', hφ', h₁', hup', hhigh, hlow⟩ := h₁.exists_insert hf hX hφ hup hj hα
    (fun u => le_antisymm ((hH _).1.1 (hαH ⟨u, rfl⟩).1) ((hH _).2.1 (hαH ⟨u, rfl⟩).2))
    fun i hi => hd (ne_of_mem_of_not_mem hi hj)
  refine ⟨f', X', φ', hf', hX', hφ', fun x => ?_, h₁', h₂.congr hf.neg.continuous
    (fun p i hi h => ?_) (fun x hx => by rw [(hhigh x (neg_le_neg_iff.1 hx)).1])
    (fun x hx => neg_lt_neg (hlow x (neg_lt_neg_iff.1 hx)))
    fun x hx t ht => (hhigh x (neg_le_neg_iff.1 hx)).2 (-t) (neg_nonneg.2 ht)⟩
  · rw [(hH x).1, (hH x).2]
    rcases lt_or_ge (f x) r with h | h
    · have := hlow x h
      exact ⟨iff_of_true h.le this.le, iff_of_false h.not_ge this.not_ge⟩
    · rw [(hhigh x h).1]
      exact ⟨.rfl, .rfl⟩
  · have h1 := hi.neg
    simp only [neg_neg] at h1
    exact neg_lt_neg (hup' p (3 - i) h1 (by omega))

/-- All circles of the first family are read off. -/
theorem HasReadings.univ_left [Fintype ι] (h : HasReadings g r H₁ H₂ α β s t)
    (hα : ∀ j, IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (α j)) (hαH : ∀ j, range (α j) ⊆ H₁ ∩ H₂)
    (hd : Pairwise fun i i' => Disjoint (range (α i)) (range (α i'))) :
    HasReadings g r H₁ H₂ α β .univ t := by
  classical
  have key : ∀ s' : Finset ι, HasReadings g r H₁ H₂ α β (s' ∪ s) t := fun s' => by
    induction s' using Finset.induction_on with
    | empty => rwa [Finset.empty_union]
    | insert j s' _ ih => rw [Finset.insert_union]; exact ih.insert (hα j) (hαH j) hd
  exact Finset.union_eq_left.2 (Finset.subset_univ s) ▸ key .univ

/-- All circles of both families are read off. -/
theorem HasReadings.univ [Fintype ι] (h : HasReadings g r H₁ H₂ α β s t)
    (hα : ∀ j, IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (α j)) (hαH : ∀ j, range (α j) ⊆ H₁ ∩ H₂)
    (hαd : Pairwise fun i i' => Disjoint (range (α i)) (range (α i')))
    (hβ : ∀ j, IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (β j)) (hβH : ∀ j, range (β j) ⊆ H₁ ∩ H₂)
    (hβd : Pairwise fun i i' => Disjoint (range (β i)) (range (β i'))) :
    HasReadings g r H₁ H₂ α β .univ .univ := by
  have h1 := ((h.univ_left hα hαH hαd).symm.univ_left hβ (fun j => inter_comm H₂ H₁ ▸ hβH j)
    hβd).symm
  rwa [neg_neg] at h1

end Checks.MorseDiagrams
