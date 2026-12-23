/-
The parts of two stacked storeys on their circles.
-/
import Canon.Lemmas.DiscEmbedding.Grope.StoreyRestrict
import Canon.Lemmas.DiscEmbedding.Grope.StoreyLoops.Induction

/-!
# Two storeys, circle by circle

A storey falls into parts, one on each of its circles, and each part is by itself a storey over
its circle.  When a second storey stands on circles of a closed set over this set and the first
storey, the parts of both form a family indexed by all the circles: each meets the set in its
circle only, two of them meet only in the set, and the caps and the body of each are those of the
two storeys which lie in it.

## Main results

* `DiscEmbedding.IsStorey.exists_onCircles`: the parts of one storey.
* `DiscEmbedding.IsStorey.exists_onCircles_sum`: the parts of two stacked storeys.
-/

open Set Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

universe u

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M]

/-- **The parts of a storey on its circles.** They are disjoint storeys over their circles; the
caps of a part are caps of the storey on discs in the part, and its body is the part of the
body. -/
theorem IsStorey.exists_onCircles {X : Set M} {κ : Type u} [Finite κ] {C : κ → ℂ × ℂ → M} {n : ℕ}
    {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {S : Set M} (h : IsStorey J X C n P S) :
    ∃ (K : κ → Set M) (Q : κ → Set (Σ ι : Type u, PlumbedDiscs J M ι)),
      (⋃ k, K k) = S ∧ Pairwise (Disjoint on K) ∧
      ∀ k, IsStorey J (⋃ _ : PUnit.{u + 1}, range fun s : ℝ => C k ((s : ℂ), 0))
          (fun _ : PUnit.{u + 1} => C k) n (Q k) (K k) ∧
        K k ∩ X = range (fun s : ℝ => C k ((s : ℂ), 0)) ∧
        storeyBody (Q k) (K k) = storeyBody P S ∩ K k ∧
        ∀ d' ∈ Q k, ∃ d ∈ P, ∃ (g : d'.1 → d.1) (hg : Injective g),
          d'.2 = d.2.comap g hg ∧ ∀ i, d.2.disc (g i) ⊆ K k := by
  obtain ⟨K, hS, hd, hc, hKX, -⟩ := h.exists_components
  choose Q hQ hsub hbody using fun k => h.restrict hS hd hc hKX
    (fun _ : PUnit.{u + 1} => k) (injective_of_subsingleton _)
  simp only [iUnion_const] at hQ hbody
  refine ⟨K, Q, hS.symm, hd, fun k => ⟨?_, hKX k, hbody k, fun d' hd' => ?_⟩⟩
  · exact (hQ k).of_base (by rw [iUnion_const]; exact (hKX k).superset.trans inter_subset_right)
      fun _ s => mem_iUnion.2 ⟨default, s, rfl⟩
  · obtain ⟨d, hdP, g, hg, he⟩ := hsub k d' hd'
    obtain ⟨-, -, -, -, -, -, -, hcaps, -⟩ := (hQ k).exists_components
    refine ⟨d, hdP, g, hg, he, fun i => ?_⟩
    have hsupp := (hcaps d' hd').2
    rw [he] at hsupp
    exact (subset_iUnion (d.2.comap g hg).disc i).trans hsupp

/-- **The parts of two stacked storeys.** Let the second stand over the first and `X₀` on circles
of `X₀`.  Then both fall into storeys over their circles which meet `X₀` in these circles and one
another only in `X₀`, and the body of a part is what it has of both bodies. -/
theorem IsStorey.exists_onCircles_sum {X₀ A B : Set M} {κA κB : Type u} [Finite κA] [Finite κB]
    {CA : κA → ℂ × ℂ → M} {CB : κB → ℂ × ℂ → M} {m n : ℕ}
    {PA PB : Set (Σ ι : Type u, PlumbedDiscs J M ι)} (hA : IsStorey J X₀ CA m PA A)
    (hB : IsStorey J (X₀ ∪ A) CB n PB B) (hcore : ∀ k (s : ℝ), CB k ((s : ℂ), 0) ∈ X₀) :
    ∃ (S : κA ⊕ κB → Set M) (P : κA ⊕ κB → Set (Σ ι : Type u, PlumbedDiscs J M ι)),
      (⋃ c, S c) = A ∪ B ∧
      (∀ c, IsStorey J
        (⋃ _ : PUnit.{u + 1}, range fun s : ℝ => Sum.elim CA CB c ((s : ℂ), 0))
        (fun _ : PUnit.{u + 1} => Sum.elim CA CB c) (Sum.elim (fun _ => m) (fun _ => n) c)
        (P c) (S c)) ∧
      (∀ c, S c ∩ X₀ = range fun s : ℝ => Sum.elim CA CB c ((s : ℂ), 0)) ∧
      (∀ c d, c ≠ d → S c ∩ S d ⊆ X₀) ∧
      (∀ c, storeyBody (P c) (S c) = (storeyBody PA A ∪ storeyBody PB B) ∩ S c) ∧
      ∀ c, ∀ d' ∈ P c, ∃ d ∈ PA ∪ PB, ∃ (g : d'.1 → d.1) (hg : Injective g),
        d'.2 = d.2.comap g hg ∧ ∀ i, d.2.disc (g i) ⊆ S c := by
  obtain ⟨KA, QA, hKA, hdA, hQA⟩ := hA.exists_onCircles
  obtain ⟨KB, QB, hKB, hdB, hQB⟩ := hB.exists_onCircles
  have hAB : A ∩ B ⊆ X₀ := fun y hy => by
    obtain ⟨k, s, rfl⟩ := mem_iUnion.1 (hB.inter_eq_cores.subset ⟨hy.2, Or.inr hy.1⟩)
    exact hcore k s
  have hin : ∀ {X S : Set M} {κ : Type u} {C : κ → ℂ × ℂ → M} {n : ℕ}
      {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)}, IsStorey J X C n P S →
      ∀ y ∈ S ∩ X, y ∈ storeyBody P S := fun h y hy =>
    ⟨hy.1, fun h' => (h.mem_of_mem_cap_inside y h').2 hy.2⟩
  have hA' : ∀ a, KA a ⊆ A := fun a => hKA ▸ subset_iUnion KA a
  have hB' : ∀ b, KB b ⊆ B := fun b => hKB ▸ subset_iUnion KB b
  refine ⟨Sum.elim KA KB, Sum.elim QA QB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [iUnion_sum]
    exact congrArg₂ (· ∪ ·) hKA hKB
  · rintro (a | b)
    exacts [(hQA a).1, (hQB b).1]
  · rintro (a | b)
    · exact (hQA a).2.1
    · refine Subset.antisymm (fun y hy => (hQB b).2.1.subset ⟨hy.1, Or.inl hy.2⟩) ?_
      rintro _ ⟨s, rfl⟩
      exact ⟨((hQB b).2.1.superset ⟨s, rfl⟩).1, hcore b s⟩
  · rintro (a | b) (a' | b') hne y ⟨hy, hy'⟩
    · exact absurd hy' (disjoint_left.1 (hdA fun e => hne (congrArg Sum.inl e)) hy)
    · exact hAB ⟨hA' a hy, hB' b' hy'⟩
    · exact hAB ⟨hA' a' hy', hB' b hy⟩
    · exact absurd hy' (disjoint_left.1 (hdB fun e => hne (congrArg Sum.inr e)) hy)
  · rintro (a | b)
    · refine (hQA a).2.2.1.trans (Subset.antisymm
        (inter_subset_inter_left _ subset_union_left) ?_)
      rintro y ⟨h | h, hy⟩
      · exact ⟨h, hy⟩
      · exact ⟨hin hA y ⟨hA' a hy, hAB ⟨hA' a hy, h.1⟩⟩, hy⟩
    · refine (hQB b).2.2.1.trans (Subset.antisymm
        (inter_subset_inter_left _ subset_union_right) ?_)
      rintro y ⟨h | h, hy⟩
      · exact ⟨hin hB y ⟨hB' b hy, Or.inr h.1⟩, hy⟩
      · exact ⟨h, hy⟩
  · rintro (a | b) d' hd'
    · obtain ⟨d, hd, h⟩ := (hQA a).2.2.2 d' hd'
      exact ⟨d, Or.inl hd, h⟩
    · obtain ⟨d, hd, h⟩ := (hQB b).2.2.2 d' hd'
      exact ⟨d, Or.inr hd, h⟩

end DiscEmbedding
