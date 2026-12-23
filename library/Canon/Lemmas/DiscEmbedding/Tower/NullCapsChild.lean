/-
The state on one circle of a storey.
-/
import Canon.Lemmas.DiscEmbedding.Grope.StoreyRestrict
import Canon.Lemmas.DiscEmbedding.Tower.NullCaps

/-!
# The state of one part of a storey

The part of a high storey on one of its circles gives the state on this circle alone, over any set
through the circle which misses the rest of the part, as soon as the double loops of the
caps in the part die off that set and the body of the part.

## Main results

* `DiscEmbedding.IsStorey.hasNullCaps_component`: the state on one circle.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

universe u

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M]

/-- **The state on one circle.** Over any `R` through the circle and missing the rest of the part
`K k` of a high storey the circle has null caps, if the double loops of the caps in the part die
off `R` and the body of the part. -/
theorem IsStorey.hasNullCaps_component {X R : Set M} {κ : Type u} [Finite κ]
    {C : κ → ℂ × ℂ → M} {n : ℕ} {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {S : Set M}
    (h : IsStorey J X C n P S) (hn : 6 ≤ n) {K : κ → Set M} (hS : S = ⋃ k, K k)
    (hd : Pairwise (Disjoint on K)) (hc : ∀ k, IsCompact (K k))
    (hX : ∀ k, K k ∩ X = range fun s : ℝ => C k ((s : ℂ), 0)) (k : κ)
    (hrim : (range fun s : ℝ => C k ((s : ℂ), 0)) ⊆ R)
    (hR : Disjoint (K k \ range fun s : ℝ => C k ((s : ℂ), 0)) R)
    (hloops : ∀ d ∈ P, ∀ pq ∈ d.2.pairs, pq.1.1 = pq.2.1 → d.2.disc pq.1.1 ⊆ K k →
      ∀ (x : ↥((J.interior M \ R) \ (storeyBody P S ∩ K k))) (γ : Path x x),
        (∀ t : unitInterval, (γ t : M) =
          d.2.toFun pq.1.1 ((1 - (t : ℝ)) • pq.1.2 + (t : ℝ) • pq.2.2, 0)) →
        γ.Homotopic (Path.refl x)) :
    HasNullCaps J R fun _ : PUnit.{u + 1} => C k := by
  obtain ⟨P', hP', hsub, hbody⟩ :=
    h.restrict hS hd hc hX (fun _ : PUnit.{u + 1} => k)
      (injective_of_subsingleton _)
  simp only [iUnion_const] at hP' hbody
  obtain ⟨-, -, -, -, -, -, -, hcaps, -⟩ := hP'.exists_components
  refine ⟨n, P', K k, hn, ?_, fun d' hd' => ?_⟩
  · refine (hP'.union_base (Z := R \ range fun s : ℝ => C k ((s : ℂ), 0)) ?_).of_base
      (fun y hy => ?_) fun _ s => hrim ⟨s, rfl⟩
    · exact disjoint_left.2 fun y hy hyR => disjoint_left.1 hR ⟨hy, hyR.2⟩ hyR.1
    · by_cases hy' : y ∈ range fun s : ℝ => C k ((s : ℂ), 0)
      · exact Or.inl ((hX k).superset hy').2
      · exact Or.inr ⟨hy, hy'⟩
  · obtain ⟨d, hdP, g, hg, he⟩ := hsub d' hd'
    rw [hbody]
    have hsupp := (hcaps d' hd').2
    rw [he] at hsupp ⊢
    refine PlumbedDiscs.HasNullDoubleLoops.comap fun pq hpq hself ⟨i, hi⟩ =>
      hloops d hdP pq hpq hself ?_
    rw [← hi]
    exact (subset_iUnion (d.2.comap g hg).disc i).trans hsupp

end DiscEmbedding
