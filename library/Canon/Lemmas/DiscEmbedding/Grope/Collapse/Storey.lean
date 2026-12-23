/-
Sets which squeeze onto graphs from their free edges.
-/
import Canon.Lemmas.DiscEmbedding.Grope.Collapse.Discs

/-!
# Graph collapsible sets

A set is graph collapsible from a set `R` of free edges when, whatever finitely many points of `R`
are prescribed, it squeezes onto an arc union through them.  A stage with a collapsible set
attached along its grid is collapsible: the stage moves first, then what is above it, keeping
fixed the finitely many ends of the arcs left below.

## Main definitions and results

* `DiscEmbedding.IsGraphCollapsible J X R`.
* `DiscEmbedding.IsGraphCollapsible.union`: one more piece below.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- The set `X` squeezes onto an arc union through any prescribed finitely many points of `R`. -/
def IsGraphCollapsible (J : ModelWithCorners ℝ EM HM) {M : Type*} [TopologicalSpace M]
    [ChartedSpace HM M] (X R : Set M) : Prop :=
  ∀ F : Set M, F.Finite → F ⊆ R →
    ∃ L, IsArcUnion J L ∧ L ⊆ X ∧ F ⊆ L ∧ SqueezesOnto J X L

/-- A closed set `K` which squeezes onto arcs and the edge `G` along which a collapsible set `X`
is attached is collapsible with it. -/
theorem IsGraphCollapsible.union [T2Space M] {K X G R : Set M} (hX : IsGraphCollapsible J X G)
    (hK : IsClosed K) (hXc : IsClosed X) (hGK : G ⊆ K) (hGX : G ⊆ X) (hKX : K ∩ X ⊆ G)
    (hcol : ∀ F : Set M, F.Finite → F ⊆ R → ∃ A, IsArcUnion J A ∧ A ⊆ K ∧ F ⊆ A ∧
      (A ∩ G).Finite ∧ SqueezesOnto J K (G ∪ A)) :
    IsGraphCollapsible J (K ∪ X) R := by
  intro F hF hFR
  obtain ⟨A, hA, hAK, hFA, hAG, hsq⟩ := hcol F hF hFR
  obtain ⟨L, hL, hLX, hAGL, hsq'⟩ := hX (A ∩ G) hAG inter_subset_right
  have hsub : A ∩ L ⊆ A ∩ G := fun x hx => ⟨hx.1, hKX ⟨hAK hx.1, hLX hx.2⟩⟩
  refine ⟨A ∪ L, hA.union hL (hAG.subset hsub), union_subset_union hAK hLX,
    hFA.trans subset_union_left, ?_⟩
  have h₁ : SqueezesOnto J (K ∪ X) (A ∪ X) := by
    have := hsq.union (SqueezesOnto.refl X) (union_subset hGK hAK) subset_rfl hK hXc
      (disjoint_left.2 fun x hx hxX => hx.2 (Or.inl (hKX ⟨hx.1, hxX⟩))) (by simp)
    rwa [union_right_comm, union_eq_right.2 hGX, union_comm X A] at this
  have h₂ : SqueezesOnto J (A ∪ X) (A ∪ L) :=
    (SqueezesOnto.refl A).union hsq' subset_rfl hLX hA.isCompact.isClosed hXc (by simp)
      (disjoint_left.2 fun x hx hxA => hx.2 (hAGL ⟨hxA, hKX ⟨hAK hxA, hx.1⟩⟩))
  exact h₁.trans h₂ (union_subset_union_left X hAK) (union_subset_union_right A hLX)

end DiscEmbedding
