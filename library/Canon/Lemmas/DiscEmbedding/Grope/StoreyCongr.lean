/-
Caps with other thickenings.
-/
import Canon.Lemmas.DiscEmbedding.Grope.Storey

/-!
# Caps with other thickenings

Balanced families of discs with the cores and collars of the caps of a storey are caps of the same
storey, with the same body.

## Main results

* `DiscEmbedding.IsStorey.congrCaps`: the storey.
* `DiscEmbedding.storeyBody_range_eq`: the body.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

universe u

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {X : Set M} {κ : Type u} {C : κ → ℂ × ℂ → M} {n : ℕ}
  {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {S : Set M}

/-- **Caps with the same cores and collars.**  They are caps of the same storey. -/
theorem IsStorey.congrCaps (h : IsStorey J X C n P S) :
    ∀ (D' : ∀ d : P, PlumbedDiscs J M d.1.1),
      (∀ d i x, (D' d).toFun i (x, 0) = d.1.2.toFun i (x, 0)) →
      (∀ d i C₀, d.1.2.HasCollar i C₀ → (D' d).HasCollar i C₀) → (∀ d, (D' d).IsBalancedSelf) →
      IsStorey J X C n (range fun d : P => (⟨d.1.1, D' d⟩ : Σ ι : Type u, PlumbedDiscs J M ι))
        S := by
  induction h with
  | @caps X κ _ C D hX hcol hD =>
    intro D' hcore hcol' hbal
    let d₀ : ↥({⟨κ, D⟩} : Set (Σ ι : Type u, PlumbedDiscs J M ι)) := ⟨⟨κ, D⟩, rfl⟩
    have hrange : (range fun d : ↥({⟨κ, D⟩} : Set (Σ ι : Type u, PlumbedDiscs J M ι)) =>
        (⟨d.1.1, D' d⟩ : Σ ι : Type u, PlumbedDiscs J M ι)) = {⟨κ, D' d₀⟩} := by
      refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨d₀, rfl⟩)
      rintro _ ⟨⟨_, rfl⟩, rfl⟩
      rfl
    have hsupp : (D' d₀).support = D.support := iUnion_congr fun i =>
      image_congr fun x _ => hcore d₀ i x
    rw [hrange, ← hsupp]
    exact .caps (D' d₀) (fun i x hx => (hcore d₀ i x).symm ▸ hX i x hx)
      (fun k => hcol' d₀ k _ (hcol k)) (hbal d₀)
  | @stage X κ _ C n A B PA PB T hX hC hoff hself hA hB ihA ihB =>
    intro D' hcore hcol' hbal
    have hrange : (range fun d : ↥(PA ∪ PB) =>
        (⟨d.1.1, D' d⟩ : Σ ι : Type u, PlumbedDiscs J M ι)) =
        (range fun d : PA => ⟨d.1.1, D' ⟨d.1, Or.inl d.2⟩⟩) ∪
          range fun d : PB => ⟨d.1.1, D' ⟨d.1, Or.inr d.2⟩⟩ := by
      refine subset_antisymm ?_ (union_subset (range_subset_iff.2 fun d => ⟨⟨d.1, Or.inl d.2⟩, rfl⟩)
        (range_subset_iff.2 fun d => ⟨⟨d.1, Or.inr d.2⟩, rfl⟩))
      rintro _ ⟨⟨d, hd | hd⟩, rfl⟩
      exacts [Or.inl ⟨⟨d, hd⟩, rfl⟩, Or.inr ⟨⟨d, hd⟩, rfl⟩]
    rw [hrange]
    exact .stage T hX hC hoff hself
      (ihA (fun d => D' ⟨d.1, Or.inl d.2⟩) (fun d => hcore ⟨d.1, Or.inl d.2⟩)
        (fun d => hcol' ⟨d.1, Or.inl d.2⟩) fun d => hbal _)
      (ihB (fun d => D' ⟨d.1, Or.inr d.2⟩) (fun d => hcore ⟨d.1, Or.inr d.2⟩)
        (fun d => hcol' ⟨d.1, Or.inr d.2⟩) fun d => hbal _)

/-- Caps with the same cores leave the same body. -/
theorem storeyBody_range_eq (D' : ∀ d : P, PlumbedDiscs J M d.1.1)
    (hcore : ∀ d i x, (D' d).toFun i (x, 0) = d.1.2.toFun i (x, 0)) :
    storeyBody (range fun d : P => (⟨d.1.1, D' d⟩ : Σ ι : Type u, PlumbedDiscs J M ι)) S =
      storeyBody P S := by
  simp only [storeyBody, biUnion_range, biUnion_eq_iUnion P fun d _ => ⋃ i,
    (fun x : ℂ => d.2.toFun i (x, 0)) '' ball 0 1]
  exact congrArg (S \ ·) (iUnion_congr fun d => iUnion_congr fun i =>
    image_congr fun x _ => hcore d i x)

end DiscEmbedding

end
