import Canon.CobordismLow.DimensionOne.Proofs.Circles.Pullback

/-!
# Thin members of families of bordisms

A member of a family is thin over a closed box of times when its fibres over the times there are
totally disconnected and, on each line in direction `i` in the box, the times at which it fails to
project submersively to the times from `i` on have empty interior.  Thinness only depends on the
member, so it passes to pullbacks along maps of parameters.

## Main definitions

* `CobordismLow.Generic.memberOver`, `CobordismLow.Generic.IsThinOver`.
-/

open Set Canon Canon.Bordism

namespace CobordismLow.Generic

variable {n m : ℕ} {k : Fin n → ℕ} {a b : SimplexCategory}

/-- The points of the member at a parameter over a closed box of times. -/
def memberOver (σ : BordismFamily n m k a.len) (s : TopologicalSimplex a.len)
    (lo hi : Fin n → ℝ) : Set (Canon.Bordism.Ambient n) :=
  {e | (e, s) ∈ σ.total ∧ e.2 ∈ Icc lo hi}

/-- The member at a parameter is thin over a closed box: totally disconnected fibres over the
times, and critical values with empty interior on each line. -/
structure IsThinOver (σ : BordismFamily n m k a.len) (s : TopologicalSimplex a.len)
    (lo hi : Fin n → ℝ) : Prop where
  isTotallyDisconnected : ∀ y,
    IsTotallyDisconnected {e | e ∈ memberOver σ s lo hi ∧ e.2 = y}
  interior_critical : ∀ (i : Fin n) (y : Fin n → ℝ),
    interior ((fun e : Canon.Bordism.Ambient n => e.2 i) ''
      {e | e ∈ memberOver σ s lo hi ∧ (∀ j, i < j → e.2 j = y j) ∧
        ¬ SurjectsOntoTimesFrom (verticalTangent σ.total (e, s)) i}) = ∅

/-- Thinness over a box gives thinness over a smaller one. -/
theorem IsThinOver.mono {σ : BordismFamily n m k a.len} {s : TopologicalSimplex a.len}
    {lo hi lo' hi' : Fin n → ℝ} (h : IsThinOver σ s lo hi) (hlo : lo ≤ lo') (hhi : hi' ≤ hi) :
    IsThinOver σ s lo' hi' := by
  have hsub : memberOver σ s lo' hi' ⊆ memberOver σ s lo hi := fun e he =>
    ⟨he.1, hlo.trans he.2.1, he.2.2.trans hhi⟩
  refine ⟨fun y t ht => h.isTotallyDisconnected y t fun e he => ⟨hsub (ht he).1, (ht he).2⟩,
    fun i y => subset_empty_iff.1 ?_⟩
  rw [← h.interior_critical i y]
  exact interior_mono (image_mono fun e he => ⟨hsub he.1, he.2⟩)

end CobordismLow.Generic
