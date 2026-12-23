/-
The invariant `Z` of a gluing along a surface without points.
-/
import Canon.Lemmas.AlgebraicTopology.PullbackOn
import Canon.Lemmas.CGP.EmptyGluingRight
import Canon.Lemmas.CGP.GluingDiffeomorphic
import Canon.Lemmas.CGP.ValueDisjointUnion

/-!
# `Z` of a gluing along a surface without points

A gluing of two decorated cobordisms along a surface without points is their disjoint union, with
no correction of the weights, so the product of values on the two is a value on it.

## Main results

* `CGP.DecoratedCobordism.IsGluing.isValue_mul`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r]

namespace DecoratedCobordism

variable {E E' E'' : DecoratedSurface r} [IsEmpty E'.surface.carrier]

/-- **`Z` is multiplicative for gluings along a surface without points.** -/
theorem IsGluing.isValue_mul {M₁ : DecoratedCobordism E E'} {M₂ : DecoratedCobordism E' E''}
    {X : DecoratedCobordism E E''} (h : M₁.IsGluing M₂ X) {v₁ v₂ : ℂ} (h₁ : M₁.IsValue v₁)
    (h₂ : M₂.IsValue v₂) : X.IsValue (v₁ * v₂) := by
  have := subsingleton_singularCohomology_surface E'
  obtain ⟨j₁, j₂, hg, hs, hf, hf2, ⟨c, hc₁, hc₂, hc⟩, β, -, hw⟩ := h
  have hout : ∀ w : M₁.toBordismB.carrier,
      w ∉ M₁.toBordismB.outCollar '' {p | p.1.1 0 = 0} := by
    rintro w ⟨⟨t, y⟩, -, -⟩
    exact isEmptyElim y
  have hin : ∀ w : M₂.toBordismB.carrier,
      w ∉ M₂.toBordismB.inCollar '' {p | p.1.1 0 = 0} := by
    rintro w ⟨⟨t, y⟩, -, -⟩
    exact isEmptyElim y
  have hf1 : X.graph.figure.1 =
      (M₁.graph.figure.map j₁).1 ∪ (M₂.graph.figure.map j₂).1 := by
    rw [← hf]
    ext z
    exact ⟨fun hz => ⟨hz, fun ⟨y, _⟩ => isEmptyElim y⟩, fun hz => hz.1⟩
  refine IsValue.of_parts hg.injective_left hg.injective_right
    (fun w => hg.isLocalDiffeomorphAt_left w (hout w))
    (fun w => hg.isLocalDiffeomorphAt_right w (hin w))
    (fun w => hg.preservesAt_left w (hout w)) (fun w => hg.preservesAt_right w (hin w))
    (fun x y he => ?_) hg.range_union hf1 hf2 ?_ ?_ ?_ h₁ h₂
  · obtain ⟨z, -⟩ := (hg.eq_iff x y).1 he
    exact isEmptyElim z
  · refine hc₁.of_comp hc (fun _ _ => rfl) hg.continuous_left
      (fun x hx h0 => ?_) ?_
    · rcases hs.subset h0 with ⟨x', hx', e⟩ | ⟨y', -, e⟩
      · exact hx (hg.injective_left e ▸ hx')
      · obtain ⟨z, -⟩ := (hg.eq_iff x y').1 e.symm
        exact isEmptyElim z
    · rintro x (⟨y, hy, e⟩ | ⟨y, -, -⟩)
      · exact Or.inl ⟨y, hy, (hg.apply_inEnd y).symm.trans (congrArg j₁ e)⟩
      · exact isEmptyElim y
  · refine hc₂.of_comp hc (fun _ _ => rfl) hg.continuous_right
      (fun x hx h0 => ?_) ?_
    · rcases hs.subset h0 with ⟨x', -, e⟩ | ⟨y', hy', e⟩
      · obtain ⟨z, -⟩ := (hg.eq_iff x' x).1 e
        exact isEmptyElim z
      · exact hx (hg.injective_right e ▸ hy')
    · rintro x (⟨y, -, -⟩ | ⟨y, hy, e⟩)
      · exact isEmptyElim y
      · exact Or.inr ⟨y, hy, (hg.apply_outEnd y).symm.trans (congrArg j₂ e)⟩
  · rw [hw, LinearMap.BilinForm.maslovIndex_of_subsingleton, sub_zero]

end DecoratedCobordism

end CGP
