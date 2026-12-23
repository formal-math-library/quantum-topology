/-
Decorated cobordisms with a given collar.
-/
import Canon.Khovanov.Mutation.Embedded
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.CollarShearModel

/-!
# Decorated cobordisms with a given collar

Every decorated cobordism between two curves is isotopic to one that agrees with a given one near
the boundary of the solid cylinder.

## Main results

* `ComparisonTheorems.WehrliEmbedded.DecoratedCobordism.exists_isotopic_eq_off`
-/

open Set Metric BarNatan.CylinderCobordism

namespace ComparisonTheorems.WehrliEmbedded.DecoratedCobordism

variable {P O₁ O₂ : Set ℂ}

/-- **Decorated cobordisms with a given collar.**  Every decorated cobordism is isotopic to one that
agrees with the decorated cobordism `X₀` outside a compact subset of the open cylinder. -/
theorem exists_isotopic_eq_off (X X₀ : DecoratedCobordism P O₁ O₂) :
    ∃ (Y : DecoratedCobordism P O₁ O₂) (K : Set (ℂ × ℝ)), X.Isotopic Y ∧ IsCompact K ∧
      K ⊆ interior solidCylinder ∧
        ∀ q ∉ K, (q ∈ Y.surface ↔ q ∈ X₀.surface) ∧ (q ∈ Y.dots ↔ q ∈ X₀.dots) := by
  have hD : ∀ q ∈ X.dots, q ∈ interior solidCylinder := fun q hq => (X.dots_subset hq).2
  obtain ⟨a, ha, hslow, ⟨η, hη, hfix⟩, ⟨r, hDr, hr⟩, hcob, hvert, K, hK, hKi, hKX⟩ :=
    exists_rotate_collar X.isCobordism X.isVertical X₀.isCobordism X₀.isVertical X.finite_dots
      fun q hq => by
        have := hD q hq
        rw [interior_solidCylinder] at this
        exact mem_ball_zero_iff.1 this.1
  have hdots : ∀ q ∈ X.dots, rotate a q = q := fun q hq => rotate_eq_self (hr q (hDr q hq).le)
  have himg : rotate a '' X.dots = X.dots := (image_congr hdots).trans (image_id' _)
  refine ⟨⟨rotate a '' X.surface, X.dots, hcob, hvert, X.finite_dots, fun q hq =>
    ⟨⟨q, X.dots_subset_surface hq, hdots q hq⟩, hD q hq⟩⟩, K ∪ (X.dots ∪ X₀.dots),
    isotopic_of_bijOn (contDiff_rotate ha).continuous.continuousOn (bijOn_rotate hslow)
      (fun q hq hq' => rotate_eq_self (hfix q hq (hq'.imp_right (Or.imp (fun h => h.trans_lt hη)
        fun h => by linarith)))) rfl himg,
    hK.union (X.finite_dots.union X₀.finite_dots).isCompact,
    union_subset hKi (union_subset hD fun q hq => (X₀.dots_subset hq).2), fun q hq => ?_⟩
  rw [mem_union, mem_union, not_or, not_or] at hq
  exact ⟨hKX q hq.1, iff_of_false hq.2.1 hq.2.2⟩

end ComparisonTheorems.WehrliEmbedded.DecoratedCobordism
