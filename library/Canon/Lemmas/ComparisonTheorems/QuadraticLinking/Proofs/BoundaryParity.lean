/-
The first Chern class of a four-manifold with boundary is characteristic.
-/
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.Unique
import Canon.Lemmas.FloerAnalysis.SpinCFour.RestrictionExists
import Canon.Lemmas.Manifold.HomologyIntersectionForm
import Canon.Lemmas.Manifold.Orientation.BoundaryOrientation
import Canon.Lemmas.NegativeDefiniteFilling.Proofs.PositiveFrame
import Canon.Lemmas.RelativeCohomology.CupOrder

/-!
# The first Chern class of a four-manifold with boundary

The value of the first Chern class of a `Spin^c` structure on a class of the second homology has the
parity of the self-intersection of this class.  This is read from the quadratic linking form of the
boundary: its values do not depend on the cocycles of a filling.

## Main results

* `ComparisonTheorems.QuadraticLinking.even_self_sub_chernClass_of_boundary`: the parity for cocycles.
* `ComparisonTheorems.QuadraticLinking.even_chernClass_sub_intersectionForm`: the parity for classes.
-/

open scoped Manifold ContDiff
open Set FloerAnalysis AlgebraicTopology

noncomputable section

namespace ComparisonTheorems.QuadraticLinking

/-- An integral relative cocycle, read with complex values. -/
theorem intCast_mem_relativeCocycles_complex {X : Type} [TopologicalSpace X] {S : Set X}
    {α : singularCochain X ℤ 2} (hα : α ∈ relativeCocycles ℤ X ℤ S 2) :
    (fun σ => (α σ : ℂ)) ∈ relativeCocycles ℂ X ℂ S 2 := by
  refine ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_,
    mem_singularCocycles_iff.2 (funext fun σ => ?_)⟩
  · rw [mem_relativeCochains_iff_forall.1 hα.1 σ hσ, Int.cast_zero]
  · have h := congrFun (mem_singularCocycles_iff.1 hα.2) σ
    simp only [singularCoboundary_apply_eq_sum] at h ⊢
    simpa using congrArg (Int.cast : ℤ → ℂ) h

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
  {oX : Manifold.Orientation (𝓡∂ 4) X}

/-- **The first Chern class is characteristic**, for cocycles of a four-manifold with boundary. -/
theorem even_self_sub_chernClass_of_boundary (hX : ((𝓡∂ 4).boundary X).Nonempty)
    (S : AlmostComplexPair oX) {c : relativeCocycles ℤ X ℤ (∅ : Set X) 2}
    (hc : S.IsChernClass (Submodule.Quotient.mk c))
    (n : relativeCocycles ℤ X ℤ ((𝓡∂ 4).boundary X) 2) {z : singularChain X (2 + 2)}
    (hz : Manifold.IsFundamentalCycle oX z) :
    Even (Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 n.1 n.1) z -
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 n.1 c.1) z) := by
  obtain ⟨cX, hrX, _⟩ := Manifold.BoundaryChart.boundaryManifold 4 X
  obtain ⟨o, ho⟩ := Manifold.Orientation.exists_isBoundary_subtypeVal (m := 3) hrX oX
  have : Nonempty ((𝓡∂ 4).boundary X) := hX.to_subtype
  have hcl : IsClosed ((𝓡∂ 4).boundary X) :=
    ModelWithCorners.isClosed_boundary (I := 𝓡∂ 4) (M := X) (n := ∞) (by simp)
  have : CompactSpace ((𝓡∂ 4).boundary X) := isCompact_iff_compactSpace.1 hcl.isCompact
  let j : C((𝓡∂ 4).boundary X, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hj : IsBoundaryPiece j := ⟨Manifold.BoundaryChart.contMDiff_subtypeVal cX hrX,
    hcl.isClosedEmbedding_subtypeVal, ho.2.2.2.1, fun y => y.2⟩
  obtain ⟨τ, hτ⟩ := hj.exists_restrictsTo (oY := -o) S.spinC
  obtain ⟨e, he⟩ := exists_isPositiveFrame { carrier := (𝓡∂ 4).boundary X, orientation := o }
  obtain ⟨x, hx⟩ := CGP.IsQuadraticLinkingValue.exists_isPoincareDual finrank_euclideanSpace_fin o
    (0 : singularCohomologyB ℤ ((𝓡∂ 4).boundary X) (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) 1)
  have key : ∀ y : relativeCocycles ℂ X ℂ ((𝓡∂ 4).boundary X) 2, (∀ s, ∃ m : ℤ, y.1 s = m) →
      IsLinkingValue o τ x ((-(1 / 2) * (intersection z y.1 y.1 -
        intersection z y.1 fun s => (c.1 s : ℂ)) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) :=
    fun y hy => ⟨X, _, ‹_›, ‹_›, _, ‹_›, oX, z, j, S, c, 0, y, hz, ho, hτ, hc, hx,
      ⟨0, 0, map_zero _, Submodule.Quotient.mk_zero _, fun s => by
        obtain ⟨m, hm⟩ := hy s
        rw [map_zero, hm]
        exact ((QuotientAddGroup.eq_zero_iff _).2
          (AddSubgroup.mem_zmultiples_iff.2 ⟨m, by simp⟩)).symm⟩, rfl⟩
  have h1 := (key ⟨_, intCast_mem_relativeCocycles_complex n.2⟩ fun s => ⟨_, rfl⟩).unique he
    (key 0 fun s => ⟨0, by simp⟩)
  have h2 : intersection z (0 : relativeCocycles ℂ X ℂ ((𝓡∂ 4).boundary X) 2).1
      (0 : relativeCocycles ℂ X ℂ ((𝓡∂ 4).boundary X) 2).1 -
      intersection z (0 : relativeCocycles ℂ X ℂ ((𝓡∂ 4).boundary X) 2).1
        (fun s => (c.1 s : ℂ)) = 0 := by
    simp [intersection]
  rw [h2, mul_zero] at h1
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1
    ((QuotientAddGroup.eq_zero_iff _).1 (h1.trans (QuotientAddGroup.mk_zero _)))
  have h3 (φ : singularCochain X ℤ 2) : intersection z (fun σ => (n.1 σ : ℂ)) (fun σ => (φ σ : ℂ)) =
      ((Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 n.1 φ) z : ℤ) : ℂ) := by
    simp only [intersection, Finsupp.linearCombination_apply, Finsupp.sum, zsmul_eq_mul,
      smul_eq_mul, Int.cast_sum, Int.cast_mul]
    exact Finset.sum_congr rfl fun σ _ => congrArg _ (Int.cast_mul _ _).symm
  simp only [h3, zsmul_one] at hm
  refine ⟨-m, ?_⟩
  have h4 : (((Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 n.1 n.1) z -
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 n.1 c.1) z : ℤ)) : ℂ) =
      ((-m + -m : ℤ) : ℂ) := by
    push_cast
    linear_combination 2 * hm
  exact_mod_cast h4

/-- **The first Chern class is characteristic**: its value on a class of the second homology of a
four-manifold with boundary has the parity of the self-intersection of the class. -/
theorem even_chernClass_sub_intersectionForm (hX : ((𝓡∂ 4).boundary X).Nonempty)
    (S : AlmostComplexPair oX) {c : relativeCocycles ℤ X ℤ (∅ : Set X) 2}
    (hc : S.IsChernClass (Submodule.Quotient.mk c)) {Q : LinearMap.BilinForm ℤ _}
    (hQ : Manifold.IsHomologyIntersectionForm (k := 2) oX Q) (x) :
    Even (singularCocycleEval ℤ 2 ⟨c.1, c.2.2⟩ x - Q x x) := by
  obtain ⟨⟨μ, hμ, hcap⟩, hval⟩ := hQ
  obtain ⟨α, hα⟩ := hcap x
  rw [hval μ α α x x hμ hα hα, ← hα.eq_singularCocycleEval ⟨c.1, c.2.2⟩,
    linearCombination_cochainCup_comm hμ.2.1 α.2 (mem_singularCocycles_iff.1 c.2.2),
    ← even_neg, neg_sub]
  exact even_self_sub_chernClass_of_boundary hX S hc α hμ

end ComparisonTheorems.QuadraticLinking
