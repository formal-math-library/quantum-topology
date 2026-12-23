/-
The existence of the first Pontryagin class of a real vector bundle over a compact space.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ComplexChern
import Canon.FurtherNotions.PontryaginClass

/-!
# The existence of the first Pontryagin class

## Main results

* `ComparisonTheorems.FramingNumber.existsUnique_isFirstPontryaginClass`: a real vector bundle over a
  compact space has exactly one first Pontryagin class.
-/

open AlgebraicTopology Bundle

namespace ComparisonTheorems.FramingNumber

attribute [local instance] ringHomIsometric_algebraMap finiteDimensional_complexified

/-- **A real vector bundle over a compact space has exactly one first Pontryagin class.** -/
theorem existsUnique_isFirstPontryaginClass {B : Type} [TopologicalSpace B] [CompactSpace B]
    [Nonempty B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {E : B → Type} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] :
    ∃! p, IsFirstPontryaginClass F E p := by
  obtain ⟨c, hc, huniq⟩ := existsUnique_isChernClass_complexified F E 2
  exact ⟨-c, show IsChernClass _ _ 2 (- -c) by rwa [neg_neg],
    fun p hp => neg_eq_iff_eq_neg.1 (huniq _ hp)⟩

end ComparisonTheorems.FramingNumber
