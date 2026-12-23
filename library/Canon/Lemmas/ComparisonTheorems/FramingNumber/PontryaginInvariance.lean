/-
The first Pontryagin class is unique and natural.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ComplexChern
import Canon.FurtherNotions.PontryaginClass

/-!
# Uniqueness and naturality of the first Pontryagin class

A map of real vector bundles that is an isomorphism on every fibre induces such a map of the
complexifications.  So the first Pontryagin class is natural.

## Main results

* `ComparisonTheorems.FramingNumber.IsFirstPontryaginClass.unique`: uniqueness.
* `ComparisonTheorems.FramingNumber.IsFirstPontryaginClass.eq_map`: naturality.
* `ComparisonTheorems.FramingNumber.IsFirstPontryaginClass.map`: the classes of isomorphic bundles.
-/

open AlgebraicTopology Bundle Module

noncomputable section

namespace ComparisonTheorems.FramingNumber

attribute [local instance] ringHomIsometric_algebraMap finiteDimensional_complexified

section Class

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : B → Type} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- A real vector bundle has at most one first Pontryagin class. -/
theorem IsFirstPontryaginClass.unique {p p' : singularCohomologyB ℤ B ℤ 4}
    (h : IsFirstPontryaginClass F E p) (h' : IsFirstPontryaginClass F E p') : p = p' :=
  neg_injective (IsChernClass.unique h h')

variable {B' : Type} [TopologicalSpace B'] {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [FiniteDimensional ℝ F'] {E' : B' → Type} [∀ b, AddCommGroup (E' b)] [∀ b, Module ℝ (E' b)]
  [∀ b, TopologicalSpace (E' b)] [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E']
  [VectorBundle ℝ F' E'] (Φ : BundleMap ℝ F E F' E')

/-- **Naturality of the first Pontryagin class**: a map of bundles of the same rank that is an
isomorphism on the fibres pulls the class of the second back to that of the first. -/
theorem IsFirstPontryaginClass.eq_map (hF : finrank ℝ F = finrank ℝ F')
    {p : singularCohomologyB ℤ B ℤ 4} {p' : singularCohomologyB ℤ B' ℤ 4}
    (h : IsFirstPontryaginClass F E p) (h' : IsFirstPontryaginClass F' E' p') :
    p = singularCohomologyB.map ℤ ℤ 4 (BundleMap.base Φ) p' := by
  have e := IsChernClass.eq_map_complexified Φ hF h h'
  exact neg_injective (e.trans (map_neg (singularCohomologyB.map ℤ ℤ 4 (BundleMap.base Φ)) p'))

/-- **The first Pontryagin classes of isomorphic bundles correspond.** -/
theorem IsFirstPontryaginClass.map (hΦ : IsHomeomorph Φ.baseMap) (hF : finrank ℝ F = finrank ℝ F')
    {p : singularCohomologyB ℤ B' ℤ 4} (h : IsFirstPontryaginClass F' E' p) :
    IsFirstPontryaginClass F E (singularCohomologyB.map ℤ ℤ 4 (BundleMap.base Φ) p) := by
  have e := IsChernClass.map (F := Complexified F) (V := fun b => Complexified (E b))
    (BundleMap.complexified Φ) hΦ
    ((finrank_complexified F).trans (hF.trans (finrank_complexified F').symm)) h
  rw [IsFirstPontryaginClass, ← map_neg]
  exact e

end Class

end ComparisonTheorems.FramingNumber
