/-
The Chern classes of the complexification of a real vector bundle.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ChernRecursion
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ComplexSections

/-!
# The Chern classes of the complexification of a real vector bundle

## Main results

* `ComparisonTheorems.FramingNumber.existsUnique_isChernClass_complexified`: existence and uniqueness over
  a compact space.
* `ComparisonTheorems.FramingNumber.IsChernClass.eq_map_complexified`: naturality.
-/

open AlgebraicTopology Bundle Module

namespace ComparisonTheorems.FramingNumber

attribute [local instance] ringHomIsometric_algebraMap finiteDimensional_complexified

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : B → Type} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle ℝ F E]

variable (F E) in
/-- The complexification of a real vector bundle over a compact space has exactly one Chern class
`c_i` for every `i`. -/
theorem existsUnique_isChernClass_complexified [CompactSpace B] [Nonempty B] (i : ℕ) :
    ∃! c, IsChernClass (Complexified F) (fun b => Complexified (E b)) i c :=
  existsUnique_isChernClass .of_compactSpace i

/-- A map of real vector bundles of the same rank that is an isomorphism on the fibres pulls the
Chern classes of the second complexification back to those of the first. -/
theorem IsChernClass.eq_map_complexified {B' : Type} [TopologicalSpace B'] {F' : Type}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] {E' : B' → Type}
    [∀ b, AddCommGroup (E' b)] [∀ b, Module ℝ (E' b)] [∀ b, TopologicalSpace (E' b)]
    [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E']
    (Φ : BundleMap ℝ F E F' E') (hF : finrank ℝ F = finrank ℝ F') {i : ℕ}
    {c : singularCohomologyB ℤ B ℤ (2 * i)} {c' : singularCohomologyB ℤ B' ℤ (2 * i)}
    (h : IsChernClass (Complexified F) (fun b => Complexified (E b)) i c)
    (h' : IsChernClass (Complexified F') (fun b => Complexified (E' b)) i c') :
    c = singularCohomologyB.map ℤ ℤ (2 * i) (BundleMap.base Φ) c' := by
  have e := IsChernClass.eq_map (BundleMap.complexified Φ)
    ((finrank_complexified F).trans (hF.trans (finrank_complexified F').symm)) h h'
  exact e

end ComparisonTheorems.FramingNumber
