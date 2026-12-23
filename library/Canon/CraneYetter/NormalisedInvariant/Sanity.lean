/-
Tests for the normalised Crane–Yetter invariant.
-/
import Canon.CraneYetter.Invariant.Sanity
import Canon.CraneYetter.NormalisedInvariant
import Canon.Lemmas.CraneYetter.SphereTrivialValue

/-!
# Tests for the normalised Crane–Yetter invariant

The four-sphere has the value `1` and no other for trivially braided `ℤ/2`-graded vector spaces,
whose state sum there is `2` and whose dimension is `2`; the invariant exists only for
pre-modular categories of non-zero dimension and closed four-manifolds; multiplied back by
`N ^ (χ - 1)` it is a state sum.
-/

namespace CraneYetter

universe w v u w'

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG
open groupCohomology groupCohomology.mulAbelianCocycles₃
open scoped Manifold

/-- Value. For trivially braided `ℤ/2`-graded vector spaces the four-sphere has the normalised
invariant `1` and no other: `2 * 2 ^ (1 - 2)`. -/
theorem isNormalisedInvariant_sphere_iff (z : ℂ) :
    IsNormalisedInvariant ℂ (twist (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1) (Manifold.sphereOrientation 4) z ↔
      z = 1 := by
  have hN : premodularDim ℂ (twist (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)) = 2 := by
    rw [premodularDim_twist, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.cast_ofNat]
  constructor
  · rintro ⟨T, y, -, hy, rfl⟩
    rw [hy.eq_two_of_sphere_four, hN, AlgebraicTopology.eulerCharacteristic_sphere_four]
    norm_num
  · rintro rfl
    obtain ⟨y, hy⟩ := exists_isStateSum_sphereTriangulation_four (k := ℂ)
    refine ⟨_, y, isOfClass_one_sphereTriangulation_four, hy, ?_⟩
    rw [hy.eq_two_of_sphere_four, hN, AlgebraicTopology.eulerCharacteristic_sphere_four]
    norm_num

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- Fails. Euclidean 4-space, which is not compact, has no normalised invariant. -/
theorem not_isNormalisedInvariant_euclideanSpace
    (o : Manifold.Orientation (𝓡 4) (EuclideanSpace ℝ (Fin 4))) (z : k) :
    ¬ IsNormalisedInvariant k θ (EuclideanSpace ℝ (Fin 4)) o z :=
  fun ⟨T, _, _, hy, _⟩ => not_isStateSum_euclideanSpace o T hy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type w'} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {z : k}

/-- Fails. A category of dimension zero has no normalised invariant, and a category with one
is pre-modular. -/
theorem IsNormalisedInvariant.isPremodular_and_premodularDim_ne_zero
    (h : IsNormalisedInvariant k θ M o z) : IsPremodular k θ ∧ premodularDim k θ ≠ 0 :=
  let ⟨_, _, _, hy, _⟩ := h
  ⟨hy.isPremodular, hy.premodularDim_ne_zero⟩

/-- Property. Multiplied by `N ^ (χ - 1)` the invariant is a state sum of a triangulation of
class `C¹`. -/
theorem IsNormalisedInvariant.exists_isStateSum (h : IsNormalisedInvariant k θ M o z) :
    ∃ T : TriangulationB M, T.IsOfClass I 1 ∧ IsStateSum k θ M o T
      (z * premodularDim k θ ^ (AlgebraicTopology.eulerCharacteristic M - 1)) := by
  obtain ⟨T, y, hT, hy, rfl⟩ := h
  refine ⟨T, hT, ?_⟩
  rwa [mul_assoc, ← zpow_add₀ hy.premodularDim_ne_zero, sub_add_sub_cancel, sub_self, zpow_zero,
    mul_one]

end CraneYetter
