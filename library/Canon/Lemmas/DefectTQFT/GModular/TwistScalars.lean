/-
The Gauss sums of a ribbon crossed fusion category in terms of the scalars of its twist.
-/
import Canon.DefectTQFT.HQFT.SurgeryInvariant
import Canon.Lemmas.DefectTQFT.GModular.Anomaly

/-!
# The Gauss sums of a ribbon crossed fusion category

The twist of a simple object `i` of degree `1` of a `G`-ribbon `G`-fusion category is an invertible
multiple `ν_i` of the identity, and the sums `Δ₊` and `Δ₋` are the sums of `ν_i (dim i)²` and of
`ν_i⁻¹ (dim i)²`.

## Main results

* `DefectTQFT.neutralGaussSum_eq_sum_twistScalar`: the formula, for given scalars.
* `DefectTQFT.exists_twistScalar`: the scalars exist and are invertible.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w w' v u

namespace DefectTQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] {S : BraidedGCrossed k G C}

omit [MonoidalLinear k C] in
/-- The twist of a simple object of degree `1`, followed by the unit isomorphism of the action, is
an invertible multiple of the identity. -/
theorem exists_twistScalar {n : ℕ} {I : Fin n → C} (hI : S.grading.IsRepresentativeSimples k 1 I) :
    ∃ ν : Fin n → kˣ, ∀ i, S.crossedTwist 1 (I i) (hI.mem i) ≫ S.action.unitIso.hom.app (I i) =
      (ν i : k) • 𝟙 (I i) :=
  ⟨fun i => Units.mk0 _ (GModular.neutralTwistScalar_spec (hI.mem i) (hI.end_scalar i)).2.2,
    fun i => (endScalar_smul_id_eq (hI.end_scalar i) _).symm⟩

/-- **The Gauss sums of a `G`-ribbon `G`-fusion category are the sums of `ν_i^{±1} (dim i)²`**,
where `ν_i` is the scalar by which the twist acts on the simple object `i` of degree `1`: the scalar
itself for `Δ₊`, which is the value `true`, and its inverse for `Δ₋`. -/
theorem neutralGaussSum_eq_sum_twistScalar (hF : S.grading.IsGFusion k) (hS : S.IsGRibbon) {n : ℕ}
    {I : Fin n → C} (hI : S.grading.IsRepresentativeSimples k 1 I) (ν : Fin n → kˣ)
    (hν : ∀ i, S.crossedTwist 1 (I i) (hI.mem i) ≫ S.action.unitIso.hom.app (I i) =
      (ν i : k) • 𝟙 (I i)) (positive : Bool) :
    neutralGaussSum S I hI.mem positive =
      ∑ i, ((bif positive then ν i else (ν i)⁻¹ : kˣ) : k) *
        PivotalCategoryB.scalarDim k (I i) ^ 2 := by
  have := hS.isSpherical
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : GModular.neutralTwistScalar S (I i) (hI.mem i) = ν i :=
    (congrArg (endScalar k) (hν i)).trans
      (endScalar_smul_id k (id_ne_zero_of_bijective_algebraMap (hI.end_scalar i)) _)
  cases positive
  · rw [cond_false, cond_false, Units.val_inv_eq_inv_val, ← h,
      GModular.scalarTrace_trivialBraiding_self_inv hF.unit_end _ (hI.end_scalar i)]
    ring
  · rw [cond_true, cond_true, ← h,
      GModular.scalarTrace_trivialBraiding_self hF.unit_end _ (hI.end_scalar i)]
    ring

end DefectTQFT
