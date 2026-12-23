import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Good
import Canon.InfinityCat.CompositeAlgebra

/-!
# Composite algebras along trivial fibrations

For a trivial fibration `φ : C' ⟶ C`, an algebra of shape `I` for `φ ≫ p` is composite exactly
when its composite with `φ` is a composite algebra for `p`.

## Main results

* `InfinityCat.forall_hasGoodRelativeTensorProducts_comp_iff_of_rlp`
* `InfinityCat.DeltaAlg.isComposite_comp_iff_of_rlp`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {n : ℕ} {C C' : SSet.{u}} {φ : C' ⟶ C}
  (hφ : (MorphismProperty.monomorphisms SSet.{u}).rlp φ) (p : C ⟶ NDelta.{u} n)
include hφ

/-- Goodness in every direction corresponds along a trivial fibration. -/
theorem forall_hasGoodRelativeTensorProducts_comp_iff_of_rlp :
    (∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal (φ ≫ p) k r → HasGoodRelativeTensorProducts r) ↔
    ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r := by
  refine ⟨fun h k D r hr => ?_, fun h k D r hr => ?_⟩
  · obtain ⟨D', ψ, hψ, hr'⟩ := hr.exists_lift_of_rlp hφ
    exact (hasGoodRelativeTensorProducts_comp_iff_of_rlp hψ).1 (h k D' _ hr')
  · obtain ⟨E, r₀, ψ, hψ, rfl, hr₀⟩ := hr.exists_push_of_rlp hφ
    exact (hasGoodRelativeTensorProducts_comp_iff_of_rlp hψ).2 (h k E r₀ hr₀)

/-- Composite algebras for `φ ≫ p` are the lifts of composite algebras for `p`. -/
theorem DeltaAlg.isComposite_comp_iff_of_rlp (I : Fin n → SimplexCategory)
    (M : NDelta.over.{u} I ⟶ C') :
    DeltaAlg.IsComposite (φ ≫ p) I M ↔ DeltaAlg.IsComposite p I (M ≫ φ) := by
  exact and_congr (isDeltaMonoidal_comp_iff_of_rlp hφ p)
    (and_congr (forall_hasGoodRelativeTensorProducts_comp_iff_of_rlp hφ p)
      (and_congr (isDeltaAlg_comp_iff_of_rlp hφ p _ M)
        (forall_congr' fun ξ => exists_composite_comp_iff_of_rlp hφ p I M ξ)))


end InfinityCat
