import Canon.Lemmas.AlgebraicGeometry.SymmetricAlgebra
import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.ShiftedAffineSpace
import Canon.Lemmas.DerivedGeometry.DGModule.ModuleNerve

/-!
# Canonical sheaves on total spaces of line bundles

The spectrum of the symmetric algebra of an invertible module `M` is the total space of a line
bundle.  Its canonical sheaf is the pullback of `M`.

## Main results

* `DerivedGeometry.Prestack.exists_isCanonicalSheafInDegree_totalSpace`
* `DerivedGeometry.Prestack.isCanonicalSheafInDegree_freeSheaf_totalSpace_iff`
-/

open CategoryTheory Simplicial SSet
open scoped TensorProduct

universe u

noncomputable section

namespace DerivedGeometry

/-- The one-forms on the total space of `M` are the pullback of `M`. -/
def oneFormsEquiv {k A M : Type u} [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup M]
    [Module k M] (e : SymmetricAlgebra k M ≃ₐ[k] A) : canonicalModule k A 1 ≃ₗ[A] A ⊗[k] M :=
  (exteriorPower.oneEquiv A Ω[A⁄k]).trans (SymmetricAlgebra.differentialsEquivOfAlgEquiv e)

namespace Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {M : Type u} [AddCommGroup M] [Module k M]
  [Module.Invertible k M] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {n : ℤ}
  (hR : ∀ m : ℤ, m ≠ 0 → (DGModule.self R.1.obj).HomologyVanishes m)
  (e : SymmetricAlgebra k M ≃ₐ[k] R.1.zeroHomology)

include hR e

/-- **Total spaces of line bundles** are smooth of dimension one. -/
theorem isSmoothOfDimension_totalSpace :
    IsSmoothOfDimension (Spec ((toAnimated k).app _ (algebraVertex R))) 1 :=
  isSmoothOfDimension_spec_iff.2 ⟨hR, AlgebraicGeometry.smoothOfRelativeDimension_spec_of_algEquiv e
    (AlgebraicGeometry.smoothOfRelativeDimension_spec_symmetricAlgebra k M)⟩

/-- **The canonical sheaf of the total space of a line bundle** is the pullback of the bundle. -/
theorem exists_isCanonicalSheafInDegree_totalSpace (n : ℤ) :
    ∃ F N, IsCanonicalSheafInDegree (Spec ((toAnimated k).app _ (algebraVertex R))) 1 n F ∧
      valueTuple _ F (Spec.dgIdentityPoint (algebraVertex R)) = oneTuple R N ∧
        Nonempty (N.toDGModule.homology n ≃ₗ[R.1.zeroHomology] R.1.zeroHomology ⊗[k] M) := by
  have hc := SatakeTheory.AnimatedEquivalence.isStronglyInitial_dgIdentityPoint (algebraVertex R)
  obtain ⟨F, hF⟩ := exists_isCanonicalSheafInDegree
    (c := ⟨_, AffineOpenPoints.isAffineOpenPoint_identityPoint _⟩) hc
    (isSmoothOfDimension_totalSpace hR e) n
  obtain ⟨N, hN⟩ := exists_pairAt_eq (y := Spec.dgIdentityPoint (algebraVertex R)) rfl F
  obtain ⟨-, -, θ⟩ := (isCanonicalSheafInDegree_iff_of_pairAt_eq
    (c := ⟨_, AffineOpenPoints.isAffineOpenPoint_identityPoint _⟩) hc hN).1 hF
  have hF' : valueTuple _ F (Spec.dgIdentityPoint (algebraVertex R)) = oneTuple R N :=
    (valueTuple_eq_tuple_pairAt F _).trans (congrArg SemifreePair.tuple hN)
  exact ⟨F, N, hF, hF', θ.map fun θ => θ.trans (oneFormsEquiv e)⟩

/-- A shift of the structure sheaf is canonical on the total space of a line bundle only if the
bundle is trivial. -/
theorem isCanonicalSheafInDegree_freeSheaf_totalSpace_iff [Nontrivial k] {l : ℤ} :
    IsCanonicalSheafInDegree (Spec ((toAnimated k).app _ (algebraVertex R))) 1 n (freeSheaf _ l) ↔
      n = l ∧ Nonempty (k ≃ₗ[k] M) := by
  have : Nontrivial (SymmetricAlgebra k M) :=
    (SymmetricAlgebra.algebraMap_leftInverse (R := k) M).injective.nontrivial
  have : Nontrivial R.1.zeroHomology := e.symm.toEquiv.nontrivial
  refine isCanonicalSheafInDegree_freeSheaf_iff.trans (and_congr_right fun _ =>
    (and_iff_right (isSmoothOfDimension_totalSpace hR e)).trans
      (Iff.trans ?_ (SymmetricAlgebra.nonempty_linearEquiv_tensor_iff e)))
  let i := TensorProduct.AlgebraTensorModule.rid k R.1.zeroHomology R.1.zeroHomology
  exact ⟨fun ⟨θ⟩ => ⟨i.trans (θ.trans (oneFormsEquiv e))⟩,
    fun ⟨θ⟩ => ⟨i.symm.trans (θ.trans (oneFormsEquiv e).symm)⟩⟩

end Prestack

end DerivedGeometry

end
