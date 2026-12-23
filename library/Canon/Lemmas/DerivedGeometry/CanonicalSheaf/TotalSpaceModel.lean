import Canon.Lemmas.AlgebraicGeometry.SymmetricAlgebra
import Canon.Lemmas.DerivedGeometry.BaseChange.ResolvedPushout
import Canon.Lemmas.DerivedGeometry.DG.LevelZeroHomology
import Canon.Lemmas.DerivedGeometry.DGModule.ModuleNerve
import Canon.Lemmas.LanglandsTheory.RankOne.CyclicPicard.Ring

/-!
# Semifree models of total spaces of line bundles

There is a line bundle no power of which is trivial, and its total space has a semifree model.  The
homology of a module over the model that is pulled back from the ground ring is so at level zero of
the forms.

## Main results

* `DerivedGeometry.exists_totalSpaceModel`
* `DerivedGeometry.nonempty_levelZero_equiv_tensor`
-/

open CategoryTheory Opposite Simplicial
open scoped TensorProduct

universe u

noncomputable section

namespace DerivedGeometry

/-- The total space of a line bundle of infinite order has a semifree model. -/
theorem exists_totalSpaceModel :
    ∃ (k : Type) (_ : CommRing k) (_ : Algebra ℚ k) (g : CommRing.Pic k)
      (R : {R : CommDGAlgCat.{0} k // IsSemifree R}), (∀ n : ℤ, g ^ n = 1 → n = 0) ∧
        (∀ m : ℤ, m ≠ 0 → (DGModule.self R.1.obj).HomologyVanishes m) ∧
          Nonempty (SymmetricAlgebra k g ≃ₐ[k] R.1.zeroHomology) := by
  have key : ∀ (k : Type) [CommRing k] [Algebra ℚ k] (g : CommRing.Pic k),
      ∃ R : {R : CommDGAlgCat.{0} k // IsSemifree R},
        (∀ m : ℤ, m ≠ 0 → (DGModule.self R.1.obj).HomologyVanishes m) ∧
          Nonempty (SymmetricAlgebra k g ≃ₐ[k] R.1.zeroHomology) := fun k _ _ g =>
    let B := CommAlgCat.of k (SymmetricAlgebra k g)
    ⟨resolvedObj k B, fun m hm x hx => mem_homogeneousBoundaries_resolvedObj B hm ⟨x, hx⟩,
      ⟨(AlgEquiv.ofBijective (resolvedZeroProj B) (bijective_resolvedZeroProj B)).symm⟩⟩
  obtain ⟨g, -, hg⟩ := LanglandsTheory.RankOne.CyclicPicard.exists_generator_pic
  obtain ⟨R, hR, he⟩ := key LanglandsTheory.RankOne.CyclicPicard.GluedPlanes g
  exact ⟨_, _, inferInstance, g, R, hg, hR, he⟩

variable {k : Type u} [CommRing k]

/-- The homology algebra of degree zero is that at level zero of the forms. -/
def levelZeroAlgEquiv (A : CommDGAlgCat.{u} k) :
    A.zeroHomology ≃ₐ[k] ((tensorForms A).obj (op ⦋0⦌)).zeroHomology :=
  AlgEquiv.ofBijective _ (zeroHomologyMap_constIncl_bijective A)

/-- If the homology of a module is pulled back from the ground ring, then so it is at level zero of
the forms. -/
theorem nonempty_levelZero_equiv_tensor {A : CommDGAlgCat.{u} k} {N : SemifreeModule A.obj}
    {n : ℤ} {M : Type u} [AddCommGroup M] [Module k M]
    (η : N.toDGModule.homology n ≃ₗ[A.zeroHomology] A.zeroHomology ⊗[k] M) :
    Nonempty ((N.baseChange ((constIncl A).app (op ⦋0⦌)).hom).toDGModule.homology n
      ≃ₗ[((tensorForms A).obj (op ⦋0⦌)).zeroHomology]
        ((tensorForms A).obj (op ⦋0⦌)).zeroHomology ⊗[k] M) := by
  let ρ := levelZeroAlgEquiv A
  let l := DGModule.homologyMapAlong ((constIncl A).app (op ⦋0⦌))
    (DGModule.toBaseChangeHom ((constIncl A).app (op ⦋0⦌)).hom N) n
  let E := AddEquiv.ofBijective l.toAddMonoidHom
    (SemifreePair.homologyMapAlong_toLevel_bijective N n)
  let t := TensorProduct.congr ρ.toLinearEquiv (LinearEquiv.refl k M)
  have ht : ∀ s z, t (s • z) = ρ s • t z := fun s z => by
    induction z with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | tmul a m => exact congrArg (· ⊗ₜ[k] m) (map_mul ρ s a)
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  refine ⟨LinearEquiv.ofBijective
    { toFun := fun c => t (η (E.symm c))
      map_add' := fun x y => by rw [map_add, map_add, map_add]
      map_smul' := fun r c => ?_ } (t.bijective.comp (η.bijective.comp E.symm.bijective))⟩
  obtain ⟨s, rfl⟩ := ρ.surjective r
  obtain ⟨x, rfl⟩ := E.surjective c
  have h : ρ s • E x = E (s • x) := (l.map_smulₛₗ s x).symm
  rw [h, E.symm_apply_apply, E.symm_apply_apply, map_smul, ht]
  rfl

end DerivedGeometry

end
