import Canon.Lemmas.DerivedGeometry.EtaleLift.AdjoinUniversal
import Canon.Lemmas.DerivedGeometry.EtaleLift.FlatComposition

/-!
# Polynomials over a dg algebra are faithfully flat

For a commutative dg algebra `A` the map `A → A[x]` is faithfully flat, as it has retractions.  It
changes every homology module that is not zero: the products of its classes with the variables are
new.  So a flat map need not be bijective on the homology of positive degree.

## Main results

* `CommDGAlgCat.isFaithfullyFlatMap_toAdjoinVariables`: faithful flatness.
* `CommDGAlgCat.not_surjective_homologyModuleMap_toAdjoinVariables`: the new classes.
-/

universe u

open CategoryTheory

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] (A : CommDGAlgCat.{u} k) (σ : Type)

/-- **Polynomials over `A` are faithfully flat over it.** -/
theorem isFaithfullyFlatMap_toAdjoinVariables :
    IsFaithfullyFlatMap (toAdjoinVariables A σ) := by
  obtain ⟨h, hh, -⟩ := exists_desc_adjoinVariables (σ := σ) (𝟙 A) fun _ => 0
  have hf := isFlatMap_toAdjoinVariables A σ
  refine ⟨RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.2 ⟨hf.1, fun p =>
    ⟨p.comap (homologyZeroMap h), ?_⟩⟩, hf.2⟩
  rw [← PrimeSpectrum.comap_comp_apply, ← homologyZeroMap_comp, hh]
  refine PrimeSpectrum.ext (Ideal.ext fun c => ?_)
  obtain ⟨c, rfl⟩ := zeroCycleClass_surjective c
  exact Iff.rfl

variable {A σ}

/-- A value of the variables gives a retraction of `A → A[x]`, on homology. -/
theorem homologyModuleMap_of_retraction {h : adjoinVariables A σ ⟶ A}
    (hh : toAdjoinVariables A σ ≫ h = 𝟙 A) {n : ℤ} (c : A.homologyModule n) :
    homologyModuleMap h n (homologyModuleMap (toAdjoinVariables A σ) n c) = c := by
  obtain ⟨z, rfl⟩ := toHomologyModule_surjective n c
  refine Subtype.ext (congrArg (RingCon.mkₐ k A.obj.homologyIdeal.ringCon) (Subtype.ext ?_))
  exact congrArg (fun f : A ⟶ A => f.hom.toAlgHom z.1) hh

/-- **A homology module that is not zero grows under `A → A[x]`.** -/
theorem not_surjective_homologyModuleMap_toAdjoinVariables [Nonempty σ] (n : ℤ)
    [Nontrivial (A.homologyModule n)] :
    ¬ Function.Surjective (homologyModuleMap (toAdjoinVariables A σ) n) := fun hs => by
  obtain ⟨c, hc⟩ := exists_ne (0 : A.homologyModule n)
  obtain ⟨z, rfl⟩ := toHomologyModule_surjective n c
  let i : σ := Classical.arbitrary σ
  obtain ⟨b, hb⟩ := hs (toHomologyModule (adjoinVariables A σ) n ⟨_,
    mul_zeroCycle_mem_cycles (map_mem_cycles (toAdjoinVariables A σ) z.2)
      (adjoinedVariable A σ i)⟩)
  have key (a : zeroCycles A) :
      b = toHomologyModule A n ⟨z.1 * a.1, mul_zeroCycle_mem_cycles z.2 a⟩ := by
    obtain ⟨h, hh, ha⟩ := exists_desc_adjoinVariables (σ := σ) (𝟙 A) fun _ => a
    rw [← homologyModuleMap_of_retraction hh b, hb, homologyModuleMap_toHomologyModule]
    refine congrArg _ (Subtype.ext ((map_mul h.hom.toAlgHom _ _).trans ?_))
    exact congrArg₂ (· * ·) (congrArg (fun f : A ⟶ A => f.hom.toAlgHom z.1) hh)
      (congrArg Subtype.val (ha i))
  refine hc ((congrArg _ (Subtype.ext (mul_one z.1).symm)).trans ((key 1).symm.trans
    ((key 0).trans ?_)))
  exact (congrArg _ (Subtype.ext (mul_zero z.1))).trans (map_zero _)

end CommDGAlgCat
