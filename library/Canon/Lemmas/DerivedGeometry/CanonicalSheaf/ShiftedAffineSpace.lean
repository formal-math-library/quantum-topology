import Canon.Lemmas.ClassicalLanglands.RelativeDimensionUnique
import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.AffineUnique
import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.FreeSheaf
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Varieties
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# Canonical sheaves on affine space

On affine space of dimension `m` the sheaf `O[l]` is the canonical sheaf of dimension `m` in degree
`l`, and no other shift is.

## Main results

* `DerivedGeometry.Prestack.isSmoothOfDimension_affineSpace`: affine space is smooth.
* `DerivedGeometry.Prestack.isCanonicalSheafInDegree_freeSheaf_affineSpace_iff`: its canonical
  sheaves.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {d : ℕ} {n : ℤ}

omit [Algebra ℚ k] in
variable (k) in
/-- The differentials of the ring of affine space have a basis. -/
theorem nonempty_basis_differentials_polynomial (m : ℕ) :
    Nonempty (Module.Basis (Fin m) (polynomialDGAlgebra k m).1.zeroHomology
      Ω[(polynomialDGAlgebra k m).1.zeroHomology⁄k]) := by
  obtain ⟨b, -⟩ := exists_basis_D_of_algEquiv
    (CommDGAlgCat.zeroHomologyOfAlgebraEquiv k (MvPolynomial (Fin m) k)).symm
    (r := fun i => MvPolynomial.X i)
    (KaehlerDifferential.mvPolynomialBasis k (Fin m))
    (KaehlerDifferential.mvPolynomialBasis_apply k _)
  exact ⟨b⟩

variable (k) in
/-- **Affine space** of dimension `m` is a smooth scheme of dimension `m`. -/
theorem isSmoothOfDimension_affineSpace (m : ℕ) :
    IsSmoothOfDimension (Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k m)))) m :=
  isSmoothOfDimension_spec_iff.2 ⟨fun n hn => fun x hx => by
    obtain rfl : x = 0 :=
      CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (A := MvPolynomial (Fin m) k) hn hx.1
    exact zero_mem _,
    AlgebraicGeometry.smoothOfRelativeDimension_spec_of_algEquiv
      (CommDGAlgCat.zeroHomologyOfAlgebraEquiv k (MvPolynomial (Fin m) k)).symm
      (AlgebraicGeometry.smoothOfRelativeDimension_spec_mvPolynomial k m)⟩

/-- **The shifts of the structure sheaf of an affine scheme that are canonical sheaves**: those of a
smooth scheme with trivial top forms. -/
theorem isCanonicalSheafInDegree_freeSheaf_iff {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    [Nontrivial R.1.zeroHomology] {l : ℤ} :
    IsCanonicalSheafInDegree (Spec ((toAnimated k).app _ (algebraVertex R))) d n (freeSheaf _ l) ↔
      n = l ∧ IsSmoothOfDimension (Spec ((toAnimated k).app _ (algebraVertex R))) d ∧
        Nonempty (R.1.zeroHomology ≃ₗ[R.1.zeroHomology] canonicalModule k R.1.zeroHomology d) := by
  let e := LinearEquiv.ofBijective _ (bijective_toSpanSingleton_freeOneGen R.1 l)
  refine (isCanonicalSheafInDegree_iff_of_pairAt_eq
    (c := ⟨_, AffineOpenPoints.isAffineOpenPoint_identityPoint _⟩)
    (SatakeTheory.AnimatedEquivalence.isStronglyInitial_dgIdentityPoint _)
    (X := ⟨R, SemifreeModule.free _ fun _ : PUnit.{u + 1} => l⟩)
    (pairAt_freeSheaf l _)).trans ⟨fun ⟨hY, hvan, ⟨θ⟩⟩ => ?_, ?_⟩
  · obtain rfl : n = l := by
      by_contra hn
      have := hvan l (Ne.symm hn)
      exact not_subsingleton R.1.zeroHomology e.injective.subsingleton
    exact ⟨rfl, hY, ⟨e.trans θ⟩⟩
  · rintro ⟨rfl, hY, ⟨θ⟩⟩
    exact ⟨hY, fun j hj => (DGModule.homologyVanishes_iff_subsingleton j).1
      (homologyVanishes_freeOne R.1 n ((isSmoothOfDimension_spec_iff.1 hY).1 _ (sub_ne_zero.2 hj))),
      ⟨e.symm.trans θ⟩⟩

/-- **The shifts of the structure sheaf of affine space that are canonical sheaves**: `O[l]` is
the canonical sheaf of dimension `d` in degree `n` when `n = l` and `d` is the dimension. -/
theorem isCanonicalSheafInDegree_freeSheaf_affineSpace_iff [Nontrivial k] {m : ℕ} {l : ℤ} :
    IsCanonicalSheafInDegree
        (Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k m)))) d n
        (freeSheaf _ l) ↔ n = l ∧ d = m := by
  let A := (polynomialDGAlgebra k m).1
  obtain ⟨b⟩ := nonempty_basis_differentials_polynomial k m
  have : Module.Finite A.zeroHomology Ω[A.zeroHomology⁄k] := .of_basis b
  have : Module.Free A.zeroHomology Ω[A.zeroHomology⁄k] := .of_basis b
  have : Nontrivial A.zeroHomology :=
    (CommDGAlgCat.zeroHomologyOfAlgebraEquiv k (MvPolynomial (Fin m) k)).toEquiv.nontrivial
  refine isCanonicalSheafInDegree_freeSheaf_iff.trans (and_congr_right fun _ => ⟨fun h => ?_, ?_⟩)
  · have : Nonempty (AlgebraicGeometry.Spec (CommRingCat.of A.zeroHomology)) :=
      inferInstanceAs (Nonempty (PrimeSpectrum A.zeroHomology))
    exact AlgebraicGeometry.SmoothOfRelativeDimension.unique _
      (isSmoothOfDimension_spec_iff.1 h.1).2
      (isSmoothOfDimension_spec_iff.1 (isSmoothOfDimension_affineSpace k m)).2
  · rintro rfl
    exact ⟨isSmoothOfDimension_affineSpace k d, ⟨LinearEquiv.ofFinrankEq _ _ (by
      rw [exteriorPower.finrank_eq, Module.finrank_eq_card_basis b, Fintype.card_fin,
        Nat.choose_self, Module.finrank_self])⟩⟩

end DerivedGeometry.Prestack

end
