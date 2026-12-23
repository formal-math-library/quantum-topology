import Canon.Lemmas.ComparisonTheorems.RelativeTensor.Proofs.PairColimits

/-!
# Relative tensor products over an interval and the two-sided bar construction

A pair of modules on the disc-like open subsets of `[-1, 1]` yields an associative algebra with a
unital right and a unital left module, an algebra over `AssocRL`.  The relative tensor products
formed over the interval are the geometric realisations of the two-sided bar construction of these
modules.

## Main results

* `FactorizationHomology.exists_isRelativeTensorProduct_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Set
open InfinityCat FactorizationHomology ComparisonTheorems.IntervalAlgebra ComparisonTheorems.IntervalModules

namespace FactorizationHomology

/-- **The relative tensor product is the realisation of the two-sided bar construction.**  Let the
pair of modules `T` on `[-1, 1]` be given by the algebra `E` over `AssocRL`, an associative algebra
with a unital right module `M` and a unital left module `N`.  Some cocone with the vertex `X`
exhibits it as the relative tensor product of the pair if and only if `X` is a colimit of the
simplicial object `Bar(M, A, N)`. -/
theorem exists_isRelativeTensorProduct_iff {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
    {B : (IntervalOp.{u} univ).1 ⟶ V} {T : (IntervalOp.{u} (Icc (-1 : ℝ) 1)).1 ⟶ V}
    {E : assocRL.{u + 1}.1 ⟶ V} (hT : IsModulePair q B T) (hE : IsOperadMap assocRL.2 q E)
    (hET : AreNaturallyEquivalentOver q (nerveMap (IntervalFam.toOperators (Icc (-1) 1)) ≫ E)
      (IntervalFam.discs (Icc (-1) 1) ≫ T)) (X : (underlying q : SSet.{u + 1}) _⦋0⦌) :
    (∃ c : nerve (IntervalOp.Disc.{u} (Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ V,
      FactorizationHomology.IsRelativeTensorProduct q B T c ∧ ι₁ ≫ c = SSet.const X.1) ↔
      ComparisonTheorems.IntervalModules.IsRelativeTensorProduct q E X := by
  rw [← (colimits_of_intervals hT.2.1 hE hET).1 X]
  constructor
  · rintro ⟨c, hc, hX⟩
    obtain ⟨-, h₀, h, x, rfl, hx, -⟩ := id hc
    have hv : (ι₀ ≫ h) = valueDiagram hT.2.1.2.1 :=
      (cancel_mono (underlying q).ι).1 ((Category.assoc _ _ _).trans
        (h₀.trans (Subcomplex.lift_ι _ _).symm))
    have hX' : ι₁ ≫ h = SSet.const X :=
      (cancel_mono (underlying q).ι).1 ((Category.assoc _ _ _).trans hX)
    obtain rfl : x = X := SSet.const_injective_of_vertex
      (nerveEquiv.symm ⟨∅, IntervalOp.isDiscLike_empty _⟩) (hx.symm.trans hX')
    exact ⟨h, hv, (FurtherNotions.GluedExcision.isRelativeTensorProduct_iff hT h₀ hx).1 hc⟩
  · rintro ⟨h, h₀, hX⟩
    have hv : ι₀ ≫ h ≫ (underlying q).ι =
        nerveMap (IntervalOp.Disc.single (Icc (-1 : ℝ) 1)) ≫ T := by
      rw [← Category.assoc, h₀]
      exact Subcomplex.lift_ι _ _
    refine ⟨h ≫ (underlying q).ι,
      (FurtherNotions.GluedExcision.isRelativeTensorProduct_iff hT hv hX.1).2 hX, ?_⟩
    rw [← Category.assoc, hX.1]
    rfl

end FactorizationHomology
