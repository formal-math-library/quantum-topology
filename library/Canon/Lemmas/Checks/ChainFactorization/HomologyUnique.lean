import Canon.Lemmas.ChainFactorization.CubeHomology
import Canon.Lemmas.InfinityCat.Exchange

/-!
# Factorization homology is unique up to equivalence

Factorization homology as a functor of the algebra is a left adjoint of the restriction to unions
of cubes.  There is only one restriction, and left adjoints of one functor are naturally
equivalent, so two functors that are factorization homology are naturally equivalent.

## Main results

* `Checks.areNaturallyEquivalent_of_adjunction`: left adjoints are unique up to equivalence.
* `Checks.areNaturallyEquivalent_of_isFactorizationHomology`: so is factorization homology.
-/

open CategoryTheory Simplicial MonoidalCategory InfinityCat FactorizationHomology ChainFactorization

universe u

namespace Checks

attribute [local instance] TwoCells.homCategoryQCat

/-- Two left adjoints of a functor between infinity-categories are naturally equivalent. -/
theorem areNaturallyEquivalent_of_adjunction {C D : SSet.QCat.{u}} {F F' : C ⟶ D} {G : D ⟶ C}
    (adj : InfinityCat.Adjunction F G) (adj' : InfinityCat.Adjunction F' G) :
    AreNaturallyEquivalent F.hom F'.hom :=
  have : @IsIso _ (Bicategory.homCategory D C) _ _ (𝟙 G) := IsIso.id G
  areNaturallyEquivalent_of_isIso
    ((Bicategory.conjugateEquiv adj'.twoCellAdjunction adj.twoCellAdjunction).symm (𝟙 G))
    (hm := Bicategory.conjugateEquiv_symm_iso _ _ _)

variable {V : SSet.{1}} {n : ℕ} {q : V ⟶ NFin.{1}}

/-- **Factorization homology is unique**: two functors from the algebras over the little cubes to
the symmetric monoidal functors on framed manifolds that are factorization homology are naturally
equivalent. -/
theorem areNaturallyEquivalent_of_isFactorizationHomology [SSet.InnerFibration q]
    {G G' : (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1}) ⟶
      (FunTensor (FrOp.proj.{1} n) q : SSet.{1})}
    (hG : IsFactorizationHomology q G) (hG' : IsFactorizationHomology q G') :
    AreNaturallyEquivalent G G' := by
  obtain ⟨R, hC, hD, hR, ⟨a⟩⟩ := RefinedNotions.isFactorizationHomology_iff.1 hG
  obtain ⟨R', _, _, hR', ⟨a'⟩⟩ := RefinedNotions.isFactorizationHomology_iff.1 hG'
  obtain rfl : R = R' := (cancel_mono (FunTensor (cubeFamilies.proj.{1} n) q).ι).1
    (hR.trans hR'.symm)
  exact areNaturallyEquivalent_of_adjunction a a'

end Checks
