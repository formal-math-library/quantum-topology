/-
Crossings of red strands are equivalences.
-/
import Canon.FoamCategories.Webster.Proofs.FirstRed.Projection
import Canon.FoamCategories.Webster.Proofs.RedCut.BlackEnds
import Canon.FoamCategories.Webster.Proofs.RedCut.BlockTilting
import Canon.FoamCategories.Webster.Proofs.RedCut.RedSweeps
import Canon.FoamCategories.Webster.Proofs.RedStrip.BraidBijective
import Canon.FoamCategories.Webster.Proofs.RedStrip.BraidTilting
import Canon.FoamCategories.Webster.Proofs.RedStrip.ReducedProducts
import Canon.FoamCategories.Webster.Proofs.UpperResolutions
import Canon.Lemmas.FloerLinks.Webster.Moves.CrossingEquivalence
import Canon.Lemmas.FloerLinks.Webster.Moves.TiltingTensor

/-!
# Crossings of red strands are equivalences

In finite type derived tensoring with the bimodule of the half twist is an equivalence, as this
bimodule is tilting, and so is the functor of every positive crossing.

## Main results

* `FloerLinks.Webster.hasHalfTwistEquivalences`
* `FloerLinks.Webster.hasCrossingEquivalences`
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster

universe u v

open KLR KLR.CupCap QuantumGroup FoamCat.Webster RedStrip

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {w : List I} {D : ℕ}
  [NeZero D]

/-- **The half twist gives equivalences.** -/
theorem hasHalfTwistEquivalences (hC : C.IsFiniteType) : HasHalfTwistEquivalences C Q D w := by
  intro n r ν K hK
  have hQ : IsParameterPolynomials C Q := Fact.out
  have ht := RedCut.isTiltingBimodule_blockUnit (P := hQ.toOther) (lam := labels C w r)
    (μ := ν.toFinsupp) (RedCut.hasBlackEnds hQ.toOther _) (RedCut.hasRedSweeps hQ.toOther _)
    (1 : Equiv.Perm (Fin n))
  have hG : IsTiltingBimodule (TensorProductAlgebra Q (labels C w r) ν)
      (TensorProductAlgebra Q (labels C w r ∘ ⇑(Fin.revPerm : Equiv.Perm (Fin n))⁻¹) ν)
      (braidingGradedBimodule C D Q (labels C w r) Fin.revPerm ν).carrier :=
    isTiltingBimodule_braidingGradedBimodule D (h1 := rfl) (hπ := (mul_one _).symm)
      (braidingStrip_bijective _ _ _ _ _ _ _) ht
  exact isEquivalence_of_isTiltingBimodule (hasUpperResolutions_of_isFiniteType hC _ ν) hG hK

/-- **Positive crossings are equivalences.** -/
theorem hasCrossingEquivalences (hC : C.IsFiniteType) : HasCrossingEquivalences C k Q w D :=
  hasCrossingEquivalences_of_halfTwist (hasReducedProducts (Fact.out : IsParameterPolynomials C Q))
    (fun ls ν => hasUpperResolutions_of_isFiniteType hC ls ν) (hasHalfTwistEquivalences hC)

end FloerLinks.Webster

end
