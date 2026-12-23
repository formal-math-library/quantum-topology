import Canon.Bridge.Proofs.DerivedGeometry.AlgebrasAgree.Conservative
import Canon.Bridge.Proofs.DerivedGeometry.AlgebrasAgree.Discrete
import Canon.Bridge.Proofs.DerivedGeometry.LinearColimit.ModuleComplexesColimit

/-!
# The functor corepresented by the module of one variable

Maps out of the module of one variable give a conservative functor on the connective complexes,
whose values are discrete exactly at the discrete complexes.

See more: Lurie, *Higher algebra*, Proposition 7.1.1.13.

## Main results

* `DerivedGeometry.exists_isUniversalArrow_oneVariable`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

/-- Maps out of the module of one variable are conservative and detect discreteness. -/
theorem exists_isUniversalArrow_oneVariable (k : Type u) [Field k] [CharZero k] :
    ∃ (g : (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1}) ⟶
        SSet.kanComplexNerve.{u})
      (θ : Edge SSet.kanComplexNerve.point (g.app _ ((moduleComplexes k).app (op ⦋0⦌)
        (nerveEquiv.symm (variablesModule (⟨1⟩ : PolynomialAlgebraCat k)))))),
      IsUniversalArrow g θ ∧ IsConservative g ∧
        ∀ M, SSet.infinityCategoryOfSpaces.IsDiscrete (g.app _ M) ↔
          M ∈ discreteConnectiveComplexes k := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  obtain ⟨θ, hθ⟩ :=
    exists_isUniversalArrow_mapsFromModule (variablesModule (⟨1⟩ : PolynomialAlgebraCat k))
  let e : variablesModule (⟨1⟩ : PolynomialAlgebraCat k) ≃ₗ[k] k :=
    LinearEquiv.funUnique (Fin 1) k k
  exact ⟨_, θ, hθ, isConservative_of_isUniversalArrow e hθ, fun M => isDiscrete_app_iff e hθ M⟩

end DerivedGeometry

end
