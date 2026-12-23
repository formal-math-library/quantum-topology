/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.LanglandsStatement.SatakeWeightFunctors.Statements
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.SatakeWeightFunctors.Proofs.Assembly
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Fibre.ConvolutionCohomology

/-!
# Weight functors on the Satake category, proved

Convolution makes the Satake category monoidal with monoidal cohomology, so the category is
semisimple, and in a semisimple category the weight functors of `IC_m` count components.

## Main results

* `LanglandsStatement.satake_weight_functors_proved`
-/

open SatakePackage

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DirectSum LanglandsSatake

namespace LanglandsStatement

/-- **Weight functors.**

Route: as in the published proof, `S_l ∩ Gr^{≤m}` is pure because one equation cuts out each
boundary, here a Plücker coordinate of a lattice model in place of the theta divisor of Corollary
5.3.8 (`HopfAlgebra.WeightRep.exists_topologicalKrullDim_component`), and `S_l` meets `Gr^m` itself
because a component has its generic point there
(`SatakePackage.SatakeTheory.semiInfiniteOrbit_inter_arcOrbit_nonempty`). The dimensions of the strata
bound the degrees of `H_c(S_l, A)` from above, and hyperbolic localisation bounds them from below;
here this is a vanishing theorem in charts
(`SatakePackage.LanglandsStatement.MatrixRealisation.subsingleton_compactDeRham_semiInfiniteCell`)
instead of Braden's theorem. Cohomology splits by duality on the cells
(`SatakePackage.LanglandsSatake.weightClauses`), not by a spectral sequence. The components count
the dimension of `F_l(IC_m)` because `IC_m` has no extensions by modules on the boundary of its
orbit, as the category is semisimple
(`SatakePackage.LanglandsSatake.weightFunctors_of_isSemisimpleCategory`). Semisimplicity comes from
the monoidal structure on cohomology
(`SatakePackage.SatakeTheory.exists_convolution_monoidal_cohomology`), not from parity. -/
theorem satake_weight_functors_proved {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] (hG : HopfAlgebra.IsReductive k H)
    [ConnectedSpace (PrimeSpectrum H)]
    {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) (N : ℕ) :
    letI := zariskiTopologyPoints (loopQuotient k H)
    (∀ l m : X →+ ℤ, P.IsDominant m → P.grassmannianPoint l ∈ closure (P.arcOrbit m) →
      (P.semiInfiniteOrbit l ∩ P.arcOrbit m).Nonempty ∧
      ∃ d : ℕ, (2 * d : ℤ) = (l + m) P.twoRho ∧
        ∀ C ∈ irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m)),
          pointsDimension (loopQuotient k H) (Subtype.val '' C) = d) ∧
    (∀ A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)),
      ρ.IsSatakeModule P N A →
        (∀ (l : X →+ ℤ) (j : ℤ), j ≠ l P.twoRho →
          Subsingleton ((compactDeRham (ρ.latticeAmbient N k)
            (ρ.isLocallyClosed_semiInfiniteCell P N l) j).obj A)) ∧
        (∀ l : X →+ ℤ, Function.Bijective ((ρ.weightFunctorToClosure P N l).app A).hom) ∧
        ∃ f : ∀ e : ℤ, ((pointPushforward (ρ.latticeAmbient N k) e).obj A) ≃ₗ[k]
            ⨁ l : {l : X →+ ℤ // l P.twoRho = e}, (ρ.weightFunctor P N l.1).obj A,
          ∀ (l : X →+ ℤ) (a : (pointPushforward (ρ.latticeAmbient N k) (l P.twoRho)).obj A),
            ((ρ.weightFunctorToClosure P N l).app A).hom (f (l P.twoRho) a ⟨l, rfl⟩) =
              ((deRhamRestriction (ρ.latticeAmbient N k) (ρ.isClosed_semiInfiniteClosure P N l)
                (l P.twoRho)).app A).hom a) ∧
    ∀ m : X →+ ℤ, P.IsDominant m → (ρ.schubertPoints P N m).Nonempty →
      (∃ A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)),
        ρ.IsIntersectionCohomology P N m A ∧ ρ.IsSatakeModule P N A) ∧
      ∀ A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)),
        ρ.IsIntersectionCohomology P N m A → ∀ l : X →+ ℤ,
          Finite (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))) ∧
          Module.Finite k ((ρ.weightFunctor P N l).obj A) ∧
          Module.finrank k ((ρ.weightFunctor P N l).obj A) =
            Nat.card (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))) :=
  SatakeTheory.satakeWeightFunctors_cycles_of_monoidal hG P (fun ρ _ _ d γ hγ => by
    obtain ⟨M, hlin, hconv, μ, hdeg, hwt, hcup, hswap, -⟩ :=
      SatakeTheory.exists_convolution_monoidal_cohomology hG P ρ γ hγ
    exact ⟨M, hlin, hconv, μ, hdeg, hwt, hcup, hswap⟩) ρ N

end LanglandsStatement

end
