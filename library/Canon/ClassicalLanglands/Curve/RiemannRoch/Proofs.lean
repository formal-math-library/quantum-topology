import Canon.ClassicalLanglands.Curve.RiemannRoch.Statements
import Canon.Lemmas.ClassicalLanglands.CurveBridge.CanonicalDuality
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Degree
import Canon.Lemmas.ClassicalLanglands.CurveBridge.ThetaCount

/-!
# Proof of Riemann–Roch, Serre duality and the count of theta characteristics

The statement is in `Canon.ClassicalLanglands.Curve.RiemannRoch.Statements`. The function field of
the curve carries the arithmetic (`Canon.Lemmas.ClassicalLanglands.CurveField`): lattice families,
residues of differentials and classes of divisors. Vector bundles, their cohomology and the cup
products are translated to it in `Canon.Lemmas.ClassicalLanglands.CurveBridge`.
-/

universe w w' u

open CategoryTheory

noncomputable section

-- So that the morphisms in the type are those of the statement, which sees fewer instances.
attribute [local instance 2000] CategoryTheory.CategoryStruct.toQuiver
  CategoryTheory.Category.toCategoryStruct

namespace AlgebraicGeometry.Scheme.Modules

open ClassicalLanglands.CurveBridge

/-- A proof of `riemannRoch_serreDuality_thetaCharacteristics`: a vector bundle is the lattice
family of its stalks in the generic fibre, with the same cohomology.

Route: Hartshorne IV.1.3 is `chi_eq_sectionDegree_add`, with the finite dimension of the cohomology:
the Euler characteristic of a lattice family changes by its relative index (`CurveField.chi_eq`),
which also gives every rank at once. Hartshorne III.7.6 is `exists_trace_isPerfPair_cup`; departure:
no embedding in projective space and no Ext groups, the trace is the sum of residues
(`CurveField.finsum_placeResidue_eq_zero`) and the pairing of adele classes with dual forms is
perfect (`CurveField.isPerfPair_dualityPairing`). Mumford's count is
`exists_thetaCharacteristics_cohomology`: square roots of `ω` correspond to the halves of the
canonical class, of which there are `2 ^ (2 * g)` (`CurveField.natCard_halves_formDivisor`). Over
the complex numbers a half exists (`CurveField.Complex.exists_nsmul_eq`), the halves are a torsor
under the classes killed by two (`CurveField.natCard_halves`), and these are counted by the theorem
of Abel and Jacobi (`CurveField.Complex.natCard_torsion_divisorClass`); departure: in place of the
Jacobian variety, descent of the constants carries the count to every algebraically closed field of
characteristic zero (`CurveField.Descent.natCard_halves_of_complex`). -/
theorem riemannRoch_serreDuality_thetaCharacteristics_proved {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f]
    [HasDerivedCategory.{w} X.Modules]
    [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of k))] :
    haveI : IsIntegral X := StatementNotions.isIntegral_of_curve f
    haveI : IsLocallyNoetherian X := StatementNotions.isLocallyNoetherian_of_curve f
    (∀ (r : ℕ) (E : X.Modules), IsLocallyFreeOfRank r E →
      Module.Finite k (cohomologyModule f E 0) ∧ Module.Finite k (cohomologyModule f E 1) ∧
      (∃ (U : X.Opens) (s : Γ(det E r, U)), s ≠ 0) ∧
      ∀ (U : X.Opens) (s : Γ(det E r, U)), s ≠ 0 →
        (Module.finrank k (cohomologyModule f E 0) : ℤ) - Module.finrank k (cohomologyModule f E 1) =
          (det E r).sectionDegree f s +
            r * (1 - (Module.finrank k
              (cohomologyModule f (SheafOfModules.unit X.ringCatSheaf) 1) : ℤ))) ∧
    (∃ e : cohomologyModule f (canonicalBundle f) 1 ≃ₗ[k] k,
      ∀ (r : ℕ) (E : X.Modules), IsLocallyFreeOfRank r E →
        (∃ B : cohomologyModule f E 0 →ₗ[k]
            cohomologyModule f (tensorObj (dual E) (canonicalBundle f)) 1 →ₗ[k] k,
          B.IsPerfPair ∧ ∀ a b,
            B a b = e ((cohomologyFunctor f 1).map (dualEvalTwist E (canonicalBundle f))
              (cupLeft f a (tensorObj (dual E) (canonicalBundle f)) 1 b))) ∧
        (∃ B : cohomologyModule f E 1 →ₗ[k]
            cohomologyModule f (tensorObj (dual E) (canonicalBundle f)) 0 →ₗ[k] k,
          B.IsPerfPair ∧ ∀ a b,
            B a b = e ((cohomologyFunctor f 1).map (dualEvalTwist E (canonicalBundle f))
              (cupRight f E b 1 a)))) ∧
    (∃ L : Fin (2 ^ (2 * Module.finrank k (cohomologyModule f (SheafOfModules.unit X.ringCatSheaf) 1))) →
        X.Modules,
      (∀ i, IsLocallyFreeOfRank 1 (L i) ∧
        Nonempty (tensorObj (L i) (L i) ≅ canonicalBundle f)) ∧
      (∀ i j, Nonempty (L i ≅ L j) → i = j) ∧
      ∀ M : X.Modules, IsLocallyFreeOfRank 1 M →
        Nonempty (tensorObj M M ≅ canonicalBundle f) → ∃ i, Nonempty (M ≅ L i)) := by
  have : IsIntegral X := StatementNotions.isIntegral_of_curve f
  have : IsLocallyNoetherian X := StatementNotions.isLocallyNoetherian_of_curve f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := ⟨⟩
  refine ⟨fun r E hE ↦ ?_, exists_trace_isPerfPair_cup f, exists_thetaCharacteristics_cohomology f⟩
  obtain ⟨U, s, hs⟩ := exists_ne_zero_det hE
  obtain ⟨h0, h1, -⟩ := chi_eq_sectionDegree_add f hE s hs
  exact ⟨h0, h1, ⟨U, s, hs⟩, fun V t ht ↦ (chi_eq_sectionDegree_add f hE t ht).2.2⟩

end AlgebraicGeometry.Scheme.Modules
