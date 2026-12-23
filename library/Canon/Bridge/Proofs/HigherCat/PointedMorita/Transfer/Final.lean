import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Complete
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Transfer.Assembly

/-!
# Pointed Morita categories: reduction of dualizability

The pointed rows of a presentation of `S` are symmetric monoidal and every pointed Morita category
of `S` is a Morita `Γ`-object of such rows.  The composite algebras in these rows have Kan levels
and Segal maps that are weak equivalences.  So duals and adjoints in the Morita diagrams of good
symmetric monoidal quasicategories make every pointed Morita category symmetric monoidal,
complete and `n`-dualizable.

## Main results

* `HigherCat.Bridge.isKDualizable_of_isPointedMoritaGamma_of_moritaGamma`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat

namespace HigherCat.Bridge

variable {n m : ℕ}

/-- Every pointed Morita category of `S` is symmetric monoidal, complete and `n`-dualizable with
all objects `n`-dualizable, given the duals and adjoints of the Morita diagrams of good symmetric
monoidal quasicategories. -/
theorem isKDualizable_of_isPointedMoritaGamma_of_moritaGamma (hn : 1 ≤ n)
    {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)}
    (hduals : ∀ S : Canon.SymmetricMonoidalQuasicategory.{u},
      (∀ p, Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn p)) →
        AdmitsAdjointCells ((deloopingSpace (ofGammaSpace (S.moritaGamma n))).cells 1))
    (hadj : ∀ S : Canon.SymmetricMonoidalQuasicategory.{u},
      (∀ p, Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn p)) →
        ∀ j, 0 < j → j < n → AdmitsAdjointCells
          (((underlyingSegal (n + 1)).obj
            ((ofGammaSpace (S.moritaGamma n)).obj (1 : ℕ))).cells j))
    {Alg : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}
    (hAlg : IsPointedMoritaGamma S n Alg) :
    IsSymmetricMonoidalComplete Alg ∧ IsKDualizable n Alg ∧
      ∀ x : (Alg.obj (1 : ℕ)).Obj, IsKDualizableObject n Alg x := by
  obtain ⟨𝒱, 𝒱', π, π', U, -, hU, hB⟩ := hAlg
  have hrow := fun l => (hU l).1
  have hdual : IsKDualizable n Alg :=
    isKDualizable_of_isMoritaRows hn (hrow (op (zeroIndex m))) hB
      (fun _ hY => kanComplex_of_isAlgRows hrow hY) hduals hadj
  have hsmc := isSymmetricMonoidalComplete_of_isMoritaRows hn hrow hB
  exact ⟨hsmc, hdual, isKDualizableObject_of_isKDualizable hsmc.1 hdual⟩

end HigherCat.Bridge
