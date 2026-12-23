/-
An open theory against the theory of its extended category.
-/
import Canon.Lemmas.ChainFactorization.OpenPresentation.CalabiYauTheory
import Canon.Lemmas.ChainFactorization.OpenPresentation.TheoryValue

/-!
# From open theories to categories and back

The theory of the extended category of an open theory maps to that theory by the strips that
identify an object with the object of its intervals.

## Main definitions

* `ChainFactorization.theoryRoundTrip`: the natural transformation.

## Main results

* `ChainFactorization.quasiIso_theoryRoundTrip`: its components are quasi-isomorphisms.
-/

universe u

noncomputable section

namespace ChainFactorization

open CategoryTheory DGSymmetricMonoidalCategory TheoryCalabiYau

variable (K : Type u) [Field K] [CharZero K] (d : ℤ) (L : Type u)

/-- The theory of the category of a theory maps to the theory. -/
def theoryRoundTrip :
    extendedCategory K d L ⋙ calabiYauToOpenTCFT K d L ⟶ 𝟭 (OpenTCFT K d L) where
  app Φ := ObjectProperty.homMk
    { app := fun X => theoryValueMap Φ X
      app_mem := fun hx => theoryValueMap_mem Φ _ hx
      d_app := fun x => LinearMap.congr_fun (isHomologyIso_theoryValueMap Φ _).1 x
      app_act := fun φ x => theoryValueMap_valueChains Φ φ x
      app_μ := fun x y => theoryValueMap_unionMap Φ _ _ x y }
  naturality _ _ φ := ObjectProperty.hom_ext _ (LeftModule.Hom.ext (funext fun X =>
    LinearMap.ext fun y => (theoryValueMap_naturality φ X y).symm))

variable {K d L}

/-- The components are quasi-isomorphisms. -/
theorem quasiIso_theoryRoundTrip (Φ : OpenTCFT K d L) :
    theoryQuasiIso K (Open K d L) ((theoryRoundTrip K d L).app Φ) :=
  fun X => isHomologyIso_theoryValueMap Φ X

end ChainFactorization

end
