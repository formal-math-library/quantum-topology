/-
The foamation theorem of Queffelec and Rose: the proof.
-/
import Canon.FoamCategories.Foamation.Statements
import Canon.Lemmas.FoamCategories.Bending.BentRelations
import Canon.Lemmas.FurtherTheory.Foamation.Lifts

/-!
# The foamation 2-functor: the proof

The foams of the generating diagrams satisfy the relations of categorified `gl_m`, so they define
a 2-functor on formal sums of shifted words, which is a foamation and gives quantum skew Howe
duality on split Grothendieck groups.
-/

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody FurtherTheory.Foamation
open CategoryTheory.Limits (IsZero)

namespace FoamCat

/-- Catalogue: qt-thm-w-foamation-2-functor-from-categorified-quantum-gl

Route: the quiver Hecke relations on upward strands, which the published proof checks from the
foam relations, are `genFoam_coreRel`, as are the zigzags of the first duality of `E_i` and `F_i`
(`zigzag_E`, `zigzag_F`), there isotopies.
Departures: the second duality, cyclicity, bubbles, `sl_2` and mixed relations, which the
published proof checks by isotopy, bending and thick calculus, follow from inverses of the maps `ρ`
by Rouquier's presentation and Brundan's substitution (`respectsRelations_of_rouquier`,
`respectsRelations_of_exists_rhoInverse`, `respectsRelations_of_bent`), the inverses coming from
retracts of thin ladders on which symmetric polynomials act (`FoamCat.respectsRelations`,
`exists_drawn_bentSigma`); the divided powers are not added, as no idempotents are split; the
2-functor is built on sums of shifted words (`RespectsRelations.toPseudofunctor`,
`RespectsRelations.isFoamation`), of degree zero by `isDeg_foamationImage`, and commutes with
the shifts by identities (`isGradedTwoFunctor_toPseudofunctor`); its values on the generators of
Queffelec and Rose are read off those on the generating diagrams (`conj_generator_iff`);
and the functor of Cautis, Kamnitzer and Morrison on webs, which is cited, is
`nonempty_skewHoweFunctor`, lifted by `exists_liftsSkewHowe`. -/
theorem exists_foamation_proved (n m : ℕ) (_hn : 2 ≤ n) (_hm : 1 ≤ m) :
    ∃ Φ : Pseudofunctor (CategorifiedGl ℚ m) (NFoam ℚ n), IsFoamationTwoFunctor n Φ ∧
      (∀ lam, ¬ IsBounded n lam → IsZero (𝟙 (Φ.obj (glWeight ℚ lam)))) ∧
      ∃ S : SkewHoweFunctor n m,
      ∃ γ : ∀ lam mu : Fin m → ℤ,
        GlUdotHom lam mu →ₗ[RatFunc ℚ]
          FoamK0Rat ℚ (Φ.obj (glWeight ℚ lam)) (Φ.obj (glWeight ℚ mu)),
        IsDecategorification Φ γ ∧ LiftsSkewHowe Φ γ S :=
  FurtherTheory.Foamation.exists_foamation respectsRelations

end FoamCat
