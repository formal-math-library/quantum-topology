/-
The closed sector of the derived extension of an open theory.
-/
import Canon.ChainFactorization.TCFT.Statements
import Canon.Lemmas.ChainFactorization.ClosedSector.OpenTheory
import Canon.Lemmas.ChainFactorization.DerivedExtension.OpenExtension

/-!
# Costello's Theorem A(3)

The derived extension of an open theory has at `C` circles the `C`th tensor power of the
Hochschild chains of the category of the theory.
-/

universe u

noncomputable section

namespace ChainFactorization

open CategoryTheory DGSymmetricMonoidalCategory DerivedExtension

variable (K : Type u) [Field K] [CharZero K] (d : ℤ) (L : Type u)

/-- Costello's Theorem A(3).

Route: Proposition 7.4.3 is followed with these lemmas.  Theorem 6.2.4 is `homPresentation`,
Lemma 6.3.1 is `ChainFactorization.DerivedExtension.isHomologyIso_coendMapRight`, the differential
of the annuli is `boundarySum_genCell_circle`, and the normalised complex is reached by
`exists_isHomologyIso_inducedModule` and `isHomologyIso_mkQ_degenerate`.  Departures: the statement
is about the cellular category itself, so Lemmas 6.1.7 and 4.4.4 and the decomposition of the moduli
spaces by ribbon graphs beneath them (Proposition 6.1.3) are not needed; there is no passage to a dg
category, so Proposition 7.3.6 and Lemma 7.4.1 are not used; the explicit complex, with its signs,
is compared directly by `isHomologyIso_closedWordsMap`.  `exists_isHomotopyInitial_openInclusion`
gives the h-splitting for several circles and `areHomotopyInverse_extendedCategory` the first
conjunct; for no circles `exists_generator_of_not_exactAt` turns the hypothesis into a generator at
the empty type. -/
theorem closedSector_iso_hochschild_proved :
    (∃ G : UnitalExtendedCalabiYau.{u, u, u} K L d ⥤ OpenTCFT K d L,
      AreHomotopyInverse (theoryQuasiIso K (Open K d L)) UnitalExtendedCalabiYau.quasiIso
        (openTCFTToCalabiYau K d L) G) ∧
      (∀ Φ : OpenTCFT K d L, ∃ (P : LeftModule.{u, u, u, u} K (Open K d L)) (p : P ⟶ Φ.obj)
        (E : LeftModule.{u, u, u, u} K (OpenClosed K d L))
        (η : P ⟶ (restrict (openInclusion K d L)).obj E),
        IsDerivedPushforward (openInclusion K d L) p E η) ∧
      ∀ (Φ : OpenTCFT K d L) (P : LeftModule.{u, u, u, u} K (Open K d L)) (p : P ⟶ Φ.obj)
        (E : LeftModule.{u, u, u, u} K (OpenClosed K d L))
        (η : P ⟶ (restrict (openInclusion K d L)).obj E),
        IsDerivedPushforward (openInclusion K d L) p E η → ∀ C : ℕ,
          (C = 0 → ¬ (valueComplex Φ.obj (emptyOpen K d L)).ExactAt 0) →
          (∀ n : ℤ, Nonempty ((valueComplex E (closedCircles K d L C)).homology n ≅
            (chainTensorPower
              (homologyComplex ((openTCFTToCalabiYau K d L).obj Φ).hochschildComplex) C).X n)) ∧
          Nonempty ((HomologicalComplex.quasiIso (ModuleCat.{u} K) (ComplexShape.down ℤ)).Q.obj
              (valueComplex E (closedCircles K d L C)) ≅
            (HomologicalComplex.quasiIso (ModuleCat.{u} K) (ComplexShape.down ℤ)).Q.obj
              (chainTensorPower ((openTCFTToCalabiYau K d L).obj Φ).hochschildComplex C)) :=
  ⟨⟨_, areHomotopyInverse_extendedCategory K d L⟩,
    fun Φ => (exists_isHomotopyInitial_openInclusion Φ).1,
    fun Φ _ _ _ _ h => ClosedSector.value_iso_hochschild_openTheory Φ h⟩

end ChainFactorization
