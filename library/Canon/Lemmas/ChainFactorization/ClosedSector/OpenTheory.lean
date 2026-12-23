/-
The closed sector of the derived extension of an open theory.
-/
import Canon.ChainFactorization.TCFT.AssociatedCalabiYau
import Canon.Lemmas.ChainFactorization.ClosedSector.CircleValue
import Canon.Lemmas.ChainFactorization.ClosedSector.SeveralCircles

/-!
# The closed sector of an open theory

The values of an open theory at sequences of intervals are those of its category, so the derived
extension at `C` circles is the `C`th tensor power of the Hochschild chains of that category.

* `ClosedSector.value_iso_hochschild_openTheory`: the theorem.
-/

universe u

noncomputable section

namespace ChainFactorization.ClosedSector

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory DerivedExtension TheoryCalabiYau

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- The category of an open theory has the values of the theory. -/
def openRealisation (Φ : OpenTCFT K d L) :
    Realisation ((openTCFTToCalabiYau K d L).obj Φ) Φ.obj where
  value _ := LinearEquiv.refl K _
  value_d _ _ := rfl
  value_perm _ _ := rfl
  value_act _ _ _ := rfl

/-- **The closed sector of an open theory.** -/
theorem value_iso_hochschild_openTheory [CharZero K] (Φ : OpenTCFT K d L)
    {P : LeftModule.{u, u, u, u} K (Open K d L)} {p : P ⟶ Φ.obj}
    {E : LeftModule.{u, u, u, u} K (OpenClosed K d L)}
    {η : P ⟶ (restrict (openInclusion K d L)).obj E}
    (h : IsDerivedPushforward (openInclusion K d L) p E η) (C : ℕ)
    (hC : C = 0 → ¬ (valueComplex Φ.obj (emptyOpen K d L)).ExactAt 0) :
    (∀ n : ℤ, Nonempty ((valueComplex E (closedCircles K d L C)).homology n ≅
      (chainTensorPower (homologyComplex (hochschildChainComplex
        ((openTCFTToCalabiYau K d L).obj Φ).toAInfinityCategory)) C).X n)) ∧
    Nonempty ((HomologicalComplex.quasiIso (ModuleCat.{u} K) (ComplexShape.down ℤ)).Q.obj
        (valueComplex E (closedCircles K d L C)) ≅
      (HomologicalComplex.quasiIso (ModuleCat.{u} K) (ComplexShape.down ℤ)).Q.obj
        (chainTensorPower (hochschildChainComplex
          ((openTCFTToCalabiYau K d L).obj Φ).toAInfinityCategory) C)) := by
  obtain ⟨g, hg, hq⟩ := exists_isHomologyIso_inducedModule (openRealisation Φ) (fun _ _ _ h => h)
    (openSplitting K d L)
  exact value_iso_hochschild Φ h _ g hg hq C hC

end ChainFactorization.ClosedSector
