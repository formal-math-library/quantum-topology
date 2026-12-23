/-
The closed sector of the derived extension of an open theory over chains on moduli spaces.
-/
import Canon.ChainFactorization.TCFT.Statements
import Canon.Lemmas.ChainFactorization.ClosedSector.OpenIntervals
import Canon.Lemmas.ChainFactorization.OpenPresentation.HomotopyInverse
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.Extension
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Proofs.ClosedSector

/-!
# Closed sectors over chains on moduli spaces

Costello's Theorem A(3) for the categories of chains on the moduli spaces of open and of open–closed
Riemann surfaces: the derived extension of an open theory has at `C` circles the `C`th tensor power
of the Hochschild chains of the category of the theory.
-/

universe u

noncomputable section

namespace ChainFactorization

open CategoryTheory DGSymmetricMonoidalCategory
open FurtherNotions.OpenClosedModuli
open StatementNotions.OpenModuli

variable (K : Type u) [Field K] [CharZero K] (d : ℤ) (L : Type u)

/-- Costello's Theorem A(3) with the categories of chains on moduli spaces of Riemann surfaces in
place of the cellular ones: there is a homotopy equivalence `Φ ↦ D_Φ` of open TCFTs with unital
extended Calabi–Yau A∞ categories that keeps the homology of the open states, and the derived
push-forward `Li_*Φ` has at `C` circles the `C`th tensor power of the Hochschild homology of `D_Φ` as
homology and is quasi-isomorphic to that power of the Hochschild chains.

The category `D_Φ` is that of the theory `cellularTheory` on the cellular category, which has the
homology of `Φ`.  The theorem follows from `value_iso_hochschild` for that theory, because
`OpenClosedChains.hasTor_iff` compares the two push-forwards by gluing an annulus to each circle. -/
theorem moduliClosedSector_iso_hochschild :
    ∃ (F : FieldTheory.{u, u, u, u} K (ModuliChains K d L) ⥤
        UnitalExtendedCalabiYau.{u, u, u} K L d)
      (G : UnitalExtendedCalabiYau.{u, u, u} K L d ⥤
        FieldTheory.{u, u, u, u} K (ModuliChains K d L)),
      AreHomotopyInverse (theoryQuasiIso K (ModuliChains K d L)) UnitalExtendedCalabiYau.quasiIso
        F G ∧
      (∀ (Φ : FieldTheory.{u, u, u, u} K (ModuliChains K d L)) (β : ModuliChains K d L) (n : ℤ),
        Nonempty (homology Φ.obj.toComplexFamily β n ≅ homology (F.obj Φ).toComplexFamily
          (List.ofFn fun o => (β.boundary.1.src o, β.boundary.1.tgt o)) n)) ∧
      (∀ Φ : FieldTheory.{u, u, u, u} K (ModuliChains K d L),
        ∃ (P : LeftModule.{u, u, u, u} K (ModuliChains K d L)) (p : P ⟶ Φ.obj)
          (E : LeftModule.{u, u, u, u} K (OpenClosedChains K d L))
          (η : P ⟶ (restrict (OpenClosedChains.openInclusion K d L)).obj E),
          IsDerivedPushforward (OpenClosedChains.openInclusion K d L) p E η) ∧
      ∀ (Φ : FieldTheory.{u, u, u, u} K (ModuliChains K d L))
        (P : LeftModule.{u, u, u, u} K (ModuliChains K d L)) (p : P ⟶ Φ.obj)
        (E : LeftModule.{u, u, u, u} K (OpenClosedChains K d L))
        (η : P ⟶ (restrict (OpenClosedChains.openInclusion K d L)).obj E),
        IsDerivedPushforward (OpenClosedChains.openInclusion K d L) p E η → ∀ C : ℕ,
          (C = 0 → ¬ (valueComplex Φ.obj ⟨⟨⟨0, 0, Fin.elim0, Fin.elim0⟩, rfl⟩⟩).ExactAt 0) →
          (∀ n : ℤ, Nonempty ((valueComplex E (OpenClosedChains.closedCircles K d L C)).homology n ≅
            (chainTensorPower (homologyComplex (F.obj Φ).hochschildComplex) C).X n)) ∧
          Nonempty ((HomologicalComplex.quasiIso (ModuleCat.{u} K) (ComplexShape.down ℤ)).Q.obj
              (valueComplex E (OpenClosedChains.closedCircles K d L C)) ≅
            (HomologicalComplex.quasiIso (ModuleCat.{u} K) (ComplexShape.down ℤ)).Q.obj
              (chainTensorPower (F.obj Φ).hochschildComplex C)) := by
  obtain ⟨G, hG⟩ := exists_areHomotopyInverse_cellularTheory K d L
  obtain ⟨H, hH⟩ := exists_areHomotopyInverse_extendedCategory K d L
  refine ⟨cellularTheory K d L ⋙ openTCFTToCalabiYau K d L, _,
    AreHomotopyInverse.comp hG hH, fun Φ β n => ?_,
    fun Φ => (OpenClosedChains.exists_isHomotopyInitial_openInclusion Φ).1, fun Φ P p E η h C hC =>
      value_iso_hochschild (OpenClosedChains.openSplitting K d L) Φ h
        (fun {H} => OpenClosedChains.hasTor_iff (OpenClosedChains.closedCircles K d L C) Φ) hC⟩
  obtain ⟨e⟩ := ((hasHomology_cellularTheory_iff (β := β.boundary) Φ).1
    (ClosedSector.hasHomology_homology Φ.obj.toComplexFamily β)).nonempty_homology_iso n
  rw [← ClosedSector.openObject_ofFn (StatementNotions.OpenModuli.openObj K d β.boundary)] at e
  exact ⟨e.symm⟩

end ChainFactorization

end
