/-
Statements of the second and third part of Costello's Theorem A.
-/
import Canon.ChainFactorization.CalabiYau.AssociatedCategory
import Canon.ChainFactorization.HomotopyEquivalence
import Canon.ChainFactorization.TCFT.AssociatedCalabiYau
import Canon.ChainFactorization.TensorPower
import Canon.FurtherNotions.OpenClosedModuli.OpenInclusion
import Mathlib.Algebra.Homology.Localization

/-!
# Open–closed extensions of open TCFTs and Hochschild homology

The statements of the second and third part of Theorem A of Costello's paper on topological
conformal field theories and Calabi–Yau categories.
-/

universe u

noncomputable section

namespace ChainFactorization

open CategoryTheory DGSymmetricMonoidalCategory
open FurtherNotions.OpenClosedModuli
open StatementNotions.OpenModuli (ModuliChains)

variable (K : Type u) [Field K] [CharZero K] (d : ℤ) (L : Type u)

/-- The derived push-forward of an open TCFT along the inclusion of `O^d_Λ` in `OC^d_Λ`, the
categories of chains on the moduli spaces of open and of open–closed Riemann surfaces, exists;
every one of them, taken on any flat resolution, is an open–closed TCFT, its unit is a
quasi-isomorphism, and it is homotopy universal among the open–closed TCFTs under the given theory.

Convention: nothing is asked of theories at the empty object (p. 21).

Catalogue: qt-thm-w-homotopy-universal-openclosed-extension-of-an-op
First proved or stated (we believe): Costello (2007), Topological conformal field theories and Calabi-Yau categories. -/
theorem exists_homotopyUniversal_openClosedTCFT :
    (∀ Φ : FieldTheory.{u, u, u, u} K (ModuliChains K d L),
      ∃ (P : LeftModule.{u, u, u, u} K (ModuliChains K d L)) (p : P ⟶ Φ.obj)
        (E : LeftModule.{u, u, u, u} K (OpenClosedChains K d L))
        (η : P ⟶ (restrict (OpenClosedChains.openInclusion K d L)).obj E),
        IsDerivedPushforward (OpenClosedChains.openInclusion K d L) p E η) ∧
    ∀ (Φ : FieldTheory.{u, u, u, u} K (ModuliChains K d L))
      (P : LeftModule.{u, u, u, u} K (ModuliChains K d L)) (p : P ⟶ Φ.obj)
      (E : LeftModule.{u, u, u, u} K (OpenClosedChains K d L))
      (η : P ⟶ (restrict (OpenClosedChains.openInclusion K d L)).obj E)
      (h : IsDerivedPushforward (OpenClosedChains.openInclusion K d L) p E η),
      ∃ (hP : IsHSplit P) (hE : IsHSplit E), quasiIso η ∧
        IsHomotopyInitial (f := OpenClosedChains.openInclusion K d L)
          (hf := OpenClosedChains.isHSplit_openInclusion K d L)
          (Y := (theoryQuasiIso K (OpenClosedChains K d L)).Q.obj ⟨E, hE⟩)
          (((Localization.isoOfHom (theoryQuasiIso K (ModuliChains K d L)).Q
              (theoryQuasiIso K (ModuliChains K d L))
              (ObjectProperty.homMk p : ⟨P, hP⟩ ⟶ Φ) h.2.1).inv ≫
            (theoryQuasiIso K (ModuliChains K d L)).Q.map (ObjectProperty.homMk η : ⟨P, hP⟩ ⟶
              (restrictTheory (OpenClosedChains.openInclusion K d L)
                (OpenClosedChains.isHSplit_openInclusion K d L)).obj ⟨E, hE⟩)) :) := sorry

/-- With `D_Φ` the extended Calabi–Yau category of the open TCFT `Φ`, the functor `Φ ↦ D_Φ` being
one half of a homotopy equivalence, the derived push-forward `Li_*Φ` exists, and at `C` circles it
has the `C`-th tensor power of the Hochschild homology of `D_Φ` as homology, graded, and is
quasi-isomorphic to that power of the Hochschild chains; for no circles this is claimed when the
value of `Φ` at the empty boundary type is not acyclic.

Convention: cellular models of pp. 33–36, an incoming circle marked once; Lemma 6.1.7 proves the open part and its maps to circles quasi-isomorphic to chains on moduli; circles are `0, …, C-1`; if `C = 0`, `Φ(∅)` must not be acyclic, else the claim as we formalise it fails (the zero functor is a theory); `CH_*` is p. 45's, not normalised.

Catalogue: qt-thm-w-closed-sector-of-the-derived-open-closed-extensi
First proved or stated (we believe): Costello (2007), Topological conformal field theories and Calabi-Yau categories. -/
theorem closedSector_iso_hochschild :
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
              (chainTensorPower ((openTCFTToCalabiYau K d L).obj Φ).hochschildComplex C)) := sorry

end ChainFactorization

end
