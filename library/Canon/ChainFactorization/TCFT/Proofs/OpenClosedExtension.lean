/-
The homotopy universal open–closed extension of an open theory.
-/
import Canon.ChainFactorization.TCFT.Statements
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.Extension

/-!
# Derived open–closed extensions of open theories

Costello's Theorem A(2): the derived push-forward of an open theory along `O^d_Λ → OC^d_Λ` is an
open–closed theory, homotopy universal among those under the given one.
-/

universe u

noncomputable section

namespace ChainFactorization

open CategoryTheory DGSymmetricMonoidalCategory
open FurtherNotions.OpenClosedModuli
open StatementNotions.OpenModuli (ModuliChains)

variable (K : Type u) [Field K] [CharZero K] (d : ℤ) (L : Type u)

/-- Costello's Theorem A(2).

Route: as in the source, the push-forward is h-split because it is so for the cellular category,
where `ChainFactorization.homPresentation` is Theorem 6.2.4 and
`ChainFactorization.AnnulusFreeness.isHSplit_inducedModule` part 2 of Lemma 6.3.1. We depart from
the source in the comparison of the two categories, which it takes from a moduli space of surfaces
with nodes (Propositions 6.1.3 and 6.1.5): an annulus at each outgoing circle turns surfaces with
circles into open surfaces with given rims, up to quasi-isomorphism, on moduli spaces
(`FurtherNotions.CircleCapping.IsCapChain.isModuliCap`) and in the cellular category
(`StatementNotions.OpenModuli.isCellCap_of_isCaps`), and open surfaces are compared as in part (1), by
systems of arcs that cut them into discs: `StatementNotions.OpenModuli.isHSplit_surfaceRims_iff` on
moduli spaces, `StatementNotions.OpenModuli.isQuasiFullyFaithful_discSystem` in the cellular category.
Flatness of the bimodule (part 1 of Lemma 6.3.1) is replaced by the flat resolutions of the module,
Theorem 4.3.2 (`ChainFactorization.DerivedExtension.barFlatResolution`), and
`ChainFactorization.DerivedExtension.exists_isHomotopyInitial` deduces the universal property, which
the source only asserts, along with Lemma 4.4.1. -/
theorem exists_homotopyUniversal_openClosedTCFT_proved :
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
                (OpenClosedChains.isHSplit_openInclusion K d L)).obj ⟨E, hE⟩)) :) := by
  refine ⟨fun Φ => (OpenClosedChains.exists_isHomotopyInitial_openInclusion Φ).1,
    fun Φ P p E η h => ?_⟩
  obtain ⟨hP, hE, _, hη, hi⟩ :=
    (OpenClosedChains.exists_isHomotopyInitial_openInclusion Φ).2 P p E η h
  exact ⟨hP, hE, hη, hi⟩

end ChainFactorization

end
