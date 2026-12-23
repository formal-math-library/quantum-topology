/-
Isomorphic objects of the category of spin surfaces.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Category
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.CylinderRefl
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.GaugeIso
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.LagrangianChange

/-!
# Isomorphic spin surfaces

In the category of spin surfaces an object depends neither on the Lagrangian subspace nor on the
marks of its spin structure: an orientation-preserving diffeomorphism that pulls one spin
structure back to one isomorphic to the other gives an isomorphism.

## Main results

* `BordismB.ExtendedSpinSurface.nonempty_iso_withLagrangian`
* `BordismB.ExtendedSpinSurface.nonempty_iso_of_isPullback`
-/

open scoped Manifold ContDiff
open CategoryTheory Module Manifold.OrientedFrameBundle AlgebraicTopology
open Canon (SpinLinkedBordism)
open Canon.SpinLinkedBordism (idCylinder changeLagrangian changeLagrangian_comp)

noncomputable section

namespace BordismB.ExtendedSpinSurface

/-- Mutually inverse spin linked bordisms give an isomorphism. -/
theorem nonempty_iso_of_comp {S T : ExtendedSpinSurface} (M : SpinLinkedBordism S T)
    (N : SpinLinkedBordism T S) (h : (M.comp N).IsEquivalent (idCylinder S))
    (h' : (N.comp M).IsEquivalent (idCylinder T)) : Nonempty (S ≅ T) :=
  ⟨⟨homMk M, homMk N, Quotient.sound h, Quotient.sound h'⟩⟩

variable (S : ExtendedSpinSurface)

/-- Reading a cylinder between two Lagrangian subspaces there and back gives the identity. -/
theorem changeLagrangian_comp_isEquivalent_idCylinder {L L'}
    (hL : S.toExtendedSurface.surface.IsLagrangianB L)
    (hL' : S.toExtendedSurface.surface.IsLagrangianB L') :
    ((changeLagrangian S L hL L' hL').comp (changeLagrangian S L' hL' L hL)).IsEquivalent
      (idCylinder (S.withLagrangian L hL)) := by
  have h : (idCylinder (S.withLagrangian L hL)).IsEquivalent (changeLagrangian S L hL L hL) :=
    Canon.SpinLinkedBordism.idCylinder_isEquivalent_cylinder (S := S.withLagrangian L hL)
      (Canon.SpinLinkedBordism.comap_push_refl S)
  exact changeLagrangian_comp.trans
    ((h.symm.comp h.symm).trans (Canon.SpinLinkedBordism.idCylinder_comp _))

/-- **An object does not depend on the Lagrangian subspace.** -/
theorem nonempty_iso_withLagrangian
    (L : Submodule ℝ (singularCohomologyB ℝ S.toExtendedSurface.surface.carrier ℝ 1))
    (hL : S.toExtendedSurface.surface.IsLagrangianB L) : Nonempty (S ≅ S.withLagrangian L hL) :=
  nonempty_iso_of_comp
    (changeLagrangian S _ S.toExtendedSurface.isLagrangian L hL)
    (changeLagrangian S L hL _ S.toExtendedSurface.isLagrangian)
    (S.changeLagrangian_comp_isEquivalent_idCylinder _ _)
    (S.changeLagrangian_comp_isEquivalent_idCylinder _ _)

variable {S}

/-- **A diffeomorphism that pulls a spin structure back up to isomorphism gives an isomorphism
of objects.** -/
theorem nonempty_iso_of_isPullback {T : ExtendedSpinSurface}
    (φ : S.toExtendedSurface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.toExtendedSurface.surface.carrier)
    (hφ : S.toExtendedSurface.surface.orientation.Preserves
      T.toExtendedSurface.surface.orientation φ)
    (h : S.spin.IsPullback φ T.spin ∅) : Nonempty (S ≅ T) := by
  have hc : ContMDiff (𝓡 2) (𝓡 2) 1 φ := φ.contMDiff.of_le (by simp)
  obtain ⟨k, hk, e⟩ := (Manifold.RigidSpinStructure.isPullback_iff hφ hc).1 h
  let σ := Manifold.RigidSpinStructure.comap hφ hc T.spin
  have hσ : S.spin.IsPullback id σ ∅ :=
    Manifold.RigidSpinStructure.isPullback_id_iff.2
      ⟨k, hk, Manifold.RigidSpinStructure.transport_injective e⟩
  let S₀ : ExtendedSpinSurface := ⟨S.toExtendedSurface, σ⟩
  obtain ⟨M, N, h₁, h₂⟩ :=
    Canon.SpinLinkedBordism.exists_comp_isEquivalent_idCylinder_of_isPullback_id S₀ hσ
  obtain ⟨i⟩ := nonempty_iso_of_comp (S := S) (T := S₀) M N h₁ h₂
  obtain ⟨L, hL, ⟨g⟩⟩ := exists_spinIso_withLagrangian (S := S₀) φ hφ rfl
  obtain ⟨j⟩ := T.nonempty_iso_withLagrangian L hL
  exact ⟨i ≪≫ isoMk g ≪≫ j.symm⟩

end BordismB.ExtendedSpinSurface

end
