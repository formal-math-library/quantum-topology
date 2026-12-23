/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Group.PrincipalPinning

/-!
# Semisimple parts and maximal tori

In a connected reductive group over an algebraically closed field of characteristic zero the
semisimple part of every element of the Lie algebra is conjugate into a given maximal torus.

## Main results

* `HopfAlgebra.RootDecomposition.exists_adjoint_semisimplePart_mem`: the conjugation.
-/

noncomputable section

open HopfAlgebra Module WithConv

universe u

namespace HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- The semisimple part of a vector acts semisimply on every representation. -/
theorem isSemisimple_lieAction_semisimplePart (M : FDComod k H) (x : PointDerivation k H) :
    (M.lieAction x.semisimplePart).IsSemisimple :=
  Module.End.isSemisimple_of_top_le_iSup_eigenspace <|
    (Module.End.iSup_maxGenEigenspace_eq_top (M.lieAction x)).ge.trans
      (iSup_mono fun _ _ hv ↦ Module.End.mem_eigenspace_iff.2
        (FDComod.lieAction_semisimplePart_apply M x hv))

variable {X : Type u} [AddCommGroup X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι : Type*} {Y : Type u} [AddCommGroup Y] [Finite ι]
  {R : RootDatum ι X Y}

/-- **Semisimple parts are conjugate into a given maximal torus** of a reductive group. -/
theorem RootDecomposition.exists_adjoint_semisimplePart_mem [ConnectedSpace (PrimeSpectrum H)]
    (F : RootDecomposition φ R) (hH : IsReductive k H) (x : PointDerivation k H) :
    ∃ g, lieAdjointRepresentation k H g x.semisimplePart ∈ LinearMap.range (torusLieHom φ) := by
  obtain ⟨M, hM⟩ := exists_comodule_adjoin_coeffSpan_eq_top (k := k) (H := H)
  have htoral : PointDerivation.IsToral (Submodule.span k {x.semisimplePart}) := by
    refine ⟨fun ξ hξ η hη ↦ ?_, fun ξ hξ ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hξ
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hη
      rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hξ
      refine semisimplePart_eq_of_isSemisimple hM ?_
      rw [map_smul]
      exact Module.End.IsSemisimple_smul a (isSemisimple_lieAction_semisimplePart M x)
  obtain ⟨X', _, _, _, φ', hφ', hmax, hle⟩ := htoral.exists_minimal_isTorus_ker
  obtain ⟨ι', _, R', -, _, ⟨F'⟩⟩ := hH.exists_rootDecomposition hφ' fun ξ hξ ↦
    hH.mem_range_torusLieHom_of_forall_lie_eq_zero hφ' hmax hξ
  obtain ⟨g, hg⟩ := F'.isRootSpanned.exists_map_eq (ρ := lieAdjointRepresentation k H)
    hasExponentials_adjointRepresentation
    (fun g x y ↦ PointDerivation.adjoint_bracket g.ofConv x y) F.isRootSpanned
  exact ⟨g, range_torusLieHom φ ▸ hg _ (hle (Submodule.mem_span_singleton_self _))⟩

end HopfAlgebra
