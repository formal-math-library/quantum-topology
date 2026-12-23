import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.FundamentalGroup.Peripheral
import Canon.Topology.IBundle
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.Smoothing
import Canon.Other.Proofs.Manifold.ThreeManifold.IBundle
import Canon.Other.Proofs.Manifold.ThreeManifold.Peripheral

/-!
# Peripheral structures and interval bundles in the two parts of the library

`FundamentalGroup.peripheralStructureB 3` compared with `Canon.peripheralStructure`, and interval
bundles over surfaces whose bases may live in another universe with
`Canon.IsIntervalBundleOverSurface`.

## Main results

* `Canon.peripheralStructure_eq_peripheralStructureB`: on a 3-manifold the structures agree.
* `Canon.preservesPeripheralStructure_iff`: so does their preservation.
* `Canon.IsIntervalBundleOverSurface.exists_isIBundle`: an interval bundle over a surface is one
  with a base in any universe.
-/

open Set
open scoped unitInterval

noncomputable section

universe u v w

namespace Canon

variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]

/-- The classes of the other part of the library are those of the boundary as a subset. -/
theorem peripheralStructure_eq_peripheralClassesB (x : M) :
    peripheralStructure x = FundamentalGroup.peripheralClassesB (manifoldBoundary 3 M) x := by
  ext S
  rw [FundamentalGroup.mem_peripheralClasses_iff]
  refine exists_congr fun a => and_congr Iff.rfl ?_
  have h : peripheralClass x a =
      {K | ∃ γ : Path (a : M) x,
        K = FundamentalGroup.peripheralSubgroupB (manifoldBoundary 3 M) a γ} :=
    Set.ext fun K => exists_congr fun γ => eq_comm
  rw [h]

/-- On a 3-manifold the two peripheral structures are equal. -/
theorem peripheralStructure_eq_peripheralStructureB
    (hM : TopManifold.IsTopologicalManifold 3 M) (x : M) :
    peripheralStructure x = FundamentalGroup.peripheralStructureB 3 M x := by
  rw [peripheralStructure_eq_peripheralClassesB, FundamentalGroup.peripheralStructureB,
    hM.boundary_eq_other]

/-- On 3-manifolds an isomorphism preserves the other part of the library's peripheral structures exactly when
it carries the one structure of this library onto the other. -/
theorem preservesPeripheralStructure_iff (hM : TopManifold.IsTopologicalManifold 3 M)
    (hN : TopManifold.IsTopologicalManifold 3 N) {x : M} {y : N}
    (φ : FundamentalGroup N y ≃* FundamentalGroup M x) :
    PreservesPeripheralStructure φ ↔
      Set.image (Set.image (Subgroup.map φ.toMonoidHom))
        (FundamentalGroup.peripheralStructureB 3 N y) =
      FundamentalGroup.peripheralStructureB 3 M x := by
  rw [PreservesPeripheralStructure, peripheralStructure_eq_peripheralStructureB hM,
    peripheralStructure_eq_peripheralStructureB hN]

/-- An interval bundle over a surface in the sense of the other part of the library is an interval bundle over
a surface of any universe: the base is second countable, hence as small as required. -/
theorem IsIntervalBundleOverSurface.exists_isIBundle (h : IsIntervalBundleOverSurface M) :
    ∃ (F : Type w) (_ : TopologicalSpace F) (p : M → F),
      TopManifold.IsTopologicalManifold 2 F ∧ IsIBundle p := by
  obtain ⟨B, _, hB, p, hp⟩ := h
  obtain ⟨X, _, ⟨χ⟩⟩ := hB.exists_homeomorph_type
  let χ' : B ≃ₜ ULift.{w} X := χ.trans Homeomorph.ulift.symm
  refine ⟨ULift.{w} X, inferInstance, χ' ∘ p,
    TopManifold.IsTopologicalManifold.ofOther (hB.of_homeomorph χ'), fun b => ?_⟩
  obtain ⟨e, he⟩ := hp (χ'.symm b)
  exact ⟨
    { toOpenPartialHomeomorph := e.toOpenPartialHomeomorph.trans
        (χ'.prodCongr (Homeomorph.refl I)).toOpenPartialHomeomorph
      baseSet := χ'.symm ⁻¹' e.baseSet
      open_baseSet := e.open_baseSet.preimage χ'.symm.continuous
      source_eq := by
        ext z
        simp [e.mem_source, χ']
      target_eq := by
        ext ⟨z, t⟩
        simp [e.mem_target, χ']
      proj_toFun := fun z hz => congrArg χ' (e.proj_toFun z (by simpa [e.mem_source] using hz)) },
    he⟩

end Canon
