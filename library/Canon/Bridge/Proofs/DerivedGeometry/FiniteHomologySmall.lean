import Canon.Bridge.Proofs.DerivedGeometry.ModuleTStructure
import Canon.Lemmas.DerivedGeometry.DGModule.SmallModels
import Mathlib.CategoryTheory.ObjectProperty.Small

/-!
# Modules with finitely generated homology are small up to isomorphism

A module whose homology is finitely generated in each degree is quasi-isomorphic to one of a
small set of models, and quasi-isomorphic semifree modules are isomorphic in the homotopy
category.

## Main results

* `DerivedGeometry.essentiallySmall_hasFiniteHomology`.
-/

universe u

open CategoryTheory SSet

namespace DerivedGeometry

variable {k : Type u} [Field k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- Up to isomorphism in the homotopy category the modules with finitely generated homology in
every degree form a small set. -/
theorem essentiallySmall_hasFiniteHomology : ObjectProperty.EssentiallySmall.{u}
    (fun X : hoFunctor.obj (moduleCategory R) => ∃ M : SemifreeModule R.1.obj,
      (∀ n, M.toDGModule.HasFiniteHomology n) ∧ Nonempty (X ≅ hoObj (moduleObject R M))) := by
  obtain ⟨S, hS, hS'⟩ := SemifreeModule.exists_small_models R.1.obj
  refine ⟨ObjectProperty.ofObj fun G : S => hoObj (moduleObject R G.1), inferInstance,
    fun X ⟨M, hM, ⟨e⟩⟩ => ?_⟩
  obtain ⟨G, hG, H, f, g, hf, hg⟩ := hS' M hM
  obtain ⟨a⟩ := nonempty_hoObj_iso_of_quasiIso hf
  obtain ⟨b⟩ := nonempty_hoObj_iso_of_quasiIso hg
  exact ⟨_, ⟨⟨G, hG⟩⟩, ⟨e ≪≫ a.symm ≪≫ b⟩⟩

end DerivedGeometry
