/-
Trivialisations of a map with empty total space.
-/
import Mathlib.Topology.FiberBundle.Trivialization

/-!
# The empty bundle

A map whose total space is empty is a bundle with empty fibre: it has a trivialisation, with
the empty fibre, whose base set is the whole base.  Conversely a map with a trivialisation
whose fibre is empty has empty total space.
-/

namespace FactorizationHomology

variable {B F Z : Type*} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace Z]

/-- A map whose total space is empty has a trivialisation with empty fibre over the whole
base. -/
theorem exists_trivialization_of_isEmpty [IsEmpty Z] [IsEmpty F] (proj : Z → B) :
    ∃ e : Bundle.Trivialization F proj, e.baseSet = Set.univ :=
  ⟨{  toFun := fun z => isEmptyElim z
      invFun := fun p => isEmptyElim p.2
      source := Set.univ
      target := Set.univ
      map_source' := fun z _ => isEmptyElim z
      map_target' := fun p _ => isEmptyElim p.2
      left_inv' := fun z _ => isEmptyElim z
      right_inv' := fun p _ => isEmptyElim p.2
      open_source := isOpen_univ
      open_target := isOpen_univ
      continuousOn_toFun := fun z _ => isEmptyElim z
      continuousOn_invFun := fun p _ => isEmptyElim p.2
      baseSet := Set.univ
      open_baseSet := isOpen_univ
      source_eq := Set.preimage_univ.symm
      target_eq := Set.ext fun p => isEmptyElim p.2
      proj_toFun := fun z _ => isEmptyElim z }, rfl⟩

/-- A map with a trivialisation whose fibre is empty has empty total space. -/
theorem isEmpty_of_trivialization [IsEmpty F] {proj : Z → B} (e : Bundle.Trivialization F proj) :
    IsEmpty Z :=
  ⟨fun z => isEmptyElim (e z).2⟩

end FactorizationHomology
