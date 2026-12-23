/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Uniqueness.PlanarStates

/-!
# The state of a disc without holes

A family of discs inside the bounding circle may be empty. The unit, as a state without circles, can
be continued along the disc without holes.

## Main results

* `AdditionalLemmas.CircleCore.exists_disc`
-/

open CategoryTheory HigherBord HigherCat HigherCat.NUpleSimplicialSpace
open Published3 (IsInjectivelyFibrant)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

open Discs DiscFamily

/-- **The disc without holes** gives a state on the bounding circle. -/
theorem exists_disc {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
    (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)))
    (hR : IsInjectivelyFibrant (Functor.uncurry.obj R)) (hR' : IsSymmetricMonoidal R) :
    ∃ (r : Chain (Fill f circle) 0) (c : Continuation f r), c.surface.discs = ∅ ∧
      (c.chain.face 1).cell.1 ∈ (unitCells R _ _).obj _ := by
  let F : DiscFamily 0 :=
    ⟨fun j => j.elim0, fun {j} => j.elim0, fun {j} => j.elim0, fun {j} => j.elim0⟩
  obtain ⟨A, hA⟩ := exists_surfaces F fun j => j.elim0
  obtain ⟨Z, hZ, hZA⟩ := hA A le_rfl
  obtain ⟨s, -⟩ := ColouredSurfaces.exists_state (f := f) h₀ hR hR' hZA fun j => j.elim0
  refine ⟨_, continuation s 0, (hZ 0).discs.trans (by simp [DiscFamily.fold]), ?_⟩
  have h : SegalGamma.unitHom (1 : ℕ) = SegalGamma.ofFun (0 : Fin 0 → Fin 2) :=
    SegalGamma.hom_ext (Fin.cases rfl fun j => j.elim0)
  rw [continuation_face]
  exact ⟨s.low.1, congrArg (fun t => ((gridsMap t (𝟙 _) (𝟙 _)).app _).app _ s.low.1) h⟩

end AdditionalLemmas.CircleCore

end
