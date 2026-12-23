/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CharacterVariety.FreeGroupReduced
import Canon.Lemmas.CharacterVariety.QuadraticWord.All
import Canon.Lemmas.CharacterVariety.QuadraticWord.Glued

/-!
# The skein algebra of the group of a glued surface is reduced

The group with the one relator `Surface.gluingWord bs`, for blocks `bs` that use every generator
exactly once, is free if one of the blocks is a free circle, and otherwise it is the group of a
quadratic word (`Canon.Lemmas.CharacterVariety.QuadraticWord.Glued`).  Hence its skein algebra
over `ℂ` is reduced as soon as the skein algebras of the groups of the quadratic words are, and
these are reduced (`Canon.Lemmas.CharacterVariety.QuadraticWord.All`).

## Main statements

* `Surface.isReduced_groupSkeinAlgebra_gluingWord_of_forall`: the reduction to quadratic words.
* `Surface.isReduced_groupSkeinAlgebra_gluingWord`: the skein algebra is reduced.
-/

namespace Surface

open CharacterVariety

variable {α : Type*}

/-- **Reduction to quadratic words.**  Let the blocks `bs` use every generator of a finite set
exactly once.  If the skein algebra over `ℂ` of the group of every quadratic word on these
generators is reduced, then so is the skein algebra of the group with the one relator
`gluingWord bs`: that group is free when a block is a free circle, and is the group of a
quadratic word otherwise. -/
theorem isReduced_groupSkeinAlgebra_gluingWord_of_forall [Finite α] (bs : List (GluingBlock α))
    (h : IsGluingSystem bs)
    (hq : ∀ fs : List (QuadraticFactor α), IsQuadraticSystem fs →
      IsReduced (GroupSkeinAlgebra ℂ (PresentedGroup {quadraticWord fs}))) :
    IsReduced (GroupSkeinAlgebra ℂ (PresentedGroup {gluingWord bs})) := by
  by_cases hfree : ∃ d, GluingBlock.free d ∈ bs
  · obtain ⟨d, hd⟩ := hfree
    obtain ⟨e⟩ := nonempty_mulEquiv_freeGroup_gluingWord bs h.1 hd
    exact GroupSkeinAlgebra.isReduced_of_retract e.toMonoidHom e.symm.toMonoidHom
      (fun a => e.symm_apply_apply a) (isReduced_groupSkeinAlgebra_freeGroup _)
  · have hfree' : ∀ d, GluingBlock.free d ∉ bs := fun d hd => hfree ⟨d, hd⟩
    obtain ⟨e⟩ := nonempty_mulEquiv_presentedGroup_gluingWord bs h.1 hfree'
    exact GroupSkeinAlgebra.isReduced_of_retract e.toMonoidHom e.symm.toMonoidHom
      (fun a => e.symm_apply_apply a) (hq _ (isQuadraticSystem_flatMap_normal bs h hfree'))

/-- The skein algebra over `ℂ` of the group with the one relator `gluingWord bs` is reduced
when the blocks `bs` use every generator of a finite set exactly once. -/
theorem isReduced_groupSkeinAlgebra_gluingWord [Fintype α] [DecidableEq α]
    (bs : List (GluingBlock α)) (h : IsGluingSystem bs) :
    IsReduced (GroupSkeinAlgebra ℂ (PresentedGroup {gluingWord bs})) :=
  isReduced_groupSkeinAlgebra_gluingWord_of_forall bs h fun fs hfs =>
    isReduced_groupSkeinAlgebra_quadraticWord_of_isQuadraticSystem fs hfs

end Surface
