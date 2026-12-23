/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.RT.Theory
import Canon.Homfly.GraphBasis.Proofs.Existence.SpineModel
import Canon.Homfly.GraphBasis.Proofs.Spanning.CutPreparation
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Bridge.Proofs.Ribbons
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Spanning.LoopHandlebody

/-!
# The loops of the standard handlebody in its drawing space

The filling of the standard surface by the standard handlebody reads the handlebody in the cube.
The coloured loops of the handlebody give vectors in the space of that surface.

## Main definitions

* `ShortProofs.SurgeryHQFT.loopModel`: the filling whose drawing space is used.
* `ShortProofs.SurgeryHQFT.loopVectors`: the vectors of the coloured loops.
-/

open scoped Manifold ContDiff
open Set CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB FieldTheoryResults.SurgeryHQFT
open SkeinStructure.GraphBasis DefectTQFT

noncomputable section

universe v u

namespace ShortProofs.SurgeryHQFT

variable {C : Type u}

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The standard surface of genus `g`, with no marked point. -/
abbrev loopSurface (g : ℕ) : DecoratedSurface C :=
  spineSurface g 0 Fin.elim0

/-- The standard handlebody with a filling whose drawing space is the part of the cube over its
inside. -/
abbrev loopModel [Limits.HasZeroMorphisms C] (g : ℕ) :
    DecoratedCobordism DecoratedSurface.empty (loopSurface g : DecoratedSurface C) :=
  spineFilling g 0 Fin.elim0

variable [BraidedCategory C] [Preadditive C] {k : Type v} [Field k] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} {r : k}

/-- The vectors of the colourings of the loops in the standard handlebody. -/
def loopVectors (Z : RTTheory k θ r) {g : ℕ} (hg : 0 < g) (p₀ : (Model.surface g).carrier) :
    Set (Z.obj (loopSurface g)) :=
  {v | ∃ (γ : GraphColours (modelLoops hg p₀) C)
      (T : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
        (S' := (loopSurface g : DecoratedSurface C)) (Model.bordism g)),
    T.figure = γ.figure ∧ v = DefectTQFT.fillingVector Z.map Z.unit
      (⟨Model.bordism g, T, 0⟩ : DecoratedCobordism DecoratedSurface.empty (loopSurface g))}

end ShortProofs.SurgeryHQFT

end
