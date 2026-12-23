/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.System

/-!
# Labels at the edges of a system of tetrahedra

## Main definitions

* `DefectTQFT.SurgeryHQFT.Labelling`: degrees at the edges of a system that multiply along every
  triangle and are the same from both sides of a glued face.
-/

universe w'

namespace DefectTQFT.SurgeryHQFT

/-- Degrees at the edges of the tetrahedra of a system: they multiply along every triangle and
are the same from both sides of a glued face. -/
structure Labelling (G : Type w') [Group G] {W : Type} [TopologicalSpace W] {B : Set W}
    (T : TetraSystem W B) where
  /-- The degree of an edge, from its first to its second vertex. -/
  deg : Fin T.card → Fin 4 → Fin 4 → G
  trans : ∀ t a b d, a < b → b < d → deg t a d = deg t a b * deg t b d
  agree : ∀ a b, T.mate a = some b → ∀ i l : Fin 3, i < l →
    deg a.1 (a.2.succAbove i) (a.2.succAbove l) = deg b.1 (b.2.succAbove i) (b.2.succAbove l)

end DefectTQFT.SurgeryHQFT
