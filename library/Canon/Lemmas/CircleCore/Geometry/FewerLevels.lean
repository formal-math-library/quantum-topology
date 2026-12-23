/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Geometry.ColourParts

/-!
# Surfaces with fewer levels

A surface with levels may be read with one level less, and so may the sheets over it.

## Main definitions

* `AdditionalLemmas.CircleCore.Stack.face`, `AdditionalLemmas.CircleCore.Colouring.face`: the surface without
  the level `i`.
-/

open CategoryTheory HigherBord HigherCat HigherCat.NUpleSimplicialSpace HigherFusion Set Simplicial
open scoped ContDiff Topology

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {a b l m : ℕ} {Z : Stack (b + 1)}

/-- The surface without the level `i`. -/
def Stack.face (Z : Stack (b + 1)) (i : Fin (b + 2)) : Stack b where
  M := Z.M
  c := Z.c ∘ i.succAbove
  contDiff := Z.contDiff
  mono := Z.mono.comp (Fin.strictMono_succAbove i).monotone
  regular j := Z.regular (i.succAbove j)

theorem Stack.face_le (Z : Stack (b + 1)) (i : Fin (b + 2)) :
    (Z.face i).c (Fin.last b) + 1 ≤ Z.c (Fin.last (b + 1)) + 1 :=
  add_le_add_left (Z.mono (Fin.le_last _)) 1

namespace Colouring

variable (Y : Colouring Z m) (i : Fin (b + 2))

/-- The colours without the level `i`. -/
def face : Colouring (Z.face i) m where
  stack β := (Y.stack β).face i
  part := Y.part
  c_eq β := congrArg (· ∘ i.succAbove) (Y.c_eq β)
  agree β := (Y.agree β).mono (Z.mono (Fin.zero_le _)) (Z.face i).c_lt.le (Z.face_le i)
  isInside β q hq := Y.isInside β q (hq.trans ((Y.stack β).face_le i))
  disjoint := Y.disjoint
  isCompact := Y.isCompact
  subset := Y.subset
  isInside_iUnion q hq := Y.isInside_iUnion q (hq.trans (Z.face_le i))

/-- Sheets without the level `i`. -/
theorem isPart_face (s : Fin m → (⦋a⦌ ⟶ ⦋1⦌)) (G : Y.Ground) :
    Z.IsPart (Y.site s G) (levelMap a (SimplexCategory.δ i.castSucc)) i.succAbove (Z.face i)
      ((Y.face i).site s G) where
  castSucc j := Fin.castSucc_succAbove_castSucc
  last := Fin.succAbove_ne_last_last (Fin.castSucc_lt_last i).ne
  c_eq _ := rfl
  agree := agree_self (Z.contDiff.differentiable (by simp))
  isInside q hq := interior_mono (subset_inter subset_rfl subset_rfl)
    ((Y.face i).isInside_iUnion q hq)
  isClosed := by
    change IsClosed ((⋃ β, Y.part β) \ ⋃ β, Y.part β)
    exact sdiff_self (a := ⋃ β, Y.part β) ▸ isClosed_empty
  le := le_rfl
  ground := subset_rfl
  left _ := subset_rfl
  right _ := subset_rfl
  left_or_right q hq hq' := absurd hq hq'

end Colouring

end AdditionalLemmas.CircleCore

end
