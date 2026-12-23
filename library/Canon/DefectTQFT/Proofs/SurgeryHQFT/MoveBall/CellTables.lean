/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Values

/-!
# Colours and coupons of the cells by their missed place

A cell is known from the place it misses: its faces have the colours of the triangles of the
other four, and its coupon is that of those four in its sign.

## Main definitions

* `DefectTQFT.MoveBall.triangleColours`: ten colours at the faces of the five cells.

## Main results

* `DefectTQFT.MoveBall.cellColour_eq_table`: the colours of the twenty faces.
* `DefectTQFT.MoveBall.FiveCells.obj_of_missed`, `DefectTQFT.MoveBall.FiveCells.coupon_of_missed`:
  colours and coupons of the dual data of a side.
* `DefectTQFT.MoveBall.FiveCells.obj_port_of_missed`: the colours at the ports of a coupon.
-/

open CategoryTheory MonoidalCategory TensorCat Set

universe w' v

noncomputable section

namespace DefectTQFT.MoveBall

open SurgeryHQFT (placeColour)

/-- **Ten colours at the faces of the five cells**, the face of a cell named by the vertex it
leaves out: `A` to `Z` stand for the triangles `034`, `023`, `024`, `013`, `014`, `123`, `134`,
`124`, `234` and `012`. -/
def triangleColours {α : Type*} (A B E F G Q S T V Z : α) : Fin 5 → Fin 4 → α :=
  ![![V, S, T, Q], ![V, A, E, B], ![S, A, G, F], ![T, E, G, Z], ![Q, B, F, Z]]

namespace FiveCells

variable {G : Type w'} [Group G] (g : Fin 5 → Fin 5 → G)
  (hg : ∀ a b d, a < b → b < d → g a d = g a b * g b d)
  {C : Type*} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C] {γ : Grading G C}
  (c : ∀ g, (γ.component g).FullSubcategory) (N : NeutralBraiding C)
  (hN : ∀ {Y : C}, γ.component 1 Y → N.mem Y) {K : Set (ℝ × ℝ × ℝ)} {P : Finset (Fin 5)}
  (F : FiveCells K P) (σ i : Bool) {t : Fin (sideSet P i).card} {l : Fin 5}
  (hl : missed P i t = l)
include hl

/-- The colours of the data of a side are those of its cells. -/
theorem obj_of_missed (j : Fin 4) :
    ((F.labelling σ g hg i).data c N hN).obj (t, j) = cellColour g hg c l j := by
  subst hl
  rfl

/-- The coupons of the data of a side are those of its cells in their signs. -/
theorem coupon_of_missed :
    Arrow.mk (((F.labelling σ g hg i).data c N hN).coupon t) =
      cellCoupon g hg c N hN l (cellSign σ i l) := by
  subst hl
  rfl

/-- The colours at the ports of a coupon. -/
theorem obj_port_of_missed {p : Bool} (hp : cellSign σ i l = p) (top : Bool) (x : Fin 2) :
    ((F.labelling σ g hg i).data c N hN).obj (t, (F.system σ i).port t top x) =
      cellColour g hg c l (if p == top then ![1, 3] x else ![2, 0] x) := by
  subst hl hp
  rfl

end FiveCells

variable {k : Type v} [Field k] {G : Type w'} [Group G] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] (S : BraidedGCrossed k G C)
  (c : ∀ g, (S.grading.component g).FullSubcategory) (g : Fin 5 → Fin 5 → G)
  (hg : ∀ a b d, a < b → b < d → g a d = g a b * g b d)

omit [MonoidalLinear k C] [PivotalCategoryB C] in
/-- **The colours of the twenty faces**, each that of the three places of the face. -/
theorem cellColour_eq_table (l : Fin 5) (j : Fin 4) :
    cellColour g hg c l j = triangleColours (placeColour S c g hg 0 3 4)
      (placeColour S c g hg 0 2 3) (placeColour S c g hg 0 2 4) (placeColour S c g hg 0 1 3)
      (placeColour S c g hg 0 1 4) (placeColour S c g hg 1 2 3) (placeColour S c g hg 1 3 4)
      (placeColour S c g hg 1 2 4) (placeColour S c g hg 2 3 4) (placeColour S c g hg 0 1 2)
      l j := by
  fin_cases l <;> fin_cases j <;>
    exact cellColour_eq_placeColour S c g hg _ _ (by decide) (by decide) rfl rfl rfl

end DefectTQFT.MoveBall

end
