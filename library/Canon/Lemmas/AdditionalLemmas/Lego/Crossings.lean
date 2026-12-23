/-
Classes of paths which cross from one pair of pants to another one.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.PantsPaths
import Canon.Lemmas.StableMappingClass.Holed.Marking

/-!
# Paths through two pairs of pants

Let `F` and `G` map the closed pair of pants to a space such that the right hole of each of them is
the left hole of the other one, run through backwards.  From the outer circle of `F` one comes to
that of `G` through the right hole or through the left one.  The loops around the holes and the
outer circles can be written with these two crossings and with one of the loops.

## Main definitions

* `AdditionalLemmas.Lego.PantsPaths.crossing`: through the right hole of `F`.
* `AdditionalLemmas.Lego.PantsPaths.rightTail`, `leftTail`, `rim`: the circles, as loops at the lowest
  point of the outer circle.

## Main results

* `AdditionalLemmas.Lego.PantsPaths.IsNext.leftTail_eq`, `IsNext.rightTail_eq`, `IsNext.rim_eq`: the
  loops of one pair of pants from those of the other one.
* `AdditionalLemmas.Lego.PantsPaths.IsNext.mapClass_exchange`: maps which exchange them.
-/

open Path.Homotopic.Quotient (mk trans_assoc trans_symm_trans symm_trans_trans symm_trans_eq
  symm_symm_eq)
open StableMappingClass (mapClass mapClass_trans mapClass_symm)

noncomputable section

namespace AdditionalLemmas.Lego.PantsPaths

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (F G : C(closedPants, Y))

/-- From the outer circle through the right hole to the outer circle of the next pair of pants. -/
def crossing (h : F right = G left) : Path.Homotopic.Quotient (F outer) (G outer) :=
  (mapClass F h rfl (mk rightOuter)).symm.trans (mapClass G rfl rfl (mk leftOuter))

/-- Around the right hole. -/
def rightTail : Path.Homotopic.Quotient (F outer) (F outer) :=
  mapClass F rfl rfl ((mk rightOuter).symm.trans ((mk rightLoop).trans (mk rightOuter)))

/-- Around the left hole. -/
def leftTail : Path.Homotopic.Quotient (F outer) (F outer) :=
  mapClass F rfl rfl ((mk leftOuter).symm.trans ((mk leftLoop).trans (mk leftOuter)))

/-- Along the outer circle. -/
def rim : Path.Homotopic.Quotient (F outer) (F outer) :=
  mapClass F rfl rfl (mk outerLoop)

/-- The outer circle goes around both holes. -/
theorem rim_eq_trans : rim F = (rightTail F).trans (leftTail F) := by
  rw [rim, mk_outerLoop, rightTail, leftTail, ← mapClass_trans]
  simp only [trans_assoc]

variable {F G}

/-- The right hole of `F` is the left hole of `G`, run through backwards. -/
def IsNext (F G : C(closedPants, Y)) : Prop :=
  ∀ t, G (leftLoop.symm t) = F (rightLoop t)

namespace IsNext

variable (h : IsNext F G)
include h

/-- The common point. -/
theorem right_eq : F right = G left := by
  simpa using (h 0).symm

/-- The common circle. -/
theorem mapClass_leftLoop : mapClass G rfl rfl (mk leftLoop) =
    (mapClass F h.right_eq h.right_eq (mk rightLoop)).symm := by
  rw [← mapClass_symm, ← Path.Homotopic.Quotient.mk_symm]
  refine congrArg mk (Path.ext (funext fun t => ?_))
  have := h (unitInterval.symm t)
  rwa [Path.symm_apply, Function.comp_apply, unitInterval.symm_symm] at this

/-- Around the left hole of `G`. -/
theorem leftTail_eq : leftTail G = (crossing F G h.right_eq).symm.trans
    ((rightTail F).symm.trans (crossing F G h.right_eq)) := by
  rw [leftTail, rightTail, crossing, mapClass_trans _ _ rfl, mapClass_trans _ _ rfl,
    mapClass_trans _ _ h.right_eq, mapClass_trans _ _ h.right_eq, h.mapClass_leftLoop,
    mapClass_symm, mapClass_symm]
  simp only [symm_trans_eq, symm_symm_eq, trans_assoc, trans_symm_trans]

/-- Around the right hole of `F`. -/
theorem rightTail_eq : rightTail F = (crossing F G h.right_eq).trans
    ((rim G).symm.trans ((rightTail G).trans (crossing F G h.right_eq).symm)) := by
  rw [rim_eq_trans, h.leftTail_eq]
  simp only [symm_trans_eq, symm_symm_eq, trans_assoc, trans_symm_trans, symm_trans_trans]
  rw [Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]

/-- **The outer circle of `G`.** -/
theorem rim_eq (h' : IsNext G F) : rim G = (crossing G F h'.right_eq).trans
    ((rim F).symm.trans ((rightTail F).trans ((crossing G F h'.right_eq).symm.trans
      ((crossing F G h.right_eq).symm.trans ((rightTail F).symm.trans
        (crossing F G h.right_eq)))))) := by
  rw [rim_eq_trans, h.leftTail_eq, h'.rightTail_eq]
  simp only [trans_assoc]

end IsNext

/-! ### Images -/

/-- The image of the image of a class. -/
theorem mapClass_map (k : C(Y, Z)) {F' : C(closedPants, Z)} (hF : ∀ p, k (F p) = F' p)
    {p q : closedPants} {x y : Y} {x' y' : Z} (hp : F p = x) (hq : F q = y) (hx : k x = x')
    (hy : k y = y') (hp' : F' p = x') (hq' : F' q = y') (P : Path.Homotopic.Quotient p q) :
    mapClass k hx hy (mapClass F hp hq P) = mapClass F' hp' hq' P := by
  obtain rfl : k.comp F = F' := ContinuousMap.ext hF
  exact StableMappingClass.mapClass_mapClass _ _ _ _ _ _ _ _ _

/-- A map carries crossings to crossings. -/
theorem mapClass_crossing (k : C(Y, Z)) {F' G' : C(closedPants, Z)} (hF : ∀ p, k (F p) = F' p)
    (hG : ∀ p, k (G p) = G' p) (h : F right = G left) (h' : F' right = G' left) :
    mapClass k (hF outer) (hG outer) (crossing F G h) = crossing F' G' h' := by
  rw [crossing, mapClass_trans _ _ (hG left), mapClass_symm,
    mapClass_map k hF _ _ _ _ h' rfl, mapClass_map k hG _ _ _ _ rfl rfl, crossing]

/-- **The exchange.**  A map which exchanges the two pairs of pants exchanges the crossings and the
outer circles, and carries the loop around the right hole to the loop on the other side. -/
theorem IsNext.mapClass_exchange (h : IsNext F G) (h' : IsNext G F) {k : C(Y, Y)}
    (hF : ∀ p, k (F p) = G p) (hG : ∀ p, k (G p) = F p) :
    mapClass k (hF outer) (hG outer) (crossing F G h.right_eq) = crossing G F h'.right_eq ∧
      mapClass k (hG outer) (hF outer) (crossing G F h'.right_eq) = crossing F G h.right_eq ∧
      mapClass k (hF outer) (hF outer) (rightTail F) = (crossing G F h'.right_eq).trans
        ((rim F).symm.trans ((rightTail F).trans (crossing G F h'.right_eq).symm)) ∧
      mapClass k (hF outer) (hF outer) (rim F) = rim G :=
  ⟨mapClass_crossing k hF hG _ _, mapClass_crossing k hG hF _ _,
    (mapClass_map k hF _ _ _ _ _ _ _).trans h'.rightTail_eq, mapClass_map k hF _ _ _ _ _ _ _⟩

end AdditionalLemmas.Lego.PantsPaths
