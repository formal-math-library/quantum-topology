/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.RowTranspose
import Canon.Lemmas.StateSum.RowNatural
import Canon.FieldTheoryResults.SurgeryHQFT.CouponBraid

/-!
# The weights of a level of coupons

A row is cut by sides from the bottom to the top into its segments.  On the vectors of a segment
between two such sides a coupon acts by postcomposition; this is its weight.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.slotsHom`, `FieldTheoryResults.SurgeryHQFT.endHom`: morphisms of the slits and of
  the ends of a row.
* `FieldTheoryResults.SurgeryHQFT.segsMap`: a level of coupons on the slits of a row.
* `FieldTheoryResults.SurgeryHQFT.segWeight`: the weight of a coupon.

## Main results

* `FieldTheoryResults.SurgeryHQFT.comp_segsMap_cons`, `FieldTheoryResults.SurgeryHQFT.comp_segsMap_pass`: the weights
  give the action on vectors cut into segments.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat CategoryTheory.Semisimple
open CenterInduction Pivotal StateSum TensorCat.Grading TensorCat.Grading.GCentre
open DefectTQFT DefectTQFT.SurgeryHQFT

universe w w' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RightRigidCategory C] {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] {J : Type*} {S S' : J → C}
  {ι : Type} (hi lo : ι → J)

variable (R S S') in
/-- A morphism of the slits on the unit object, moved beside the object `X` at the end. -/
def slotsHom {ts ts' : List (G × J × J)}
    (m : slotsObj S S' R ts (𝟙_ C) ⟶ slotsObj S S' R ts' (𝟙_ C)) (X : C) :
    slotsObj S S' R ts X ⟶ slotsObj S S' R ts' X :=
  (slotsObjIso R S S' ts X).hom ≫ X ◁ m ≫ (slotsObjIso R S S' ts' X).inv

variable (R S S') in
/-- A morphism of the ends in front of the same slits. -/
def endHom (ts : List (G × J × J)) {X X' : C} (f : X ⟶ X') :
    slotsObj S S' R ts X ⟶ slotsObj S S' R ts X' :=
  (slotsObjIso R S S' ts X).hom ≫ f ▷ slotsObj S S' R ts (𝟙_ C) ≫
    (slotsObjIso R S S' ts X').inv

omit [Group G] [MonoidalPreadditive C] in
/-- Morphisms of the slits commute with morphisms of the ends. -/
theorem endHom_slotsHom {ts ts' : List (G × J × J)}
    (m : slotsObj S S' R ts (𝟙_ C) ⟶ slotsObj S S' R ts' (𝟙_ C)) {X X' : C} (f : X ⟶ X') :
    endHom R S S' ts f ≫ slotsHom R S S' m X' = slotsHom R S S' m X ≫ endHom R S S' ts' f := by
  simp [slotsHom, endHom, ← whisker_exchange_assoc]

omit [Group G] [MonoidalPreadditive C] in
/-- Morphisms of the ends compose. -/
theorem endHom_comp (ts : List (G × J × J)) {X X' X'' : C} (f : X ⟶ X') (g : X' ⟶ X'') :
    endHom R S S' ts f ≫ endHom R S S' ts g = endHom R S S' ts (f ≫ g) := by
  simp [endHom]

variable {M : ℕ} (inputs outputs : Fin M → List (G × ι)) (shift : Fin M → G)
  (mc : ∀ c, slotsObj S S' R (dualRow hi lo ((outputs c).map (moveLabel (shift c)))) (𝟙_ C) ⟶
    slotsObj S S' R (dualRow hi lo ((inputs c).map (moveLabel (shift c)))) (𝟙_ C))

/-- The slits of a level of coupons moved segment by segment. -/
def segsMap : ∀ (segs : List (Fin M ⊕ (G × ι))) (X : C),
    slotsObj S S' R (dualRow hi lo (layerBottom outputs shift segs)) X ⟶
      slotsObj S S' R (dualRow hi lo (layerTop inputs shift segs)) X
  | [], X => 𝟙 X
  | .inl c :: r, X =>
    eqToHom ((congrArg (fun l => slotsObj S S' R l X) (List.map_append ..)).trans
        (slotsObj_append S S' _ _ X).symm) ≫
      slotsHom R S S' (mc c) _ ≫
      endHom R S S' _ (segsMap r X) ≫
      eqToHom ((slotsObj_append S S' _ _ X).trans
        (congrArg (fun l => slotsObj S S' R l X) (List.map_append ..).symm))
  | .inr a :: r, X => segsMap r X ▷ cutObj S S' R (dualSlit hi lo a)

variable (k) in
/-- The weight of the coupon `c` between the sides `t` and `t'`. -/
def segWeight (c : Fin M) (t t' : J) :
    (S t ⟶ slotsObj S S' R (dualRow hi lo ((outputs c).map (moveLabel (shift c)))) (S t')) →ₗ[k]
      (S t ⟶ slotsObj S S' R (dualRow hi lo ((inputs c).map (moveLabel (shift c)))) (S t')) :=
  Linear.rightComp k (S t) (slotsHom R S S' (mc c) (S t'))

omit [MonoidalPreadditive C] in
/-- The vectors of a segment in front of those of the rest of a row. -/
theorem comp_segsMap_cons (c : Fin M) (r : List (Fin M ⊕ (G × ι))) {X : C} (t t' : J)
    (a : S t ⟶ slotsObj S S' R (dualRow hi lo ((outputs c).map (moveLabel (shift c)))) (S t'))
    (b : S t' ⟶ slotsObj S S' R (dualRow hi lo (layerBottom outputs shift r)) X) :
    a ≫ endHom R S S' _ b ≫
        eqToHom ((slotsObj_append S S' _ _ X).trans
          (congrArg (fun l => slotsObj S S' R l X) (List.map_append ..).symm)) ≫
        segsMap hi lo inputs outputs shift mc (.inl c :: r) X =
      segWeight k hi lo inputs outputs shift mc c t t' a ≫
        endHom R S S' _ (b ≫ segsMap hi lo inputs outputs shift mc r X) ≫
        eqToHom ((slotsObj_append S S' _ _ X).trans
          (congrArg (fun l => slotsObj S S' R l X) (List.map_append ..).symm)) := by
  have key : ∀ {T A A' B B' Y Z : C} (f : T ⟶ A) (g : A ⟶ B) (h : B = Z) (h' : Z = B)
      (m : B ⟶ B') (e : B' ⟶ Y) (m' : A ⟶ A') (g' : A' ⟶ B'),
      g ≫ m = m' ≫ g' →
        f ≫ g ≫ eqToHom h ≫ eqToHom h' ≫ m ≫ e = (f ≫ m') ≫ g' ≫ e := by
    rintro T A A' B B' Y Z f g rfl h' m e m' g' hm
    simp [reassoc_of% hm]
  refine (key a _ _ _ _ _ _ _ (endHom_slotsHom (mc c) b)).trans ?_
  refine congrArg (_ ≫ ·) ?_
  rw [← endHom_comp]
  exact (Category.assoc _ _ _).symm

omit [MonoidalPreadditive C] in
/-- The vectors of a slit that passes in front of those of the rest of a row. -/
theorem comp_segsMap_pass (s : G × ι) (r : List (Fin M ⊕ (G × ι))) {X : C} (t t' : J)
    (a : S t ⟶ S t' ⊗ cutObj S S' R (dualSlit hi lo s))
    (b : S t' ⟶ slotsObj S S' R (dualRow hi lo (layerBottom outputs shift r)) X) :
    (a ≫ b ▷ cutObj S S' R (dualSlit hi lo s)) ≫
        segsMap hi lo inputs outputs shift mc (.inr s :: r) X =
      a ≫ (b ≫ segsMap hi lo inputs outputs shift mc r X) ▷ cutObj S S' R (dualSlit hi lo s) := by
  simp only [segsMap, comp_whiskerRight]
  exact Category.assoc _ _ _

end FieldTheoryResults.SurgeryHQFT

end
