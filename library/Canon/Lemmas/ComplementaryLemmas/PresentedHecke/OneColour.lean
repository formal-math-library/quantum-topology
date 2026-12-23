import Canon.Lemmas.ComplementaryLemmas.PresentedHecke.Polynomials
import Canon.Lemmas.ComplementaryLemmas.Soergel.Demazure

/-!
# One-colour relations in a model of the Soergel calculus

Consequences of the one-colour relations in every model: a strand is cut by a polynomial with
Demazure quotient `1`, a needle around a polynomial is its Demazure quotient, and the second
relation of a Frobenius object follows from the first.

## Main results

* `ComplementaryLemmas.SoergelCalculus.split_polyLeft_merge`
* `ComplementaryLemmas.SoergelCalculus.merge_split`
-/

noncomputable section

open Module CategoryTheory MonoidalCategory CoxeterMatrix.Realization

namespace ComplementaryLemmas.SoergelCalculus

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h]
  [Module.Free k h] [Module.Finite k h] {P : M.Realization k h} {W : Type*} [Group W]
  {cs : CoxeterSystem M W}

variable (D : P.DiagrammaticHeckeModel cs)

/-- Cutting a strand is a difference of two polynomials beside it. -/
theorem endDot_startDot {s : B} {δ : Dual k h} (hδ : δ (P.coroot s) = 1) :
    D.gens.endDot s ≫ D.gens.startDot s =
      D.gens.polyLeft (SymmetricAlgebra.ι k _ δ) (D.gens.obj s) - D.gens.polyRight
        (P.polyAction cs (cs.simple s) (SymmetricAlgebra.ι k _ δ)) (D.gens.obj s) := by
  have h1 : (D.gens.box 1 : 𝟙_ D.C ⟶ 𝟙_ D.C) = 𝟙 _ := by rw [map_one]; rfl
  have := D.forcing s (SymmetricAlgebra.ι k _ δ) 1 (by
    rw [polyAction_simple_linear, hδ, one_smul, mul_one, sub_sub_cancel])
  rw [h1, Category.id_comp] at this
  exact eq_sub_of_add_eq' this.symm

/-- A start dot at the left of a strand is a combination of split vertices with polynomials. -/
theorem startDot_strand {s : B} {δ : Dual k h} (hδ : δ (P.coroot s) = 1) :
    (λ_ _).inv ≫ D.gens.startDot s ▷ D.gens.obj s =
      D.gens.polyLeft (SymmetricAlgebra.ι k _ δ) (D.gens.obj s) ≫ D.gens.split s -
        D.gens.split s ≫ D.gens.obj s ◁ D.gens.polyLeft
          (P.polyAction cs (cs.simple s) (SymmetricAlgebra.ι k _ δ)) (D.gens.obj s) := by
  have h1 : D.gens.split s ≫ D.gens.endDot s ▷ D.gens.obj s = (λ_ _).inv := by
    rw [← cancel_mono (λ_ _).hom, Category.assoc, D.counit, Iso.inv_hom_id]
  rw [← h1, Category.assoc, ← comp_whiskerRight, endDot_startDot D hδ, ← polyRight_whiskerRight,
    polyLeft_comp, polyLeft_tensor, ← Preadditive.comp_sub]
  exact congrArg (D.gens.split s ≫ ·) (tensorRight (D.gens.obj s)).map_sub

/-- A polynomial at the right of a strand moves to its left, at the price of a broken strand. -/
theorem polyRight_eq {s : B} {f g : SymmetricAlgebra k (Dual k h)}
    (hg : SymmetricAlgebra.ι k _ (P.root s) * g = f - P.polyAction cs (cs.simple s) f) :
    D.gens.polyRight f (D.gens.obj s) =
      D.gens.polyLeft (P.polyAction cs (cs.simple s) f) (D.gens.obj s) +
        D.gens.endDot s ≫ (D.gens.box g : 𝟙_ D.C ⟶ 𝟙_ D.C) ≫ D.gens.startDot s := by
  have hs := polyAction_simple_simple P cs s f
  have := D.forcing s (P.polyAction cs (cs.simple s) f) (-g) (by rw [mul_neg, hg, hs, neg_sub])
  have hn : (D.gens.box (-g) : 𝟙_ D.C ⟶ 𝟙_ D.C) = -D.gens.box g := map_neg D.gens.box g
  rw [hs, hn, Preadditive.neg_comp, Preadditive.comp_neg] at this
  exact eq_add_of_add_neg_eq this.symm

/-- A polynomial enclosed by a needle is replaced by its Demazure quotient. -/
theorem split_polyLeft_merge {s : B} {f g : SymmetricAlgebra k (Dual k h)}
    (hg : SymmetricAlgebra.ι k _ (P.root s) * g = f - P.polyAction cs (cs.simple s) f) :
    D.gens.split s ≫ D.gens.obj s ◁ D.gens.polyLeft f (D.gens.obj s) ≫ D.gens.merge s =
      D.gens.polyLeft g (D.gens.obj s) := by
  have h1 : D.gens.split s ≫ D.gens.endDot s ▷ D.gens.obj s = (λ_ _).inv := by
    rw [← cancel_mono (λ_ _).hom, Category.assoc, D.counit, Iso.inv_hom_id]
  have h2 : D.gens.startDot s ▷ D.gens.obj s ≫ D.gens.merge s = (λ_ _).hom := by
    rw [← cancel_epi (λ_ _).inv, D.unit, Iso.inv_hom_id]
  rw [← polyRight_whiskerRight, polyRight_eq D hg, MonoidalPreadditive.add_whiskerRight,
    Preadditive.add_comp, Preadditive.comp_add, ← polyLeft_tensor, polyLeft_comp,
    reassoc_of% D.needle s, Limits.zero_comp, zero_add]
  simp only [comp_whiskerRight, Category.assoc]
  rw [h2, reassoc_of% h1]
  rfl

/-- A polynomial with Demazure quotient `1` cuts two parallel strands apart. -/
theorem id_eq_merge_split {s : B} {δ : Dual k h} (hδ : δ (P.coroot s) = 1) :
    𝟙 (D.gens.obj s ⊗ D.gens.obj s) =
      D.gens.merge s ≫ D.gens.split s ≫
          D.gens.obj s ◁ D.gens.polyLeft (SymmetricAlgebra.ι k _ δ) (D.gens.obj s) -
        D.gens.obj s ◁ D.gens.polyLeft
            (P.polyAction cs (cs.simple s) (SymmetricAlgebra.ι k _ δ)) (D.gens.obj s) ≫
          D.gens.merge s ≫ D.gens.split s := by
  have h2 : D.gens.startDot s ▷ D.gens.obj s ≫ D.gens.merge s = (λ_ _).hom := by
    rw [← cancel_epi (λ_ _).inv, D.unit, Iso.inv_hom_id]
  have key : D.gens.split s ▷ D.gens.obj s ≫ (α_ _ _ _).hom ≫ D.gens.obj s ◁
      ((D.gens.endDot s ≫ D.gens.startDot s) ▷ D.gens.obj s ≫ D.gens.merge s) = 𝟙 _ := by
    rw [comp_whiskerRight, Category.assoc, h2, MonoidalCategory.whiskerLeft_comp,
      ← associator_naturality_middle_assoc, triangle, ← comp_whiskerRight, ← comp_whiskerRight,
      D.counit', id_whiskerRight]
  have hs : (D.gens.polyLeft (SymmetricAlgebra.ι k _ δ) (D.gens.obj s) - D.gens.polyRight
      (P.polyAction cs (cs.simple s) (SymmetricAlgebra.ι k _ δ)) (D.gens.obj s)) ▷ D.gens.obj s =
      D.gens.polyLeft (SymmetricAlgebra.ι k _ δ) (D.gens.obj s ⊗ D.gens.obj s) -
        D.gens.obj s ◁ D.gens.polyLeft
          (P.polyAction cs (cs.simple s) (SymmetricAlgebra.ι k _ δ)) (D.gens.obj s) := by
    rw [polyLeft_tensor, ← polyRight_whiskerRight]
    exact (tensorRight (D.gens.obj s)).map_sub
  have hw (a b : D.gens.obj s ⊗ D.gens.obj s ⟶ D.gens.obj s) : D.gens.obj s ◁ (a - b) =
      D.gens.obj s ◁ a - D.gens.obj s ◁ b := (tensorLeft (D.gens.obj s)).map_sub
  rw [← key, endDot_startDot D hδ, hs, Preadditive.sub_comp, polyLeft_comp, hw,
    Preadditive.comp_sub, Preadditive.comp_sub, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.whiskerLeft_comp, ← reassoc_of% D.frobenius s]
  congr 1
  rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc, D.frobenius]

/-- The second relation of a Frobenius object follows from the first, if some linear form has
Demazure quotient `1`. -/
theorem merge_split {s : B} {δ : Dual k h} (hδ : δ (P.coroot s) = 1) :
    D.gens.obj s ◁ D.gens.split s ≫ (α_ _ _ _).inv ≫ D.gens.merge s ▷ D.gens.obj s =
      D.gens.merge s ≫ D.gens.split s := by
  have h0 : D.gens.split s ≫ D.gens.obj s ◁ D.gens.split s ≫ (α_ _ _ _).inv ≫
      D.gens.merge s ▷ D.gens.obj s = 0 := by
    rw [← reassoc_of% D.coassoc s, ← comp_whiskerRight, D.needle,
      MonoidalPreadditive.zero_whiskerRight, Limits.comp_zero]
  have h1 : D.gens.split s ≫ D.gens.obj s ◁ D.gens.polyLeft (SymmetricAlgebra.ι k _ δ)
      (D.gens.obj s) ≫ D.gens.obj s ◁ D.gens.split s ≫ (α_ _ _ _).inv ≫
        D.gens.merge s ▷ D.gens.obj s = D.gens.split s := by
    have hp := split_polyLeft_merge D (s := s) (f := SymmetricAlgebra.ι k _ δ) (g := 1) (by
      rw [polyAction_simple_linear, hδ, one_smul, mul_one, sub_sub_cancel])
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, polyLeft_comp, polyLeft_tensor,
      MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
      ← reassoc_of% D.coassoc s, ← comp_whiskerRight, ← comp_whiskerRight, hp, polyLeft_one,
      id_whiskerRight, Category.comp_id]
  rw [← Category.id_comp (D.gens.obj s ◁ D.gens.split s ≫ _), id_eq_merge_split D hδ,
    Preadditive.sub_comp]
  simp only [Category.assoc]
  rw [h0, h1, Limits.comp_zero, Limits.comp_zero, sub_zero]

end ComplementaryLemmas.SoergelCalculus
