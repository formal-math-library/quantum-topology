import Canon.Lemmas.CategoryTheory.MatMonoidal.Twist
import Canon.Lemmas.CategoryTheory.MatMonoidal.Rigid
import Canon.Lemmas.CategoryTheory.MatMonoidal.Braided
import Canon.Lemmas.Tangle.Ribbon.Valuation

/-!
# The generators of the presented ribbon category in the additive envelope

Let `θ` be an automorphism of the identity functor of a braided monoidal preadditive category `C`
with right duals and `U` a finite family of objects of `C`, an object of the additive envelope
`Mat_ C`. The valuation `TangleB.RibbonCat.valuation (Mat_.twist θ) U` sends the generators of the
presented ribbon category to matrices over `C`. Their entries are the values of the same
generators under the valuations `TangleB.RibbonCat.valuation θ (U.X x)` at the members of the
family, at the indices at which the two ends of every strand carry the same member, and they
vanish at all other indices:

* `Mat_.crossing_hom_apply_self`, `Mat_.crossing_hom_apply_of_ne`, `Mat_.crossing_inv_apply_self`,
  `Mat_.crossing_inv_apply_of_ne`: the two crossings of two families;
* `Mat_.gen_cup_true_apply_self`, …, `Mat_.gen_cap_false_apply_of_ne`: the cups and the caps of
  both signs.
-/

open CategoryTheory MonoidalCategory BraidedCategory Autonomous Autonomous.WordCat
attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon

universe v u

namespace CategoryTheory.Mat_

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C]

/-! ### Crossings -/

/-- The positive crossing of two families, between the unitors of the two-letter words, is the
monomial morphism of the positive crossings of their members. -/
theorem crossing_hom_eq_mono (M N : Mat_ C) :
    (M ◁ (ρ_ N).hom ≫ (β_ M N).hom ≫ N ◁ (ρ_ M).inv :
        M ⊗ (N ⊗ 𝟙_ (Mat_ C)) ⟶ N ⊗ (M ⊗ 𝟙_ (Mat_ C))) =
      mono (M := tensorObj M (tensorObj N unitSingle)) (N := tensorObj N (tensorObj M unitSingle))
        (fun p => (p.2.1, p.1, PUnit.unit)) fun p =>
          M.X p.1 ◁ (ρ_ (N.X p.2.1)).hom ≫ (β_ (M.X p.1) (N.X p.2.1)).hom ≫
            N.X p.2.1 ◁ (ρ_ (M.X p.1)).inv := by
  rw [braiding_def]
  simp only [braiding_hom_def, whiskerLeft_def, rightUnitor_hom_def, rightUnitor_inv_def,
    id_eq_mono, tensorHom_mono, mono_comp_mono]
  refine mono_congr fun p => ⟨rfl, ?_⟩
  simp

/-- The negative crossing of two families, between the unitors of the two-letter words, is the
monomial morphism of the negative crossings of their members. -/
theorem crossing_inv_eq_mono (M N : Mat_ C) :
    (M ◁ (ρ_ N).hom ≫ (β_ N M).inv ≫ N ◁ (ρ_ M).inv :
        M ⊗ (N ⊗ 𝟙_ (Mat_ C)) ⟶ N ⊗ (M ⊗ 𝟙_ (Mat_ C))) =
      mono (M := tensorObj M (tensorObj N unitSingle)) (N := tensorObj N (tensorObj M unitSingle))
        (fun p => (p.2.1, p.1, PUnit.unit)) fun p =>
          M.X p.1 ◁ (ρ_ (N.X p.2.1)).hom ≫ (β_ (N.X p.2.1) (M.X p.1)).inv ≫
            N.X p.2.1 ◁ (ρ_ (M.X p.1)).inv := by
  rw [braiding_def]
  simp only [braiding_inv_def, whiskerLeft_def, rightUnitor_hom_def, rightUnitor_inv_def,
    id_eq_mono, tensorHom_mono, mono_comp_mono]
  refine mono_congr fun p => ⟨rfl, ?_⟩
  simp

/-- The entry of the positive crossing of two families at the indices at which both strands keep
their members is the positive crossing of the two members. -/
theorem crossing_hom_apply_self (M N : Mat_ C) (x : M.ι) (y : N.ι) :
    (M ◁ (ρ_ N).hom ≫ (β_ M N).hom ≫ N ◁ (ρ_ M).inv :
        M ⊗ (N ⊗ 𝟙_ (Mat_ C)) ⟶ N ⊗ (M ⊗ 𝟙_ (Mat_ C)))
        (x, y, PUnit.unit) (y, x, PUnit.unit) =
      M.X x ◁ (ρ_ (N.X y)).hom ≫ (β_ (M.X x) (N.X y)).hom ≫ N.X y ◁ (ρ_ (M.X x)).inv := by
  rw [crossing_hom_eq_mono]
  exact mono_apply_self (M := tensorObj M (tensorObj N unitSingle))
    (N := tensorObj N (tensorObj M unitSingle)) _ _ (x, y, PUnit.unit)

/-- The entries of the positive crossing of two families vanish at the indices at which a strand
changes its member. -/
theorem crossing_hom_apply_of_ne (M N : Mat_ C) {x x' : M.ι} {y y' : N.ι} (h : x ≠ x' ∨ y ≠ y') :
    (M ◁ (ρ_ N).hom ≫ (β_ M N).hom ≫ N ◁ (ρ_ M).inv :
        M ⊗ (N ⊗ 𝟙_ (Mat_ C)) ⟶ N ⊗ (M ⊗ 𝟙_ (Mat_ C)))
        (x, y, PUnit.unit) (y', x', PUnit.unit) = 0 := by
  rw [crossing_hom_eq_mono]
  refine mono_apply_of_ne (M := tensorObj M (tensorObj N unitSingle))
    (N := tensorObj N (tensorObj M unitSingle)) _ _ fun e => ?_
  rcases h with h | h
  · exact h (Prod.mk.inj (Prod.mk.inj e).2).1
  · exact h (Prod.mk.inj e).1

/-- The entry of the negative crossing of two families at the indices at which both strands keep
their members is the negative crossing of the two members. -/
theorem crossing_inv_apply_self (M N : Mat_ C) (x : M.ι) (y : N.ι) :
    (M ◁ (ρ_ N).hom ≫ (β_ N M).inv ≫ N ◁ (ρ_ M).inv :
        M ⊗ (N ⊗ 𝟙_ (Mat_ C)) ⟶ N ⊗ (M ⊗ 𝟙_ (Mat_ C)))
        (x, y, PUnit.unit) (y, x, PUnit.unit) =
      M.X x ◁ (ρ_ (N.X y)).hom ≫ (β_ (N.X y) (M.X x)).inv ≫ N.X y ◁ (ρ_ (M.X x)).inv := by
  rw [crossing_inv_eq_mono]
  exact mono_apply_self (M := tensorObj M (tensorObj N unitSingle))
    (N := tensorObj N (tensorObj M unitSingle)) _ _ (x, y, PUnit.unit)

/-- The entries of the negative crossing of two families vanish at the indices at which a strand
changes its member. -/
theorem crossing_inv_apply_of_ne (M N : Mat_ C) {x x' : M.ι} {y y' : N.ι} (h : x ≠ x' ∨ y ≠ y') :
    (M ◁ (ρ_ N).hom ≫ (β_ N M).inv ≫ N ◁ (ρ_ M).inv :
        M ⊗ (N ⊗ 𝟙_ (Mat_ C)) ⟶ N ⊗ (M ⊗ 𝟙_ (Mat_ C)))
        (x, y, PUnit.unit) (y', x', PUnit.unit) = 0 := by
  rw [crossing_inv_eq_mono]
  refine mono_apply_of_ne (M := tensorObj M (tensorObj N unitSingle))
    (N := tensorObj N (tensorObj M unitSingle)) _ _ fun e => ?_
  rcases h with h | h
  · exact h (Prod.mk.inj (Prod.mk.inj e).2).1
  · exact h (Prod.mk.inj e).1

/-! ### Cups and caps -/

variable [RightRigidCategory C]

open TangleB.RibbonCat

variable (θ : 𝟭 C ≅ 𝟭 C) (U : Mat_ C)

/-- The cup of sign `true` of a family is the coevaluation followed by a monomial morphism. -/
theorem gen_cup_true_eq :
    (valuation (twist θ) U).gen (.cup true) =
      (η_ U (Uᘁ) : 𝟙_ (Mat_ C) ⟶ U ⊗ (Uᘁ : Mat_ C)) ≫
        mono (M := tensorObj U (dual U)) (N := tensorObj U (tensorObj (dual U) unitSingle))
          (fun p => (p.1, p.2, PUnit.unit)) fun p => U.X p.1 ◁ (ρ_ ((U.X p.2)ᘁ)).inv := by
  change (η_ U (Uᘁ) : 𝟙_ (Mat_ C) ⟶ U ⊗ (Uᘁ : Mat_ C)) ≫ U ◁ (ρ_ (Uᘁ : Mat_ C)).inv = _
  congr 1
  simp only [whiskerLeft_def, rightUnitor_inv_def, id_eq_mono, tensorHom_mono]
  refine mono_congr fun p => ⟨rfl, ?_⟩
  simp
  rfl

/-- The entry of the cup of sign `true` of a family at a diagonal index is the cup of the
member. -/
theorem gen_cup_true_apply_self (x : U.ι) :
    (valuation (twist θ) U).gen (.cup true) PUnit.unit (x, x, PUnit.unit) =
      (valuation θ (U.X x)).gen (.cup true) := by
  rw [gen_cup_true_eq]
  refine (comp_mono_apply (K := unitSingle) (M := tensorObj U (dual U))
    (N := tensorObj U (tensorObj (dual U) unitSingle)) _ (fun p => (p.1, p.2, PUnit.unit))
    (fun p q h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1) _ PUnit.unit
    (x, x)).trans ?_
  rw [coevaluation_apply_self]
  rfl

/-- The entries of the cup of sign `true` of a family vanish off the diagonal indices. -/
theorem gen_cup_true_apply_of_ne {x y : U.ι} (h : x ≠ y) :
    (valuation (twist θ) U).gen (.cup true) PUnit.unit (x, y, PUnit.unit) = 0 := by
  rw [gen_cup_true_eq]
  refine (comp_mono_apply (K := unitSingle) (M := tensorObj U (dual U))
    (N := tensorObj U (tensorObj (dual U) unitSingle)) _ (fun p => (p.1, p.2, PUnit.unit))
    (fun p q h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1) _ PUnit.unit
    (x, y)).trans ?_
  rw [coevaluation_apply_of_ne U h, Limits.zero_comp]
  rfl

/-- The cup of sign `false` of a family is the coevaluation followed by a monomial morphism. -/
theorem gen_cup_false_eq :
    (valuation (twist θ) U).gen (.cup false) =
      (η_ U (Uᘁ) : 𝟙_ (Mat_ C) ⟶ U ⊗ (Uᘁ : Mat_ C)) ≫
        mono (M := tensorObj U (dual U)) (N := tensorObj (dual U) (tensorObj U unitSingle))
          (fun p => (p.2, p.1, PUnit.unit)) fun p =>
            (β_ ((U.X p.2)ᘁ) (U.X p.1)).inv ≫ ((U.X p.2)ᘁ) ◁ θ.inv.app (U.X p.1) ≫
              ((U.X p.2)ᘁ) ◁ (ρ_ (U.X p.1)).inv := by
  change ((η_ U (Uᘁ) ≫ (β_ (Uᘁ : Mat_ C) U).inv) ≫ (Uᘁ : Mat_ C) ◁ ((twist θ).app U).inv) ≫
    (Uᘁ : Mat_ C) ◁ (ρ_ U).inv = _
  rw [Category.assoc, Category.assoc]
  congr 1
  rw [braiding_def, Iso.app_inv, twist_inv_app]
  simp only [braiding_inv_def, whiskerLeft_def, rightUnitor_inv_def, id_eq_mono, tensorHom_mono,
    mono_comp_mono]
  refine mono_congr fun p => ⟨rfl, ?_⟩
  simp
  rfl

/-- The entry of the cup of sign `false` of a family at a diagonal index is the cup of the
member. -/
theorem gen_cup_false_apply_self (x : U.ι) :
    (valuation (twist θ) U).gen (.cup false) PUnit.unit (x, x, PUnit.unit) =
      (valuation θ (U.X x)).gen (.cup false) := by
  rw [gen_cup_false_eq]
  refine (comp_mono_apply (K := unitSingle) (M := tensorObj U (dual U))
    (N := tensorObj (dual U) (tensorObj U unitSingle)) _ (fun p => (p.2, p.1, PUnit.unit))
    (fun p q h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1 (Prod.mk.inj h).1) _ PUnit.unit
    (x, x)).trans ?_
  rw [coevaluation_apply_self]
  change _ = ((η_ (U.X x) ((U.X x)ᘁ) ≫ (β_ ((U.X x)ᘁ) (U.X x)).inv) ≫
    ((U.X x)ᘁ) ◁ (θ.app (U.X x)).inv) ≫ ((U.X x)ᘁ) ◁ (ρ_ (U.X x)).inv
  simp

/-- The entries of the cup of sign `false` of a family vanish off the diagonal indices. -/
theorem gen_cup_false_apply_of_ne {x y : U.ι} (h : x ≠ y) :
    (valuation (twist θ) U).gen (.cup false) PUnit.unit (x, y, PUnit.unit) = 0 := by
  rw [gen_cup_false_eq]
  refine (comp_mono_apply (K := unitSingle) (M := tensorObj U (dual U))
    (N := tensorObj (dual U) (tensorObj U unitSingle)) _ (fun p => (p.2, p.1, PUnit.unit))
    (fun p q h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1 (Prod.mk.inj h).1) _ PUnit.unit
    (y, x)).trans ?_
  rw [coevaluation_apply_of_ne U (Ne.symm h), Limits.zero_comp]
  rfl

/-- The cap of sign `true` of a family is a monomial morphism followed by the evaluation. -/
theorem gen_cap_true_eq :
    (valuation (twist θ) U).gen (.cap true) =
      mono (M := tensorObj (dual U) (tensorObj U unitSingle)) (N := tensorObj (dual U) U)
          (fun p => (p.1, p.2.1)) (fun p => ((U.X p.1)ᘁ) ◁ (ρ_ (U.X p.2.1)).hom) ≫
        (ε_ U (Uᘁ) : (Uᘁ : Mat_ C) ⊗ U ⟶ 𝟙_ (Mat_ C)) := by
  change (Uᘁ : Mat_ C) ◁ (ρ_ U).hom ≫ (ε_ U (Uᘁ) : (Uᘁ : Mat_ C) ⊗ U ⟶ 𝟙_ (Mat_ C)) = _
  congr 1
  simp only [whiskerLeft_def, rightUnitor_hom_def, id_eq_mono, tensorHom_mono]
  refine mono_congr fun p => ⟨rfl, ?_⟩
  simp
  rfl

/-- The entry of the cap of sign `true` of a family at a diagonal index is the cap of the
member. -/
theorem gen_cap_true_apply_self (x : U.ι) :
    (valuation (twist θ) U).gen (.cap true) (x, x, PUnit.unit) PUnit.unit =
      (valuation θ (U.X x)).gen (.cap true) := by
  rw [gen_cap_true_eq]
  refine (mono_comp_apply (M := tensorObj (dual U) (tensorObj U unitSingle))
    (N := tensorObj (dual U) U) (K := unitSingle) _ _ _ (x, x, PUnit.unit) PUnit.unit).trans ?_
  rw [evaluation_apply_self]
  rfl

/-- The entries of the cap of sign `true` of a family vanish off the diagonal indices. -/
theorem gen_cap_true_apply_of_ne {x y : U.ι} (h : x ≠ y) :
    (valuation (twist θ) U).gen (.cap true) (x, y, PUnit.unit) PUnit.unit = 0 := by
  rw [gen_cap_true_eq]
  refine (mono_comp_apply (M := tensorObj (dual U) (tensorObj U unitSingle))
    (N := tensorObj (dual U) U) (K := unitSingle) _ _ _ (x, y, PUnit.unit) PUnit.unit).trans ?_
  rw [evaluation_apply_of_ne U h, Limits.comp_zero]
  rfl

/-- The cap of sign `false` of a family is a monomial morphism followed by the evaluation. -/
theorem gen_cap_false_eq :
    (valuation (twist θ) U).gen (.cap false) =
      mono (M := tensorObj U (tensorObj (dual U) unitSingle)) (N := tensorObj (dual U) U)
          (fun p => (p.2.1, p.1)) (fun p => U.X p.1 ◁ (ρ_ ((U.X p.2.1)ᘁ)).hom ≫
            θ.hom.app (U.X p.1) ▷ ((U.X p.2.1)ᘁ) ≫ (β_ (U.X p.1) ((U.X p.2.1)ᘁ)).hom) ≫
        (ε_ U (Uᘁ) : (Uᘁ : Mat_ C) ⊗ U ⟶ 𝟙_ (Mat_ C)) := by
  change U ◁ (ρ_ (Uᘁ : Mat_ C)).hom ≫ ((twist θ).app U).hom ▷ (Uᘁ : Mat_ C) ≫
    (β_ U (Uᘁ : Mat_ C)).hom ≫ (ε_ U (Uᘁ) : (Uᘁ : Mat_ C) ⊗ U ⟶ 𝟙_ (Mat_ C)) = _
  rw [← Category.assoc, ← Category.assoc, Category.assoc (U ◁ (ρ_ (Uᘁ : Mat_ C)).hom)]
  congr 1
  rw [braiding_def, Iso.app_hom, twist_hom_app]
  simp only [braiding_hom_def, whiskerLeft_def, whiskerRight_def, rightUnitor_hom_def, id_eq_mono,
    tensorHom_mono, mono_comp_mono]
  refine mono_congr fun p => ⟨rfl, ?_⟩
  simp
  rfl

/-- The entry of the cap of sign `false` of a family at a diagonal index is the cap of the
member. -/
theorem gen_cap_false_apply_self (x : U.ι) :
    (valuation (twist θ) U).gen (.cap false) (x, x, PUnit.unit) PUnit.unit =
      (valuation θ (U.X x)).gen (.cap false) := by
  rw [gen_cap_false_eq]
  refine (mono_comp_apply (M := tensorObj U (tensorObj (dual U) unitSingle))
    (N := tensorObj (dual U) U) (K := unitSingle) _ _ _ (x, x, PUnit.unit) PUnit.unit).trans ?_
  rw [evaluation_apply_self]
  change _ = U.X x ◁ (ρ_ ((U.X x)ᘁ)).hom ≫ (θ.app (U.X x)).hom ▷ ((U.X x)ᘁ) ≫
    (β_ (U.X x) ((U.X x)ᘁ)).hom ≫ ε_ (U.X x) ((U.X x)ᘁ)
  simp

/-- The entries of the cap of sign `false` of a family vanish off the diagonal indices. -/
theorem gen_cap_false_apply_of_ne {x y : U.ι} (h : x ≠ y) :
    (valuation (twist θ) U).gen (.cap false) (x, y, PUnit.unit) PUnit.unit = 0 := by
  rw [gen_cap_false_eq]
  refine (mono_comp_apply (M := tensorObj U (tensorObj (dual U) unitSingle))
    (N := tensorObj (dual U) U) (K := unitSingle) _ _ _ (x, y, PUnit.unit) PUnit.unit).trans ?_
  rw [evaluation_apply_of_ne U (Ne.symm h), Limits.comp_zero]
  rfl

end CategoryTheory.Mat_
