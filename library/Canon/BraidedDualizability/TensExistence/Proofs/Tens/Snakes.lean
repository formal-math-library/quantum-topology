/-
Naturality of zigzags in a monoidal category.
-/
import Canon.BraidedDualizability.TensExistence.Proofs.Homotopy.Zigzags

/-!
# Naturality of zigzags

Units and counits of two pairs that exchange a morphism `f` with a morphism `f'` the other way
give zigzags that commute with `f` and `f'`. A zigzag fixes a morphism from or to the unit object
that the unit and the counit exchange with another one up to inverse scalars.

* `BraidedDualizability.TensBridge.rightSnake_natural`, `leftSnake_natural`
* `BraidedDualizability.TensBridge.comp_rightSnake_eq`, `rightSnake_comp_eq`,
  `comp_leftSnake_eq`, `leftSnake_comp_eq`
-/

universe v u

open CategoryTheory MonoidalCategory

namespace BraidedDualizability.TensBridge

variable {H : Type u} [Category.{v} H] [MonoidalCategory H] {x y x' y' : H}
  {g : 𝟙_ H ⟶ x ⊗ y} {e : y ⊗ x ⟶ 𝟙_ H} {g' : 𝟙_ H ⟶ x' ⊗ y'} {e' : y' ⊗ x' ⟶ 𝟙_ H}
  {f : y' ⟶ y} {f' : x ⟶ x'}

/-- The zigzag on the right object commutes with exchanged morphisms. -/
theorem rightSnake_natural (he : f ▷ x ≫ e = y' ◁ f' ≫ e') (hg : g' ≫ x' ◁ f = g ≫ f' ▷ y) :
    f ≫ rightSnake g e = rightSnake g' e' ≫ f := by
  calc f ≫ rightSnake g e
      = (ρ_ y').inv ≫ y' ◁ g ≫ (α_ y' x y).inv ≫ (f ▷ x ≫ e) ▷ y ≫ (λ_ y).hom := by
        rw [rightSnake, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
          associator_inv_naturality_left_assoc, comp_whiskerRight_assoc]
    _ = (ρ_ y').inv ≫ y' ◁ (g ≫ f' ▷ y) ≫ (α_ y' x' y).inv ≫ e' ▷ y ≫ (λ_ y).hom := by
        rw [he, comp_whiskerRight_assoc, whiskerLeft_comp_assoc,
          associator_inv_naturality_middle_assoc]
    _ = rightSnake g' e' ≫ f := by
        rw [← hg, rightSnake, whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
          whisker_exchange_assoc, leftUnitor_naturality]
        simp only [Category.assoc]

/-- The zigzag on the left object commutes with exchanged morphisms. -/
theorem leftSnake_natural (he : f ▷ x ≫ e = y' ◁ f' ≫ e') (hg : g' ≫ x' ◁ f = g ≫ f' ▷ y) :
    f' ≫ leftSnake g' e' = leftSnake g e ≫ f' := by
  calc f' ≫ leftSnake g' e'
      = (λ_ x).inv ≫ g' ▷ x ≫ (α_ x' y' x).hom ≫ x' ◁ (y' ◁ f' ≫ e') ≫ (ρ_ x').hom := by
        rw [leftSnake, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
          associator_naturality_right_assoc, whiskerLeft_comp_assoc]
    _ = (λ_ x).inv ≫ (g' ≫ x' ◁ f) ▷ x ≫ (α_ x' y x).hom ≫ x' ◁ e ≫ (ρ_ x').hom := by
        rw [← he, comp_whiskerRight_assoc, whiskerLeft_comp_assoc,
          associator_naturality_middle_assoc]
    _ = leftSnake g e ≫ f' := by
        rw [hg, leftSnake, comp_whiskerRight_assoc, associator_naturality_left_assoc,
          ← whisker_exchange_assoc, rightUnitor_naturality]
        simp only [Category.assoc]

section Points

variable {s t : 𝟙_ H ⟶ 𝟙_ H} {p : 𝟙_ H ⟶ y} {p' : 𝟙_ H ⟶ x} {q : y ⟶ 𝟙_ H} {q' : x ⟶ 𝟙_ H}

/-- A scalar acting on a point precedes it. -/
theorem point_scalar (s : 𝟙_ H ⟶ 𝟙_ H) (p : 𝟙_ H ⟶ y) :
    p ≫ (λ_ y).inv ≫ s ▷ y ≫ (λ_ y).hom = s ≫ p := by
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, leftUnitor_naturality,
    unitors_equal, unitors_inv_equal, rightUnitor_naturality_assoc, Iso.inv_hom_id_assoc]

/-- A scalar acting on a point on the right precedes it. -/
theorem point_scalar' (s : 𝟙_ H ⟶ 𝟙_ H) (p : 𝟙_ H ⟶ x) :
    p ≫ (ρ_ x).inv ≫ x ◁ s ≫ (ρ_ x).hom = s ≫ p := by
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, rightUnitor_naturality,
    ← unitors_equal, ← unitors_inv_equal, leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc]

/-- The zigzag on the right object fixes a point. -/
theorem comp_rightSnake_eq (he : (λ_ x).inv ≫ p ▷ x ≫ e = q' ≫ s)
    (hg : g ≫ q' ▷ y ≫ (λ_ y).hom = t ≫ p) (hst : t ≫ s = 𝟙 _) :
    p ≫ rightSnake g e = p := by
  calc p ≫ rightSnake g e
      = g ≫ ((λ_ x).inv ≫ p ▷ x ≫ e) ▷ y ≫ (λ_ y).hom := by
        rw [rightSnake, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
          associator_inv_naturality_left_assoc, ← unitors_inv_equal,
          ← leftUnitor_inv_naturality_assoc, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
          leftUnitor_tensor_inv_assoc, Iso.hom_inv_id_assoc]
    _ = (g ≫ q' ▷ y ≫ (λ_ y).hom) ≫ (λ_ y).inv ≫ s ▷ y ≫ (λ_ y).hom := by
        rw [he, comp_whiskerRight_assoc]; simp
    _ = p := by
        rw [hg, Category.assoc, point_scalar, ← Category.assoc, hst, Category.id_comp]

/-- The zigzag on the left object fixes a point. -/
theorem comp_leftSnake_eq (he : (ρ_ y).inv ≫ y ◁ p' ≫ e = q ≫ s)
    (hg : g ≫ x ◁ q ≫ (ρ_ x).hom = t ≫ p') (hst : t ≫ s = 𝟙 _) :
    p' ≫ leftSnake g e = p' := by
  calc p' ≫ leftSnake g e
      = g ≫ x ◁ ((ρ_ y).inv ≫ y ◁ p' ≫ e) ≫ (ρ_ x).hom := by
        rw [leftSnake, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
          associator_naturality_right_assoc, unitors_inv_equal,
          ← rightUnitor_inv_naturality_assoc, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc]
        monoidal
    _ = (g ≫ x ◁ q ≫ (ρ_ x).hom) ≫ (ρ_ x).inv ≫ x ◁ s ≫ (ρ_ x).hom := by
        rw [he, whiskerLeft_comp_assoc]; simp
    _ = p' := by
        rw [hg, Category.assoc, point_scalar', ← Category.assoc, hst, Category.id_comp]

/-- The zigzag on the right object fixes a copoint. -/
theorem rightSnake_comp_eq (he : (ρ_ y).inv ≫ y ◁ p' ≫ e = q ≫ s)
    (hg : g ≫ x ◁ q ≫ (ρ_ x).hom = t ≫ p') (hst : t ≫ s = 𝟙 _) :
    rightSnake g e ≫ q = q := by
  calc rightSnake g e ≫ q
      = (ρ_ y).inv ≫ y ◁ (g ≫ x ◁ q ≫ (ρ_ x).hom) ≫ e := by
        rw [rightSnake]
        simp only [Category.assoc]
        rw [← leftUnitor_naturality, ← whisker_exchange_assoc,
          ← associator_inv_naturality_right_assoc, unitors_equal, rightUnitor_naturality,
          whiskerLeft_comp_assoc, whiskerLeft_comp_assoc]
        monoidal
    _ = ((ρ_ y).inv ≫ y ◁ t ≫ (ρ_ y).hom) ≫ q ≫ s := by
        rw [hg, ← he]; simp
    _ = q := by
        rw [Category.assoc, Category.assoc, ← rightUnitor_naturality_assoc, whisker_exchange_assoc,
          ← rightUnitor_inv_naturality_assoc, ← unitors_equal, ← unitors_inv_equal,
          leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc, hst, Category.comp_id]

/-- The zigzag on the left object fixes a copoint. -/
theorem leftSnake_comp_eq (he : (λ_ x).inv ≫ p ▷ x ≫ e = q' ≫ s)
    (hg : g ≫ q' ▷ y ≫ (λ_ y).hom = t ≫ p) (hst : t ≫ s = 𝟙 _) :
    leftSnake g e ≫ q' = q' := by
  calc leftSnake g e ≫ q'
      = (λ_ x).inv ≫ (g ≫ q' ▷ y ≫ (λ_ y).hom) ▷ x ≫ e := by
        rw [leftSnake]
        simp only [Category.assoc]
        rw [← rightUnitor_naturality, whisker_exchange_assoc,
          ← associator_naturality_left_assoc, ← unitors_equal, leftUnitor_naturality,
          comp_whiskerRight_assoc, comp_whiskerRight_assoc]
        monoidal
    _ = ((λ_ x).inv ≫ t ▷ x ≫ (λ_ x).hom) ≫ q' ≫ s := by
        rw [hg, ← he]; simp
    _ = q' := by
        rw [Category.assoc, Category.assoc, ← leftUnitor_naturality_assoc,
          ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc, unitors_equal,
          unitors_inv_equal, rightUnitor_naturality_assoc, Iso.inv_hom_id_assoc, hst,
          Category.comp_id]

end Points

end BraidedDualizability.TensBridge
