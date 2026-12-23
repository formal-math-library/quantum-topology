/-
The action of a generator of an algebra on the modules of the algebra.
-/
import Canon.FrobeniusSchur.Indicator
import Mathlib.CategoryTheory.Monoidal.Bimod

/-!
# The action of a generator of an algebra on its modules

Let `A` be an algebra of a monoidal category, `ι : z ⟶ A` a morphism from an object `z`, and
`e n : z^{⊗n} ⟶ A` the powers of `ι`: `e 0` is the unit of `A` and `e (n + 1) = μ ∘ (ι ⊗ e n)`.

* `Bimod.tensorHom_generator_comp_mul`: the powers of `ι` commute with `ι`, up to the
  rebracketing `z^{⊗n} ⊗ z ≅ z ⊗ z^{⊗n}`.
* `Bimod.isIso_generator_actLeft`, `Bimod.isIso_generator_actRight`: if some positive power of
  `ι` is an isomorphism `z^{⊗(m+1)} ≅ 𝟙` followed by the unit of `A`, then `ι` acts by an
  isomorphism `z ⊗ M ⟶ M` on every left module and `M ⊗ z ⟶ M` on every right module.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj BraidRep FrobeniusSchur

namespace CategoryTheory

/-- If `F L' ≫ L` and `G L ≫ L'` are isomorphisms, for endofunctors `F`, `G` and morphisms
`L : F M ⟶ M`, `L' : G M ⟶ M`, then `L` is an isomorphism. -/
theorem isIso_of_isIso_map_comp {C : Type u} [Category.{v} C] (F G : C ⥤ C) {M : C}
    (L : F.obj M ⟶ M) (L' : G.obj M ⟶ M) [IsIso (F.map L' ≫ L)] [IsIso (G.map L ≫ L')] :
    IsIso L := by
  have hs : (inv (G.map L ≫ L') ≫ G.map L) ≫ L' = 𝟙 M := by
    rw [Category.assoc, IsIso.inv_hom_id]
  have hr : F.map L' ≫ L ≫ inv (F.map L' ≫ L) = 𝟙 _ := by
    rw [← Category.assoc, IsIso.hom_inv_id]
  have ht : F.map (inv (G.map L ≫ L') ≫ G.map L) ≫ F.map L' = 𝟙 _ := by
    rw [← F.map_comp, hs, F.map_id]
  have hrt : L ≫ inv (F.map L' ≫ L) = F.map (inv (G.map L ≫ L') ≫ G.map L) := by
    calc L ≫ inv (F.map L' ≫ L)
        = (F.map (inv (G.map L ≫ L') ≫ G.map L) ≫ F.map L') ≫ L ≫ inv (F.map L' ≫ L) := by
          rw [ht, Category.id_comp]
      _ = F.map (inv (G.map L ≫ L') ≫ G.map L) := by rw [Category.assoc, hr, Category.comp_id]
  have : IsIso (F.map L') := ⟨⟨L ≫ inv (F.map L' ≫ L), hr, by rw [hrt, ht]⟩⟩
  exact IsIso.of_isIso_comp_left (F.map L') L

end CategoryTheory

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : Mon C} {z : C}

/-- The unit of an algebra commutes with every morphism `ι : z ⟶ A` into it, up to the unit
constraints. -/
theorem one_tensorHom_comp_mul (ι : z ⟶ A.X) :
    (η[A.X] ⊗ₘ ι) ≫ μ[A.X] = ((λ_ z).hom ≫ (ρ_ z).inv) ≫ (ι ⊗ₘ η[A.X]) ≫ μ[A.X] := by
  rw [tensorHom_def', tensorHom_def, Category.assoc, Category.assoc, Category.assoc,
    MonObj.one_mul, MonObj.mul_one, leftUnitor_naturality, rightUnitor_naturality,
    Iso.inv_hom_id_assoc]

/-- If `x : P ⟶ A` commutes with `ι : z ⟶ A` up to a morphism `w : P ⊗ z ⟶ z ⊗ P`, then
`ι · x : z ⊗ P ⟶ A` commutes with `ι` up to the associator followed by `z ◁ w`. -/
theorem mul_tensorHom_comp_mul (ι : z ⟶ A.X) {P : C} (x : P ⟶ A.X) (w : P ⊗ z ⟶ z ⊗ P)
    (h : (x ⊗ₘ ι) ≫ μ[A.X] = w ≫ (ι ⊗ₘ x) ≫ μ[A.X]) :
    (((ι ⊗ₘ x) ≫ μ[A.X]) ⊗ₘ ι) ≫ μ[A.X] =
      ((α_ z P z).hom ≫ z ◁ w) ≫ (ι ⊗ₘ ((ι ⊗ₘ x) ≫ μ[A.X])) ≫ μ[A.X] := by
  calc (((ι ⊗ₘ x) ≫ μ[A.X]) ⊗ₘ ι) ≫ μ[A.X]
      = ((ι ⊗ₘ x) ⊗ₘ ι) ≫ μ[A.X] ▷ A.X ≫ μ[A.X] := by
        rw [tensorHom_def ((ι ⊗ₘ x) ≫ μ[A.X]), comp_whiskerRight, tensorHom_def (ι ⊗ₘ x)]
        simp only [Category.assoc]
        rw [whisker_exchange_assoc]
    _ = (α_ z P z).hom ≫ (ι ⊗ₘ ((x ⊗ₘ ι) ≫ μ[A.X])) ≫ μ[A.X] := by
        rw [MonObj.mul_assoc, associator_naturality_assoc, ← id_tensorHom,
          tensorHom_comp_tensorHom_assoc, Category.comp_id]
    _ = ((α_ z P z).hom ≫ z ◁ w) ≫ (ι ⊗ₘ ((ι ⊗ₘ x) ≫ μ[A.X])) ≫ μ[A.X] := by
        rw [h, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]

/-- The powers `e n : z^{⊗n} ⟶ A` of a morphism `ι : z ⟶ A` into an algebra commute with `ι`:
`e n · ι = ι · e n` after the rebracketing `z^{⊗n} ⊗ z ≅ z ⊗ z^{⊗n}`. -/
theorem tensorHom_generator_comp_mul (ι : z ⟶ A.X) (e : ∀ n, tensorPow z n ⟶ A.X)
    (he0 : e 0 = η[A.X]) (hes : ∀ n, e (n + 1) = (ι ⊗ₘ e n) ≫ μ[A.X]) :
    ∀ n, (e n ⊗ₘ ι) ≫ μ[A.X] = (tensorPowShift z n).hom ≫ (ι ⊗ₘ e n) ≫ μ[A.X]
  | 0 => by
      rw [he0]
      exact one_tensorHom_comp_mul ι
  | n + 1 => by
      rw [hes n]
      exact mul_tensorHom_comp_mul ι (e n) (tensorPowShift z n).hom
        (tensorHom_generator_comp_mul ι e he0 hes n)

section Left

variable {B : Mon C} (M : Bimod A B)

/-- The action of a product `x · y` on a left module is the action of `y` followed by the
action of `x`. -/
theorem tensorHom_comp_mul_whiskerRight_comp_actLeft {P Q : C} (x : P ⟶ A.X) (y : Q ⟶ A.X) :
    ((x ⊗ₘ y) ≫ μ[A.X]) ▷ M.X ≫ M.actLeft =
      (α_ P Q M.X).hom ≫ P ◁ (y ▷ M.X ≫ M.actLeft) ≫ x ▷ M.X ≫ M.actLeft := by
  rw [comp_whiskerRight, Category.assoc, M.left_assoc, ← tensorHom_id,
    associator_naturality_assoc, tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    Category.comp_id, tensorHom_def', Category.assoc]

/-- Let `ι : z ⟶ A` and `x : P ⟶ A` be morphisms into an algebra that commute up to an
isomorphism `P ⊗ z ≅ z ⊗ P` and whose product `ι · x` is an isomorphism `z ⊗ P ≅ 𝟙` followed by
the unit of `A`.  Then `ι` acts on every left module `M` by an isomorphism `z ⊗ M ⟶ M`. -/
theorem isIso_whiskerRight_comp_actLeft (ι : z ⟶ A.X) {P : C} (x : P ⟶ A.X)
    (w : P ⊗ z ⟶ z ⊗ P) [IsIso w] (hw : (x ⊗ₘ ι) ≫ μ[A.X] = w ≫ (ι ⊗ₘ x) ≫ μ[A.X])
    (φ : z ⊗ P ⟶ 𝟙_ C) [IsIso φ] (hφ : (ι ⊗ₘ x) ≫ μ[A.X] = φ ≫ η[A.X]) :
    IsIso (ι ▷ M.X ≫ M.actLeft) := by
  have hΦ : ((ι ⊗ₘ x) ≫ μ[A.X]) ▷ M.X ≫ M.actLeft = φ ▷ M.X ≫ (λ_ M.X).hom := by
    rw [hφ, comp_whiskerRight, Category.assoc, M.one_actLeft]
  have h1 : z ◁ (x ▷ M.X ≫ M.actLeft) ≫ ι ▷ M.X ≫ M.actLeft =
      (α_ z P M.X).inv ≫ φ ▷ M.X ≫ (λ_ M.X).hom := by
    rw [← hΦ, tensorHom_comp_mul_whiskerRight_comp_actLeft, Iso.inv_hom_id_assoc]
  have h2 : P ◁ (ι ▷ M.X ≫ M.actLeft) ≫ x ▷ M.X ≫ M.actLeft =
      (α_ P z M.X).inv ≫ w ▷ M.X ≫ φ ▷ M.X ≫ (λ_ M.X).hom := by
    rw [← hΦ, ← comp_whiskerRight_assoc, ← hw, tensorHom_comp_mul_whiskerRight_comp_actLeft,
      Iso.inv_hom_id_assoc]
  have i1 : IsIso (z ◁ (x ▷ M.X ≫ M.actLeft) ≫ ι ▷ M.X ≫ M.actLeft) := by
    rw [h1]
    infer_instance
  have i2 : IsIso (P ◁ (ι ▷ M.X ≫ M.actLeft) ≫ x ▷ M.X ≫ M.actLeft) := by
    rw [h2]
    infer_instance
  exact @isIso_of_isIso_map_comp _ _ (tensorLeft z) (tensorLeft P) _ _ (x ▷ M.X ≫ M.actLeft)
    i1 i2

/-- Let `e n : z^{⊗n} ⟶ A` be the powers of a morphism `ι : z ⟶ A` into an algebra.  If the
power `e (m + 1)` is an isomorphism `z^{⊗(m+1)} ≅ 𝟙` followed by the unit of `A`, then `ι` acts
on every left module `M` by an isomorphism `z ⊗ M ⟶ M`. -/
theorem isIso_generator_actLeft (ι : z ⟶ A.X) (e : ∀ n, tensorPow z n ⟶ A.X)
    (he0 : e 0 = η[A.X]) (hes : ∀ n, e (n + 1) = (ι ⊗ₘ e n) ≫ μ[A.X]) (m : ℕ)
    (φ : tensorPow z (m + 1) ⟶ 𝟙_ C) [IsIso φ] (hφ : e (m + 1) = φ ≫ η[A.X]) :
    IsIso (ι ▷ M.X ≫ M.actLeft) :=
  @isIso_whiskerRight_comp_actLeft _ _ _ _ _ _ M ι _ (e m) (tensorPowShift z m).hom _
    (tensorHom_generator_comp_mul ι e he0 hes m) φ ‹IsIso φ› ((hes m).symm.trans hφ)

end Left

section Right

variable {B : Mon C} (M : Bimod B A)

/-- The action of a product `x · y` on a right module is the action of `x` followed by the
action of `y`. -/
theorem whiskerLeft_tensorHom_comp_mul_comp_actRight {P Q : C} (x : P ⟶ A.X) (y : Q ⟶ A.X) :
    M.X ◁ ((x ⊗ₘ y) ≫ μ[A.X]) ≫ M.actRight =
      (α_ M.X P Q).inv ≫ (M.X ◁ x ≫ M.actRight) ▷ Q ≫ M.X ◁ y ≫ M.actRight := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, M.right_assoc, ← id_tensorHom,
    associator_inv_naturality_assoc, id_tensorHom, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, Category.comp_id, tensorHom_def, Category.assoc]

/-- Let `ι : z ⟶ A` and `x : P ⟶ A` be morphisms into an algebra that commute up to an
isomorphism `P ⊗ z ≅ z ⊗ P` and whose product `ι · x` is an isomorphism `z ⊗ P ≅ 𝟙` followed by
the unit of `A`.  Then `ι` acts on every right module `M` by an isomorphism `M ⊗ z ⟶ M`. -/
theorem isIso_whiskerLeft_comp_actRight (ι : z ⟶ A.X) {P : C} (x : P ⟶ A.X)
    (w : P ⊗ z ⟶ z ⊗ P) [IsIso w] (hw : (x ⊗ₘ ι) ≫ μ[A.X] = w ≫ (ι ⊗ₘ x) ≫ μ[A.X])
    (φ : z ⊗ P ⟶ 𝟙_ C) [IsIso φ] (hφ : (ι ⊗ₘ x) ≫ μ[A.X] = φ ≫ η[A.X]) :
    IsIso (M.X ◁ ι ≫ M.actRight) := by
  have hΦ : M.X ◁ ((ι ⊗ₘ x) ≫ μ[A.X]) ≫ M.actRight = M.X ◁ φ ≫ (ρ_ M.X).hom := by
    rw [hφ, MonoidalCategory.whiskerLeft_comp, Category.assoc, M.actRight_one]
  have h1 : (M.X ◁ x ≫ M.actRight) ▷ z ≫ M.X ◁ ι ≫ M.actRight =
      (α_ M.X P z).hom ≫ M.X ◁ w ≫ M.X ◁ φ ≫ (ρ_ M.X).hom := by
    rw [← hΦ, ← MonoidalCategory.whiskerLeft_comp_assoc, ← hw,
      whiskerLeft_tensorHom_comp_mul_comp_actRight, Iso.hom_inv_id_assoc]
  have h2 : (M.X ◁ ι ≫ M.actRight) ▷ P ≫ M.X ◁ x ≫ M.actRight =
      (α_ M.X z P).hom ≫ M.X ◁ φ ≫ (ρ_ M.X).hom := by
    rw [← hΦ, whiskerLeft_tensorHom_comp_mul_comp_actRight, Iso.hom_inv_id_assoc]
  have i1 : IsIso ((M.X ◁ x ≫ M.actRight) ▷ z ≫ M.X ◁ ι ≫ M.actRight) := by
    rw [h1]
    infer_instance
  have i2 : IsIso ((M.X ◁ ι ≫ M.actRight) ▷ P ≫ M.X ◁ x ≫ M.actRight) := by
    rw [h2]
    infer_instance
  exact @isIso_of_isIso_map_comp _ _ (tensorRight z) (tensorRight P) _ _
    (M.X ◁ x ≫ M.actRight) i1 i2

/-- Let `e n : z^{⊗n} ⟶ A` be the powers of a morphism `ι : z ⟶ A` into an algebra.  If the
power `e (m + 1)` is an isomorphism `z^{⊗(m+1)} ≅ 𝟙` followed by the unit of `A`, then `ι` acts
on every right module `M` by an isomorphism `M ⊗ z ⟶ M`. -/
theorem isIso_generator_actRight (ι : z ⟶ A.X) (e : ∀ n, tensorPow z n ⟶ A.X)
    (he0 : e 0 = η[A.X]) (hes : ∀ n, e (n + 1) = (ι ⊗ₘ e n) ≫ μ[A.X]) (m : ℕ)
    (φ : tensorPow z (m + 1) ⟶ 𝟙_ C) [IsIso φ] (hφ : e (m + 1) = φ ≫ η[A.X]) :
    IsIso (M.X ◁ ι ≫ M.actRight) :=
  @isIso_whiskerLeft_comp_actRight _ _ _ _ _ _ M ι _ (e m) (tensorPowShift z m).hom _
    (tensorHom_generator_comp_mul ι e he0 hes m) φ ‹IsIso φ› ((hes m).symm.trans hφ)

end Right

end Bimod
