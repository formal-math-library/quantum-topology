/-
Chain maps between two complexes that are reduced along splitting homotopies.
-/
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Tactic.Abel

/-!
# Reduction along a splitting homotopy

Let `A` be an object of a preadditive category with a differential `D : A ⟶ A` and a
*splitting homotopy* `h : A ⟶ A`, and let `B` be another such object, with `D'` and `h'`.  The
endomorphism `1 - D h - h D` of `A` is a chain map homotopic to the identity; it factors
through the part of `A` that survives when the part contracted by `h` is removed.  A morphism
`ι : A ⟶ B` that identifies the surviving parts of `A` and of `B` then gives the morphism

`(1 - h D) ι (1 - D' h')`,

which is a chain map as soon as `ι` commutes with the differentials that `D` and `D'` induce
on the surviving parts (`BarNatan.comm_reducedHom`), and whose composite with the morphism
built in the same way from an inverse identification `ι'` is `1 - D h - h D`
(`BarNatan.reducedHom_comp_reducedHom`).

This is Lemma 4.5 of Bar-Natan's *Khovanov's homology for tangles and cobordisms* (a cone over
a strong deformation retract may be replaced by the cone over the retract), written for the
whole complex at once: the chain maps of the second and of the third Reidemeister move have
this form.
-/

open CategoryTheory

namespace BarNatan

variable {𝒜 : Type*} [Category 𝒜] [Preadditive 𝒜] {A B : 𝒜}

/-- The morphism `(1 - h D) ι (1 - D' h')` from `A` to `B`, for endomorphisms `D`, `h` of `A`
and `D'`, `h'` of `B`, and a morphism `ι` from `A` to `B`. -/
def reducedHom (D h : A ⟶ A) (D' h' : B ⟶ B) (ι : A ⟶ B) : A ⟶ B :=
  (𝟙 A - h ≫ D) ≫ ι ≫ (𝟙 B - D' ≫ h')

section

variable {D h : A ⟶ A} {D' h' : B ⟶ B} {ι : A ⟶ B} {ι' : B ⟶ A}

/-- The defect of `(1 - h D) ι (1 - D' h')` from commuting with the differentials is the
defect of `ι`, between the endomorphisms `1 - D h - h D` of the two sides. -/
theorem comm_reducedHom_sub (hD : D ≫ D = 0) (hD' : D' ≫ D' = 0) (hι : h ≫ ι = 0)
    (hι' : ι ≫ h' = 0) :
    D ≫ reducedHom D h D' h' ι - reducedHom D h D' h' ι ≫ D' =
      (𝟙 A - D ≫ h - h ≫ D) ≫ (D ≫ ι - ι ≫ D') ≫ (𝟙 B - D' ≫ h' - h' ≫ D') := by
  have hD₂ : ∀ {Z : 𝒜} (f : A ⟶ Z), D ≫ D ≫ f = 0 := fun f => by
    rw [← Category.assoc, hD, Limits.zero_comp]
  have hD'₂ : ∀ {Z : 𝒜} (f : B ⟶ Z), D' ≫ D' ≫ f = 0 := fun f => by
    rw [← Category.assoc, hD', Limits.zero_comp]
  have hι₂ : ∀ {Z : 𝒜} (f : B ⟶ Z), h ≫ ι ≫ f = 0 := fun f => by
    rw [← Category.assoc, hι, Limits.zero_comp]
  have hι'₂ : ∀ {Z : 𝒜} (f : B ⟶ Z), ι ≫ h' ≫ f = 0 := fun f => by
    rw [← Category.assoc, hι', Limits.zero_comp]
  simp only [reducedHom, Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc,
    Category.id_comp, Category.comp_id, hD₂, hD'₂, hι₂, hι'₂, Limits.comp_zero, sub_zero,
    zero_sub, Preadditive.comp_neg]
  abel

/-- **A chain map between two reduced complexes.**  Suppose that `D` and `D'` are
differentials, that `h ι = 0` and `ι h' = 0`, that `1 - D h - h D` factors as
`(1 - h D) (ι ι') (1 - D h)` and likewise on the other side, and that `ι` commutes with the
reduced differentials `D - D h D` and `D' - D' h' D'` between `ι ι'` and `ι' ι`.  Then
`(1 - h D) ι (1 - D' h')` commutes with `D` and `D'`. -/
theorem comm_reducedHom (hD : D ≫ D = 0) (hD' : D' ≫ D' = 0) (hι : h ≫ ι = 0)
    (hι' : ι ≫ h' = 0)
    (hπ : (𝟙 A - h ≫ D) ≫ (ι ≫ ι') ≫ (𝟙 A - D ≫ h) = 𝟙 A - D ≫ h - h ≫ D)
    (hπ' : (𝟙 B - h' ≫ D') ≫ (ι' ≫ ι) ≫ (𝟙 B - D' ≫ h') = 𝟙 B - D' ≫ h' - h' ≫ D')
    (hΘ : (ι ≫ ι') ≫ ((D - D ≫ h ≫ D) ≫ ι - ι ≫ (D' - D' ≫ h' ≫ D')) ≫ ι' ≫ ι = 0) :
    D ≫ reducedHom D h D' h' ι = reducedHom D h D' h' ι ≫ D' := by
  have hι₂ : ∀ {Z : 𝒜} (f : B ⟶ Z), h ≫ ι ≫ f = 0 := fun f => by
    rw [← Category.assoc, hι, Limits.zero_comp]
  have hι'₂ : ∀ {Z : 𝒜} (f : B ⟶ Z), ι ≫ h' ≫ f = 0 := fun f => by
    rw [← Category.assoc, hι', Limits.zero_comp]
  have hΔ : (𝟙 A - D ≫ h) ≫ (D ≫ ι - ι ≫ D') ≫ (𝟙 B - h' ≫ D') =
      (D - D ≫ h ≫ D) ≫ ι - ι ≫ (D' - D' ≫ h' ≫ D') := by
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc, Category.id_comp,
      Category.comp_id, hι₂, hι'₂, Limits.comp_zero, sub_zero, zero_sub, Preadditive.comp_neg]
    abel
  rw [← sub_eq_zero, comm_reducedHom_sub hD hD' hι hι', ← hπ, ← hπ']
  have key : ((𝟙 A - h ≫ D) ≫ (ι ≫ ι') ≫ (𝟙 A - D ≫ h)) ≫ (D ≫ ι - ι ≫ D') ≫
      (𝟙 B - h' ≫ D') ≫ (ι' ≫ ι) ≫ (𝟙 B - D' ≫ h') =
      (𝟙 A - h ≫ D) ≫ ((ι ≫ ι') ≫ ((𝟙 A - D ≫ h) ≫ (D ≫ ι - ι ≫ D') ≫ (𝟙 B - h' ≫ D')) ≫
        ι' ≫ ι) ≫ (𝟙 B - D' ≫ h') := by
    simp only [Category.assoc]
  rw [key, hΔ, hΘ, Limits.zero_comp, Limits.comp_zero]

/-- **The composite of two chain maps between reduced complexes.**  Suppose that `h' h' = 0`,
that `ι h' = 0` and `h' ι' = 0`, and that `1 - D h - h D` factors as
`(1 - h D) (ι ι') (1 - D h)`.  Then `(1 - h D) ι (1 - D' h')` followed by
`(1 - h' D') ι' (1 - D h)` is `1 - D h - h D`. -/
theorem reducedHom_comp_reducedHom (hh' : h' ≫ h' = 0) (hι' : ι ≫ h' = 0) (hι'' : h' ≫ ι' = 0)
    (hπ : (𝟙 A - h ≫ D) ≫ (ι ≫ ι') ≫ (𝟙 A - D ≫ h) = 𝟙 A - D ≫ h - h ≫ D) :
    reducedHom D h D' h' ι ≫ reducedHom D' h' D h ι' = 𝟙 A - D ≫ h - h ≫ D := by
  have hh'₂ : ∀ {Z : 𝒜} (f : B ⟶ Z), h' ≫ h' ≫ f = 0 := fun f => by
    rw [← Category.assoc, hh', Limits.zero_comp]
  have hι'₂ : ∀ {Z : 𝒜} (f : B ⟶ Z), ι ≫ h' ≫ f = 0 := fun f => by
    rw [← Category.assoc, hι', Limits.zero_comp]
  have key : ι ≫ (𝟙 B - D' ≫ h') ≫ (𝟙 B - h' ≫ D') ≫ ι' = ι ≫ ι' := by
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc, Category.id_comp,
      hι'', hh'₂, hι'₂, Limits.comp_zero, sub_zero]
  have key₂ : reducedHom D h D' h' ι ≫ reducedHom D' h' D h ι' =
      (𝟙 A - h ≫ D) ≫ (ι ≫ (𝟙 B - D' ≫ h') ≫ (𝟙 B - h' ≫ D') ≫ ι') ≫ (𝟙 A - D ≫ h) := by
    simp only [reducedHom, Category.assoc]
  rw [key₂, key, hπ]

end

end BarNatan
