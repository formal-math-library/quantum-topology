/-
The Karoubi envelope of a linear rigid monoidal category with regular morphisms is a
multifusion category.
-/
import Canon.Lemmas.CategoryTheory.KaroubiLeftRigid
import Canon.Lemmas.SemisimpleAbelian.Indecomposable
import Mathlib.CategoryTheory.Idempotents.Biproducts

/-!
# The Karoubi envelope as a multifusion category

A morphism `f` is von Neumann regular when `f ≫ g ≫ f = f` for some `g`.

Let `S` be a rigid monoidal category, linear over a field `K` with bilinear tensor product and
finite biproducts, whose morphisms are regular and whose morphism spaces are finite
dimensional, and in which every non-zero morphism can be preceded by a morphism from one of
finitely many objects `G j` without becoming zero. Then the Karoubi envelope of `S`, with the
monoidal structure `Karoubi.monoidalCategory` and the linear structure `Karoubi.linear`, is a
multifusion category over `K` (`Karoubi.isMultifusion_of_regular`). The steps, each a
hypothesis of `SemisimpleAbelian.isMultifusion_of_regular`:

* `Karoubi.exists_comp_comp_eq`: the morphisms of the envelope are regular;
* `Karoubi.finite_hom`: its morphism spaces are finite dimensional;
* `Karoubi.exists_ne_zero_of_separating`: every non-zero object of the envelope receives a
  non-zero morphism from the image of some `G j`.

The hypothesis on the objects `G j` holds for the image `F.obj g` under an additive functor
`F` of an object `g` through which the identities factor
(`CategoryTheory.Functor.exists_map_comp_ne_zero`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace CategoryTheory.Idempotents.Karoubi

section Regular

variable {S : Type u} [Category.{v} S]

/-- If every morphism of a category is regular, so is every morphism of its Karoubi envelope:
a regular inverse `g` of the underlying morphism of `f : (X, p) ⟶ (Y, q)` gives the regular
inverse `q ≫ g ≫ p`. -/
theorem exists_comp_comp_eq (hreg : ∀ {X Y : S} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f)
    {P Q : Karoubi S} (f : P ⟶ Q) : ∃ g : Q ⟶ P, f ≫ g ≫ f = f := by
  obtain ⟨g, hg⟩ := hreg f.f
  refine ⟨⟨Q.p ≫ g ≫ P.p, ?_⟩, Hom.ext ?_⟩
  · simp only [Category.assoc, P.idem, Q.idem_assoc]
  · change f.f ≫ (Q.p ≫ g ≫ P.p) ≫ f.f = f.f
    rw [Category.assoc, Category.assoc, p_comp, comp_p_assoc, hg]

end Regular

section Linear

variable (K : Type w) [Field K] {S : Type u} [Category.{v} S] [Preadditive S] [Linear K S]

/-- The morphism spaces of the Karoubi envelope of a linear category with finite-dimensional
morphism spaces are finite dimensional: they are subspaces of those of the category. -/
theorem finite_hom (hfin : ∀ X Y : S, Module.Finite K (X ⟶ Y)) (P Q : Karoubi S) :
    letI : Linear K (Karoubi S) := Karoubi.linear K
    Module.Finite K (P ⟶ Q) := by
  let _ : Linear K (Karoubi S) := Karoubi.linear K
  have := hfin P.X Q.X
  let φ : (P ⟶ Q) →ₗ[K] (P.X ⟶ Q.X) :=
    { toFun := fun f => f.f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective φ fun _ _ h => Hom.ext h

end Linear

section Separating

variable {S : Type u} [Category.{v} S] [Preadditive S]

/-- If every non-zero morphism of a preadditive category can be preceded by a morphism from
some member of a family `G` without becoming zero, then every non-zero object of the Karoubi
envelope receives a non-zero morphism from the image of some member. -/
theorem exists_ne_zero_of_separating {J : Type*} (G : J → S)
    (hG : ∀ {X Y : S} (f : X ⟶ Y), f ≠ 0 → ∃ (j : J) (a : G j ⟶ X), a ≫ f ≠ 0)
    (P : Karoubi S) (hP : 𝟙 P ≠ 0) :
    ∃ (j : J) (f : (toKaroubi S).obj (G j) ⟶ P), f ≠ 0 := by
  have hp : P.p ≠ 0 := fun h => hP (hom_eq_zero_iff.2 h)
  obtain ⟨j, a, ha⟩ := hG P.p hp
  refine ⟨j, ⟨a ≫ P.p, ?_⟩, fun h => ha (hom_eq_zero_iff.1 h)⟩
  change 𝟙 (G j) ≫ (a ≫ P.p) ≫ P.p = a ≫ P.p
  rw [Category.id_comp, Category.assoc, P.idem]

end Separating

section Generator

variable {C : Type*} [Category C] [Preadditive C] {S : Type*} [Category S] [Preadditive S]

/-- Let `F` be an additive functor and `X` an object whose identity is a finite sum of
morphisms that factor through an object `g`. Then every non-zero morphism out of `F.obj X`
can be preceded by the image of a morphism `g ⟶ X` without becoming zero. -/
theorem _root_.CategoryTheory.Functor.exists_map_comp_ne_zero (F : C ⥤ S) [F.Additive]
    {g X : C} {n : ℕ} (a : Fin n → (X ⟶ g)) (b : Fin n → (g ⟶ X))
    (hab : ∑ t, a t ≫ b t = 𝟙 X) {Y : S} (f : F.obj X ⟶ Y) (hf : f ≠ 0) :
    ∃ c : g ⟶ X, F.map c ≫ f ≠ 0 := by
  by_contra h
  have h0 : ∀ c : g ⟶ X, F.map c ≫ f = 0 := fun c => by_contra fun hc => h ⟨c, hc⟩
  apply hf
  rw [← Category.id_comp f, ← F.map_id, ← hab, F.map_sum, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [F.map_comp, Category.assoc, h0, comp_zero]

end Generator

section Multifusion

attribute [local instance] monoidalCategoryStruct monoidalCategory

variable (K : Type w) [Field K] {S : Type u} [Category.{v} S] [Preadditive S] [Linear K S]
  [MonoidalCategory S] [MonoidalPreadditive S] [MonoidalLinear K S] [HasFiniteBiproducts S]
  [RigidCategory S]

/-- **The Karoubi envelope as a multifusion category.** Let `S` be a rigid monoidal category,
linear over a field `K` with bilinear tensor product and finite biproducts, whose morphisms
are regular, whose morphism spaces are finite dimensional, and in which every non-zero
morphism can be preceded by a morphism from one of finitely many objects `G j` without
becoming zero. Then the Karoubi envelope of `S` is a multifusion category over `K`. -/
theorem isMultifusion_of_regular
    (hreg : ∀ {X Y : S} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f)
    (hfin : ∀ X Y : S, Module.Finite K (X ⟶ Y)) {J : Type*} [Finite J] (G : J → S)
    (hG : ∀ {X Y : S} (f : X ⟶ Y), f ≠ 0 → ∃ (j : J) (a : G j ⟶ X), a ≫ f ≠ 0) :
    letI : Linear K (Karoubi S) := Karoubi.linear K
    TensorCat.IsMultifusion K (Karoubi S) := by
  let _ : Linear K (Karoubi S) := Karoubi.linear K
  exact SemisimpleAbelian.isMultifusion_of_regular K (fun f => exists_comp_comp_eq hreg f)
    (fun P Q => finite_hom K hfin P Q) (fun j => (toKaroubi S).obj (G j))
    (fun P hP => exists_ne_zero_of_separating G hG P hP) ⟨rigidCategory⟩ inferInstance
    (monoidalLinear K)

end Multifusion

end CategoryTheory.Idempotents.Karoubi
