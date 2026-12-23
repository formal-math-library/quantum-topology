import Canon.CategoryTheory.Monoidal.TensorCategory.Symmetric
import Mathlib.CategoryTheory.Preadditive.Biproducts

noncomputable section

universe v u

namespace CategoryTheory.glRel

open MonoidalCategory Limits
open scoped MonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {V : C} [HasRightDual V]

/-- The relations `glRel V A x y` are symmetric in `x` and `y`: by naturality of the braiding
`β ≫ (x ⊗ y) = (y ⊗ x) ≫ β` and commutativity `β ≫ μ = μ` of `A`, the two equations
`δ ≫ (x ⊗ y) ≫ μ = ev ≫ η` and `δ ≫ β ≫ (x ⊗ y) ≫ μ = ev ≫ η` trade places.
Catalogue: qt-con-gl-v. -/
theorem symm {A : CommMon C} {x y : Vᘁ ⊗ V ⟶ A.X} (h : glRel V A x y) : glRel V A y x := by
  have key : ∀ a b : Vᘁ ⊗ V ⟶ A.X,
      (β_ _ _).hom ≫ (a ⊗ₘ b) ≫ μ[A.X] = (b ⊗ₘ a) ≫ μ[A.X] := fun a b => by
    rw [← BraidedCategory.braiding_naturality_assoc, IsCommMonObj.mul_comm]
  obtain ⟨h₁, h₂⟩ := h
  refine ⟨?_, ?_⟩
  · rw [← key x y]
    exact h₂
  · rw [key y x]
    exact h₁

/-- `glRel V A x y ↔ glRel V A y x`: exchanging the matrices `X` and `Y = X⁻¹`.
Catalogue: qt-con-gl-v. -/
theorem comm {A : CommMon C} (x y : Vᘁ ⊗ V ⟶ A.X) : glRel V A x y ↔ glRel V A y x :=
  ⟨symm, symm⟩

/-- Algebra maps preserve the relations: if `glRel V A x y` and `f : A ⟶ B` is a morphism of
commutative algebras, then `glRel V B (x ≫ f) (y ≫ f)`.
Catalogue: qt-con-gl-v. -/
theorem map {A B : CommMon C} (f : A ⟶ B) {x y : Vᘁ ⊗ V ⟶ A.X} (h : glRel V A x y) :
    glRel V B (x ≫ f.hom.hom) (y ≫ f.hom.hom) := by
  have gen : ∀ (M N : C) [MonObj M] [MonObj N] (φ : M ⟶ N), IsMonHom φ →
      ∀ a b : Vᘁ ⊗ V ⟶ M,
        (glComul V ≫ (a ⊗ₘ b) ≫ μ = ε_ V Vᘁ ≫ η ∧
          glComul V ≫ (β_ _ _).hom ≫ (a ⊗ₘ b) ≫ μ = ε_ V Vᘁ ≫ η) →
        (glComul V ≫ ((a ≫ φ) ⊗ₘ (b ≫ φ)) ≫ μ = ε_ V Vᘁ ≫ η ∧
          glComul V ≫ (β_ _ _).hom ≫ ((a ≫ φ) ⊗ₘ (b ≫ φ)) ≫ μ = ε_ V Vᘁ ≫ η) := by
    intro M N _ _ φ _ a b ⟨h₁, h₂⟩
    refine ⟨?_, ?_⟩
    · rw [← tensorHom_comp_tensorHom_assoc, ← IsMonHom.mul_hom, reassoc_of% h₁,
        IsMonHom.one_hom]
    · rw [← tensorHom_comp_tensorHom_assoc, ← IsMonHom.mul_hom, reassoc_of% h₂,
        IsMonHom.one_hom]
  exact gen A.X B.X f.hom.hom f.hom.isMonHom_hom x y h

variable [Preadditive C]

/-- An algebra map `f : S ⟶ A` out of a commutative algebra with two maps `i, j : V* ⊗ V ⟶ S`
kills the images `δ ≫ (i ⊗ j) ≫ μ - ev ≫ η` of `δ - ev_V` and
`δ ≫ β ≫ (i ⊗ j) ≫ μ - ev ≫ η` of `δ^op - ev_V` iff its components `x = i ≫ f`, `y = j ≫ f`
satisfy `glRel V A x y`.
Catalogue: qt-con-gl-v. -/
theorem iff_comp_relations_eq_zero {S A : CommMon C} (i j : Vᘁ ⊗ V ⟶ S.X) (f : S ⟶ A) :
    ((glComul V ≫ (i ⊗ₘ j) ≫ μ[S.X] - ε_ V Vᘁ ≫ η[S.X]) ≫ f.hom.hom = 0 ∧
      (glComul V ≫ (β_ _ _).hom ≫ (i ⊗ₘ j) ≫ μ[S.X] - ε_ V Vᘁ ≫ η[S.X]) ≫ f.hom.hom = 0) ↔
    glRel V A (i ≫ f.hom.hom) (j ≫ f.hom.hom) := by
  have gen : ∀ (M N : C) [MonObj M] [MonObj N] (φ : M ⟶ N), IsMonHom φ →
      ∀ a b : Vᘁ ⊗ V ⟶ M,
        ((glComul V ≫ (a ⊗ₘ b) ≫ μ - ε_ V Vᘁ ≫ η) ≫ φ = 0 ∧
          (glComul V ≫ (β_ _ _).hom ≫ (a ⊗ₘ b) ≫ μ - ε_ V Vᘁ ≫ η) ≫ φ = 0) ↔
        (glComul V ≫ ((a ≫ φ) ⊗ₘ (b ≫ φ)) ≫ μ = ε_ V Vᘁ ≫ η ∧
          glComul V ≫ (β_ _ _).hom ≫ ((a ≫ φ) ⊗ₘ (b ≫ φ)) ≫ μ = ε_ V Vᘁ ≫ η) := by
    intro M N _ _ φ _ a b
    have e : (a ⊗ₘ b) ≫ μ ≫ φ = ((a ≫ φ) ⊗ₘ (b ≫ φ)) ≫ μ := by
      rw [IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc]
    simp only [Preadditive.sub_comp, sub_eq_zero, Category.assoc, e, IsMonHom.one_hom]
  exact gen S.X A.X f.hom.hom f.hom.isMonHom_hom i j

variable [HasBinaryBiproduct (Vᘁ ⊗ V) (Vᘁ ⊗ V)]

/-- The second reader's form. Let `S = S(V* ⊗ V ⊕ V* ⊗ V)`, given by its universal property
`hS` over `ι : (V* ⊗ V) ⊞ (V* ⊗ V) ⟶ S`. An algebra map `f : S ⟶ A` with components
`x = inl ≫ ι ≫ f` and `y = inr ≫ ι ≫ f` kills the images of `δ - ev_V` and `δ^op - ev_V`
iff `glRel V A x y`. (The equivalence holds for any `ι`; `hS` says which algebra `S` is.)
Catalogue: qt-con-gl-v. -/
theorem iff_symAlg_hom_kills_relations {S A : CommMon C}
    (ι : (Vᘁ ⊗ V) ⊞ (Vᘁ ⊗ V) ⟶ S.X)
    (_hS : ∀ (B : CommMon C) (g : (Vᘁ ⊗ V) ⊞ (Vᘁ ⊗ V) ⟶ B.X),
      ∃! f : S ⟶ B, ι ≫ f.hom.hom = g)
    (f : S ⟶ A) {x y : Vᘁ ⊗ V ⟶ A.X} (hx : biprod.inl ≫ ι ≫ f.hom.hom = x)
    (hy : biprod.inr ≫ ι ≫ f.hom.hom = y) :
    ((glComul V ≫ ((biprod.inl ≫ ι) ⊗ₘ (biprod.inr ≫ ι)) ≫ μ[S.X] - ε_ V Vᘁ ≫ η[S.X]) ≫
        f.hom.hom = 0 ∧
      (glComul V ≫ (β_ _ _).hom ≫ ((biprod.inl ≫ ι) ⊗ₘ (biprod.inr ≫ ι)) ≫ μ[S.X] -
        ε_ V Vᘁ ≫ η[S.X]) ≫ f.hom.hom = 0) ↔
    glRel V A x y := by
  subst hx hy
  exact (iff_comp_relations_eq_zero (biprod.inl ≫ ι) (biprod.inr ≫ ι) f).trans
    (Iff.of_eq (congrArg₂ (glRel V A) (Category.assoc _ _ _) (Category.assoc _ _ _)))

/-- With `S = S(V* ⊗ V ⊕ V* ⊗ V)` as above, `glRel V A x y` holds iff there is exactly one
algebra map `S ⟶ A` with components `x, y` that kills the images of `δ - ev_V` and
`δ^op - ev_V`; so `S / (δ - ev, δ^op - ev)` would represent `glRel`.
Catalogue: qt-con-gl-v. -/
theorem iff_existsUnique_symAlg_hom {S : CommMon C} (ι : (Vᘁ ⊗ V) ⊞ (Vᘁ ⊗ V) ⟶ S.X)
    (hS : ∀ (B : CommMon C) (g : (Vᘁ ⊗ V) ⊞ (Vᘁ ⊗ V) ⟶ B.X),
      ∃! f : S ⟶ B, ι ≫ f.hom.hom = g)
    (A : CommMon C) (x y : Vᘁ ⊗ V ⟶ A.X) :
    glRel V A x y ↔ ∃! f : S ⟶ A,
      (biprod.inl ≫ ι ≫ f.hom.hom = x ∧ biprod.inr ≫ ι ≫ f.hom.hom = y) ∧
      (glComul V ≫ ((biprod.inl ≫ ι) ⊗ₘ (biprod.inr ≫ ι)) ≫ μ[S.X] - ε_ V Vᘁ ≫ η[S.X]) ≫
          f.hom.hom = 0 ∧
        (glComul V ≫ (β_ _ _).hom ≫ ((biprod.inl ≫ ι) ⊗ₘ (biprod.inr ≫ ι)) ≫ μ[S.X] -
          ε_ V Vᘁ ≫ η[S.X]) ≫ f.hom.hom = 0 := by
  constructor
  · intro h
    obtain ⟨f, hf, huniq⟩ := hS A (biprod.desc x y)
    have hx : biprod.inl ≫ ι ≫ f.hom.hom = x := by
      rw [hf]
      exact biprod.inl_desc x y
    have hy : biprod.inr ≫ ι ≫ f.hom.hom = y := by
      rw [hf]
      exact biprod.inr_desc x y
    refine ⟨f, ⟨⟨hx, hy⟩, (iff_symAlg_hom_kills_relations ι hS f hx hy).2 h⟩, ?_⟩
    rintro g ⟨⟨gx, gy⟩, -⟩
    refine huniq g (biprod.hom_ext' _ _ ?_ ?_)
    · exact gx.trans (biprod.inl_desc x y).symm
    · exact gy.trans (biprod.inr_desc x y).symm
  · rintro ⟨f, ⟨⟨hx, hy⟩, hk⟩, -⟩
    exact (iff_symAlg_hom_kills_relations ι hS f hx hy).1 hk

end CategoryTheory.glRel
