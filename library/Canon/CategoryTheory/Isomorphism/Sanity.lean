/-
Tests for isomorphisms in a category and for isomorphic objects.
-/
import Canon.CategoryTheory.Isomorphism
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Tests for `CategoryTheory.IsIsomorphism`

Two objects `A` and `B` are isomorphic when `∃ f : A ⟶ B, IsIsomorphism f`.

* Agreement with Mathlib: `IsIsomorphism f` is `IsIso f`, and two objects are isomorphic
  exactly when `Nonempty (A ≅ B)`, which is `IsIsomorphic A B`.
* First properties: identities are isomorphisms, composites of isomorphisms are isomorphisms,
  a one-sided inverse on each side gives one inverse, the inverse is an isomorphism, and being
  isomorphic is reflexive, symmetric and transitive.
* Sets: the isomorphisms are the bijections. A map from a point into a set of two elements has
  a retraction and is no isomorphism; a map from two elements onto a point has a section and is
  no isomorphism.
* Paths in a graph: in the category whose objects are the vertices of a quiver and whose
  morphisms are the paths, the isomorphisms are the paths of length `0`, and two vertices are
  isomorphic only if they are equal, however many paths run between them.
* Vector spaces over `ℂ`: finite-dimensional spaces are isomorphic exactly when their
  dimensions agree, so `ℂ` is isomorphic to `Fin 1 → ℂ` and not to `Fin 2 → ℂ`. On a
  one-dimensional space every non-zero vector `ψ` gives the isomorphism `z ↦ z • ψ` from `ℂ`, so
  `ψ` and `-ψ` give two of them, and `-1` is an isomorphism from `ℂ` to itself other than the
  identity.
-/

namespace CategoryTheory.IsomorphismSanity

universe v u

open CategoryTheory

section General

variable {C : Type u} [Category.{v} C]

/-- A morphism is an isomorphism exactly when it is one in Mathlib's sense. -/
theorem isIsomorphism_iff_isIso {A B : C} (f : A ⟶ B) : IsIsomorphism f ↔ IsIso f :=
  ⟨fun h => ⟨h⟩, fun h => h.out⟩

/-- Two objects are isomorphic exactly when Mathlib's type of isomorphisms between them has an
element. -/
theorem exists_isIsomorphism_iff_nonempty_iso (A B : C) :
    (∃ f : A ⟶ B, IsIsomorphism f) ↔ Nonempty (A ≅ B) :=
  ⟨fun ⟨f, g, h₁, h₂⟩ => ⟨⟨f, g, h₁, h₂⟩⟩, fun ⟨e⟩ => ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩

/-- Two objects are isomorphic exactly when they are so in Mathlib's sense. -/
theorem exists_isIsomorphism_iff_isIsomorphic (A B : C) :
    (∃ f : A ⟶ B, IsIsomorphism f) ↔ IsIsomorphic A B :=
  exists_isIsomorphism_iff_nonempty_iso A B

/-- Every identity is an isomorphism. -/
theorem isIsomorphism_id (A : C) : IsIsomorphism (𝟙 A) :=
  ⟨𝟙 A, Category.id_comp _, Category.id_comp _⟩

/-- A composite of two isomorphisms is an isomorphism. -/
theorem isIsomorphism_comp {A B D : C} {f : A ⟶ B} {g : B ⟶ D} (hf : IsIsomorphism f)
    (hg : IsIsomorphism g) : IsIsomorphism (f ≫ g) := by
  obtain ⟨f', hf₁, hf₂⟩ := hf
  obtain ⟨g', hg₁, hg₂⟩ := hg
  refine ⟨g' ≫ f', ?_, ?_⟩
  · rw [Category.assoc, ← Category.assoc g, hg₁, Category.id_comp, hf₁]
  · rw [Category.assoc, ← Category.assoc f', hf₂, Category.id_comp, hg₂]

/-- A morphism that undoes `f` on one side equals any morphism that undoes it on the other
side. In particular an isomorphism has exactly one inverse. -/
theorem inverse_unique {A B : C} {f : A ⟶ B} {g g' : B ⟶ A} (h₁ : f ≫ g = 𝟙 A)
    (h₂ : g' ≫ f = 𝟙 B) : g = g' := by
  rw [← Category.id_comp g, ← h₂, Category.assoc, h₁, Category.comp_id]

/-- The inverse of an isomorphism is an isomorphism. -/
theorem isIsomorphism_inverse {A B : C} {f : A ⟶ B} {g : B ⟶ A} (h₁ : f ≫ g = 𝟙 A)
    (h₂ : g ≫ f = 𝟙 B) : IsIsomorphism g :=
  ⟨f, h₂, h₁⟩

/-- Every object is isomorphic to itself. -/
theorem exists_isIsomorphism_refl (A : C) : ∃ f : A ⟶ A, IsIsomorphism f :=
  ⟨𝟙 A, isIsomorphism_id A⟩

/-- If `A` is isomorphic to `B`, then `B` is isomorphic to `A`. -/
theorem exists_isIsomorphism_symm {A B : C} (h : ∃ f : A ⟶ B, IsIsomorphism f) :
    ∃ g : B ⟶ A, IsIsomorphism g := by
  obtain ⟨f, g, h₁, h₂⟩ := h
  exact ⟨g, f, h₂, h₁⟩

/-- If `A` is isomorphic to `B` and `B` to `D`, then `A` is isomorphic to `D`. -/
theorem exists_isIsomorphism_trans {A B D : C} (h : ∃ f : A ⟶ B, IsIsomorphism f)
    (h' : ∃ g : B ⟶ D, IsIsomorphism g) : ∃ k : A ⟶ D, IsIsomorphism k := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  exact ⟨f ≫ g, isIsomorphism_comp hf hg⟩

end General

section Sets

/-- In the category of sets the isomorphisms are the bijections. -/
theorem isIsomorphism_type_iff_bijective {X Y : Type u} (f : X ⟶ Y) :
    IsIsomorphism f ↔ Function.Bijective f := by
  rw [isIsomorphism_iff_isIso, isIso_iff_bijective]

/-- The map from a point to the set of two truth values with value `true` has a retraction,
and it is no isomorphism. -/
theorem retraction_not_isIsomorphism :
    (∃ g : Bool ⟶ Unit, (↾fun _ : Unit => true) ≫ g = 𝟙 Unit) ∧
      ¬ IsIsomorphism (↾fun _ : Unit => true : Unit ⟶ Bool) := by
  refine ⟨⟨↾fun _ => (), rfl⟩, fun h => ?_⟩
  obtain ⟨x, hx⟩ := ((isIsomorphism_type_iff_bijective _).1 h).2 false
  exact Bool.noConfusion hx

/-- The map from the set of two truth values to a point has a section, and it is no
isomorphism. -/
theorem section_not_isIsomorphism :
    (∃ g : Unit ⟶ Bool, g ≫ (↾fun _ : Bool => ()) = 𝟙 Unit) ∧
      ¬ IsIsomorphism (↾fun _ : Bool => () : Bool ⟶ Unit) := by
  refine ⟨⟨↾fun _ => true, rfl⟩, fun h => ?_⟩
  exact Bool.noConfusion
    (((isIsomorphism_type_iff_bijective _).1 h).1 (a₁ := true) (a₂ := false) rfl)

end Sets

section Paths

variable {V : Type u} [Quiver.{v + 1} V]

/-- A path of a quiver, as a morphism of its category of paths. -/
def pathHom {a b : V} (p : Quiver.Path a b) : (Paths.of V).obj a ⟶ (Paths.of V).obj b :=
  p

/-- In the category of paths of a quiver, where the identities are the paths of length `0`, a
path is an isomorphism exactly when its length is `0`. -/
theorem isIsomorphism_pathHom_iff {a b : V} (p : Quiver.Path a b) :
    IsIsomorphism (pathHom p) ↔ p.length = 0 := by
  constructor
  · rintro ⟨q, h, -⟩
    have key : ∀ q' : Quiver.Path b a, Quiver.Path.comp p q' = Quiver.Path.nil →
        p.length = 0 := by
      intro q' hq
      have := congrArg Quiver.Path.length hq
      rw [Quiver.Path.length_comp, Quiver.Path.length_nil] at this
      omega
    exact key q h
  · intro h
    obtain rfl : a = b := Quiver.Path.eq_of_length_zero p h
    obtain rfl : p = Quiver.Path.nil := Quiver.Path.eq_nil_of_length_zero p h
    exact ⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩

/-- In the category of paths of a quiver two vertices are isomorphic only if they are equal,
whatever paths run between them. -/
theorem exists_isIsomorphism_paths_iff (a b : V) :
    (∃ p : (Paths.of V).obj a ⟶ (Paths.of V).obj b, IsIsomorphism p) ↔ a = b := by
  constructor
  · rintro ⟨p, hp⟩
    exact Quiver.Path.eq_of_length_zero (V := V) (a := a) (b := b) p
      ((isIsomorphism_pathHom_iff (a := a) (b := b) p).1 hp)
  · rintro rfl
    exact ⟨𝟙 _, 𝟙 _, Category.id_comp _, Category.id_comp _⟩

end Paths

section VectorSpaces

/-- Two finite-dimensional complex vector spaces are isomorphic exactly when they have the same
dimension. -/
theorem exists_isIsomorphism_moduleCat_iff_finrank_eq (V W : Type) [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] :
    (∃ f : ModuleCat.of ℂ V ⟶ ModuleCat.of ℂ W, IsIsomorphism f) ↔
      Module.finrank ℂ V = Module.finrank ℂ W := by
  rw [exists_isIsomorphism_iff_nonempty_iso,
    ← FiniteDimensional.nonempty_linearEquiv_iff_finrank_eq]
  exact ⟨fun ⟨e⟩ => ⟨e.toLinearEquiv⟩, fun ⟨e⟩ => ⟨e.toModuleIso⟩⟩

/-- The complex numbers and the space of complex functions on a point are isomorphic (and are
not the same space). -/
theorem exists_isIsomorphism_complex_line :
    ∃ f : ModuleCat.of ℂ ℂ ⟶ ModuleCat.of ℂ (Fin 1 → ℂ), IsIsomorphism f := by
  rw [exists_isIsomorphism_moduleCat_iff_finrank_eq]
  simp

/-- The complex numbers are not isomorphic to the complex plane `ℂ²`, although there are
linear maps in both directions. -/
theorem not_exists_isIsomorphism_complex_plane :
    ¬ ∃ f : ModuleCat.of ℂ ℂ ⟶ ModuleCat.of ℂ (Fin 2 → ℂ), IsIsomorphism f := by
  rw [exists_isIsomorphism_moduleCat_iff_finrank_eq]
  simp

/-- On a one-dimensional complex vector space `V`, each non-zero vector `ψ` gives an
isomorphism `ℂ ⟶ V`, which takes `1` to `ψ`. -/
theorem isIsomorphism_toSpanSingleton {V : Type} [AddCommGroup V] [Module ℂ V]
    (h : Module.finrank ℂ V = 1) {ψ : V} (hψ : ψ ≠ 0) :
    IsIsomorphism (ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ V ψ)) := by
  have hbij : Function.Bijective (LinearMap.toSpanSingleton ℂ V ψ) := by
    refine ⟨fun z w hzw => ?_, fun v => ?_⟩
    · simp only [LinearMap.toSpanSingleton_apply] at hzw
      exact smul_left_injective ℂ hψ hzw
    · obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' ψ hψ).1 h v
      exact ⟨c, by simpa using hc⟩
  have he : ((LinearEquiv.ofBijective _ hbij : ℂ ≃ₗ[ℂ] V) : ℂ →ₗ[ℂ] V) =
      LinearMap.toSpanSingleton ℂ V ψ := rfl
  rw [← he]
  exact ⟨ModuleCat.ofHom (LinearEquiv.ofBijective _ hbij).symm.toLinearMap,
    by ext; simp, by ext x; simp⟩

/-- The two isomorphisms `ℂ ⟶ V` given by `ψ` and by `-ψ` are different. -/
theorem toSpanSingleton_ne_neg {V : Type} [AddCommGroup V] [Module ℂ V] {ψ : V} (hψ : ψ ≠ 0) :
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ V ψ) ≠
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ V (-ψ)) := by
  intro h
  have h1 := congrArg (fun f : ModuleCat.of ℂ ℂ ⟶ ModuleCat.of ℂ V => f.hom (1 : ℂ)) h
  simp only [ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul] at h1
  have h2 : (2 : ℂ) • ψ = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h1]
    exact add_neg_cancel ψ
  exact hψ ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- Multiplication by `-1` is an isomorphism from `ℂ` to itself, and it is not the identity. -/
theorem neg_isIsomorphism_ne_id :
    IsIsomorphism (ModuleCat.ofHom (-LinearMap.id : ℂ →ₗ[ℂ] ℂ)) ∧
      ModuleCat.ofHom (-LinearMap.id : ℂ →ₗ[ℂ] ℂ) ≠ 𝟙 (ModuleCat.of ℂ ℂ) := by
  refine ⟨⟨ModuleCat.ofHom (-LinearMap.id), by ext; simp, by ext; simp⟩, fun h => ?_⟩
  have := congrArg (fun f : ModuleCat.of ℂ ℂ ⟶ ModuleCat.of ℂ ℂ => f.hom (1 : ℂ)) h
  simp at this
  norm_num [neg_eq_iff_eq_neg] at this

end VectorSpaces

end CategoryTheory.IsomorphismSanity
