import Canon.CategoryTheory.FiberedCategory.CartesianMorphism
import Mathlib.CategoryTheory.FiberedCategory.Cartesian
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.PUnit

/-!
Tests for `CategoryTheory.Functor.IsCartesianMorphism`: agreement with Mathlib's strongly
cartesian morphisms, isomorphisms and composites, the identity functor, the projection
`C × D ⥤ C` (cartesian means invertible in the fibre direction), and a map of sets that is not
cartesian over the point.
-/

namespace CartesianMorphismSanity

open CategoryTheory CategoryTheory.Functor

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {F : Type u₂} [Category.{v₁} C] [Category.{v₂} F]

/-- The notion is Mathlib's `IsStronglyCartesian`, taken over the image of the morphism. -/
theorem isCartesianMorphism_iff_isStronglyCartesian (p : F ⥤ C) {ξ η : F} (φ : ξ ⟶ η) :
    p.IsCartesianMorphism φ ↔ p.IsStronglyCartesian (p.map φ) φ := by
  constructor
  · intro hφ
    refine ⟨fun {ζ} g ψ hψ => ?_⟩
    have hg : g ≫ p.map φ = p.map ψ := (IsHomLift.eq_of_isHomLift p (g ≫ p.map φ) ψ)
    obtain ⟨θ, ⟨h1, h2⟩, huniq⟩ := hφ ψ g hg
    refine ⟨θ, ⟨by subst h1; infer_instance, h2⟩, fun θ' ⟨h1', h2'⟩ => huniq θ' ⟨?_, h2'⟩⟩
    exact (IsHomLift.eq_of_isHomLift p g θ').symm
  · intro hφ ζ ψ h hh
    have : p.IsHomLift (h ≫ p.map φ) ψ := by rw [hh]; infer_instance
    obtain ⟨θ, ⟨h1, h2⟩, huniq⟩ := hφ.universal_property' h ψ
    refine ⟨θ, ⟨(IsHomLift.eq_of_isHomLift p h θ).symm, h2⟩, fun θ' ⟨h1', h2'⟩ => huniq θ' ⟨?_, h2'⟩⟩
    subst h1'
    infer_instance

/-- Every isomorphism is cartesian. -/
theorem isCartesianMorphism_of_isIso (p : F ⥤ C) {ξ η : F} (φ : ξ ⟶ η) [IsIso φ] :
    p.IsCartesianMorphism φ := by
  intro ζ ψ h hh
  refine ⟨ψ ≫ inv φ, ⟨?_, by simp⟩, fun θ ⟨_, h2⟩ => by simp [← h2]⟩
  rw [p.map_comp, ← hh, Category.assoc, ← p.map_comp, IsIso.hom_inv_id, p.map_id, Category.comp_id]

/-- Cartesian morphisms are closed under composition. -/
theorem IsCartesianMorphism_comp (p : F ⥤ C) {ξ η κ : F} {φ : ξ ⟶ η} {χ : η ⟶ κ}
    (hφ : p.IsCartesianMorphism φ) (hχ : p.IsCartesianMorphism χ) :
    p.IsCartesianMorphism (φ ≫ χ) := by
  intro ζ ψ h hh
  rw [p.map_comp, ← Category.assoc] at hh
  obtain ⟨θ₁, ⟨h1, h2⟩, hu1⟩ := hχ ψ (h ≫ p.map φ) hh
  obtain ⟨θ, ⟨h3, h4⟩, hu2⟩ := hφ θ₁ h h1.symm
  refine ⟨θ, ⟨h3, by rw [← Category.assoc, h4, h2]⟩, fun θ' ⟨h5, h6⟩ => hu2 θ' ⟨h5, ?_⟩⟩
  exact hu1 (θ' ≫ φ) ⟨by rw [p.map_comp, h5], by rw [Category.assoc, h6]⟩

/-- For the identity functor every morphism is cartesian. -/
theorem isCartesianMorphism_id_functor {X Y : C} (φ : X ⟶ Y) :
    (𝟭 C).IsCartesianMorphism φ := by
  intro ζ ψ h hh
  exact ⟨h, ⟨rfl, hh⟩, fun θ ⟨h1, _⟩ => h1⟩

/-- An instance of the previous test: the map `Bool → PUnit` of sets, which is not injective,
is cartesian for the identity functor. -/
theorem isCartesianMorphism_id_functor_bool :
    (𝟭 Type).IsCartesianMorphism (↾fun _ : Bool => PUnit.unit) :=
  isCartesianMorphism_id_functor _

/-- For the projection `C × D ⥤ C` a morphism `(f, g)` is cartesian exactly when its second
component `g` is an isomorphism. -/
theorem isCartesianMorphism_fst_iff {D : Type*} [Category D] {ξ η : C × D} (φ : ξ ⟶ η) :
    (CategoryTheory.Prod.fst C D).IsCartesianMorphism φ ↔ IsIso φ.2 := by
  constructor
  · intro hφ
    obtain ⟨θ, ⟨h1, h2⟩, -⟩ := hφ (ζ := (ξ.1, η.2)) (φ.1, 𝟙 η.2) (𝟙 ξ.1) (by simp)
    obtain ⟨θ', -, hu⟩ := hφ (ζ := ξ) φ (𝟙 ξ.1) (by simp)
    have hθ1 : θ.1 = 𝟙 ξ.1 := h1
    have hθ2 : θ.2 ≫ φ.2 = 𝟙 η.2 := congrArg _root_.Prod.snd h2
    have e1 : (𝟙 ξ : ξ ⟶ ξ) = θ' := hu (𝟙 ξ) ⟨rfl, Category.id_comp φ⟩
    have e2 : ((𝟙 ξ.1, φ.2 ≫ θ.2) : ξ ⟶ ξ) = θ' := by
      refine hu _ ⟨rfl, ?_⟩
      refine Prod.ext ?_ ?_
      · exact Category.id_comp φ.1
      · change (φ.2 ≫ θ.2) ≫ φ.2 = φ.2
        rw [Category.assoc, hθ2, Category.comp_id]
    have e3 : φ.2 ≫ θ.2 = 𝟙 ξ.2 := congrArg _root_.Prod.snd (e2.trans e1.symm)
    exact ⟨θ.2, e3, hθ2⟩
  · intro hiso ζ ψ h hh
    have hh' : h ≫ φ.1 = ψ.1 := hh
    refine ⟨(h, ψ.2 ≫ inv φ.2), ⟨rfl, ?_⟩, ?_⟩
    · refine Prod.ext ?_ ?_
      · exact hh'
      · change (ψ.2 ≫ inv φ.2) ≫ φ.2 = ψ.2
        simp
    · rintro θ ⟨h1, h2⟩
      have h1' : θ.1 = h := h1
      have h2' : θ.2 ≫ φ.2 = ψ.2 := congrArg _root_.Prod.snd h2
      refine Prod.ext h1' ?_
      change θ.2 = ψ.2 ≫ inv φ.2
      rw [← h2', Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- Over the one-point category the map `Bool → PUnit` of sets is not cartesian: the two
maps `PUnit → Bool` are both lifts of the identity. -/
theorem not_isCartesianMorphism_star_bool :
    ¬ (Functor.star Type).IsCartesianMorphism (↾fun _ : Bool => PUnit.unit) := by
  intro h
  obtain ⟨θ, -, hu⟩ := h (ζ := PUnit) (𝟙 PUnit) (𝟙 _) (Subsingleton.elim _ _)
  have e1 := hu (↾fun _ => true) ⟨Subsingleton.elim _ _, rfl⟩
  have e2 := hu (↾fun _ => false) ⟨Subsingleton.elim _ _, rfl⟩
  have := congrArg (fun f : PUnit ⟶ Bool => f PUnit.unit) (e1.trans e2.symm)
  simp at this

end CartesianMorphismSanity
