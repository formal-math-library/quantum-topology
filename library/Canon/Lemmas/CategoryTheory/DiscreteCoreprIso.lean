import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.Yoneda

/-!
# Maps of discrete representable simplicial presheaves

A morphism `f` of a small category induces a map of corepresentable functors, and, after each
set of values is read as a constant simplicial set, a map of simplicial presheaves.  This file
records that this map sends a point `g` to `f.unop ≫ g`, and that it is an isomorphism exactly
when `f` is one.  It also records when the map `[n] → [0]` of the simplex category is an
isomorphism.

## Main results

* `CategoryTheory.whiskerRight_coyoneda_map_const_app_app`: the value on a point.
* `CategoryTheory.isIso_whiskerRight_coyoneda_map_const_iff`: the map is an isomorphism iff `f`
  is.
* `SimplexCategory.isIso_const_zero_iff`: `[n] → [0]` is an isomorphism iff `n = 0`.
-/

open CategoryTheory Opposite Simplicial

namespace CategoryTheory

variable {K : Type} [SmallCategory K]

/-- The map of discrete corepresentables induced by `f` sends a point `g` to `f.unop ≫ g`, in
every simplicial degree. -/
theorem whiskerRight_coyoneda_map_const_app_app {X Y : Kᵒᵖ} (f : X ⟶ Y) (k : K)
    (n : SimplexCategoryᵒᵖ) (g : X.unop ⟶ k) :
    ((Functor.whiskerRight (coyoneda.map f) (Functor.const SimplexCategoryᵒᵖ)).app k).app n g =
      f.unop ≫ g :=
  rfl

/-- The map of discrete corepresentables induced by `f` is an isomorphism iff `f` is. -/
theorem isIso_whiskerRight_coyoneda_map_const_iff {X Y : Kᵒᵖ} (f : X ⟶ Y) :
    IsIso (Functor.whiskerRight (coyoneda.map f) (Functor.const SimplexCategoryᵒᵖ)) ↔ IsIso f := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : ∀ k : K, IsIso ((coyoneda.map f).app k) := fun k ↦ by
      have h2 : IsIso ((Functor.whiskerRight (coyoneda.map f)
          (Functor.const SimplexCategoryᵒᵖ)).app k) := inferInstance
      exact (inferInstance : IsIso (((evaluation SimplexCategoryᵒᵖ (Type)).obj (op ⦋0⦌)).map
        ((Functor.whiskerRight (coyoneda.map f) (Functor.const SimplexCategoryᵒᵖ)).app k)))
    have h3 : IsIso (coyoneda.map f) := NatIso.isIso_of_isIso_app _
    exact Coyoneda.isIso f
  · exact Functor.isIso_whiskerRight _ _

end CategoryTheory

/-- The map `[n] → [0]` of the simplex category is an isomorphism iff `n = 0`. -/
theorem SimplexCategory.isIso_const_zero_iff (x : SimplexCategory) :
    IsIso (SimplexCategory.const x ⦋0⦌ 0) ↔ x.len = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact Nat.le_zero.1 (SimplexCategory.len_le_of_mono (SimplexCategory.const x ⦋0⦌ 0))
  · obtain rfl : x = ⦋0⦌ := SimplexCategory.ext h
    have : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by
      ext
      simp
    rw [this]
    infer_instance
