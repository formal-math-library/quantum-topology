/-
Composition with isomorphic functors on natural transformations.
-/
import Mathlib.CategoryTheory.Whiskering
import Mathlib.CategoryTheory.HomCongr

/-!
# Transformations composed with isomorphic functors

* `CategoryTheory.bijective_whiskerLeft_of_iso`: composition with isomorphic functors is bijective
  on the same transformations.
-/

namespace CategoryTheory

universe v₁ v₂ v₃ u₁ u₂ u₃

/-- Composition with isomorphic functors is bijective on transformations together. -/
theorem bijective_whiskerLeft_of_iso {A : Type u₁} {B : Type u₂} {C : Type u₃} [Category.{v₁} A]
    [Category.{v₂} B] [Category.{v₃} C] {T T' : A ⥤ B} (e : T ≅ T') {G G' : B ⥤ C}
    (h : Function.Bijective fun η : G ⟶ G' => Functor.whiskerLeft T η) :
    Function.Bijective fun η : G ⟶ G' => Functor.whiskerLeft T' η := by
  have hc : (fun η : G ⟶ G' => Functor.whiskerLeft T' η) =
      ((Functor.isoWhiskerRight e G).homCongr (Functor.isoWhiskerRight e G')) ∘
        fun η : G ⟶ G' => Functor.whiskerLeft T η := by
    funext η
    ext a
    simp [← Functor.map_comp]
  rw [hc]
  exact (Equiv.bijective _).comp h

end CategoryTheory
