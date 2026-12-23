/-
Tests for graded additive functors.
-/
import Canon.CategoryTheory.Preadditive.GradedAdditiveFunctor
import Canon.Lemmas.CategoryTheory.GradedLineDegree
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-!
# Tests for `CategoryTheory.GradedAdditiveFunctor`

The translation of graded lines is a graded additive functor; the doubling of the indices (which
is additive but doubles degrees) and the square on morphisms (which respects degrees but is not
additive) are not.  A graded additive functor preserves zero morphisms, zero objects and
biproducts; identities and composites are graded additive; and a functor underlies a graded
additive functor exactly when it is graded additive in the sense of the class
`CategoryTheory.Functor.GradedAdditive`.
-/

namespace CategoryTheory.GradedAdditiveFunctorSanity

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits GradedPreadditive

section Lines

/-- Example of the source: the translation `ℤ{a} ↦ ℤ{a + 1}` of graded lines, the identity on
hom groups, is a graded additive functor. -/
theorem exists_toFunctor_eq_translate :
    ∃ G : GradedAdditiveFunctor GradedLine GradedLine, G.toFunctor = GradedLine.translate :=
  ⟨{ GradedLine.translate with
      map_add := fun f g => GradedLine.translate_map_add f g
      map_mem := fun {a b s f} hf => by
        rw [GradedLine.mem_homDeg_iff] at hf ⊢
        show s = (b.n + 1) - (a.n + 1) ∨ f = 0
        rcases hf with hf | hf
        · left
          rw [hf]
          ring
        · exact Or.inr hf }, rfl⟩

/-- Non-example: the doubling `ℤ{a} ↦ ℤ{2a}` is additive and maps homogeneous morphisms to
homogeneous morphisms, but it doubles the degrees: it is not a graded additive functor. -/
theorem not_exists_toFunctor_eq_double :
    ¬ ∃ G : GradedAdditiveFunctor GradedLine GradedLine, G.toFunctor = GradedLine.double := by
  rintro ⟨G, hG⟩
  have h1 : GradedLine.gen ⟨0⟩ ⟨1⟩ ∈ homDeg (⟨0⟩ : GradedLine) ⟨1⟩ 1 := by
    rw [GradedLine.mem_homDeg_iff]
    left
    norm_num
  have h2 := G.map_mem h1
  have h3 : GradedLine.double.map (GradedLine.gen ⟨0⟩ ⟨1⟩) ∈
      homDeg (GradedLine.double.obj ⟨0⟩) (GradedLine.double.obj ⟨1⟩) 1 := by
    rw [← hG]
    exact h2
  rw [GradedLine.mem_homDeg_iff] at h3
  rcases h3 with h3 | h3
  · have h4 : (1 : ℤ) = 2 * 1 - 2 * 0 := h3
    norm_num at h4
  · exact GradedLine.gen_ne_zero _ _ h3

/-- Non-example: the functor that squares the morphisms of graded lines respects degrees, but it
is not additive: it is not a graded additive functor. -/
theorem not_exists_toFunctor_eq_square :
    ¬ ∃ G : GradedAdditiveFunctor GradedLine GradedLine, G.toFunctor = GradedLine.square := by
  rintro ⟨G, hG⟩
  have h := G.map_add (GradedLine.gen ⟨0⟩ ⟨0⟩) (GradedLine.gen ⟨0⟩ ⟨0⟩)
  have h' : GradedLine.square.map (GradedLine.gen ⟨0⟩ ⟨0⟩ + GradedLine.gen ⟨0⟩ ⟨0⟩) =
      GradedLine.square.map (GradedLine.gen ⟨0⟩ ⟨0⟩) +
        GradedLine.square.map (GradedLine.gen ⟨0⟩ ⟨0⟩) := by
    rw [← hG]
    exact h
  exact GradedLine.square_map_gen_add_gen _ _ h'

end Lines

section Laws

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [GradedPreadditive C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [GradedPreadditive D]
  {E : Type u₃} [Category.{v₃} E] [Preadditive E] [GradedPreadditive E]

/-- The functor under a graded additive functor is additive in Mathlib's sense. -/
instance toFunctor_additive (G : GradedAdditiveFunctor C D) : G.toFunctor.Additive :=
  ⟨fun {_ _ f g} => G.map_add f g⟩

/-- A graded additive functor sends zero morphisms to zero morphisms. -/
theorem map_zero (G : GradedAdditiveFunctor C D) (X Y : C) : G.map (0 : X ⟶ Y) = 0 :=
  G.toFunctor.map_zero X Y

/-- A graded additive functor preserves the zero object. -/
theorem isZero_obj (G : GradedAdditiveFunctor C D) {X : C} (hX : IsZero X) :
    IsZero (G.obj X) :=
  G.toFunctor.map_isZero hX

/-- A graded additive functor preserves direct sums. -/
theorem preservesBinaryBiproducts (G : GradedAdditiveFunctor C D) :
    PreservesBinaryBiproducts G.toFunctor :=
  preservesBinaryBiproducts_of_preservesBiproducts _

/-- Link with the class `Functor.GradedAdditive`: a functor underlies a graded additive functor
exactly when it is graded additive. -/
theorem gradedAdditive_iff_exists (F : C ⥤ D) :
    F.GradedAdditive ↔ ∃ G : GradedAdditiveFunctor C D, G.toFunctor = F := by
  constructor
  · intro h
    exact ⟨{ F with
      map_add := fun f g => F.map_add
      map_mem := fun hf => Functor.GradedAdditive.map_mem hf }, rfl⟩
  · rintro ⟨G, rfl⟩
    exact { map_mem := fun hf => G.map_mem hf }

/-- The identity functor is graded additive. -/
theorem exists_toFunctor_eq_id : ∃ G : GradedAdditiveFunctor C C, G.toFunctor = 𝟭 C :=
  (gradedAdditive_iff_exists _).1 inferInstance

/-- The composite of two graded additive functors is graded additive. -/
theorem exists_toFunctor_eq_comp (G : GradedAdditiveFunctor C D) (H : GradedAdditiveFunctor D E) :
    ∃ K : GradedAdditiveFunctor C E, K.toFunctor = G.toFunctor ⋙ H.toFunctor :=
  ⟨{ G.toFunctor ⋙ H.toFunctor with
      map_add := fun f g => by
        show H.map (G.map (f + g)) = H.map (G.map f) + H.map (G.map g)
        rw [G.map_add, H.map_add]
      map_mem := fun hf => H.map_mem (G.map_mem hf) }, rfl⟩

/-- A graded additive functor sends an isomorphism of degree `0` to an isomorphism of degree
`0`. -/
theorem mapIso_hom_mem (G : GradedAdditiveFunctor C D) {X Y : C} (e : X ≅ Y)
    (he : e.hom ∈ homDeg X Y 0) : (G.toFunctor.mapIso e).hom ∈ homDeg (G.obj X) (G.obj Y) 0 :=
  G.map_mem he

end Laws

end CategoryTheory.GradedAdditiveFunctorSanity
