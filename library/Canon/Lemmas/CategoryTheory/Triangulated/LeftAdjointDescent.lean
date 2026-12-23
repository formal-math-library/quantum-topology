import Canon.Lemmas.CategoryTheory.LeftAdjointGenerators
import Canon.Lemmas.CategoryTheory.Triangulated.ConservativeLocalizing
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Left adjoints descend along conservative pullbacks

Let `G : D ⥤ C` be an exact functor and `R a : C ⥤ B a` exact functors with left adjoints `L a`
which preserve coproducts and jointly detect zero objects. If the partial left adjoint of
`G ⋙ R a` is defined everywhere, then `G` has a left adjoint: its partial left adjoint is defined
on the images of the `L a`, and these lie in no proper localising property. In this way pullback
of crystals along a proper map gets its left adjoint from covers by closed subprestacks of
products of projective lines, with no compact generators, no presentability and no adjoint
functor theorem.

## Main results

* `CategoryTheory.Functor.leftAdjointObjIsDefined_obj_of_comp`: partial left adjoints compose.
* `CategoryTheory.Functor.isRightAdjoint_of_forall_comp`: the criterion.
-/

universe w

namespace CategoryTheory

open Limits Pretriangulated Triangulated

section

variable {B C : Type*} [Category* B] [Category* C] {L : B ⥤ C} {R : C ⥤ B} (adj : L ⊣ R)
include adj

/-- If the partial left adjoint of a composite with a right adjoint is defined at an object, then
that of the first functor is defined at its image under the left adjoint. -/
theorem Functor.leftAdjointObjIsDefined_obj_of_comp {D : Type*} [Category* D] (G : D ⥤ C) {X : B}
    (h : (G ⋙ R).leftAdjointObjIsDefined X) : G.leftAdjointObjIsDefined (L.obj X) := by
  rw [leftAdjointObjIsDefined_iff_exists_universal] at h ⊢
  obtain ⟨Z, η, hη⟩ := h
  refine ⟨Z, (adj.homEquiv _ _).symm η, fun Y => ?_⟩
  have h' : (fun φ : Z ⟶ Y => (adj.homEquiv _ _).symm η ≫ G.map φ) =
      (adj.homEquiv _ _).symm ∘ fun φ => η ≫ (G ⋙ R).map φ :=
    funext fun φ => (adj.homEquiv_naturality_right_symm η (G.map φ)).symm
  rw [h']
  exact (Equiv.bijective _).comp (hη Y)

end

section

variable {D C : Type*} [Category* D] [Category* C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [CategoryTheory.IsTriangulated C]
  [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (G : D ⥤ C) [G.CommShift ℤ] [G.IsTriangulated]
  [HasCoproducts.{w} D] [HasCoproducts.{w} C]
  {A : Type w} {B : A → Type*} [∀ a, Category (B a)] [∀ a, Preadditive (B a)]
  [∀ a, HasZeroObject (B a)] [∀ a, HasShift (B a) ℤ]
  [∀ a (n : ℤ), (shiftFunctor (B a) n).Additive] [∀ a, Pretriangulated (B a)]
  {L : ∀ a, B a ⥤ C} {R : ∀ a, C ⥤ B a} [∀ a, (R a).CommShift ℤ] [∀ a, (R a).IsTriangulated]
  [∀ a, PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (R a)]

/-- A functor has a left adjoint as soon as its composites with a jointly conservative family of
exact coproduct preserving right adjoints have left adjoints. -/
theorem Functor.isRightAdjoint_of_forall_comp (adj : ∀ a, L a ⊣ R a)
    (hR : ∀ X : C, (∀ a, IsZero ((R a).obj X)) → IsZero X)
    (hS : ∀ a (X : B a), (G ⋙ R a).leftAdjointObjIsDefined X) : G.IsRightAdjoint :=
  G.isRightAdjoint_of_generates.{w} (fun X => ∃ a Y, X = (L a).obj Y)
    (fun _ ⟨a, Y, hY⟩ =>
      hY ▸ Functor.leftAdjointObjIsDefined_obj_of_comp (adj a) G (hS a Y))
    fun Q hQ hQi hQc hle =>
      CompactLocalizing.prop_of_conservative R Q adj hR fun a X => hle _ ⟨a, _, rfl⟩

end

end CategoryTheory
