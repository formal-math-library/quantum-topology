import Canon.Lemmas.CategoryTheory.Triangulated.ConservativeLocalizing
import Canon.Lemmas.CategoryTheory.Triangulated.LocallySmallGenerated

/-!
# Conservative right adjoints reflect local smallness

Exact functors with left adjoints which preserve coproducts and jointly detect zero objects
reflect local smallness: the maps out of a value of a left adjoint form a small set, and such
values lie in no proper triangulated property closed under coproducts.

## Main results

* `CategoryTheory.Triangulated.CompactLocalizing.locallySmall_of_conservative`: the statement.
-/

universe w v u

open CategoryTheory Limits Pretriangulated
open scoped ZeroObject

namespace CategoryTheory.Triangulated.CompactLocalizing

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] [HasZeroObject C] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [HasCoproducts.{w} C] {A : Type w} {B : A → Type*} [∀ a, Category (B a)]
  [∀ a, HasShift (B a) ℤ] [∀ a, HasZeroObject (B a)] [∀ a, Preadditive (B a)]
  [∀ a (n : ℤ), (shiftFunctor (B a) n).Additive] [∀ a, Pretriangulated (B a)]
  [∀ a, LocallySmall.{w} (B a)] (R : ∀ a, C ⥤ B a) [∀ a, (R a).CommShift ℤ]
  [∀ a, (R a).IsTriangulated]
  [∀ a, PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (R a)]

/-- **A category with jointly conservative cocontinuous exact right adjoints to locally small
categories is locally small.** -/
theorem locallySmall_of_conservative {L : ∀ a, B a ⥤ C} (adj : ∀ a, L a ⊣ R a)
    (hR : ∀ X : C, (∀ a, IsZero ((R a).obj X)) → IsZero X) : LocallySmall.{w} C := by
  refine ⟨fun c b => ?_⟩
  let Q : ObjectProperty C := fun X => ∀ n : ℤ, Small.{w} (X⟦n⟧ ⟶ b)
  have hmap : ∀ {X Y : C} (_ : X ≅ Y), Small.{w} (X ⟶ b) → Small.{w} (Y ⟶ b) := fun e _ =>
    small_map (e.homCongr (Iso.refl b)).symm
  have : Q.IsClosedUnderIsomorphisms :=
    ⟨fun e hX n => hmap ((shiftFunctor C n).mapIso e) (hX n)⟩
  have : Q.IsTriangulated :=
    { exists_zero := ⟨0, isZero_zero C, fun n =>
        have hz : IsZero ((0 : C)⟦n⟧) := Functor.map_isZero _ (isZero_zero C)
        have : Subsingleton ((0 : C)⟦n⟧ ⟶ b) := ⟨fun f g => hz.eq_of_src f g⟩
        small_subsingleton _⟩
      isStableUnderShiftBy := fun m => ⟨fun X hX n =>
        hmap ((shiftFunctorAdd C m n).app X) (hX (m + n))⟩
      toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ n => by
        let T' := (Triangle.shiftFunctor C n).obj T
        have : Small.{w} (T'.obj₁ ⟶ b) := h₁ n
        have : Small.{w} (T'.obj₃ ⟶ b) := h₃ n
        exact small_hom_of_distinguished T' (Triangle.shift_distinguished T hT n) b }
  have : ∀ J : Type w, Q.IsClosedUnderColimitsOfShape (Discrete J) := fun J =>
    ⟨fun X ⟨p⟩ n => by
      let hl := isColimitOfPreserves (shiftFunctor C n) p.isColimit
      have := fun j => p.prop_diag_obj j n
      exact small_of_injective
        (f := fun (g : X⟦n⟧ ⟶ b) (j : Discrete J) => (p.ι.app j)⟦n⟧' ≫ g)
        fun g g' h => hl.hom_ext fun j => congrFun h j⟩
  exact hmap ((shiftFunctorZero C ℤ).app c) (prop_of_conservative R Q adj hR
    (fun a Y n => small_map (((shiftEquiv C n).toAdjunction.homEquiv _ b).trans
      ((adj a).homEquiv _ _))) c 0)

end CategoryTheory.Triangulated.CompactLocalizing
