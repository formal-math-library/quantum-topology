import Canon.DerivedGeometry.DerivedStack
import Canon.Lemmas.DerivedGeometry.Proofs.ConvergentLimit
import Canon.Lemmas.InfinityCat.Limits.OppositeCocones

/-!
# Derived stacks are sheaves of spaces

A prestack is a derived stack when the functor to spaces that classifies it takes finite products of
animated algebras to products of spaces, and its value at `A` is the limit of its values at the
augmented Čech conerve of every étale covering `A ⟶ B`.

## Main results

* `DerivedGeometry.preservesFiniteProductsOfPoints_iff`, `DerivedGeometry.hasEtaleDescent_iff`,
  `DerivedGeometry.isDerivedStack_iff_isLimitOfDiagram`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat InfinityFoundations

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {Y : Over (animatedAlgebras k)}
  {F : animatedAlgebras k ⟶ kanComplexNerve.{u}}

/-- The prestack given by a functor `F` to spaces takes finite products of algebras to products of
spaces exactly when `F` does. -/
theorem preservesFiniteProductsOfPoints_iff (hF : IsClassifiedBySpaces Y.hom F) :
    PreservesFiniteProductsOfPoints Y ↔ ∀ (n : ℕ)
      (T : nerve (ProductShape.{u} n)ᵒᵖ ⟶ animatedAlgebras k),
        IsProductDiagram T → IsProductDiagram (T ≫ F) := by
  have : Quasicategory kanComplexNerve.{u} := SSet.quasicategory_infinityCategoryOfSpaces
  refine forall_congr' fun n => forall₂_congr fun T _ => ?_
  have hI (m) : Small.{u} ((nerve (Discrete (ULift.{u + 1} (Fin n)))ᵒᵖ).obj m) :=
    have : LocallySmall.{u} (Discrete (ULift.{u + 1} (Fin n)))ᵒᵖ := ⟨fun _ _ => inferInstance⟩
    small_nerve_obj_of_locallySmall _ m
  have key {G : Discrete (ULift.{u + 1} (Fin n)) ⥤ ProductShape n}
      (e : Discrete.functor (fun i => WithTerminal.incl.obj (Discrete.mk i)) = G) :
      IsLocalAlong (Over.homMk (nerveMap G.op) rfl :
        Over.mk (nerveMap G.op ≫ T) ⟶ Over.mk T) Y ↔ IsProductDiagram (T ≫ F) := by
    subst e
    exact (isLocalAlong_nerveMap_iff_isFinalCone hF hI
      (initialOpOfTerminal WithTerminal.starTerminal)
      (NatTrans.op (productShapeCofan.{u} n).ι) T).trans
        (isColimitCocone_nerveCocone_iff_isFinalCone _ (T ≫ F)).symm
  exact key (Discrete.functor_ext fun _ => rfl)

/-- The prestack given by a functor `F` to spaces has étale descent exactly when `F A` is the limit
of the spaces `F Bⁿ` for the augmented Čech conerve `A ⟶ B⁰ ⇉ B¹ ⋯` of every étale covering; `α` are
the morphisms from the augmentation. -/
theorem hasEtaleDescent_iff (hF : IsClassifiedBySpaces Y.hom F)
    (α : (Functor.const (AsSmall.{u + 1} SimplexCategory)).obj (AsSmall.up.obj WithInitial.star) ⟶
      AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up) :
    HasEtaleDescent Y ↔ ∀ (A B : (animatedAlgebras k) _⦋0⦌) (f : SSet.Edge A B),
      animatedAlgebras.IsEtale f.edge → animatedAlgebras.IsFaithfullyFlat f.edge →
      ∀ T : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ animatedAlgebras k,
        IsAugmentedCechConerve f T → ∃ c : ConeOver (cosimplicialInclusion ≫ T ≫ F),
          coneCylinder c = nerveHomotopy α ≫ T ≫ F ∧ IsLimitOfDiagram _ c := by
  have : Small.{u} (AsSmall.{u + 1} SimplexCategory) :=
    small_of_injective (f := (AsSmall.down (C := SimplexCategory)).obj) fun _ _ h => ULift.ext _ _ h
  have : LocallySmall.{u} (AsSmall.{u + 1} SimplexCategory) := ⟨fun a b =>
    small_of_injective (f := fun g : a ⟶ b => (AsSmall.down (C := SimplexCategory)).map g)
      fun _ _ h => ULift.ext _ _ h⟩
  have : Nonempty (AsSmall.{u + 1} SimplexCategory) := ⟨AsSmall.up.obj ⦋0⦌⟩
  exact forall₅_congr fun _ _ _ _ _ => forall₂_congr fun T _ =>
    isLocalAlong_nerveMap_iff_isLimitOfDiagram hF (small_nerve_obj_of_locallySmall _)
      (WithInitial.starInitial.isInitialObj AsSmall.equiv.functor _) α T

/-- **Derived stacks as functors**: the prestack given by a functor `F` from animated algebras to
spaces is a derived stack exactly when `F` takes finite products of algebras to products of spaces,
and `F A` is the limit of the spaces `F Bⁿ` for the augmented Čech conerve `A ⟶ B⁰ ⇉ B¹ ⋯` of every
étale covering; `α` are the morphisms from the augmentation. -/
theorem isDerivedStack_iff_isLimitOfDiagram (hF : IsClassifiedBySpaces Y.hom F)
    (α : (Functor.const (AsSmall.{u + 1} SimplexCategory)).obj (AsSmall.up.obj WithInitial.star) ⟶
      AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up) :
    IsDerivedStack Y ↔
      (∀ (n : ℕ) (T : nerve (ProductShape.{u} n)ᵒᵖ ⟶ animatedAlgebras k),
        IsProductDiagram T → IsProductDiagram (T ≫ F)) ∧
      ∀ (A B : (animatedAlgebras k) _⦋0⦌) (f : SSet.Edge A B),
        animatedAlgebras.IsEtale f.edge → animatedAlgebras.IsFaithfullyFlat f.edge →
        ∀ T : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ animatedAlgebras k,
          IsAugmentedCechConerve f T → ∃ c : ConeOver (cosimplicialInclusion ≫ T ≫ F),
            coneCylinder c = nerveHomotopy α ≫ T ≫ F ∧ IsLimitOfDiagram _ c :=
  (and_iff_right hF.1).trans
    (and_congr (preservesFiniteProductsOfPoints_iff hF) (hasEtaleDescent_iff hF α))

end DerivedGeometry

end
