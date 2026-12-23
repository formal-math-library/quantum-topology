import Canon.Lemmas.ComplementaryLemmas.Quasicategory.NerveMonoids
import Canon.Lemmas.InfinityCat.Cylinder

/-!
# Homomorphisms of commutative monoid objects, in the nerve of a category

A natural transformation between functors on the finite based sets `⟨n⟩` is a homotopy between their
maps to the nerve of a category. A homomorphism of commutative monoid objects gives a natural
transformation of their powers.

## Main definitions

* `ComplementaryLemmas.NerveMonoids.transformation`: the homotopy of a natural transformation.
* `ComplementaryLemmas.NerveMonoids.powersMap`: the map of powers of a homomorphism.
-/

universe v u

open CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open scoped MonObj

noncomputable section

namespace ComplementaryLemmas.NerveMonoids

variable {C : Type u} [Category.{v} C]

section Transformation

variable {F F' : FinBasedSet.Skel ⥤ C} (α : F ⟶ F')

/-- The homotopy between maps to a nerve given by a natural transformation of functors on the finite
based sets `⟨n⟩`. -/
def transformation : nerve (AsSmall.{max u v} FinBasedSet.Skel) ⊗ Δ[1] ⟶ nerve C :=
  InfinityCat.nerveHomotopy (Functor.whiskerLeft AsSmall.down
    (Functor.whiskerRight α (AsSmall.up : C ⥤ AsSmall.{0} C))) ≫ NerveProducts.nerveIsoAsSmall.inv

/-- The homotopy starts at the first functor. -/
theorem ι₀_transformation : ι₀ ≫ transformation α = nerveOf F :=
  congrArg (· ≫ NerveProducts.nerveIsoAsSmall.inv) (InfinityCat.ι₀_nerveHomotopy _)

/-- The homotopy ends at the second functor. -/
theorem ι₁_transformation : ι₁ ≫ transformation α = nerveOf F' :=
  congrArg (· ≫ NerveProducts.nerveIsoAsSmall.inv) (InfinityCat.ι₁_nerveHomotopy _)

/-- The edges of the homotopy are the components of the natural transformation. -/
theorem component_transformation (n : FinBasedSet.Skel) :
    SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm (AsSmall.up.obj n))) (𝟙 Δ[1]) ≫
      transformation α) = ComposableArrows.mk₁ (α.app n) :=
  (InfinityCat.component_comp _ _ _).trans ((congrArg (fun e ↦
    NerveProducts.nerveIsoAsSmall.inv.app (op ⦋1⦌) e)
      (InfinityCat.component_nerveHomotopy _ (AsSmall.up.obj n))).trans
        (ComposableArrows.ext₁ rfl rfl
          ((Category.id_comp _).trans (Category.comp_id (α.app n))).symm))

end Transformation

section Powers

variable [CartesianMonoidalCategory C] [BraidedCategory C] {G H : C} [MonObj G] [IsCommMonObj G]
  [MonObj H] [IsCommMonObj H] (f : G ⟶ H) [IsMonHom f]

/-- The map of powers of a homomorphism of commutative monoid objects. -/
def powersMap : powers G ⟶ powers H where
  app n := Limits.Pi.map fun _ : Fin n ↦ f
  naturality m n φ := Pi.hom_ext _ _ fun i ↦ by
    have hG : (powers G).map φ ≫ Pi.π (fun _ : Fin n ↦ G) i =
      ∏ j : Fin m with φ.hom.hom.toFun (some j) = some i, Pi.π (fun _ ↦ G) j := Pi.lift_π _ _
    have hH : (powers H).map φ ≫ Pi.π (fun _ : Fin n ↦ H) i =
      ∏ j : Fin m with φ.hom.hom.toFun (some j) = some i, Pi.π (fun _ ↦ H) j := Pi.lift_π _ _
    refine ((Category.assoc _ _ _).trans ((congrArg ((powers G).map φ ≫ ·) (Pi.map_π _ i)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) hG).trans
        (map_prod (IsMonHom.monoidHom f _) _ _))))).trans ?_
    exact ((Category.assoc _ _ _).trans ((congrArg (Limits.Pi.map (fun _ : Fin m ↦ f) ≫ ·) hH).trans
      ((comp_prod H _ _ _).trans (Finset.prod_congr rfl fun j _ ↦ Pi.map_π _ j)))).symm

end Powers

end ComplementaryLemmas.NerveMonoids
