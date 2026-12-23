/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DerivedGeometry.MappingStack
import Canon.Lemmas.IntegralTransform.Surface.Proofs.Power

/-!
# The points of a mapping stack

## Main results

* `DerivedGeometry.Prestack.exists_iso_fibre_mappingStack`: the points over an animated algebra.
* `DerivedGeometry.Prestack.exists_equiv_hom_mappingStack`: the maps from a prestack.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (K : SSet.{u + 1}) (X : Prestack k)

/-- `DerivedGeometry.Prestack.mappingStack` has over an animated algebra `A` the points
`Map(K, X)(A) = Map(K, X(A))`: the maps from `K` to the space of points of `X` over `A`.  A map is
the evaluation of its point. -/
theorem exists_iso_fibre_mappingStack (A : (animatedAlgebras k) _⦋0⦌) :
    ∃ e : (ihom K).obj (Limits.pullback X.proj (SSet.const A : Δ[0] ⟶ _)) ≅
        Limits.pullback (mappingStack K X).proj (SSet.const A : Δ[0] ⟶ _),
      K ◁ (e.hom ≫ pullback.fst _ _) ≫ fibrewisePower.ev K X.obj =
        (ihom.ev K).app _ ≫ pullback.fst _ _ := by
  have := IntegralTransform.Surface.isIso_fibrePower K X.obj A
  refine ⟨@asIso _ _ _ _ (IntegralTransform.Surface.fibrePower K X.obj A) this, ?_⟩
  exact (MonoidalClosed.uncurry_natural_left _ (fibrewisePower.maps K X.obj)).symm.trans
    ((congrArg MonoidalClosed.uncurry ((Category.assoc _ _ _).trans
      (IntegralTransform.Surface.fibrePower_fst_maps K X.obj A))).trans
        ((MonoidalClosed.uncurry_eq _).trans (ihom.ev_naturality K _)))

/-- The maps from a prestack `T` to `DerivedGeometry.Prestack.mappingStack K X` are the families of
maps from `T` to `X` over the animated algebras with the parameters `K`. -/
theorem exists_equiv_hom_mappingStack (T : Prestack k) :
    ∃ e : (T ⟶ mappingStack K X) ≃ {Φ : K ⊗ T.points ⟶ X.points // Φ ≫ X.proj = snd _ _ ≫ T.proj},
      ∀ f, (e f).1 = K ◁ f.hom.left ≫ fibrewisePower.ev K X.obj := by
  let F : (T ⟶ mappingStack K X) → {Φ : K ⊗ T.points ⟶ X.points // Φ ≫ X.proj = snd _ _ ≫ T.proj} :=
    fun f => ⟨K ◁ f.hom.left ≫ fibrewisePower.ev K X.obj, (Category.assoc _ _ _).trans
      ((congrArg (K ◁ f.hom.left ≫ ·) (fibrewisePower.ev_hom K X.obj)).trans
        ((whiskerLeft_snd_assoc _ _ _).trans (congrArg (snd _ _ ≫ ·) (Over.w f.hom))))⟩
  exact ⟨⟨F, fun Φ => ObjectProperty.homMk (fibrewisePower.lift Φ.1 Φ.2), fun f =>
    ObjectProperty.hom_ext _ (fibrewisePower.hom_ext (fibrewisePower.lift_ev _ (F f).2)),
    fun Φ => Subtype.ext (fibrewisePower.lift_ev _ Φ.2)⟩, fun _ => rfl⟩

end DerivedGeometry.Prestack
