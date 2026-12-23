import Canon.Lemmas.Checks.ModulePullback
import Canon.Lemmas.ClassicalLanglands.SquareRoot.PullbackComparisons

/-!
# Comparison maps of tensor products

Maps out of inverse images of `L` and `M` give one out of the inverse image of `L ⊗ M`. It is an
isomorphism if both are, and such maps along composable morphisms compose if both do.

## Main results

* `FurtherNotions.TensorComparison.isIso_tensorPullback_tensorMap`.
* `FurtherNotions.TensorComparison.map_tensorPullback_tensorMap`.
-/

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace FurtherNotions.TensorComparison

variable {X Y Z : Scheme.{u}}

/-- The product of two isomorphisms out of inverse images is an isomorphism. -/
theorem isIso_tensorPullback_tensorMap (g : X ⟶ Y) {L M : Y.Modules} {L' M' : X.Modules}
    (a : (pullback g).obj L ⟶ L') (b : (pullback g).obj M ⟶ M') [IsIso a] [IsIso b] :
    IsIso (tensorPullback g L M ≫ tensorMap a b) := by
  have := Checks.ModulePullback.isIso_tensorPullback g L M
  have : IsIso (tensorMap a b) :=
    ⟨tensorMap (inv a) (inv b), by rw [← tensorMap_comp, IsIso.hom_inv_id, IsIso.hom_inv_id,
      tensorMap_id], by rw [← tensorMap_comp, IsIso.inv_hom_id, IsIso.inv_hom_id, tensorMap_id]⟩
  infer_instance

/-- Products of maps out of inverse images compose if the maps do. -/
theorem map_tensorPullback_tensorMap {g₁ : X ⟶ Y} {g₂ : Y ⟶ Z} {g₃ : X ⟶ Z} (e : g₁ ≫ g₂ = g₃)
    {L M : Z.Modules} {L' M' : Y.Modules} {L'' M'' : X.Modules}
    {a : (pullback g₂).obj L ⟶ L'} {a' : (pullback g₁).obj L' ⟶ L''}
    {a'' : (pullback g₃).obj L ⟶ L''} {b : (pullback g₂).obj M ⟶ M'}
    {b' : (pullback g₁).obj M' ⟶ M''} {b'' : (pullback g₃).obj M ⟶ M''}
    (ha : (pullback g₁).map a ≫ a' =
      (pullbackComp g₁ g₂).hom.app L ≫ (pullbackCongr e).hom.app L ≫ a'')
    (hb : (pullback g₁).map b ≫ b' =
      (pullbackComp g₁ g₂).hom.app M ≫ (pullbackCongr e).hom.app M ≫ b'') :
    (pullback g₁).map (tensorPullback g₂ L M ≫ tensorMap a b) ≫
        tensorPullback g₁ L' M' ≫ tensorMap a' b' =
      (pullbackComp g₁ g₂).hom.app (Scheme.Modules.tensorObj L M) ≫
        (pullbackCongr e).hom.app (Scheme.Modules.tensorObj L M) ≫
          tensorPullback g₃ L M ≫ tensorMap a'' b'' := by
  subst e
  have h := tensorPullback_comp g₁ g₂ rfl L M
  rw [Functor.map_comp, Category.assoc, ← Category.assoc ((pullback g₁).map (tensorMap a b)),
    tensorPullback_natural, Category.assoc, ← tensorMap_comp, ha, hb]
  refine Eq.trans ?_ ((congrArg (· ≫ tensorMap a'' b'') h).trans ?_)
  · rw [Category.assoc, Category.assoc, ← tensorMap_comp]
    exact congrArg₂ (fun s t => (pullback g₁).map (tensorPullback g₂ L M) ≫
      tensorPullback g₁ _ _ ≫ tensorMap s t) (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm
  · exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)

end FurtherNotions.TensorComparison
