/-
The associated bundle commutes with inverse images of torsors.
-/
import Canon.ClassicalLanglands.AssociatedBundlePullback
import Canon.Lemmas.ClassicalLanglands.SquareRoot.InducedIso
import Canon.Lemmas.ClassicalLanglands.SquareRoot.TorsorVectorBundle

/-!
# Associated bundles and inverse images of torsors

For an equivariant map of torsors `q : P₁ → P` over `g : Y₁ → Y`, which is then cartesian, the
adjoint of the comparison map of associated bundles, `g^* V_P → V_{P₁}`, is an isomorphism. It is
the case of the trivial change of group of the comparison along induced torsors.

## Main results

* `ClassicalLanglands.isIso_comparison`
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace TensorProduct Opposite AlgebraicGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y Y₁ P P₁ : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (f₁ : Y₁ ⟶ Spec (.of k))
  (π : P ⟶ Y) (π₁ : P₁ ⟶ Y₁)
  (α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P)
  (hα : α ≫ π = pullback.fst _ _ ≫ π)
  (α₁ : pullback (π₁ ≫ f₁) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P₁)
  (hα₁ : α₁ ≫ π₁ = pullback.fst _ _ ≫ π₁)
  (g : Y₁ ⟶ Y) (hg : g ≫ f = f₁) (q : P₁ ⟶ P) (hq : q ≫ π = π₁ ≫ g)
  (hequiv : α₁ ≫ q = productMap f f₁ π π₁ g hg q hq ≫ α) (V : FDComod.{u, u} k H)

include hequiv in
theorem changeFactor_id_comp_act :
    changeFactor (π₁ ≫ f₁) (AlgHom.id k H) ≫ α₁ ≫ q =
      inducedProductMap f f₁ π π₁ g hg q hq (AlgHom.id k H) ≫ α := by
  rw [hequiv, ← Category.assoc]
  refine congrArg (· ≫ α) (pullback.hom_ext ?_ ?_)
  · simp
  · simp

/-- The comparison of associated bundles is the comparison along the trivial change of group. -/
theorem associatedBundlePullback_eq_inducedPullback :
    associatedBundlePullback f f₁ π π₁ α hα α₁ hα₁ g hg q hq hequiv V =
      inducedPullback f f₁ π π₁ α hα α₁ hα₁ g hg q hq (AlgHom.id k H) (AlgHom.id k H)
        (changeFactor_id_comp_act f f₁ π π₁ α α₁ g hg q hq hequiv)
        (LinearEquiv.refl k V.carrier).toLinearMap (fun v => by simp) Function.injective_id := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ?_)
  refine ModuleCat.hom_ext (LinearMap.ext fun s => Subtype.ext ?_)
  rfl

variable {f f₁ π π₁ α hα α₁ hα₁} in
/-- **The associated bundle commutes with inverse images**: for an equivariant map of torsors
over `g` the map `g^* V_P → V_{P₁}` is an isomorphism. -/
theorem isIso_comparison (hT : IsTorsorAction f π α hα) (hT₁ : IsTorsorAction f₁ π₁ α₁ hα₁) :
    IsIso (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm
      ((associatedBundleComparison f f₁ π π₁ α hα α₁ hα₁ g hg q hq hequiv).app V)) := by
  have := hT.isQuasicoherent_associatedBundle V
  have h := isIso_inducedComparison f f₁ π π₁ α hα α₁ hα₁ g hg q hq (AlgHom.id k H)
    (AlgHom.id k H) (changeFactor_id_comp_act f f₁ π π₁ α α₁ g hg q hq hequiv)
    (LinearEquiv.refl k V.carrier) (fun v => by simp) Function.injective_id hT hT₁
  exact (congrArg (fun φ => IsIso
    (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm φ))
      (associatedBundlePullback_eq_inducedPullback f f₁ π π₁ α hα α₁ hα₁ g hg q hq hequiv V)).mpr h

end ClassicalLanglands
