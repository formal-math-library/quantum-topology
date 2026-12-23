/-
The bundles of a family of torsors on a curve.
-/
import Canon.ClassicalLanglands.BunDeterminant.TwistedBundle
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleOperations
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundlePullback
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunTwistMap
import Canon.Lemmas.ClassicalLanglands.SquareRoot.TorsorBaseChange
import Canon.Lemmas.ClassicalLanglands.SquareRoot.TorsorExact
import Canon.Lemmas.ClassicalLanglands.StackLineBundle.TensorComparison

/-!
# Bundles of families of torsors

For a family of `G`-bundles, `G = Spec H`, the bundles `V_P` and `V_P ⊗ L` are vector bundles and
the comparison maps along arrows of `Bun C G` are isomorphisms.

## Main results

* `ClassicalLanglands.Bun.isTorsorAction`
* `ClassicalLanglands.Bun.isVectorBundle_twistedBundle`
* `ClassicalLanglands.Bun.isIso_associatedBundleMap`
* `ClassicalLanglands.Bun.isIso_twistedBundleComparison`
* `ClassicalLanglands.Bun.shortExact_associatedBundle`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

/-- The tensor product of two isomorphisms is an isomorphism. -/
theorem tensorMap_isIso {X : Scheme.{u}} {M M' N N' : X.Modules} (φ : M ⟶ M') (ψ : N ⟶ N')
    (hφ : IsIso φ) (hψ : IsIso ψ) : IsIso (tensorMap φ ψ) :=
  ⟨tensorMap (inv φ) (inv ψ),
    by rw [← tensorMap_comp, IsIso.hom_inv_id, IsIso.hom_inv_id, tensorMap_id],
    by rw [← tensorMap_comp, IsIso.inv_hom_id, IsIso.inv_hom_id, tensorMap_id]⟩

/-- The tensor product with the zero module is zero. -/
theorem isZero_tensorObj {X : Scheme.{u}} (M : X.Modules) {N : X.Modules} (hN : IsZero N) :
    IsZero (tensorObj M N) := by
  refine (IsZero.iff_id_eq_zero _).2 (tensorObj_hom_ext fun U m n => ?_)
  have hn : n = 0 := congrArg (fun φ : N ⟶ N => φ.app U n) ((IsZero.iff_id_eq_zero _).1 hN)
  rw [hn]
  show tmulLinear _ _ U (TensorProduct.tmul _ m 0) = 0
  rw [TensorProduct.tmul_zero, map_zero]

end AlgebraicGeometry.Scheme.Modules

namespace ClassicalLanglands.Bun

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : Over (Spec (CommRingCat.of k))}
  (a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))

/-- A family of torsors satisfies the laws of a torsor action. -/
theorem isTorsorAction :
    IsTorsorAction (C ⊗ a.base).hom a.torsor.proj.left a.torsor.schemeAct
      a.torsor.schemeAct_proj :=
  isTorsorAction_of_schemeTorsor a.torsor a.torsor.schemeAct rfl a.torsor.schemeAct_proj

/-- The bundle `V_P` of a family is locally free of rank `dim V`. -/
theorem isLocallyFreeOfRank_associatedBundle (V : FDComod.{u, u} k H) :
    Scheme.Modules.IsLocallyFreeOfRank (Module.finrank k V) (a.torsor.associatedBundle V) :=
  (isTorsorAction a).isLocallyFreeOfRank_associatedBundle V

/-- The bundle `V_P` of a family is a vector bundle. -/
theorem isVectorBundle_associatedBundle (V : FDComod.{u, u} k H) :
    (a.torsor.associatedBundle V).IsVectorBundle :=
  (isLocallyFreeOfRank_associatedBundle a V).isVectorBundle

variable {L : C.left.Modules}

/-- The bundle `V_P ⊗ L` of a family is a vector bundle. -/
theorem isVectorBundle_twistedBundle (V : FDComod.{u, u} k H) (hL : L.IsVectorBundle) :
    (twistedBundle V L a).IsVectorBundle :=
  (isVectorBundle_associatedBundle a V).tensorObj (hL.pullback _)

/-- A zero twist gives the zero bundle. -/
theorem isZero_twistedBundle (V : FDComod.{u, u} k H) (hL : IsZero L) :
    IsZero (twistedBundle V L a) :=
  Scheme.Modules.isZero_tensorObj _ (Functor.map_isZero _ hL)

/-- A short exact sequence of representations gives one of bundles of a family. -/
theorem shortExact_associatedBundle (S : ShortComplex (FDComod.{u, u} k H)) (hS : S.ShortExact) :
    (S.map (associatedBundleFunctor (C ⊗ a.base).hom a.torsor.proj.left a.torsor.schemeAct
      a.torsor.schemeAct_proj)).ShortExact :=
  (isTorsorAction a).shortExact_associatedBundle S hS

variable {a} {b : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}

/-- Along a map of families the comparison of associated bundles is an isomorphism. -/
instance isIso_associatedBundleMap (V : FDComod.{u, u} k H) (φ : a ⟶ b) :
    IsIso (associatedBundleMap V φ) := by
  have := isIso_comparison (C ◁ φ.base).left (Over.w _) φ.map.hom.left
    (congrArg CommaMorphism.left φ.map.isPullback.w) (schemeAct_comp_hom φ) V
    (isTorsorAction b) (isTorsorAction a)
  exact IsIso.comp_isIso' inferInstance this

/-- Along a map of families the comparison of the twisted bundles is an isomorphism. -/
instance isIso_twistedBundleComparison (V : FDComod.{u, u} k H) (L : C.left.Modules) (φ : a ⟶ b) :
    IsIso (twistedBundleComparison V L φ) := by
  rw [twistedBundleComparison_eq]
  exact FurtherNotions.TensorComparison.isIso_tensorPullback_tensorMap _ _ _

end ClassicalLanglands.Bun
