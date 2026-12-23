import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.Functorial
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Instance.Unit
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunRepFamily

/-!
# Families of vector bundles on a curve over a stack, and their Weil pairing

A stack is given here by the category `Y` of its points with the functor `π` to the bases of the
points.  For families `E` and `M` of vector bundles on `X × S`, one for each point `S → Y`, the
tensor product is a family, and the Weil pairing `W(E, M) = D(E ⊗ M) ⊗ D(E)⁻¹ ⊗ D(M)⁻¹ ⊗ D(O)` is a
line bundle on the stack.

## Main definitions

* `AlgebraicGeometry.DetCohomology.BundleFamily f π`: families of vector bundles.
* `BundleFamily.tensor`, `BundleFamily.unit`: tensor products and the trivial family.
* `BundleFamily.weilClass`: the class of the Weil pairing among the line bundles on the stack.
-/

noncomputable section

universe u v w

open CategoryTheory Limits

namespace AlgebraicGeometry

namespace Scheme.Modules

variable {X Y Z : Scheme.{u}}

/-- A map out of the inverse image along an identity is the identification if it is the identity on
sections. -/
theorem eq_pullbackId_of_sec {g : X ⟶ X} (e : g = 𝟙 X) {M : X.Modules}
    {a : (pullback g).obj M ⟶ M} (h : ∀ (U : X.Opens) (hU : g ⁻¹ᵁ U ≤ U) (z : Γ(M, U)),
      a.app (g ⁻¹ᵁ U) (pullbackSec g M U z) = sectionRes M hU z) :
    a = (pullbackCongr e).hom.app M ≫ (pullbackId X).hom.app M := by
  subst e
  refine pullback_sec_hom_ext fun U z => ?_
  have key := unit_conjugateEquiv Adjunction.id
      (pullbackPushforwardAdjunction (𝟙 X)) (pullbackId X).hom M
  rw [conjugateEquiv_pullbackId_hom] at key
  refine (h U le_rfl z).trans ((ConcreteCategory.congr_hom (M.presheaf.map_id _) z).trans ?_)
  simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp]
  exact congr(($key).app U z)

/-- Functions are pulled back along an identity by restriction. -/
theorem app_eq_of_eq_id {g : X ⟶ X} (e : g = 𝟙 X) {U : X.Opens} (hU : g ⁻¹ᵁ U ≤ U)
    (r : Γ(X, U)) : g.app U r = X.presheaf.map (homOfLE hU).op r := by
  subst e
  rw [Scheme.Hom.id_app]
  exact (ConcreteCategory.congr_hom (X.presheaf.map_id _) r).symm

/-- Maps out of inverse images compose if they do so on sections. -/
theorem isPullbackComp_of_sec {g₁ : X ⟶ Y} {g₂ : Y ⟶ Z} {g₃ : X ⟶ Z} (e : g₁ ≫ g₂ = g₃)
    {L : Z.Modules} {L' : Y.Modules} {L'' : X.Modules} {b : (pullback g₂).obj L ⟶ L'}
    {a : (pullback g₁).obj L' ⟶ L''} {c : (pullback g₃).obj L ⟶ L''}
    (h : ∀ (U : Z.Opens) (hU : g₁ ⁻¹ᵁ (g₂ ⁻¹ᵁ U) ≤ g₃ ⁻¹ᵁ U) (x : Γ(L, U)),
      a.app _ (pullbackSec g₁ L' _ (b.app _ (pullbackSec g₂ L U x))) =
        sectionRes L'' hU (c.app _ (pullbackSec g₃ L U x))) :
    IsPullbackComp g₁ g₂ e b a c := by
  subst e
  refine isPullbackComp_rfl (pullback_pullback_hom_ext g₁ g₂ fun U x => ?_)
  refine (pullback_map_comp_pullbackSec g₁ b a _).trans ((h U le_rfl x).trans ?_)
  refine (ConcreteCategory.congr_hom (L''.presheaf.map_id _) _).trans ?_
  exact (congrArg (c.app _) (pullbackComp_pullbackSec g₁ g₂ L x)).symm

end Scheme.Modules

namespace DetCohomology

open Scheme.Modules hiding pullback
open ClassicalLanglands (tensorPullback_totalIdIso)

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  {Y : Type w} [Category.{v} Y] (π : Y ⥤ Over (Spec (.of k)))

variable {f} in
/-- A map out of the inverse image along an identity of bases is the identification if it is the
identity on sections. -/
theorem eq_totalIdIso_of_sec {S : Over (Spec (.of k))} {φ : S ⟶ S} (h : φ = 𝟙 S)
    {E : (Total f S).Modules} {a : (Scheme.Modules.pullback (totalMap f φ)).obj E ⟶ E}
    (ha : ∀ (U : (Total f S).Opens) (hU : totalMap f φ ⁻¹ᵁ U ≤ U) (z : Γ(E, U)),
      a.app (totalMap f φ ⁻¹ᵁ U) (pullbackSec (totalMap f φ) E U z) = sectionRes E hU z) :
    a = (totalIdIso f φ h E).hom := by
  rw [totalIdIso, pullbackIdCongrIso_hom]
  exact eq_pullbackId_of_sec (totalMap_id f h) ha

/-- A family of vector bundles on the products of `X` with the bases of the points of a stack. -/
abbrev BundleFamily := StackFamily f π fun _ E => E.IsVectorBundle

namespace BundleFamily

variable {f π} (E M : BundleFamily f π)

/-- The comparison maps of a family compose. -/
theorem isPullbackComp_map {a b c : Y} (g : a ⟶ b) (h : b ⟶ c) :
    IsPullbackComp (totalMap f (π.map g)) (totalMap f (π.map h)) (totalMap_map_comp f π g h)
      (E.map h).hom (E.map g).hom (E.map (g ≫ h)).hom := by
  rw [IsPullbackComp, E.map_comp, totalCompIso_eq_symm f _ _ _ _ _ (totalMap_map_comp f π g h)]
  exact (Iso.hom_inv_id_assoc _ _).symm

/-- The tensor product of two families. -/
def tensor : BundleFamily f π :=
  StackFamily.ofHom (fun y => Scheme.Modules.tensorObj (E.obj y) (M.obj y))
    (fun y => (E.prop y).tensorObj (M.prop y))
    (fun g => tensorPullback _ _ _ ≫ tensorMap (E.map g).hom (M.map g).hom)
    (fun _ => FurtherNotions.TensorComparison.isIso_tensorPullback_tensorMap _ _ _)
    (fun a => tensorPullback_totalIdIso _ (π.map_id a) (congrArg Iso.hom (E.map_id a))
      (congrArg Iso.hom (M.map_id a)))
    fun g h => isPullbackComp_iff.2 (FurtherNotions.TensorComparison.map_tensorPullback_tensorMap _
      (E.isPullbackComp_map g h).map_comp (M.isPullbackComp_map g h).map_comp)

/-- The tensor product of comparison maps. -/
theorem tensor_map_hom {a b : Y} (g : a ⟶ b) : ((E.tensor M).map g).hom =
    tensorPullback (totalMap f (π.map g)) _ _ ≫ tensorMap (E.map g).hom (M.map g).hom :=
  rfl

variable (f π) in
/-- The family of structure sheaves. -/
def unit : BundleFamily f π :=
  StackFamily.ofHom (fun y => structureModule (Total f (π.obj y)))
    (fun _ => isVectorBundle_structureModule _)
    (fun g => unitPullback (totalMap f (π.map g))) (fun _ => isIso_unitPullback _)
    (fun a => eq_totalIdIso_of_sec (π.map_id a) fun _ hU z =>
      (unitPullback_pullbackSec _ z).trans (app_eq_of_eq_id (totalMap_id f (π.map_id a)) hU z))
    fun _ _ => StackModule.isPullbackComp_unit _

variable [IsSmoothProjectiveCurve f]

/-- The class of the Weil pairing `W(E, M) = D(E ⊗ M) ⊗ D(E)⁻¹ ⊗ D(M)⁻¹ ⊗ D(O)` of two families,
among the line bundles on the stack. -/
def weilClass : (StackModule.IsoClass π)ˣ :=
  (E.tensor M).detClass (detBaseChangeData f) * (E.detClass (detBaseChangeData f))⁻¹ *
    (M.detClass (detBaseChangeData f))⁻¹ * (unit f π).detClass (detBaseChangeData f)

end BundleFamily

end DetCohomology

end AlgebraicGeometry
