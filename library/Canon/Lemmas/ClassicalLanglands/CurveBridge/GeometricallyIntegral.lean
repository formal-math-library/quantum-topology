import Canon.Lemmas.ClassicalLanglands.CurveBridge.Scheme
import Mathlib.AlgebraicGeometry.Geometrically.Connected

/-!
# Geometrically connected smooth curves are geometrically integral

## Main results

* `AlgebraicGeometry.isDomain_tensorProduct_functions`: the functions on an affine open
  subset of a geometrically connected smooth curve stay a domain over every extension of the field
  of constants.
-/

universe u

open CategoryTheory Limits ClassicalLanglands.CurveBridge
open scoped TensorProduct

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 f] [QuasiCompact f] [GeometricallyConnected f]

/-- The base change of a geometrically connected smooth curve to an extension of the field of
constants is integral. -/
theorem isIntegral_pullback {κ : Type u} [Field κ] (g : Spec (.of κ) ⟶ Spec (.of k)) :
    IsIntegral (pullback f g) := by
  have : ConnectedSpace ↥(pullback f g) :=
    pullback_of_geometrically GeometricallyConnected.geometrically_connectedSpace κ g
  have : SmoothOfRelativeDimension 1 (pullback.snd f g) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback f g) inferInstance
  exact isIntegral_of_connected (pullback.snd f g)

/-- The functions on a non-empty affine open subset of a geometrically connected smooth curve over a
field `k` stay a domain over every field extension of `k`. -/
theorem isDomain_tensorProduct_functions {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U]
    (κ : Type u) [Field κ] [Algebra k κ] :
    letI := (constants f U).toAlgebra
    IsDomain (κ ⊗[k] Γ(X, U)) := by
  let _ := (constants f U).toAlgebra
  let g : Spec (.of κ) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k κ))
  have := isIntegral_pullback f g
  have hi : hU.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, U))) := by
    have e := IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hU le_top
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at e
    exact e.symm
  have h := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct k κ Γ(X, U))
  rw [← hi] at h
  have hp := (IsPullback.of_hasPullback f g).flip
  let j := hp.lift _ _ (h.w.trans (Category.assoc _ _ _).symm)
  have hj : IsPullback j _ (pullback.fst f g) hU.fromSpec :=
    .of_right (by rwa [hp.lift_fst]) (hp.lift_snd _ _ _) hp
  have : IsOpenImmersion j := MorphismProperty.of_isPullback hj.flip inferInstance
  have : Nonempty (Spec (.of (κ ⊗[k] Γ(X, U)))) :=
    inferInstanceAs (Nonempty (PrimeSpectrum (κ ⊗[k] Γ(X, U))))
  exact (affine_isIntegral_iff _).1 (isIntegral_of_isOpenImmersion j)

end AlgebraicGeometry
