/-
Choices of points induced on a pull-back of a principal bundle: naturality.
-/
import Canon.FiniteGauge.PullbackFunctor
import Canon.FiniteGauge.PullbackPoints
import Canon.Lemmas.FiniteGauge.CharClassNaturality
import Canon.Lemmas.FiniteGauge.CylinderWeight

/-!
# Induced choices of points on a pull-back

A choice of a point in every fibre of a principal bundle induces one on every pull-back
(`FiniteGauge.PrincipalBundleB.pullbackPoints`).  The induced choices are compatible with
morphisms of bundles, and the path transport and the differences of two choices of the
pull-back are those of the bundle, read along the map.
-/

universe u v

namespace FiniteGauge

open CategoryTheory

namespace PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Pulling back a choice of points and mapping it by a pulled-back morphism is mapping it and
pulling it back. -/
theorem pullback_mapPoints {P P' : PrincipalBundleB Γ X} (φ : P ⟶ P') (f : C(Y, X))
    (S : ∀ x, P.proj ⁻¹' {x}) :
    (φ.pullback f).mapPoints (P.pullbackPoints f S) = P'.pullbackPoints f (φ.mapPoints S) :=
  rfl

/-- The inverse of a pulled-back morphism is the pull-back of the inverse. -/
theorem inv_pullback {P P' : PrincipalBundleB Γ X} (φ : P ⟶ P') (f : C(Y, X)) :
    inv (φ.pullback f) = (inv φ).pullback f :=
  (Functor.map_inv (pullbackFunctor Γ f) φ).symm

/-- Mapping a choice of points by the inverse of a morphism and back gives the choice. -/
theorem mapPoints_mapPoints_inv {P P' : PrincipalBundleB Γ X} (φ : P ⟶ P')
    (S : ∀ x, P'.proj ⁻¹' {x}) : φ.mapPoints ((inv φ).mapPoints S) = S :=
  funext fun x => Subtype.ext
    (congrArg (fun h : P' ⟶ P' => h.toFun (S x).1) (IsIso.inv_hom_id φ))

/-- The path transport of a pull-back, relative to an induced choice of points, is the
pull-back of the path transport of the bundle. -/
theorem toPathTransport_pullbackPoints (P : PrincipalBundleB Γ X) (f : C(Y, X))
    (S : ∀ x, P.proj ⁻¹' {x}) :
    (P.pullback f).toPathTransport (P.pullbackPoints f S) = (P.toPathTransport S).comap f :=
  toPathTransport_eq_comap P (P.pullback f) f
    (F := fun q : {q : Y × P.TotalSpace // f q.1 = P.proj q.2} => q.1.2)
    (continuous_snd.comp continuous_subtype_val) (fun _ _ => rfl) (fun e => e.2.symm) S
    (P.pullbackPoints f S) (fun _ => rfl)

/-- Two induced choices of points in the fibres of a pull-back differ, over a point, by the
group element by which the two choices differ over the image of the point. -/
theorem gaugeDiff_pullbackPoints (P : PrincipalBundleB Γ X) (f : C(Y, X))
    (S S' : ∀ x, P.proj ⁻¹' {x}) (y : Y) :
    (P.pullback f).gaugeDiff (P.pullbackPoints f S) (P.pullbackPoints f S') y =
      P.gaugeDiff S S' (f y) :=
  gaugeDiff_eq_of_map P (P.pullback f) f
    (F := fun q : {q : Y × P.TotalSpace // f q.1 = P.proj q.2} => q.1.2) (fun _ _ => rfl) S S'
    (P.pullbackPoints f S) (P.pullbackPoints f S') y rfl rfl

end PrincipalBundleB

end FiniteGauge
