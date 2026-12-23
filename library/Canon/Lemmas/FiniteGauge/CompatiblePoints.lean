/-
Bundles with an identification of their pull-back: compatible choices of points.
-/
import Canon.FiniteGauge.PullbackFunctor
import Canon.Lemmas.FiniteGauge.BundlePoints
import Canon.Lemmas.FiniteGauge.PullbackPoints
import Canon.Lemmas.FiniteGauge.StateSpaceSections
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# Compatible choices of points

Let `ι : Y → X` be a map, `Q` a principal bundle over `Y` with a choice `Sec` of a point in
every fibre, and `(P, θ)` a bundle over `X` with a morphism `θ` from its pull-back to `Q`.  A
choice `S` of points of `P` is compatible when `θ` carries the induced points of the pull-back
to `Sec`.  The path transport of `P` relative to compatible points restricts to the path
transport of `Q` relative to `Sec`, and it is determined up to the gauge transformations that
are `1` on the range of `ι`.
-/

universe v

open CategoryTheory AlgebraicTopology BordismB

noncomputable section

namespace FiniteGauge

variable {Γ : Type v} [Group Γ] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

namespace PrincipalBundleB

variable {ι : C(Y, X)} {Q : PrincipalBundleB Γ Y}

/-- A bundle with an identification of its pull-back along an injective map has a choice
of points which the identification carries to a given choice of points. -/
theorem exists_mapPoints_pullbackPoints_eq (hι : Function.Injective ι)
    (a : CostructuredArrow (pullbackFunctor Γ ι) Q) (Sec : ∀ y, Q.proj ⁻¹' {y}) :
    ∃ S : ∀ x, a.left.proj ⁻¹' {x},
      Hom.mapPoints a.hom (a.left.pullbackPoints ι S) = Sec := by
  let θ : a.left.pullback ι ⟶ Q := a.hom
  obtain ⟨S, hS⟩ := a.left.exists_pullbackPoints_eq hι (Hom.mapPoints (inv θ) Sec)
  exact ⟨S, (congrArg (Hom.mapPoints θ) hS).trans (mapPoints_mapPoints_inv θ Sec)⟩

/-- The path transport relative to compatible points restricts to the path transport of
the bundle on the subspace. -/
theorem comap_toPathTransport_of_mapPoints_eq (a : CostructuredArrow (pullbackFunctor Γ ι) Q)
    {Sec : ∀ y, Q.proj ⁻¹' {y}} {S : ∀ x, a.left.proj ⁻¹' {x}}
    (hS : Hom.mapPoints a.hom (a.left.pullbackPoints ι S) = Sec) :
    (a.left.toPathTransport S).comap ι = Q.toPathTransport Sec := by
  rw [← toPathTransport_pullbackPoints, ← hS]
  exact (toPathTransport_mapPoints a.hom _).symm

/-- Two compatible choices of points give path transports which differ by a gauge
transformation that is `1` on the subspace. -/
theorem exists_gauge_of_mapPoints_eq (a : CostructuredArrow (pullbackFunctor Γ ι) Q)
    {Sec : ∀ y, Q.proj ⁻¹' {y}} {S S' : ∀ x, a.left.proj ⁻¹' {x}}
    (hS : Hom.mapPoints a.hom (a.left.pullbackPoints ι S) = Sec)
    (hS' : Hom.mapPoints a.hom (a.left.pullbackPoints ι S') = Sec) :
    ∃ k : X → Γ, (∀ x ∈ Set.range ι, k x = 1) ∧
      a.left.toPathTransport S' = (a.left.toPathTransport S).gauge k := by
  refine ⟨a.left.gaugeDiff S S', ?_, a.left.toPathTransport_eq_gauge S S'⟩
  rintro _ ⟨y, rfl⟩
  let θ : a.left.pullback ι ⟶ Q := a.hom
  have h : a.left.pullbackPoints ι S = a.left.pullbackPoints ι S' :=
    (mapPoints_inv_mapPoints θ _).symm.trans
      ((congrArg (Hom.mapPoints (inv θ)) (hS.trans hS'.symm)).trans
        (mapPoints_inv_mapPoints θ _))
  rw [← gaugeDiff_pullbackPoints, h, gaugeDiff_self]

/-- A morphism carries compatible points to compatible points. -/
theorem mapPoints_left_mapPoints_eq {a b : CostructuredArrow (pullbackFunctor Γ ι) Q}
    (φ : a ⟶ b) {Sec : ∀ y, Q.proj ⁻¹' {y}} {S : ∀ x, a.left.proj ⁻¹' {x}}
    (hS : Hom.mapPoints a.hom (a.left.pullbackPoints ι S) = Sec) :
    Hom.mapPoints b.hom (b.left.pullbackPoints ι (Hom.mapPoints φ.left S)) = Sec := by
  rw [← hS, ← CostructuredArrow.w φ]
  rfl

end PrincipalBundleB

end FiniteGauge
