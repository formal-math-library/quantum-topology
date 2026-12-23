/-
Bundles with an identification of their pull-back: every path transport occurs.
-/
import Canon.Lemmas.FiniteGauge.CompatiblePoints
import Canon.Lemmas.FiniteGauge.StateSpaceSections

/-!
# Every path transport with the given restriction is the transport of a bundle

Every path transport on `X` whose restriction along `ι` is the path transport of `Q` is the
path transport of a bundle with an identification of its pull-back with `Q`, relative to
compatible points.
-/

universe v

open CategoryTheory AlgebraicTopology BordismB

noncomputable section

namespace FiniteGauge

variable {Γ : Type v} [Group Γ] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

namespace PrincipalBundleB

/-- Every path transport whose restriction is the path transport of `Q` is the path
transport of a bundle with an identification, relative to compatible points. -/
theorem exists_costructuredArrow_toPathTransport_eq [LocallyPathConnectedSpace X]
    (hX : SemilocallySimplyConnected X) [LocallyPathConnectedSpace Y] (ι : C(Y, X))
    (Q : PrincipalBundleB Γ Y) (Sec : ∀ y, Q.proj ⁻¹' {y}) (ρ : PathTransport X Γ)
    (hρ : ρ.comap ι = Q.toPathTransport Sec) :
    ∃ (a : CostructuredArrow (pullbackFunctor Γ ι) Q) (S : ∀ x, a.left.proj ⁻¹' {x}),
      Hom.mapPoints a.hom (a.left.pullbackPoints ι S) = Sec ∧ a.left.toPathTransport S = ρ := by
  obtain ⟨P, S, hP⟩ := exists_toPathTransport_eq hX ρ
  have h : (P.pullback ι).toPathTransport (P.pullbackPoints ι S) = Q.toPathTransport Sec := by
    rw [toPathTransport_pullbackPoints, hP, hρ]
  obtain ⟨θ, hθ⟩ := exists_hom_mapPoints_eq (P.pullbackPoints ι S) Sec h
  exact ⟨CostructuredArrow.mk (S := pullbackFunctor Γ ι) (Y := P) θ, S, hθ, hP⟩

end PrincipalBundleB

end FiniteGauge
