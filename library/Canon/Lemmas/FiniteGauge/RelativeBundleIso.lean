/-
Bundles with an identification of their pull-back: gauge equivalent transports.
-/
import Canon.Lemmas.FiniteGauge.CompatiblePoints
import Canon.Lemmas.FiniteGauge.RelativeBundle
import Canon.Lemmas.FiniteGauge.StateSpaceSections

/-!
# Gauge equivalent path transports give isomorphic bundles

Two bundles with an identification of their pull-back whose path transports, relative to
compatible choices of points, differ by a gauge transformation that is `1` on the subspace are
isomorphic.
-/

universe v

open CategoryTheory AlgebraicTopology BordismB

noncomputable section

namespace FiniteGauge

variable {Γ : Type v} [Group Γ] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

namespace PrincipalBundleB

variable {ι : C(Y, X)} {Q : PrincipalBundleB Γ Y}

/-- Two bundles with identifications whose path transports, relative to compatible points,
differ by a gauge transformation that is `1` on the subspace are isomorphic. -/
theorem isIsomorphic_of_toPathTransport_eq_gauge [LocallyPathConnectedSpace X]
    {a b : CostructuredArrow (pullbackFunctor Γ ι) Q} {Sec : ∀ y, Q.proj ⁻¹' {y}}
    {S : ∀ x, a.left.proj ⁻¹' {x}} {S' : ∀ x, b.left.proj ⁻¹' {x}}
    (hS : Hom.mapPoints a.hom (a.left.pullbackPoints ι S) = Sec)
    (hS' : Hom.mapPoints b.hom (b.left.pullbackPoints ι S') = Sec) (k : X → Γ)
    (hk : ∀ x ∈ Set.range ι, k x = 1)
    (h : b.left.toPathTransport S' = (a.left.toPathTransport S).gauge k) : IsIsomorphic a b := by
  set S₁ : ∀ x, a.left.proj ⁻¹' {x} := fun x =>
    ⟨MulOpposite.op (k x) • (S x : a.left.TotalSpace),
      (a.left.isQuotientCoveringMap.map_smul _).trans (S x).2⟩ with hS₁
  have hT : a.left.toPathTransport S₁ = b.left.toPathTransport S' := by
    rw [h]
    exact a.left.toPathTransport_smul S k
  obtain ⟨φ, hφ⟩ := exists_hom_mapPoints_eq S₁ S' hT
  have hpb : a.left.pullbackPoints ι S₁ = a.left.pullbackPoints ι S := by
    funext y
    refine Subtype.ext (Subtype.ext ?_)
    simp [pullbackPoints, hS₁, hk (ι y) ⟨y, rfl⟩]
  have hw : (pullbackFunctor Γ ι).map φ ≫ b.hom = a.hom := by
    refine hom_ext_of_mapPoints_eq _ _ (a.left.pullbackPoints ι S₁) ?_
    have e1 : Hom.mapPoints ((pullbackFunctor Γ ι).map φ ≫ b.hom) (a.left.pullbackPoints ι S₁) =
        Hom.mapPoints b.hom (b.left.pullbackPoints ι (φ.mapPoints S₁)) := rfl
    rw [e1, hφ, hS', hpb, hS]
  have := CostructuredArrow.isGroupoid_of_isGroupoid (pullbackFunctor Γ ι) Q
  exact ⟨asIso (CostructuredArrow.homMk φ hw)⟩

end PrincipalBundleB

end FiniteGauge
