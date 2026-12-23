/-
The automorphisms of a principal bundle and the gauge transformations of its transport.
-/
import Canon.Lemmas.FiniteGauge.BundlePoints
import Canon.Lemmas.FiniteGauge.StateSpaceSections

/-!
# Automorphisms of a bundle and gauge transformations that fix its path transport

The automorphisms of a principal bundle correspond to the gauge transformations that fix its
path transport relative to a choice of points.
-/

universe v

open CategoryTheory AlgebraicTopology BordismB

noncomputable section

namespace FiniteGauge

variable {Γ : Type v} [Group Γ] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

namespace PrincipalBundleB

/-- An endomorphism of a bundle moves a choice of points by a gauge transformation that fixes
the path transport of the bundle relative to the choice. -/
theorem gauge_gaugeDiff_mapPoints (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x})
    (φ : P ⟶ P) :
    (P.toPathTransport S).gauge (P.gaugeDiff S (φ.mapPoints S)) = P.toPathTransport S := by
  rw [← P.toPathTransport_eq_gauge S (φ.mapPoints S), toPathTransport_mapPoints]

/-- Two endomorphisms of a bundle that move a choice of points by the same gauge transformation
are equal. -/
theorem hom_ext_of_gaugeDiff_mapPoints_eq (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x})
    (φ ψ : P ⟶ P) (h : P.gaugeDiff S (φ.mapPoints S) = P.gaugeDiff S (ψ.mapPoints S)) :
    φ = ψ := by
  refine hom_ext_of_mapPoints_eq φ ψ S ?_
  rw [P.eq_smul_gaugeDiff S (φ.mapPoints S), P.eq_smul_gaugeDiff S (ψ.mapPoints S), h]

/-- Every gauge transformation that fixes the path transport of a bundle relative to a choice
of points is the one by which some automorphism of the bundle moves the choice. -/
theorem exists_aut_gaugeDiff_mapPoints_eq [LocallyPathConnectedSpace X]
    (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x}) (k : X → Γ)
    (hk : (P.toPathTransport S).gauge k = P.toPathTransport S) :
    ∃ α : Aut P, P.gaugeDiff S (α.hom.mapPoints S) = k := by
  have h1 : P.toPathTransport S = P.toPathTransport (fun x =>
      ⟨MulOpposite.op (k x) • (S x : P.TotalSpace),
        (P.isQuotientCoveringMap.map_smul _).trans (S x).2⟩) := by
    rw [P.toPathTransport_smul S k, hk]
  obtain ⟨φ, hφ⟩ := exists_hom_mapPoints_eq S _ h1
  have : IsIso φ := isIso_hom φ
  refine ⟨asIso φ, funext fun x => ?_⟩
  rw [asIso_hom, hφ, gaugeDiff_eq_iff]

/-- The automorphisms of a bundle are as many as the gauge transformations which fix its
path transport. -/
theorem card_aut_eq_card_stabilizer [LocallyPathConnectedSpace X] (P : PrincipalBundleB Γ X)
    (S : ∀ x, P.proj ⁻¹' {x}) :
    Nat.card (Aut P) = Nat.card {k : X → Γ // (∀ x ∈ (∅ : Set X), k x = 1) ∧
      (P.toPathTransport S).gauge k = P.toPathTransport S} := by
  refine Nat.card_congr (Equiv.ofBijective (fun α : Aut P =>
    (⟨P.gaugeDiff S (α.hom.mapPoints S), fun _ hx => (Set.notMem_empty _ hx).elim,
      P.gauge_gaugeDiff_mapPoints S α.hom⟩ : {k : X → Γ // (∀ x ∈ (∅ : Set X), k x = 1) ∧
        (P.toPathTransport S).gauge k = P.toPathTransport S})) ⟨fun α β h => ?_, fun k => ?_⟩)
  · exact Iso.ext (P.hom_ext_of_gaugeDiff_mapPoints_eq S α.hom β.hom (congrArg Subtype.val h))
  · obtain ⟨α, hα⟩ := P.exists_aut_gaugeDiff_mapPoints_eq S k.1 k.2.2
    exact ⟨α, Subtype.ext hα⟩

end PrincipalBundleB

end FiniteGauge
