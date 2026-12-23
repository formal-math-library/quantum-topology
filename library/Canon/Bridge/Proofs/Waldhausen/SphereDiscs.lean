/-
Disjoint discs in a topological sphere.
-/
import Canon.Topology.ThreeManifold.Moise.Proofs.Smooth.Surface

/-!
# Discs in a topological sphere

Finitely many disjoint discs in a set homeomorphic to the sphere do not separate it.

## Main results

* `WaldhausenSphere.isPreconnected_diff_discs`
-/

open Set Metric Function Canon

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N]

/-- A homeomorphism of a set with the sphere, extended to the whole space. -/
theorem exists_maps_sphere {K : Set N} (hne : K.Nonempty) (φ : K ≃ₜ TwoSphere) :
    ∃ (π : N → TwoSphere) (ψ : TwoSphere → N), ContinuousOn π K ∧ Continuous ψ ∧
      (∀ y, ψ y ∈ K ∧ π (ψ y) = y) ∧ ∀ x ∈ K, ψ (π x) = x := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨fun x => if h : x ∈ K then φ ⟨x, h⟩ else φ ⟨x₀, hx₀⟩, fun y => φ.symm y, ?_,
    continuous_subtype_val.comp φ.symm.continuous, fun y => ⟨(φ.symm y).2, ?_⟩, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact φ.continuous.congr fun x => by rw [domRestrict_apply, dif_pos x.2]
  · simp only [dif_pos (φ.symm y).2, Subtype.coe_eta, φ.apply_symm_apply]
  · simp only [dif_pos hx, φ.symm_apply_apply]

/-- Disjoint discs do not separate a sphere. -/
theorem isPreconnected_diff_discs {K : Set N} (φ : K ≃ₜ TwoSphere) {ι : Type} [Finite ι]
    {g : ι → ℂ → N} (hg : ∀ i, IsDiscMap (g i)) (hgK : ∀ i, MapsTo (g i) (closedBall 0 1) K)
    (hd : Pairwise fun i j => Disjoint (g i '' closedBall 0 1) (g j '' closedBall 0 1)) :
    IsPreconnected (K \ ⋃ i, g i '' closedBall 0 1) := by
  rcases K.eq_empty_or_nonempty with hK | hK
  · rw [hK, empty_sdiff]
    exact isPreconnected_empty
  obtain ⟨π, ψ, hπ, hψ, hπψ, hψπ⟩ := exists_maps_sphere hK φ
  have hi : InjOn π K := fun x hx y hy e => by rw [← hψπ x hx, e, hψπ y hy]
  have h := (isPreconnected_compl_discs (g := fun i => π ∘ g i)
    (fun i => ⟨hπ.comp (hg i).continuousOn (hgK i), hi.comp (hg i).injOn (hgK i)⟩)
    fun i j hij => by
      simp only [image_comp]
      exact (hd hij).image hi (hgK i).image_subset (hgK j).image_subset).image ψ hψ.continuousOn
  convert h using 1
  ext x
  constructor
  · rintro ⟨hx, hn⟩
    refine ⟨π x, fun hπx => hn ?_, hψπ x hx⟩
    obtain ⟨i, z, hz, he⟩ := mem_iUnion.1 hπx
    exact mem_iUnion.2 ⟨i, z, hz, hi (hgK i hz) hx he⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(hπψ y).1, fun hn => hy ?_⟩
    obtain ⟨i, z, hz, he⟩ := mem_iUnion.1 hn
    exact mem_iUnion.2 ⟨i, z, hz, by rw [comp_apply, he, (hπψ y).2]⟩

end WaldhausenSphere
