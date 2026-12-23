/-
Surfaces with few circles of a slope separate when the first Betti number is one.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.CircleCount
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.ClosedSeparates
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.Colouring

/-!
# Few circles separate

With first Betti number one let a class onto the integers take the value `±k` on a curve of the
torus meeting the slope once.  A surface of the slope that does not separate has at least `k`
circles.  So in a two-coloured surface with fewer than `2 k` circles at most one component on the
torus does not separate, hence none does.

## Main results

* `CyclicSurgery.card_components_add_le`: the circles of two components.
* `CyclicSurgery.not_isPreconnected_compl_component_of_card_lt`: few circles separate.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace CyclicSurgery

open Manifold3 (slopeDistance)
open Manifold3.CyclicSurgery (slopeClass)

variable {M : Type} [TopologicalSpace M]

/-- The trace of a proper surface on a torus bounding the manifold has finitely many
components. -/
theorem finite_connectedComponents_trace [T2Space M] {τ : Circle × Circle → M}
    (hτ : IsEmbedding τ) (hbd : range τ = TopManifold.boundary 3 M) {T : Set M}
    (hT : TopManifold.IsProperSubmanifold 3 2 T) : Finite (ConnectedComponents (τ ⁻¹' T)) := by
  obtain ⟨ι, _, γ, -, -, hU⟩ := exists_circleFamily_of_isProperSubmanifold hτ hbd hT
  let f : ι → ConnectedComponents (τ ⁻¹' T) := fun i =>
    ConnectedComponents.mk ⟨γ i 1, hU.subset (mem_iUnion.2 ⟨i, 1, rfl⟩)⟩
  refine Finite.of_surjective f fun c => ?_
  obtain ⟨⟨q, hq⟩, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨i, u, rfl⟩ := mem_iUnion.1 (hU.symm.subset hq)
  let g : Circle → τ ⁻¹' T := fun v => ⟨γ i v, hU.subset (mem_iUnion.2 ⟨i, v, rfl⟩)⟩
  have hg : Continuous g := (γ i).continuous.subtype_mk _
  exact ⟨i, ConnectedComponents.coe_eq_coe'.2
    ((isPreconnected_range hg).subset_connectedComponent ⟨u, rfl⟩ ⟨1, rfl⟩)⟩

/-- Two components of a set have together at most as many components of their traces as the
whole set. -/
theorem card_components_add_le {X : Type*} [TopologicalSpace X] {τ : X → M} (hτ : Continuous τ)
    {T : Set M} [Finite (ConnectedComponents (τ ⁻¹' T))] {p q : M}
    (hne : q ∉ connectedComponentIn T p) (hq : q ∈ T) :
    Nat.card (ConnectedComponents (τ ⁻¹' connectedComponentIn T p)) +
      Nat.card (ConnectedComponents (τ ⁻¹' connectedComponentIn T q)) ≤
        Nat.card (ConnectedComponents (τ ⁻¹' T)) := by
  let ι : ∀ y : M, τ ⁻¹' connectedComponentIn T y → τ ⁻¹' T := fun y =>
    Set.inclusion (preimage_mono (connectedComponentIn_subset T y))
  let F : ∀ y : M, ConnectedComponents (τ ⁻¹' connectedComponentIn T y) →
      ConnectedComponents (τ ⁻¹' T) := fun y =>
    (continuous_inclusion (preimage_mono (connectedComponentIn_subset T y))).connectedComponentsMap
  -- a circle of the trace stays in one component
  have hstay : ∀ (y : M) (a : τ ⁻¹' connectedComponentIn T y) (b : τ ⁻¹' T),
      b ∈ connectedComponent (ι y a) → τ b ∈ connectedComponentIn T y := fun y a b hb => by
    rw [connectedComponentIn_eq a.2]
    exact (isPreconnected_connectedComponent.image (τ ∘ (Subtype.val : τ ⁻¹' T → X))
      (hτ.comp continuous_subtype_val).continuousOn).subset_connectedComponentIn
      ⟨ι y a, mem_connectedComponent, rfl⟩ (image_subset_iff.2 fun x _ => x.2) ⟨b, hb, rfl⟩
  have hinj : ∀ y, Injective (F y) := fun y c d h => by
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe d
    have hb : ι y a ∈ connectedComponent (ι y b) := ConnectedComponents.coe_eq_coe'.1 h
    set C : Set X := Subtype.val '' connectedComponent (ι y b)
    have hC : IsPreconnected C :=
      isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
    have hsub : C ⊆ τ ⁻¹' connectedComponentIn T y := image_subset_iff.2 fun x hx => hstay y b x hx
    refine ConnectedComponents.coe_eq_coe'.2 ?_
    have hD : IsPreconnected (Subtype.val ⁻¹' C : Set (τ ⁻¹' connectedComponentIn T y)) :=
      IsInducing.subtypeVal.isPreconnected_image.1 (by
        rw [image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hsub)]
        exact hC)
    exact hD.subset_connectedComponent (x := b) ⟨ι y b, mem_connectedComponent, rfl⟩
      ⟨ι y a, hb, rfl⟩
  have : ∀ y, Finite (ConnectedComponents (τ ⁻¹' connectedComponentIn T y)) := fun y =>
    Finite.of_injective _ (hinj y)
  rw [← Nat.card_sum]
  refine Nat.card_le_card_of_injective (Sum.elim (F p) (F q))
    ((hinj p).sumElim (hinj q) fun c d h => ?_)
  obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe d
  have hb : ι p a ∈ connectedComponent (ι q b) := ConnectedComponents.coe_eq_coe'.1 h
  refine hne ?_
  rw [connectedComponentIn_eq (show τ a ∈ connectedComponentIn T p from a.2),
    ← connectedComponentIn_eq (hstay q b (ι p a) hb)]
  exact mem_connectedComponentIn hq

variable [T2Space M] [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **Few circles separate.** A component on the torus of a two-coloured surface of the slope
separates if the surface has fewer circles than twice the value of a class onto the integers on
a curve meeting the slope once. -/
theorem not_isPreconnected_compl_component_of_card_lt (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (B : Manifold3.BoundaryTori M 1)
    (hbd : range (B.torus 0) = TopManifold.boundary 3 M)
    (hrank : ∀ x y : FundamentalGroup M (B.torus 0 (1, 1)), ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧
      x ^ m * y ^ n ∈ commutator (FundamentalGroup M (B.torus 0 (1, 1))))
    {r t : ℤ × ℤ} (hr : IsCoprime r.1 r.2) (ht : slopeDistance r t = 1)
    {φ : FundamentalGroup M (B.torus 0 (1, 1)) →* Multiplicative ℤ} (hφ : Surjective φ)
    {T : Set M} (hT : Canon.IsSmoothTwoSidedSurface T) (hslope : HasSlope (B.torus 0) r.1 r.2 T)
    (hcol : IsTwoColoured T (range (B.torus 0)))
    (hlt : Nat.card (ConnectedComponents (B.torus 0 ⁻¹' T)) < 2 *
      (φ (FundamentalGroup.map ⟨B.torus 0, (B.isEmbedding 0).continuous⟩ (1, 1)
        (slopeClass t))).toAdd.natAbs)
    {p : M} (hp : p ∈ T ∩ range (B.torus 0)) :
    ¬ IsPreconnected (connectedComponentIn T p)ᶜ := by
  intro hpre
  obtain ⟨U, V, hU, hV, hUV, hcov, hmeet⟩ := hcol
  have hprop := hT.isProperlyEmbeddedSurface.isProperSubmanifold
  obtain ⟨q, hq, hqp, hqpre⟩ := exists_nonseparating_component_notMem hprop hU hV hUV hcov hmeet
    (fun q hq hd => Manifold3.CyclicSurgery.not_isPreconnected_compl_component_of_disjoint hM B
      hrank hT hq hd) hp hpre
  have hcount : ∀ y ∈ T ∩ range (B.torus 0), IsPreconnected (connectedComponentIn T y)ᶜ →
      (φ (FundamentalGroup.map ⟨B.torus 0, (B.isEmbedding 0).continuous⟩ (1, 1)
        (slopeClass t))).toAdd.natAbs ≤
        Nat.card (ConnectedComponents (B.torus 0 ⁻¹' connectedComponentIn T y)) :=
    fun y hy hy' => by
      have h := natAbs_map_slopeClass_le_mul_card_of_hasSlope
        ⟨B.torus 0, (B.isEmbedding 0).continuous⟩ (B.isEmbedding 0) hbd hr (hT.component y)
        ⟨y, mem_connectedComponentIn hy.1, hy.2⟩
        (fun f hf hfS => hslope f hf fun z => connectedComponentIn_subset _ _ (hfS z))
        hy' hrank hφ t
      rwa [Prod.mk.eta, ht, one_mul] at h
  have := finite_connectedComponents_trace (B.isEmbedding 0) hbd hprop
  have := card_components_add_le (B.isEmbedding 0).continuous hqp hq.1
  have := hcount p hp hpre
  have := hcount q hq hqpre
  omega

end CyclicSurgery

end
