/-
No periodic exterior in which the injective closed surfaces are tori.
-/
import Canon.Bridge.Proofs.SmithConjecture.ClosedSurface
import Canon.Bridge.Proofs.SmithConjecture.Downstairs.Components
import Canon.Bridge.Proofs.SmithConjecture.Downstairs.PieceSurface
import Canon.Bridge.Proofs.SmithConjecture.Downstairs.SmoothSide
import Canon.Bridge.Proofs.SmithConjecture.Representation

/-!
# The contradiction downstairs

A periodic exterior in which inner tori separate, in which every connected closed two-sided
injective surface with non-trivial group is a torus, and in which the side of a smooth inner torus
is again a periodic exterior, cannot exist, given the hyperbolisation of atoroidal manifolds with
toral boundary: it or such a side is geometrically atoroidal, so has a parabolic representation
with non-commutative image, so a reduced closed surface, and there is none.

## Main results

* `SmithConjecture.false_of_torus_surfaces`
-/

open Set Metric Function Topology Canon NormalSurfaces.TorusUniqueness
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace SmithConjecture

variable
  (hyp : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [ConnectedSpace M],
    Manifold.IsOrientableB (𝓡∂ 3) M → Manifold3.IsIrreducible M →
    Manifold3.HasToroidalBoundary M → (TopManifold.boundary 3 M).Nonempty →
    Manifold3.IsPi1Injective (TopManifold.boundary 3 M) → ∀ x : M,
    (∀ H : Subgroup (FundamentalGroup M x), Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
      ∃ C ∈ FundamentalGroup.peripheralStructureB 3 M x, ∃ K ∈ C, H ≤ K) →
    Nonempty (M ≃ₜ (Circle × Circle) × I) ∨
      (∃ (F : Type) (_ : TopologicalSpace F) (p : M → F),
        Surface.IsNonorientableOfGenus F 2 ∧ IsIBundle p) ∨
      Hyperbolic.CarriesFiniteVolumeStructure ↥(TopManifold.boundary 3 M)ᶜ)

include hyp in
/-- A geometrically atoroidal periodic exterior has an injective closed surface with non-trivial
group that is not a torus. -/
theorem false_of_isGeomAtoroidal {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {p : ℕ}
    (hM : IsPeriodicExterior M p) (hg : IsGeomAtoroidal M)
    (htorus : ∀ S : Set M, Canon.IsSmoothTwoSidedSurface S → IsConnected S →
      S ∩ Canon.manifoldBoundary 3 M = ∅ → Canon.IsPi1Injective S →
      (∃ y : S, Nontrivial (FundamentalGroup S y)) → Nonempty (S ≃ₜ Circle × Circle)) : False := by
  have := hM.isToralPiece.compactSpace
  have := hM.isToralPiece.connectedSpace
  obtain ⟨b, m, φ, hφm, hker, ρ, hρ, ht, hper, hne⟩ :=
    exists_parabolic_representation hyp hM hg
  obtain ⟨S, hS, hSne, hSb, -, hinj, hred⟩ := exists_closed_surface_of_parabolic hM.nonempty_torus
    hM.prime hφm hker Hyperbolic.moebius Hyperbolic.moebius_eq_one_iff ρ hρ ht hper hne
  exact false_of_reduced_surface hM.isToralPiece hg hS hSne hSb hinj hred htorus

include hyp in
/-- **No periodic exterior with torus surfaces**: inner tori separate, injective closed surfaces
with non-trivial group are tori and sides of smooth inner tori are periodic exteriors: this is
contradictory. -/
theorem false_of_torus_surfaces {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {p : ℕ}
    (hM : IsPeriodicExterior M p) (hsep : ∀ F : Set M, IsInnerTorus F → ¬ IsPreconnected Fᶜ)
    (htorus : ∀ S : Set M, Canon.IsSmoothTwoSidedSurface S → IsConnected S →
      S ∩ Canon.manifoldBoundary 3 M = ∅ → Canon.IsPi1Injective S →
      (∃ y : S, Nontrivial (FundamentalGroup S y)) → Nonempty (S ≃ₜ Circle × Circle))
    (hside : ∀ F C : Set M, Canon.IsSmoothTwoSidedSurface F → IsInnerTorus F → IsClosed C →
      IsConnected C → frontier C = F → Disjoint C (Canon.manifoldBoundary 3 M) →
      Canon.manifoldBoundary 3 C = Subtype.val ⁻¹' F → IsToralPiece C →
      IsPeriodicExterior C p) : False := by
  have hX := hM.isToralPiece
  have := hX.compactSpace
  have := hX.connectedSpace
  have := hX.isOrientableManifold.1.secondCountable
  have hTM := TopManifold.IsTopologicalManifold.ofOther hX.isOrientableManifold.1
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  rcases exists_smooth_isGeomAtoroidal_side
      (Bridge.isOrientableB_halfSpace_of_isOrientableManifold hX.isOrientableManifold)
      ((Manifold3.isIrreducible_iff_other hTM).2 hX.isIrreducible) hM.nonempty_torus hsep with
    hg | ⟨-, F, C, cs, hms, -, -, -, -, hFs, hF, hC, hCc, hfr, hCb, hvs, hvb, hbd, hCX, hg⟩
  · exact false_of_isGeomAtoroidal hyp hM hg htorus
  refine false_of_isGeomAtoroidal hyp (hside F C hFs hF hC hCc hfr hCb hbd hCX) hg
    fun S hS hSc hSb hSi hπ => ?_
  obtain ⟨h₁, h₂, h₃⟩ :=
    piece_surface_image hF hC hCc.isPreconnected hfr hbd hCb hvs hvb hS hSb hSi
  let e : S ≃ₜ (Subtype.val '' S : Set M) := (IsEmbedding.subtypeVal.homeomorphImage S)
  obtain ⟨y, hy⟩ := hπ
  have he : Injective (FundamentalGroup.map (e : C(S, (Subtype.val '' S : Set M))) y) := by
    refine fundamentalGroup_map_injective_of_comp
      (g := (e.symm : C((Subtype.val '' S : Set M), S))) ?_
    rw [e.symm_comp_toContinuousMap]
    exact fundamentalGroup_map_id_injective y
  obtain ⟨t⟩ := htorus _ h₁ (hSc.image _ continuous_subtype_val.continuousOn) h₃ h₂
    ⟨e y, he.nontrivial⟩
  exact ⟨e.trans t⟩

end SmithConjecture
