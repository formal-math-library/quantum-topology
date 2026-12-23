/-
The group of a cusped structure on the interior of a compact manifold.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.HolonomyLift.Family
import Canon.Lemmas.FundamentalGroup.InteriorPush
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG

/-!
# The arc of lifted holonomies of a compact manifold bounded by one torus

For a compact orientable manifold bounded by one torus whose interior has a complete hyperbolic
structure of finite volume, the cusp has a basis in which the curve `(p, q)` of the torus has
slope `(p, q)`, and the group is finitely generated, as is its preimage in `SL(2, ℂ)`.  The
inclusion of this preimage starts an analytic arc of representations (`HolonomyLift.Family`),
whether or not the group itself lifts to `SL(2, ℂ)`.

## Main results

* `Hyperbolic.CompleteStructure.group_fg_interior`: the group is finitely generated.
* `Hyperbolic.CompleteStructure.group_fg_comap_moebius`: so is its preimage in `SL(2, ℂ)`.
* `Hyperbolic.CompleteStructure.exists_cuspBasis_holonomyFamily`: the arc.
-/

noncomputable section

open Metric Topology
open scoped Manifold ContDiff MatrixGroups

namespace Hyperbolic.CompleteStructure

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- The group of a complete structure on the interior of a compact connected manifold is finitely
generated, as it is the fundamental group of the manifold. -/
theorem group_fg_interior (S : CompleteStructure ((𝓡∂ 3).interior M)) : Group.FG S.Γ := by
  obtain ⟨x⟩ := ‹ConnectedSpace M›.toNonempty
  have : LocallyPathConnectedSpace M :=
    Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨y, ⟨e⟩⟩ := Manifold.exists_interior_fundamentalGroup_mulEquiv (J := 𝓡∂ 3) x
  obtain ⟨p, rfl⟩ := S.proj_isQuotientCoveringMap.surjective y
  let f : FundamentalGroup M x ≃* S.Γ :=
    (e.symm.trans (S.proj_isQuotientCoveringMap.fundamentalGroupEquiv ⟨p, rfl⟩)).trans
      (MulEquiv.inv' S.Γ).symm
  have : Group.FG (FundamentalGroup M x) := Canon.fundamentalGroup_fg (𝓡∂ 3)
  exact Group.fg_of_surjective (f := f.toMonoidHom) f.surjective

/-- The preimage in `SL(2, ℂ)` of a finitely generated group of Möbius transformations is
finitely generated. -/
theorem group_fg_comap_moebius {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} [Group.FG Γ]
    (hΓ : Γ ≤ orientationPreserving) : Group.FG (Γ.comap moebius) := by
  classical
  obtain ⟨s, hs⟩ := (Group.fg_iff_subgroup_fg Γ).1 ‹_›
  choose A hA using fun γ : s => MonoidHom.mem_range.1
    (hΓ (hs.le (Subgroup.subset_closure γ.2)))
  refine (Group.fg_iff_subgroup_fg _).2 ⟨insert (-1) (s.attach.image A), le_antisymm ?_ ?_⟩
  · rw [Subgroup.closure_le]
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · show moebius (-1) ∈ Γ
      rw [moebius_neg, map_one]
      exact Γ.one_mem
    · obtain ⟨γ, -, rfl⟩ := Finset.mem_image.1 hx
      show moebius (A γ) ∈ Γ
      rw [hA]
      exact hs.le (Subgroup.subset_closure γ.2)
  · intro x hx
    set H := Subgroup.closure (↑(insert (-1) (s.attach.image A)) : Set SL(2, ℂ))
    have h1 : (-1 : SL(2, ℂ)) ∈ H := Subgroup.subset_closure (Finset.mem_insert_self _ _)
    have hsub : Subgroup.closure ↑s ≤ H.map moebius := (Subgroup.closure_le _).2 fun γ hγ =>
      ⟨A ⟨γ, hγ⟩, Subgroup.subset_closure (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem A (Finset.mem_attach _ _))), hA _⟩
    obtain ⟨y, hy, hyx⟩ := hsub (hs.ge hx)
    rcases eq_or_eq_neg_of_moebius_eq hyx with rfl | rfl
    · exact hy
    · rw [show x = -1 * -x by rw [neg_one_mul, neg_neg]]
      exact H.mul_mem h1 hy

/-- **The arc of lifted holonomies of a manifold bounded by one torus.** If the interior of a
compact orientable manifold bounded by one torus has a complete structure of finite volume, then
there are a basis of the cusp in which the curve `(p, q)` of the torus has slope `(p, q)` and an
analytic arc of representations of the preimage `G` of the group in `SL(2, ℂ)`, starting at the
inclusion, irreducible there, in which the preimages of `m ^ a * l ^ b` have the traces
`± 2 cosh ((a z + b v z) / 2)`, with `v' 0` not real. -/
theorem exists_cuspBasis_holonomyFamily [SecondCountableTopology M]
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (T : Manifold3.BoundaryTori M 1)
    (S : CompleteStructure ((𝓡∂ 3).interior M)) (hvol : S.volume < ⊤) :
    let G := S.Γ.comap moebius
    Group.FG G ∧ Function.Surjective (moebius.subgroupComap S.Γ) ∧ ∃ c : S.CuspBasis 1,
      (∀ p q, S.HasSlope Subtype.val (T.curve 0 p q) (c.meridian 0) (c.longitude 0) p q) ∧
      ∃ r > 0, ∃ (R : ℂ → G →* SL(2, ℂ)) (v : ℂ → ℂ), R 0 = G.subtype ∧
        (∀ γ i j, AnalyticOnNhd ℂ (fun z => R z γ i j) (ball 0 r)) ∧
        AnalyticOnNhd ℂ v (ball 0 r) ∧ v 0 = 0 ∧ (deriv v 0).im ≠ 0 ∧
        (∀ z ∈ ball (0 : ℂ) r, ∀ (a b : ℤ) (γ : G),
          moebius.subgroupComap S.Γ γ = c.meridian 0 ^ a * c.longitude 0 ^ b →
          (R z γ).1.trace = 2 * Complex.cosh ((a * z + b * v z) / 2) ∨
            (R z γ).1.trace = -(2 * Complex.cosh ((a * z + b * v z) / 2))) ∧
        ∃ γ δ : G, (R 0 (γ * δ * γ⁻¹ * δ⁻¹)).1.trace ≠ 2 := by
  intro G
  obtain ⟨hΓ, n, ⟨c⟩⟩ := S.exists_cuspBasis_interior hor hvol
  obtain ⟨-, -, c', -, hslope, -⟩ :=
    c.exists_equiv_boundaryTori T IsEmbedding.subtypeVal Subtype.range_coe (Or.inl inferInstance)
  have := S.group_fg_interior
  have hfg : Group.FG G := group_fg_comap_moebius hΓ
  have hπ : Function.Surjective (moebius.subgroupComap S.Γ) := fun γ => by
    obtain ⟨A, hA⟩ := MonoidHom.mem_range.1 (hΓ γ.2)
    exact ⟨⟨A, show moebius A ∈ S.Γ by rw [hA]; exact γ.2⟩, Subtype.ext hA⟩
  exact ⟨hfg, hπ, c', hslope 0,
    c'.exists_analytic_holonomyFamily hor hvol _ hπ G.subtype fun _ => rfl⟩

end Hyperbolic.CompleteStructure

end
