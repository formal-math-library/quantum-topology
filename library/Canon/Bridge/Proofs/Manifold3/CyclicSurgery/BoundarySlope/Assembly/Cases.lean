/-
The bound at a boundary slope in the cases where all surfaces within a piece separate.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Assembly.Export
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.NotFibred
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Peripheral.Neighbours
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Straight.Longitude

/-!
# The three cases of a boundary slope

If no class onto the integers kills the slope, every surface of the slope separates.  If the
classes are fibred, a surface that is no fibre separates, and so does each surface with group
within a piece of a split without trivial strands.  What is left is a slope killed by a class
whose kernel is not finitely generated.

## Main results

* `Manifold3.CyclicSurgery.exists_twoSidedCut_component`: the collar of a component.
* `Manifold3.CyclicSurgery.fg_ker_of_rank_le_one`: one fibred class, all fibred.
* `Manifold3.CyclicSurgery.slopeDistance_le_one_of_cases`: the bound.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.CyclicSurgery

open _root_.CyclicSurgery (Split HasSlope)
open _root_.CyclicSurgery.Split (IsSideSetting)

variable {M : Type} [TopologicalSpace M]

/-- Dependence modulo commutators does not depend on the base point. -/
theorem rank_le_one_of_path {x y : M} (q : Path x y)
    (hrank : ∀ a b : FundamentalGroup M x, ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧
      a ^ m * b ^ n ∈ commutator (FundamentalGroup M x)) :
    ∀ a b : FundamentalGroup M y, ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧
      a ^ m * b ^ n ∈ commutator (FundamentalGroup M y) := by
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath q
  intro a b
  obtain ⟨m, n, hmn, h⟩ := hrank (e.symm a) (e.symm b)
  refine ⟨m, n, hmn, ?_⟩
  have h' : (commutator (FundamentalGroup M x)).map e.toMonoidHom ≤ commutator _ := by
    rw [commutator_def, commutator_def, Subgroup.map_commutator]
    exact Subgroup.commutator_mono le_top le_top
  have h'' := h' ⟨_, h, rfl⟩
  rwa [MulEquiv.coe_toMonoidHom, map_mul, map_zpow, map_zpow, e.apply_symm_apply,
    e.apply_symm_apply] at h''

/-- When any two elements are dependent modulo commutators, one class onto the integers with
finitely generated kernel leaves no other at any base point. -/
theorem fg_ker_of_rank_le_one [PathConnectedSpace M] {x : M}
    (hrank : ∀ a b : FundamentalGroup M x, ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧
      a ^ m * b ^ n ∈ commutator (FundamentalGroup M x))
    {φ : FundamentalGroup M x →* Multiplicative ℤ} (hφ : Surjective φ) (hfg : φ.ker.FG) (y : M)
    (ψ : FundamentalGroup M y →* Multiplicative ℤ) (hψ : Surjective ψ) : ψ.ker.FG := by
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x y)
  have he : ψ.ker = φ.ker.map e.toMonoidHom := by
    rw [ker_eq_ker_of_rank_le_one hrank hφ (ψ := ψ.comp e.toMonoidHom) (hψ.comp e.surjective),
      ← MonoidHom.comap_ker, Subgroup.map_comap_eq_self_of_surjective e.surjective]
  rw [he, Subgroup.fg_iff_submonoid_fg]
  exact ((Subgroup.fg_iff_submonoid_fg _).1 hfg).map _

variable [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M]

/-- A component of an essential system has a collar. -/
theorem exists_twoSidedCut_component {S : Set M} (hS : IsEssentialSystem S) (p : M) :
    ∃ E : Canon.TwoSidedCut M, E.surface = connectedComponentIn S p := by
  obtain ⟨hprop, -, htwo, -⟩ := hS
  have hM : TopManifold.IsTopologicalManifold 3 M :=
    TopManifold.IsTopologicalManifold.of_chartedSpace
  have hp := hprop.connectedComponentIn p
  exact ((htwo.connectedComponentIn hprop p).toOther hM
    (hp.isTopologicalManifold hM)).exists_twoSidedCut hp.2.1.isCompact

variable [ConnectedSpace M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **The three cases.** The distance is at most one if it is so when a class with kernel not
finitely generated kills the first slope. -/
theorem slopeDistance_le_one_of_cases (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : IsIrreducible M) (T : BoundaryTori M 1)
    (hrank : ∀ a b : FundamentalGroup M (T.torus 0 (1, 1)), ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧
      a ^ m * b ^ n ∈ commutator (FundamentalGroup M (T.torus 0 (1, 1))))
    (C : Hyperbolic.CompleteStructure ((𝓡∂ 3).interior M)) (hvol : C.volume < ⊤)
    {r₁ r₂ : ℤ × ℤ} (h₁ : IsCoprime r₁.1 r₁.2) (h₂ : IsCoprime r₂.1 r₂.2)
    {W₁ W₂ : Type} [TopologicalSpace W₁] [TopologicalSpace W₂]
    (hW₁ : IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r₁.1 r₁.2) W₁)
    (hW₂ : IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r₂.1 r₂.2) W₂)
    (x₁ : W₁) [IsCyclic (FundamentalGroup W₁ x₁)] (x₂ : W₂) [IsCyclic (FundamentalGroup W₂ x₂)]
    {S : Set M} (hS : IsEssentialSystem S) (p : S) (hpT : (p : M) ∈ range (T.torus 0))
    (hslope : HasSlope (T.torus 0) r₁.1 r₁.2 (connectedComponentIn S p))
    (hnf : ∀ N : Subgroup (FundamentalGroup M p), ∀ _ : N.Normal,
      IsCyclic (FundamentalGroup M p ⧸ N) →
      ¬ N ≤ (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(connectedComponentIn S (p : M), M))
        ⟨p, mem_connectedComponentIn p.2⟩).range)
    (hlongitude : ∀ φ : FundamentalGroup M (T.torus 0 (1, 1)) →* Multiplicative ℤ, Surjective φ →
      φ (FundamentalGroup.map
        (⟨T.torus 0, (T.isEmbedding 0).continuous⟩ : C(Circle × Circle, M)) (1, 1)
        (slopeClass r₁)) = 1 → ¬ φ.ker.FG → slopeDistance r₁ r₂ ≤ 1) :
    slopeDistance r₁ r₂ ≤ 1 := by
  have : LocallyPathConnectedSpace M := Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let τ : C(Circle × Circle, M) := ⟨T.torus 0, (T.isEmbedding 0).continuous⟩
  have hbd : range τ = TopManifold.boundary 3 M := by
    rw [TopManifold.boundary_eq_modelBoundary, ← T.iUnion_range]
    exact (iUnion_eq_const fun i => by rw [Subsingleton.elim i 0]; rfl).symm
  obtain ⟨E, hE⟩ := exists_twoSidedCut_component hS (p : M)
  have hmeet : p.1 ∈ E.surface := hE ▸ mem_connectedComponentIn p.2
  by_cases hkill : ∃ φ : FundamentalGroup M (T.torus 0 (1, 1)) →* Multiplicative ℤ,
      Surjective φ ∧ φ (FundamentalGroup.map τ (1, 1) (slopeClass r₁)) = 1
  swap
  · -- no class kills the slope
    refine slopeDistance_le_one_of_sides hM hirr T C hvol h₁ h₂ hW₁ hW₂ x₁ x₂ hS p.2 hpT hslope
      (fun hcompl => (hkill ?_).elim) (fun P g _ _ _ _ _ _ _ _ G hG _ hne hs _ _ => ?_)
    · obtain ⟨f, hf, hfS⟩ := _root_.CyclicSurgery.exists_circle_of_meets (T.isEmbedding 0) hbd
        (hS.1.connectedComponentIn (p : M)) ⟨p, mem_connectedComponentIn p.2, hpT⟩
      exact E.exists_surjective_slopeClass_eq_one τ (hE ▸ hcompl) (fun z => hE ▸ hfS z)
        (hslope f hf hfS)
    · exact _root_.CyclicSurgery.not_isPreconnected_compl_of_hasSlope τ (T.isEmbedding 0) hbd
        (fun φ hφ h => hkill ⟨φ, hφ, h⟩) hG hne hs
  obtain ⟨φ, hφ, hφr⟩ := hkill
  by_cases hfg : φ.ker.FG
  swap
  · exact hlongitude φ hφ hφr hfg
  -- all classes are fibred
  have hor := Bridge.isOrientableManifold_of_isOrientableB_halfSpace hM
  refine slopeDistance_le_one_of_sides hM hirr T C hvol h₁ h₂ hW₁ hW₂ x₁ x₂ hS p.2 hpT hslope
    (fun hcompl => ?_) (fun P g hPbd hpc hpc₁ hpc₂ hinj hflat hg hann G hG hGc _ _ _ hin => ?_)
  · exfalso
    obtain ⟨ψ, hψ, -⟩ := E.exists_surjective_killsSetLoops ⟨_, hmeet⟩ (hE ▸ hcompl) (p : M)
    have hconn : IsPathConnected E.surface := by
      have : ConnectedSpace E.surface :=
        isConnected_iff_connectedSpace.1 (hE ▸ isConnected_connectedComponentIn_iff.2 p.2)
      have : LocallyPathConnectedSpace E.surface := E.locallyPathConnectedSpace_surface
      exact isPathConnected_iff_pathConnectedSpace.2
        (pathConnectedSpace_iff_connectedSpace.2 inferInstance)
    refine not_fg_ker_of_not_fibre E hconn (hE ▸ hcompl) ⟨p, hmeet⟩
      (rank_le_one_of_path (PathConnectedSpace.somePath _ _) hrank) ?_ hψ
      (fg_ker_of_rank_le_one hrank hφ hfg _ ψ hψ)
    suffices key : ∀ F : Set M, F = connectedComponentIn S (p : M) → ∀ hw : p.1 ∈ F,
        ∀ N : Subgroup (FundamentalGroup M p), ∀ _ : N.Normal,
          IsCyclic (FundamentalGroup M p ⧸ N) →
          ¬ N ≤ (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(F, M))
            ⟨p, hw⟩).range from key _ hE hmeet
    rintro F rfl hw
    exact hnf
  · have : PathConnectedSpace P.surface := isPathConnected_iff_pathConnectedSpace.1 hpc
    obtain ⟨x₀⟩ := (inferInstance : Nonempty P.surface)
    obtain ⟨g', hg', hb⟩ := P.exists_isOfType_surface hor hPbd hpc hflat
    obtain rfl := hg'.genus_eq_of_isOfType hg
    have hs : ∀ k, 0 < k → P.sideStrand x₀ k ∉ (P.sideIncl x₀ (decide (Odd k))).range :=
      fun k hk => P.sideStrand_notMem_range_of_isOfType x₀ hg hb hann (hinj x₀) hk
    obtain ⟨F, hF⟩ := hG.isTwoSided.exists_twoSidedCut hG.1.isCompact
    subst hF
    have hFc : IsPathConnected F.surface := by
      have : ConnectedSpace F.surface := isConnected_iff_connectedSpace.1 hGc
      have : LocallyPathConnectedSpace F.surface := F.locallyPathConnectedSpace_surface
      exact isPathConnected_iff_pathConnectedSpace.2
        (pathConnectedSpace_iff_connectedSpace.2 inferInstance)
    rcases hin with ⟨hin, -⟩ | ⟨hin, -⟩
    · exact P.not_isPreconnected_compl_of_isGroupWithin x₀ hpc₁ hpc₂ hflat (hinj x₀) hs
        (fun ψ hψ => fg_ker_of_rank_le_one hrank hφ hfg _ ψ hψ) F hFc hin
    · exact P.swap.not_isPreconnected_compl_of_isGroupWithin (P.swapIncl x₀) hpc₂ hpc₁
        (P.swap_flat hflat) (P.injective_swap_surface x₀ (hinj x₀))
        (fun k _ => P.sideStrand_notMem_swap x₀ TopManifold.IsTopologicalManifold.of_chartedSpace
          hpc₁ hpc₂ hflat (hinj x₀) hs)
        (fun ψ hψ => fg_ker_of_rank_le_one hrank hφ hfg _ ψ hψ) F hFc hin

end Manifold3.CyclicSurgery

end
