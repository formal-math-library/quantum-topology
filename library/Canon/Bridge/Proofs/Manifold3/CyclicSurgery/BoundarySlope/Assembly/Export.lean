/-
The bound at a boundary slope from what the two sides of a minimal split supply.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Annulus.Exclude
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Assembly.BandSideData
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Assembly.OneSide
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Assembly.PositiveGenus
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Assembly.Reduction
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Assembly.SwapData
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Genus0.Bound
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Peripheral.Neighbours
import Canon.Bridge.Proofs.Manifold3.Incompressible
import Canon.Lemmas.Manifold3.TwoSidedBasic
import Canon.Manifold3.EssentialSystem
import Canon.Surface.Basic.Witnesses.TypeUnique

/-!
# The bound at a boundary slope

A slope of an essential system with cyclic filling gives, unless its component is non-separating,
a split with fewest circles.  An annulus and a planar split are
excluded; a split of positive genus is in the setting
of the two sides, so a band side or a second side on each piece bounds the distance.

## Main results

* `Manifold3.CyclicSurgery.isCyclic_filling`: cyclic at one point, cyclic at each.
* `Manifold3.CyclicSurgery.exists_band_or_side`: what a side supplies.
* `Manifold3.CyclicSurgery.slopeDistance_le_one_of_surface`: the bound beside one separating
  surface.
* `Manifold3.CyclicSurgery.slopeDistance_le_one_of_sides`: the bound.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.CyclicSurgery

open _root_.CyclicSurgery (Split HasSlope IsCompressedWithin)
open _root_.CyclicSurgery.Split (IsSideSetting)

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- A filling of a connected manifold whose group is cyclic at one point has cyclic groups. -/
theorem isCyclic_filling {W : Type} [TopologicalSpace W] {T : Set M} (hT : T.Nonempty)
    {c : Unit → Circle → M} (hW : IsDehnFilling M (fun _ : Unit => T) c W) (x₁ : W)
    [IsCyclic (FundamentalGroup W x₁)] (x : W) : IsCyclic (FundamentalGroup W x) := by
  obtain ⟨j, g, hj, hg, -, hcov, hint, -, -⟩ := hW.2.2
  have : LocallyPathConnectedSpace M := Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_closedBall (0 : ℂ) 1).isPathConnected ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
  have hW' : PathConnectedSpace W := pathConnectedSpace_iff_univ.2 (by
    rw [← hcov, show (⋃ i, range (g i)) = range (g ()) from
      le_antisymm (iUnion_subset fun _ => subset_rfl) (subset_iUnion (fun i => range (g i)) ())]
    refine (isPathConnected_range hj.continuous).union (isPathConnected_range (hg ()).continuous) ?_
    obtain ⟨y, hy⟩ := hT
    exact ⟨j y, (hint ()).ge ⟨y, hy, rfl⟩⟩)
  exact isCyclic_of_surjective
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (hW'.somePath x₁ x)).toMonoidHom
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (hW'.somePath x₁ x)).surjective

omit [ConnectedSpace M] in
/-- **One side in the setting.** With malnormal periods the first piece of a split of positive
genus in the setting of the two sides is a band side, or a second side taking the capped surface
injectively. -/
theorem exists_band_or_side (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (T : BoundaryTori M 1)
    {r : ℤ × ℤ} {Q : Split M} [PathConnectedSpace Q.surface]
    (hQ : IsSideSetting (T.torus 0) r.1 r.2 Q)
    (hgenus : ¬ Surface.IsOfType Q.surface 0 (2 * Q.num) 0) (y₀ : Q.surface)
    (hper : Function.Injective (Q.periodHom y₀))
    (hmal : ∀ v ≠ 1, ∀ h, h * Q.periodHom y₀ v * h⁻¹ ∈ (Q.periodHom y₀).range →
      h ∈ (Q.periodHom y₀).range) :
    Nonempty (Tower.BandData (Q.surfaceHomOne y₀) (Q.strandOne y₀)
        (fun i : Fin Q.num => Q.loop y₀ (2 * (i : ℕ)))
        (QuotientGroup.mk' (Q.circleKernel y₀ univ))) ∨
      (Nonempty (Tower.SideData (Q.surfaceHomOne y₀) (Q.strandOne y₀)
          (fun i : Fin Q.num => Q.loop y₀ (2 * (i : ℕ)))
          (QuotientGroup.mk' (Q.circleKernel y₀ univ))) ∧
        (Q.circleKernel (Set.inclusion inter_subset_left y₀) univ).comap (Q.surfaceHomOne y₀) ≤
          Q.circleKernel y₀ univ) := by
  have hor := Bridge.isOrientableManifold_of_isOrientableB_halfSpace hM
  obtain ⟨g, hg, hb⟩ := Q.exists_isOfType_surface hor hQ.range_torus hQ.isPathConnected_surface
    hQ.flat
  have hg0 : g ≠ 0 := fun h => hgenus (h ▸ hg)
  obtain ⟨Ψ, hP, hΨ⟩ := hQ.coordinates
  have hinj := hQ.isPi1Injective y₀
  have hs : ∀ k, 0 < k → Q.sideStrand y₀ k ∉ (Q.sideIncl y₀ (decide (Odd k))).range :=
    fun k hk => Q.sideStrand_notMem_range_of_isOfType y₀ hg hb (Or.inl hg0) hinj hk
  have hmal1 := hmal (.ofAdd (1, 0)) fun h => by
    simpa using congrArg (fun v => (Multiplicative.toAdd v).1) h
  have htwo : Q.periodHom y₀ (.ofAdd (2, 0)) ≠ 1 := fun h => by
    simpa using congrArg (fun v => (Multiplicative.toAdd v).1) (hper (h.trans (map_one _).symm))
  rcases Q.exists_bandSide_or_freeSide hor hQ.range_torus y₀ hQ.isPathConnected_pieceOne
    hQ.isPathConnected_pieceTwo hQ.flat (T.isEmbedding 0) hP hΨ hQ.parallel_pieceOne hinj hs hmal1
    htwo hgenus with ⟨i, hi, hband, hsec⟩ | h
  · exact Or.inl (Q.nonempty_bandData hor hQ.range_torus y₀ hQ.isPathConnected_pieceOne
      hQ.isPathConnected_pieceTwo hQ.flat (T.isEmbedding 0) hP hΨ hQ.parallel_pieceOne hinj hs
      hmal1 htwo hgenus hi hband hsec)
  · exact Or.inr h

/-- **The bound beside a separating surface.** Let a separating π₁-injective surface that is not
boundary parallel have the slope `±r₁`, and both slopes cyclic fillings.  The distance is at most
one if surfaces that a compression leaves within a piece of a minimal split with no more circles
separate. -/
theorem slopeDistance_le_one_of_surface (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : IsIrreducible M) (T : BoundaryTori M 1)
    (C : Hyperbolic.CompleteStructure ((𝓡∂ 3).interior M)) (hvol : C.volume < ⊤)
    {r₁ r₂ : ℤ × ℤ} (h₁ : IsCoprime r₁.1 r₁.2) (h₂ : IsCoprime r₂.1 r₂.2)
    {W₁ W₂ : Type} [TopologicalSpace W₁] [TopologicalSpace W₂]
    (hW₁ : IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r₁.1 r₁.2) W₁)
    (hW₂ : IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r₂.1 r₂.2) W₂)
    (x₁ : W₁) [IsCyclic (FundamentalGroup W₁ x₁)] (x₂ : W₂) [IsCyclic (FundamentalGroup W₂ x₂)]
    {F : Set M} (hF : TopManifold.IsProperSubmanifold 3 2 F) (hFc : IsConnected F)
    (hne : (F ∩ range (T.torus 0)).Nonempty) (hslope : HasSlope (T.torus 0) r₁.1 r₁.2 F)
    (hFi : IsPi1Injective F) (hFp : ¬ IsBoundaryParallel F) (hFsep : ¬ IsPreconnected Fᶜ)
    (hsep : ∀ (P : Split M) (g : ℕ), range P.torus = TopManifold.boundary 3 M →
      2 * P.num ≤ Nat.card (ConnectedComponents (T.torus 0 ⁻¹' F)) →
      IsPathConnected P.surface → IsPathConnected P.pieceOne → IsPathConnected P.pieceTwo →
      IsPi1Injective P.surface →
      (∀ n ∈ P.surface, n ∉ range P.collar →
        ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
          ∀ y ∈ Φ.source, (y ∈ P.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ P.pieceTwo ↔ (Φ y).2 ≤ 0)) →
      Surface.IsOfType P.surface g (2 * P.num) 0 → (g ≠ 0 ∨ 1 < P.num) → ∀ G : Set M,
      Canon.IsSmoothTwoSidedSurface G → IsConnected G → (G ∩ range (T.torus 0)).Nonempty →
      HasSlope (T.torus 0) r₁.1 r₁.2 G → IsPi1Injective G →
      IsCompressedWithin (T.torus 0) r₁.1 r₁.2 G P.pieceOne (2 * P.num) ∨
        IsCompressedWithin (T.torus 0) r₁.1 r₁.2 G P.pieceTwo (2 * P.num) → ¬ IsPreconnected Gᶜ) :
    slopeDistance r₁ r₂ ≤ 1 := by
  refine slopeDistance_le_one_of_split hM T C hvol h₁ h₂ hW₁ hW₂ hF hFc hne hslope hFi hFp hFsep ?_
  intro G P R Ψ g a b hG hGc _ hGp hGsep htorus hΨ hsurf hRτ hR hsec hbd hcard hpc hpc₁ hpc₂
    hinj hflat hmin hg hper hab hf₁ hf₂
  rcases Nat.eq_zero_or_pos g with rfl | hgpos
  · rcases eq_or_ne P.num 1 with hn | hn
    · exact (_root_.CyclicSurgery.false_of_annulus hM hirr P R Ψ hn hG hGc hGp hGsep htorus hsurf
        hRτ hR hsec hbd hpc hpc₁ hpc₂ hflat hinj hg hper).elim
    · have hn2 : 2 ≤ P.num := by have := P.num_pos; omega
      refine ((P.isSideSetting_of_minimal htorus hΨ hbd hpc hpc₁ hpc₂ hinj hflat hmin
        (hsep P 0 hbd hcard hpc hpc₁ hpc₂ hinj hflat hg (.inr hn2))).false_of_planar hM T C hvol
        hg hn2 hf₁ (isCyclic_filling (range_nonempty _) hW₁ x₁)).elim
  have hset := P.isSideSetting_of_minimal htorus hΨ hbd hpc hpc₁ hpc₂ hinj hflat hmin
    (hsep P g hbd hcard hpc hpc₁ hpc₂ hinj hflat hg (.inl hgpos.ne'))
  have hgenus : ¬ Surface.IsOfType P.surface 0 (2 * P.num) 0 :=
    fun h => hgpos.ne' (hg.genus_eq_of_isOfType h)
  have : PathConnectedSpace P.surface := isPathConnected_iff_pathConnectedSpace.1 hpc
  obtain ⟨x₀⟩ := (inferInstance : Nonempty P.surface)
  refine P.natAbs_le_one_of_sides x₀
    (fun Q => IsSideSetting (T.torus 0) r₁.1 r₁.2 Q ∧ ¬ Surface.IsOfType Q.surface 0 (2 * Q.num) 0)
    (fun Q _ y₀ hQ => ?_)
    (fun Q _ y₀ => Q.nonempty_bandData_two_of_swap y₀)
    (fun Q _ y₀ => Q.nonempty_sideData_two_of_swap y₀)
    (fun Q _ y₀ => Q.capped_le_two_of_swap y₀) hM hirr hbd hab hpc₁ hpc₂ hflat
    (hinj x₀) hgenus (fun Q hQ => ⟨hQ.1.swap, by rw [Q.swap_surface]; exact hQ.2⟩) ⟨hset, hgenus⟩
    hf₁ hf₂ (isCyclic_filling (range_nonempty _) hW₁ x₁)
    (isCyclic_filling (range_nonempty _) hW₂ x₂)
  obtain ⟨Ψ', hΨ', -⟩ := hQ.1.coordinates
  obtain ⟨hper', hmal⟩ := Q.periodHom_malnormal y₀ hM T C hvol Ψ' hΨ'
  exact exists_band_or_side hM T hQ.1 hQ.2 y₀ hper' hmal

/-- **The bound at a boundary slope.** Let a component of an essential system have the slope
`±r₁`, and both slopes cyclic fillings. If the distance is at most one when that component does
not separate, and surfaces that a compression leaves within a piece of a minimal split separate,
the distance is at most one. -/
theorem slopeDistance_le_one_of_sides (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : IsIrreducible M) (T : BoundaryTori M 1)
    (C : Hyperbolic.CompleteStructure ((𝓡∂ 3).interior M)) (hvol : C.volume < ⊤)
    {r₁ r₂ : ℤ × ℤ} (h₁ : IsCoprime r₁.1 r₁.2) (h₂ : IsCoprime r₂.1 r₂.2)
    {W₁ W₂ : Type} [TopologicalSpace W₁] [TopologicalSpace W₂]
    (hW₁ : IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r₁.1 r₁.2) W₁)
    (hW₂ : IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r₂.1 r₂.2) W₂)
    (x₁ : W₁) [IsCyclic (FundamentalGroup W₁ x₁)] (x₂ : W₂) [IsCyclic (FundamentalGroup W₂ x₂)]
    {S : Set M} (hS : IsEssentialSystem S) {p : M} (hp : p ∈ S) (hpT : p ∈ range (T.torus 0))
    (hslope : HasSlope (T.torus 0) r₁.1 r₁.2 (connectedComponentIn S p))
    (hlong : IsPreconnected (connectedComponentIn S p)ᶜ → slopeDistance r₁ r₂ ≤ 1)
    (hsep : ∀ (P : Split M) (g : ℕ), range P.torus = TopManifold.boundary 3 M →
      IsPathConnected P.surface → IsPathConnected P.pieceOne → IsPathConnected P.pieceTwo →
      IsPi1Injective P.surface →
      (∀ n ∈ P.surface, n ∉ range P.collar →
        ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
          ∀ y ∈ Φ.source, (y ∈ P.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ P.pieceTwo ↔ (Φ y).2 ≤ 0)) →
      Surface.IsOfType P.surface g (2 * P.num) 0 → (g ≠ 0 ∨ 1 < P.num) → ∀ G : Set M,
      Canon.IsSmoothTwoSidedSurface G → IsConnected G → (G ∩ range (T.torus 0)).Nonempty →
      HasSlope (T.torus 0) r₁.1 r₁.2 G → IsPi1Injective G →
      IsCompressedWithin (T.torus 0) r₁.1 r₁.2 G P.pieceOne (2 * P.num) ∨
        IsCompressedWithin (T.torus 0) r₁.1 r₁.2 G P.pieceTwo (2 * P.num) → ¬ IsPreconnected Gᶜ) :
    slopeDistance r₁ r₂ ≤ 1 := by
  by_cases hcompl : IsPreconnected (connectedComponentIn S p)ᶜ
  · exact hlong hcompl
  obtain ⟨hprop, -, htwo, hcomp⟩ := hS
  obtain ⟨hinc, -, hpar⟩ := hcomp p hp
  have hconn : IsConnected (connectedComponentIn S p) := isConnected_connectedComponentIn_iff.2 hp
  exact slopeDistance_le_one_of_surface hM hirr T C hvol h₁ h₂ hW₁ hW₂ x₁ x₂
    (hprop.connectedComponentIn p) hconn ⟨p, mem_connectedComponentIn hp, hpT⟩ hslope
    (hinc.toOther (htwo.connectedComponentIn hprop p) hconn).isPi1Injective hpar hcompl
    fun P g hbd _ => hsep P g hbd

end Manifold3.CyclicSurgery

end
