/-
The tower of cuts of hyperbolisation.
-/
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.SurfaceFamily
import Canon.Bridge.Proofs.Manifold3.Pattern.TowerTop
import Canon.Bridge.Proofs.Manifold3.TopSurface.Cases
import Canon.Manifold3.Hyperbolisation.Proofs.Exceptional.Piece
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.MalnormalCusp
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerShape.Ball

/-!
# The tower of cuts of hyperbolisation

A manifold bounded by tori in the two cases of the cut of hyperbolisation has a tower of cuts,
outside the virtually-boundary case and with peripheral free abelian subgroups of rank two, given
the normal surfaces of the tower induction: its first level has the top shape, as some boundary map
is not fibred, and its boundary planes are malnormal.

## Main results

* `Manifold3.Hyperbolisation.isTowerShape_setBoundary`: the shape of the first level.
* `Manifold3.Hyperbolisation.exists_hasCutTower_of_normalSurfaces`: the tower.
-/

noncomputable section

open Set Function Topology
open Canon.Chartwise (SpheresBoundBalls)
open NormalSurfaces.Haken.Hierarchy (IsNonFibredMap)
open NormalSurfaces.TorusUniqueness (IsVirtuallyBoundary)
open scoped Manifold ContDiff

namespace Manifold3.Hyperbolisation

variable {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N]
  [ConnectedSpace N]

variable (hor : Manifold.IsOrientableB (𝓡∂ 3) N) (hirr : IsIrreducible N)
  (htori : HasToroidalBoundary N) (hne : (TopManifold.boundary 3 N).Nonempty)
  (hinj : IsPi1Injective (TopManifold.boundary 3 N))

include hor hirr htori hne hinj

/-- **The shape of the first level**: tori, injective, and a boundary map which is not fibred. -/
theorem isTowerShape_setBoundary (x : N)
    (hcase : (∃ (k : ℕ) (_ : BoundaryTori N k), 3 ≤ k) ∨
      ∀ φ : FundamentalGroup N x →* Multiplicative ℤ, Surjective φ → ¬ φ.ker.FG)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Set E} (e : N ≃ₜ A) :
    IsTowerShape A (setBoundary A) ∅ := by
  have hM := TopManifold.IsTopologicalManifold.ofOther
    (isToralPiece_of_hasToroidalBoundary hor hirr htori hne hinj).isOrientableManifold.1
  have hbd : TopManifold.boundary 3 N = Canon.manifoldBoundary 3 N := hM.boundary_eq_other
  have hi : e '' TopManifold.boundary 3 N = TopManifold.boundary 3 A := TopManifold.image_boundary e
  have houter : outerBoundary A (setBoundary A) = ∅ := by simp [outerBoundary]
  have hpre : (Subtype.val ⁻¹' setBoundary A : Set A) = TopManifold.boundary 3 A :=
    preimage_image_eq _ Subtype.val_injective
  refine ⟨fun z hz => .inl ⟨?_, ?_⟩, ?_, .inr ⟨rfl, rfl, ?_⟩⟩
  · rw [houter, union_empty]
    exact disjoint_empty _
  · obtain ⟨k, τ, -⟩ := exists_boundaryTori htori
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨v, hv, rfl⟩ := hi.symm ▸ hw
    have hv' := hv
    rw [TopManifold.boundary_eq_modelBoundary, ← τ.iUnion_range] at hv'
    obtain ⟨i, hiv⟩ := mem_iUnion.1 hv'
    have hφ : IsEmbedding fun u : Circle × Circle => (e (τ.torus i u) : E) :=
      IsEmbedding.subtypeVal.comp (e.isEmbedding.comp (τ.isEmbedding i))
    refine ⟨hφ.toHomeomorph.trans (Homeomorph.setCongr ?_)⟩
    have hT : range (τ.torus i) ⊆ TopManifold.boundary 3 N := by
      rw [TopManifold.boundary_eq_modelBoundary, ← τ.iUnion_range]
      exact subset_iUnion (fun j => range (τ.torus j)) i
    refine Subset.antisymm ?_ fun a ha => ?_
    · refine (isPreconnected_range hφ.continuous).subset_connectedComponentIn ?_ ?_
      · obtain ⟨u, rfl⟩ := hiv
        exact ⟨u, rfl⟩
      · rintro _ ⟨u, rfl⟩
        exact ⟨_, hi ▸ ⟨_, hT ⟨u, rfl⟩, rfl⟩, rfl⟩
    · have hK : connectedComponentIn (setBoundary A) (e v) ⊆ A :=
        (connectedComponentIn_subset _ _).trans (setBoundary_subset A)
      have hK' : (Subtype.val ⁻¹' connectedComponentIn (setBoundary A) (e v) : Set A) ⊆
          e '' connectedComponentIn (TopManifold.boundary 3 N) v := by
        rw [e.image_connectedComponentIn hv, hi]
        refine IsPreconnected.subset_connectedComponentIn ?_
          (mem_connectedComponentIn (F := setBoundary A) ⟨e v, hi ▸ ⟨v, hv, rfl⟩, rfl⟩) ?_
        · refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
          rw [Subtype.image_preimage_coe, inter_eq_right.2 hK]
          exact isPreconnected_connectedComponentIn
        · exact fun b hb => hpre.subset
            (mem_preimage.2 (connectedComponentIn_subset (setBoundary A) _ hb))
      obtain ⟨w, hw, hwa⟩ := hK' (a := ⟨a, hK ha⟩) ha
      obtain ⟨u, rfl⟩ := τ.connectedComponentIn_subset i hiv hw
      exact ⟨u, congrArg Subtype.val hwa⟩
  · rw [hpre, ← hi]
    exact hinj.image e
  · obtain ⟨f₀, hno, hf₀⟩ := exists_circleMap_isNonFibredMap hor hirr htori hne hinj x hcase
    refine ⟨f₀.comp (e.symm : C(A, N)), ?_, fun f hf => ?_⟩
    · rintro ⟨θ, hθ, hθf⟩
      rw [← hi] at hθ hθf
      refine hno ⟨θ ∘ e, hθ.comp e.continuous.continuousOn fun y hy => ⟨y, hbd ▸ hy, rfl⟩,
        fun y hy => (hθf (e y) ⟨y, hbd ▸ hy, rfl⟩).trans ?_⟩
      exact congrArg f₀ (e.symm_apply_apply y)
    · have h := (hf₀ (f.comp (e : C(N, A))) fun y hy => ?_).comp_homeomorph e.symm
      · rwa [show (f.comp (e : C(N, A))).comp (e.symm : C(A, N)) = f from
          ContinuousMap.ext fun a => congrArg f (e.apply_symm_apply a)] at h
      · exact (hf (hi ▸ ⟨y, hbd ▸ hy, rfl⟩)).trans (congrArg f₀ (e.symm_apply_apply y))

/-- **The tower of cuts**, given the normal surfaces. -/
theorem exists_hasCutTower_of_normalSurfaces
    (hgood : ∀ (P : Type) [TopologicalSpace P] [T2Space P] [SigmaCompactSpace P]
      [ConnectedSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P],
      Canon.ManifoldOrientation (𝓡 3) P → SpheresBoundBalls (univ : Set P) →
      HasNormalSurfaces towerInvariant P)
    (x : N)
    (hperiph : ∀ H : Subgroup (FundamentalGroup N x), Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
      ∃ C ∈ FundamentalGroup.peripheralStructureB 3 N x, ∃ K ∈ C, H ≤ K)
    (hvb : ¬ IsVirtuallyBoundary N)
    (hcase : (∃ (k : ℕ) (_ : BoundaryTori N k), 3 ≤ k) ∨
      ∀ φ : FundamentalGroup N x →* Multiplicative ℤ, Surjective φ → ¬ φ.ker.FG) :
    ∃ m : Pattern.Marking N, m.cusp = TopManifold.boundary 3 N ∧ m.sides = ∅ ∧
      Pattern.HasCutTower N m :=
  exists_hasCutTower_of_inputs hgood isBallProperty_towerInvariant
    (isToralPiece_of_hasToroidalBoundary hor hirr htori hne hinj).isOrientableManifold hirr hne
    fun _ _ _ _ _ _ e => ⟨isTowerShape_setBoundary hor hirr htori hne hinj x hcase e,
      isMalnormalCusp_setBoundary hor hirr htori hne hinj x hperiph hvb e⟩

end Manifold3.Hyperbolisation

end
