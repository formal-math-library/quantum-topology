/-
A bounded minimal geometric family of tori in a polyhedral manifold with toral frontier.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Tori.Minimal
import Canon.Diagram.MoveBound.Proofs.Tower.Tori.Recursion
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.BoundaryBands

/-!
# Bounded minimal geometric families of tori

In a polyhedral manifold with toral frontier the empty family is geometric when the manifold is
geometrically atoroidal.  Otherwise the boundary is incompressible and the manifold is reached by a
chain of no step, so the recursion gives a bounded geometric family, and a minimal subfamily of it
is bounded.

## Main results

* `LowDimensionalTopology.Tower.exists_chain_start`: the manifold as a piece.
* `LowDimensionalTopology.Tower.exists_minimal_tori`: **the bounded minimal family**.
-/

open Set Topology TopManifold Diagram
open scoped Manifold ContDiff

noncomputable section

namespace LowDimensionalTopology.Tower

open Manifold3.GeometricDecompositionReduction (IsGeometricFamily)
open NormalSurfaces.TorusUniqueness (IsToralPiece IsGeomAtoroidal IsInnerTorus BandFamily)

/-- The height of the tower fits below `(t + 10) ^ 108`. -/
theorem chainHeight_le {t c : ℕ} (ht : 0 < t) (hc : c ≤ 100) :
    (c + 12) * (6 * (384 * t + 2) ^ 36) + 7 ≤ (t + 10) ^ 108 := by
  have h9 : (386 * t) ^ 9 ≤ (t + 10) ^ 26 := by
    rw [add_pow]
    refine le_trans ?_ (Finset.single_le_sum (f := fun m => t ^ m * 10 ^ (26 - m) * Nat.choose 26 m)
      (fun _ _ => Nat.zero_le _) (show 9 ∈ Finset.range (26 + 1) by simp))
    rw [mul_pow, mul_comm (386 ^ 9), mul_assoc (t ^ 9)]
    exact Nat.mul_le_mul_left _ (by decide)
  have h36 : (384 * t + 2) ^ 36 ≤ (t + 10) ^ 104 := by
    refine (Nat.pow_le_pow_left (show 384 * t + 2 ≤ 386 * t by omega) 36).trans ?_
    rw [show (36 : ℕ) = 9 * 4 from rfl, pow_mul, show (104 : ℕ) = 26 * 4 from rfl, pow_mul]
    exact Nat.pow_le_pow_left h9 4
  have hpos : 1 ≤ (t + 10) ^ 104 := Nat.one_le_pow _ _ (by omega)
  have h4 : 700 ≤ (t + 10) ^ 4 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 10 ≤ t + 10 by omega) 4)
  rw [show (108 : ℕ) = 4 + 104 from rfl, pow_add]
  calc (c + 12) * (6 * (384 * t + 2) ^ 36) + 7
      ≤ 672 * (t + 10) ^ 104 + 7 * (t + 10) ^ 104 := by
        refine Nat.add_le_add ?_ (by omega)
        rw [show 672 * (t + 10) ^ 104 = 112 * (6 * (t + 10) ^ 104) by ring]
        exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 6 h36)
    _ ≤ 700 * (t + 10) ^ 104 := by omega
    _ ≤ (t + 10) ^ 4 * (t + 10) ^ 104 := Nat.mul_le_mul_right _ h4

/-- The closure of the only component of a connected set in space. -/
theorem closure_component_empty {M : Set (EuclideanSpace ℝ (Fin 3))} (hc : IsClosed M)
    (hconn : IsConnected M) (x : M) :
    M = closure (Subtype.val '' connectedComponentIn (⋃₀ (∅ : Set (Set M)))ᶜ x) := by
  have : ConnectedSpace M := isConnected_iff_connectedSpace.1 hconn
  rw [sUnion_empty, compl_empty, connectedComponentIn_univ,
    PreconnectedSpace.connectedComponent_eq_univ, image_univ, Subtype.range_coe, hc.closure_eq]

variable {M : Set (EuclideanSpace ℝ (Fin 3))} [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- **The start.**  A manifold that is not geometrically atoroidal is a toral piece and
homeomorphic to a piece reached by a chain of no step. -/
theorem exists_chain_start (hc : IsCompact M) (hconn : IsConnected M)
    (hor : Canon.IsOrientableManifold 3 M) (hirr : Canon.IsIrreducible M)
    (hbd : ∀ x ∈ Canon.manifoldBoundary 3 M,
      Nonempty (connectedComponentIn (Canon.manifoldBoundary 3 M) x ≃ₜ Circle × Circle))
    (hbne : (Canon.manifoldBoundary 3 M).Nonempty) (hg : ¬ IsGeomAtoroidal M) :
    IsToralPiece M ∧
      ∃ (S : BandFamily M) (y : M), S.HasStepChain y 0 ∧ Nonempty (M ≃ₜ S.piece y) := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 hc
  have : ConnectedSpace M := isConnected_iff_connectedSpace.1 hconn
  -- an injective torus
  obtain ⟨F, hF⟩ : ∃ F : Set M, IsInnerTorus F :=
    by_contra fun h => hg fun F hF => absurd ⟨F, hF⟩ h
  obtain ⟨⟨c, hce, -, hcF⟩, hFi⟩ := hF
  have hem : IsEmbedding fun k : Circle × Circle => c (k, 0) :=
    hce.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
  let j : C(Circle × Circle, M) := ⟨fun k => c (k, 0), hem.continuous⟩
  have hj : ∀ p, Function.Injective (FundamentalGroup.map j p) :=
    NormalSurfaces.TorusUniqueness.injective_map_of_isPi1Injective_range hem (hcF.symm ▸ hFi)
  refine ⟨⟨inferInstance, inferInstance, hor, hirr, hbne, hbd,
    NormalSurfaces.TorusUniqueness.isPi1Injective_manifoldBoundary hirr hbd j hj⟩, ?_⟩
  obtain ⟨S, hn, hS, φ, hφ⟩ :=
    NormalSurfaces.TorusUniqueness.exists_boundaryBands hirr hbd j hj
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  have hy : (φ x₀ : M) ∈ S.cut := (φ x₀).2
  refine ⟨S, φ x₀, .start (hn (by rwa [← Canon.manifoldBoundary_eq_boundary])) hy (hS _ hy), ?_⟩
  have hrange : Subtype.val '' range φ = S.piece (φ x₀) := by
    refine Subset.antisymm (((isPreconnected_range φ.continuous).image _
      continuous_subtype_val.continuousOn).subset_connectedComponentIn
        ⟨φ x₀, mem_range_self x₀, rfl⟩ (Subtype.coe_image_subset _ _)) ?_
    show connectedComponentIn S.cut (φ x₀ : M) ⊆ _
    rw [connectedComponentIn_eq_image hy]
    exact image_mono (IsClopen.connectedComponent_subset
      ⟨(isCompact_range φ.continuous).isClosed, hφ.isOpen_range⟩ (mem_range_self x₀))
  exact ⟨hφ.isEmbedding.toHomeomorph.trans
    ((IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr hrange))⟩

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- **Bounded minimal geometric families.**  A polyhedral manifold of size `t` with toral frontier
has a minimal geometric family whose tori and closed pieces are bounded in `t`, given bounded
inner tori in its pieces. -/
theorem exists_minimal_tori {c : ℕ} (hc : c ≤ 100) (hstep : HasBoundedTori c) (t : ℕ)
    (M : Set (EuclideanSpace ℝ (Fin 3))) (hM : IsPolyhedronWith t M) (hconn : IsConnected M)
    (hman : IsTopologicalManifold 3 M) (hirr : Manifold3.IsIrreducible M)
    (htor : ∀ x ∈ frontier M, Nonempty (connectedComponentIn (frontier M) x ≃ₜ Circle × Circle)) :
    let B := iteratedExp ((t + 10) ^ 108) (t + 10)
    ∃ 𝒯 : Set (Set M), Minimal IsGeometricFamily 𝒯 ∧ 𝒯.ncard ≤ B ∧
      (∀ T ∈ 𝒯, IsPolyhedronWith B (Subtype.val '' T)) ∧
      ∀ x ∉ ⋃₀ 𝒯,
        IsPolyhedronWith B (closure (Subtype.val '' connectedComponentIn (⋃₀ 𝒯)ᶜ x)) := by
  intro B
  have hMc := hM.isCompact
  obtain ⟨x₀⟩ := hconn.nonempty.to_subtype
  have ht : 0 < t := by
    obtain ⟨s, hs, _, hsM⟩ := id hM
    obtain ⟨i, -⟩ := mem_iUnion.1 (hsM.subset x₀.2)
    exact i.pos.trans_le hs
  obtain ⟨cs, hcs⟩ := Manifold3.exists_smoothStructure_halfSpace hman
  let := cs
  have : CompactSpace M := isCompact_iff_compactSpace.1 hMc
  have : ConnectedSpace M := isConnected_iff_connectedSpace.1 hconn
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hor := isOrientableManifold_of_isClosed hMc.isClosed hman
  have horB : Manifold.IsOrientableB (𝓡∂ 3) M :=
    Bridge.isOrientableB_halfSpace_of_isOrientableManifold hor
  have hirr' : Canon.IsIrreducible M := hirr.toOther hman
  have hbd : ∀ x ∈ Canon.manifoldBoundary 3 M,
      Nonempty (connectedComponentIn (Canon.manifoldBoundary 3 M) x ≃ₜ Circle × Circle) := by
    have himg : Subtype.val '' Canon.manifoldBoundary 3 M = frontier M :=
      Canon.image_manifoldBoundary_eq_frontier finrank_euclideanSpace_fin hMc.isClosed
    intro x hx
    obtain ⟨τ⟩ := htor x (himg.subset (mem_image_of_mem _ hx))
    refine ⟨(IsEmbedding.subtypeVal.homeomorphImage _).trans ((Homeomorph.setCongr ?_).trans τ)⟩
    rw [Manifold3.image_connectedComponentIn_of_isEmbedding IsEmbedding.subtypeVal hx, himg]
  have hbne : (Canon.manifoldBoundary 3 M).Nonempty := by
    obtain ⟨z, hz⟩ : (frontier M).Nonempty :=
      nonempty_frontier_iff.2 ⟨hconn.nonempty, fun h => noncompact_univ _ (h ▸ hMc)⟩
    exact ⟨⟨z, hMc.isClosed.frontier_subset hz⟩, hman.boundary_eq_other.subset
      ((mem_boundary_iff_mem_frontier hMc.isClosed hman _).2 hz)⟩
  by_cases hg : IsGeomAtoroidal M
  · -- no torus is needed
    have hem : IsTorusFamily (∅ : Set (Set M)) := ⟨finite_empty, pairwiseDisjoint_empty, by simp⟩
    have hgeo : IsGeometricFamily (∅ : Set (Set M)) := ⟨finite_empty, pairwiseDisjoint_empty,
      by simp, fun x hx => isGeometricAt_of_closedPiece hMc hconn hman hirr htor hem hx
        (closure_component_empty hMc.isClosed hconn x)
        (seifert_or_finiteVolume_of_tori hor hirr' hbd hbne hg)⟩
    refine ⟨∅, ⟨hgeo, fun _ _ _ => empty_subset _⟩, by simp, by simp, fun x _ => ?_⟩
    rw [← closure_component_empty hMc.isClosed hconn x]
    exact hM.mono (le_trans (by omega) (self_le_iteratedExp _ _))
  -- the recursion
  obtain ⟨hMtoral, S, y, hch, he⟩ := exists_chain_start hMc hconn hor hirr' hbd hbne hg
  set N := 6 * (384 * t + 2) ^ 36
  obtain ⟨𝒲, hW, -, hWT, hWcard, hWP⟩ := exists_refinedFamily hstep hMc hconn hirr htor (N := N)
    (fun S' y' n' h s hs => h.lt_of_step horB hirr
      (by rwa [← Canon.manifoldBoundary_eq_boundary]) s hs hM hman (Homeomorph.refl M))
    N t 0 ∅ x₀ M S y (by omega) ⟨finite_empty, pairwiseDisjoint_empty, by simp⟩ (by simp)
    (closure_component_empty hMc.isClosed hconn x₀) hM hMtoral hch he
  set h := (c + 12) * N + 2
  set R := iteratedExp h (t + 10)
  have hall : ∀ z : M, z ∈ connectedComponentIn (⋃₀ (∅ : Set (Set M)))ᶜ x₀ := fun z => by
    rw [sUnion_empty, compl_empty, connectedComponentIn_univ,
      PreconnectedSpace.connectedComponent_eq_univ]
    exact mem_univ z
  simp only [sdiff_empty] at hWT hWcard
  have hgeo : IsGeometricFamily 𝒲 :=
    ⟨hW.1, hW.2.1, hW.2.2, fun z hz => (hWP z (hall z) hz).1⟩
  obtain ⟨l, p, hl, hp, hcover, -⟩ := exists_closed_pieces hMc hconn hman hgeo
  obtain ⟨𝒯, h𝒯W, h𝒯, hpieces⟩ := exists_minimal_subfamily hman hgeo
    (fun i => closure (connectedComponentIn (⋃₀ 𝒲)ᶜ (p i))) (B := R)
    (fun i => closure_val_image hMc.isClosed _ ▸ (hWP _ (hall _) (hp i)).2) fun x hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover.subset x.2)
      rw [closure_val_image hMc.isClosed] at hi
      obtain ⟨w, hw, hwx⟩ := hi
      exact ⟨i, by rw [connectedComponentIn_eq_of_mem_closure (hp i) (Subtype.ext hwx ▸ hw) hx]⟩
  -- the sizes
  have hy : 0 < t + 10 := by omega
  have hheight : (c + 12) * N + 7 ≤ (t + 10) ^ 108 := chainHeight_le ht hc
  have hRB : R ≤ B := iteratedExp_le_iteratedExp
    (by omega) le_rfl
  have hlB : l * R ≤ B := by
    have h2 : 2 ≤ R := le_trans (by omega) (self_le_iteratedExp _ _)
    have h3 : 2 * R + 1 ≤ iteratedExp (h + 3) (t + 10) :=
      iteratedExp_linear_le hy h2 le_rfl (by omega)
    have hcard : l ≤ 2 * R + 1 := hl.trans (by omega)
    exact (iteratedExp_mul_le hy (hcard.trans h3)
      (iteratedExp_le_iteratedExp (by omega) le_rfl)).trans
        (iteratedExp_le_iteratedExp (by omega) le_rfl)
  refine ⟨𝒯, h𝒯, ((ncard_le_ncard h𝒯W hW.1).trans hWcard).trans hRB,
    fun T hT => (hWT T (h𝒯W hT)).2.mono hRB, fun x _ => ?_⟩
  rw [closure_val_image hMc.isClosed]
  exact (hpieces x).mono hlB

end LowDimensionalTopology.Tower

end
