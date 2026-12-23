/-
The end of a hierarchy of sides: balls with one suture each.
-/
import Canon.Bridge.Proofs.Sutured.BallsEndpoint
import Canon.Bridge.Proofs.Sutured.PieceBridge.OfSideBalanced
import Canon.Manifold3.ThurstonNorm.Proofs.SmoothUpgrade
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.BallPiece

/-!
# Sides made of balls

When the components of the edge of a side are spheres with one suture each and spheres in the
open side bound balls, every component of a balanced copy of the side is a closed ball, up to a
diffeomorphism, with one annulus.  So the copy has a diagram without circles, which is admissible.

## Main results

* `Sutured.SuturedManifold.IsSideCopy.exists_diagram_without_circles_of_balls`
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Sutured.SuturedManifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o}
  {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o₀ : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ} {e : M → N}

namespace IsSideCopy

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- A three-manifold with boundary is locally connected. -/
theorem locallyConnectedSpace_source : LocallyConnectedSpace M := by
  have hcv : Convex ℝ {v : EuclideanSpace ℝ (Fin 3) | 0 ≤ v 0} :=
    convex_halfSpace_ge (f := fun v : EuclideanSpace ℝ (Fin 3) => v 0)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
  have : LocallyPathConnectedSpace {v : EuclideanSpace ℝ (Fin 3) | 0 ≤ v 0} :=
    hcv.locallyPathConnectedSpace
  have : LocallyConnectedSpace (EuclideanHalfSpace 3) :=
    inferInstanceAs (LocallyConnectedSpace {v : EuclideanSpace ℝ (Fin 3) | 0 ≤ v 0})
  exact ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M

omit [T2Space N] [SigmaCompactSpace N] in
/-- A component of the source is sent onto a component of the side. -/
theorem image_connectedComponent (hc : γ.IsSideCopy o₀ h s e) (x : M) :
    e '' connectedComponent x = connectedComponentIn {y | 0 ≤ h y} (e x) := by
  have hx : e x ∈ {y : N | 0 ≤ h y} := hc.range_eq.subset (mem_range_self x)
  refine ((isPreconnected_connectedComponent.image e hc.contMDiff.continuous.continuousOn
    ).subset_connectedComponentIn (mem_image_of_mem e mem_connectedComponent)
    ((image_subset_range _ _).trans hc.range_eq.subset)).antisymm fun y hy => ?_
  obtain ⟨w, rfl⟩ := hc.range_eq.superset (connectedComponentIn_subset _ _ hy)
  have hpre : IsPreconnected (e ⁻¹' connectedComponentIn {y | 0 ≤ h y} (e x)) := by
    rw [← hc.isEmbedding.isInducing.isPreconnected_image, image_preimage_eq_of_subset
      ((connectedComponentIn_subset _ _).trans hc.range_eq.superset)]
    exact isPreconnected_connectedComponentIn
  exact mem_image_of_mem e
    (hpre.subset_connectedComponent (mem_connectedComponentIn hx) hy)

/-- Near a sphere of the edge a copy is a closed ball, up to a diffeomorphism. -/
theorem exists_ball_component (hc : γ.IsSideCopy o₀ h s e)
    (hh : Canon.Chartwise.IsCompactSide h)
    (hb : Canon.Chartwise.SpheresBoundBalls {y | 0 < h y}) {x : M}
    (hx : x ∈ (𝓡∂ 3).boundary M)
    (hsph : Nonempty (connectedComponentIn {y | h y = 0} (e x) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∃ ι : Manifold.ClosedBall 3 → M, IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ ι ∧ Injective ι ∧
      range ι = connectedComponent x := by
  have := locallyConnectedSpace_source (M := M)
  have hx0 : h (e x) = 0 := hc.image_boundary.subset (mem_image_of_mem e hx)
  obtain ⟨φ⟩ := hh.nonempty_homeomorph_closedBall hb hx0 hsph
  let U : TopologicalSpace.Opens M := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have : CompactSpace U := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  let ψ : U ≃ₜ Manifold.ClosedBall 3 := (hc.isEmbedding.homeomorphImage (U : Set M)).trans
    ((Homeomorph.setCongr (hc.image_connectedComponent x)).trans φ)
  obtain ⟨d, -⟩ := Manifold3.exists_diffeomorph_homotopic ψ.symm
  refine ⟨fun p => d p, fun p => IsLocalDiffeomorphAt.comp (𝓡∂ 3) M (d.isLocalDiffeomorph p)
    (Manifold.isLocalDiffeomorph_subtype_val U (d p)),
    Subtype.val_injective.comp d.injective, ?_⟩
  exact (range_comp (Subtype.val : U → M) d).trans
    (by rw [EquivLike.range_eq_univ, image_univ, Subtype.range_val]; rfl)

/-- **The end of the hierarchy.**  A balanced copy of a side in whose open part spheres bound
balls, with spheres as components of the edge and a connected set of sutures in each, has an
admissible diagram without circles. -/
theorem exists_diagram_without_circles_of_balls (hc : γ.IsSideCopy o₀ h s e) (hγ : γ.IsBalanced)
    (hh : Canon.Chartwise.IsCompactSide h)
    (hb : Canon.Chartwise.SpheresBoundBalls {y | 0 < h y})
    (hsph : ∀ y, h y = 0 → Nonempty (connectedComponentIn {x | h x = 0} y ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hsut : ∀ y, h y = 0 →
      IsPreconnected (connectedComponentIn {x | h x = 0} y ∩ {x | s x = 0})) :
    ∃ D : BalancedDiagram γ, D.size = 0 ∧ D.IsAdmissible := by
  have hbd : ∀ i (p : Circle × ℝ), γ.collar i p ∈ (𝓡∂ 3).boundary M := fun i p =>
    γ.collar_subset i (mem_range_self p)
  choose ι hιl hιi hιr using fun i : Fin γ.numAnnuli =>
    hc.exists_ball_component hh hb (hbd i (1, 0))
      (hsph _ (hc.image_boundary.subset (mem_image_of_mem e (hbd i (1, 0)))))
  have hline : ∀ i, range (γ.collar i) ⊆ range (ι i) := fun i => by
    rw [hιr i]
    exact (isPreconnected_range (γ.collar i).contMDiff.continuous).subset_connectedComponent
      (mem_range_self (1, 0))
  -- the edge in one ball is one component of the edge
  have hsame : ∀ i j, γ.suture j 1 ∈ range (ι i) →
      e (γ.suture j 1) ∈ connectedComponentIn {y | h y = 0} (e (γ.suture i 1)) := by
    intro i j hj
    have hS : IsPreconnected {p : Manifold.ClosedBall 3 | ‖p.val‖ = 1} := by
      refine (Manifold.ClosedBall.isEmbedding_val (n := 3)).isInducing.isPreconnected_image.1 ?_
      rw [show Manifold.ClosedBall.val '' {p : Manifold.ClosedBall 3 | ‖p.val‖ = 1} =
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 from ext fun v =>
        ⟨fun ⟨p, hp, hv⟩ => by rw [← hv, mem_sphere_zero_iff_norm]; exact hp,
          fun hv => ⟨Manifold.ClosedBall.mk v (mem_sphere_zero_iff_norm.1 hv).le,
            mem_sphere_zero_iff_norm.1 hv, rfl⟩⟩]
      exact isPreconnected_sphere (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1
    have hmem : ∀ q ∈ range (ι i), q ∈ (𝓡∂ 3).boundary M →
        e q ∈ (e ∘ ι i) '' {p : Manifold.ClosedBall 3 | ‖p.val‖ = 1} := by
      rintro _ ⟨p, rfl⟩ hp
      refine ⟨p, ?_, rfl⟩
      have hp' : p ∈ ι i ⁻¹' (𝓡∂ 3).boundary M := hp
      rw [(hιl i).preimage_boundary (by simp), Manifold.ClosedBall.boundary_eq] at hp'
      exact hp'
    refine (hS.image (e ∘ ι i) (hc.contMDiff.continuous.comp
      (hιl i).contMDiff.continuous).continuousOn).subset_connectedComponentIn
      (hmem _ (hline i (mem_range_self _)) (hbd i (1, 0))) ?_ (hmem _ hj (hbd j (1, 0)))
    rintro _ ⟨p, hp, rfl⟩
    refine hc.image_boundary.subset (mem_image_of_mem e ?_)
    have hp' : p ∈ ι i ⁻¹' (𝓡∂ 3).boundary M := by
      rw [(hιl i).preimage_boundary (by simp), Manifold.ClosedBall.boundary_eq]
      exact hp
    exact hp'
  -- so there is one annulus in each ball
  have hone : ∀ i j, γ.suture j 1 ∈ range (ι i) → j = i := by
    intro i j hj
    have hb₀ : ∀ k, h (e (γ.suture k 1)) = 0 := fun k =>
      hc.image_boundary.subset (mem_image_of_mem e (hbd k (1, 0)))
    let Z := connectedComponentIn {y | h y = 0} (e (γ.suture i 1)) ∩ {y | s y = 0}
    have hz : ∀ k z, s (e (γ.suture k z)) = 0 := fun k z =>
      le_antisymm ((hc.sign_collar_iff k z 0).2.2 le_rfl) ((hc.sign_collar_iff k z 0).1.2 le_rfl)
    let C : Fin γ.numAnnuli → Set N := fun k => range fun z => e (γ.suture k z)
    have hCc : ∀ k, IsClosed (C k) := fun k => (isCompact_range (hc.contMDiff.continuous.comp
      ((γ.collar k).contMDiff.continuous.comp
        (continuous_id.prodMk continuous_const)))).isClosed
    have hZ : Z ⊆ C i ∪ ⋃ k ∈ ({i}ᶜ : Set (Fin γ.numAnnuli)), C k := by
      rintro y ⟨hy, hys⟩
      obtain ⟨w, hw, rfl⟩ := hc.image_boundary.symm.subset (connectedComponentIn_subset _ _ hy)
      obtain ⟨k, ⟨z, t⟩, -, rfl⟩ := mem_iUnion.1 (hc.mem_annuli_of_sign_eq_zero hw hys)
      obtain rfl : t = 0 :=
        le_antisymm ((hc.sign_collar_iff k z t).2.1 (le_of_eq hys))
          ((hc.sign_collar_iff k z t).1.1 (le_of_eq hys.symm))
      rcases eq_or_ne k i with rfl | hki
      · exact Or.inl ⟨z, rfl⟩
      · exact Or.inr (mem_biUnion hki ⟨z, rfl⟩)
    by_contra hne
    obtain ⟨y, -, hyi, hyk⟩ := isPreconnected_closed_iff.1 (hsut _ (hb₀ i)) (C i)
      (⋃ k ∈ ({i}ᶜ : Set (Fin γ.numAnnuli)), C k) (hCc i)
      ((toFinite _).isClosed_biUnion fun k _ => hCc k) hZ
      ⟨_, ⟨mem_connectedComponentIn (hb₀ i), hz i 1⟩, ⟨1, rfl⟩⟩
      ⟨_, ⟨hsame i j hj, hz j 1⟩, mem_biUnion hne ⟨1, rfl⟩⟩
    obtain ⟨z, rfl⟩ := hyi
    obtain ⟨k, hk, z', hz'⟩ := mem_iUnion₂.1 hyk
    exact disjoint_left.1 (γ.collar_disjoint hk) ⟨(z', 0), rfl⟩
      ⟨(z, 0), (hc.isEmbedding.injective hz').symm⟩
  refine Sutured.exists_diagram_without_circles_of_balls γ hγ hc.tori_eq ι hιl hιi
    (fun i j hij => ?_) (fun q => ?_) hline
  · show Disjoint (range (ι i)) (range (ι j))
    rw [hιr i, hιr j]
    refine connectedComponent_disjoint fun he => hij ?_
    exact (hone i j (by rw [hιr i, he]; exact mem_connectedComponent)).symm
  · obtain ⟨w, hw, hwb⟩ := hγ.1 q
    obtain ⟨w', hw', hwA⟩ := hγ.2.2 w hwb
    obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 hwA
    refine ⟨i, ?_⟩
    have hqi : γ.collar i p ∈ connectedComponent q := by
      rw [connectedComponent_eq hw]
      exact (isPreconnected_connectedComponentIn (F := (𝓡∂ 3).boundary M)).subset_connectedComponent
        (mem_connectedComponentIn hwb) hw'
    have hi' : γ.collar i p ∈ connectedComponent (γ.collar i (1, 0)) :=
      hιr i ▸ hline i (mem_range_self p)
    rw [hιr i, connectedComponent_eq hi', ← connectedComponent_eq hqi]
    exact mem_connectedComponent

end IsSideCopy

end Sutured.SuturedManifold

end
