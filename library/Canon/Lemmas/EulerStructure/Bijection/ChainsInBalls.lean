/-
One-chains with given boundary which lie in balls.
-/
import Canon.Lemmas.EulerStructure.Correspondence.EmbeddedBall
import Canon.Lemmas.EulerStructure.Correspondence.Carried
import Canon.Lemmas.EulerStructure.EnclosingBall
import Canon.Lemmas.Manifold.ModelTopology

/-!
# One-chains in balls

In a manifold of dimension at least two, finitely many points lie in a set which meets every
component in the interior of an embedded closed ball.  If these points, with coefficients, are the
boundary of a one-chain, they are the boundary of a one-chain of this set.

## Main results

* `AlgebraicTopology.exists_mem_carriedChains_d_eq`: chains are replaced by chains in a subset.
* `EulerVect.exists_balls`: the balls.
* `EulerVect.isPathConnected_of_balls`: their components.
-/

universe u

open Set Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {V : Set X}

/-- **Chains are replaced by chains in a subset.**  If a subset meets every component in a
path-connected set, and contains the points of the boundary of a one-chain, then this boundary is
the boundary of a chain carried by the subset. -/
theorem exists_mem_carriedChains_d_eq (hV : ∀ x ∈ V, IsPathConnected (V ∩ connectedComponent x))
    {m : X → ℤ} (hm : (Function.support m).Finite) (hmV : Function.support m ⊆ V)
    {c : (intChains X).X 1} (hc : ((intChains X).d 1 0).hom c = ∑ᶠ x, m x • pointChain x) :
    ∃ a ∈ carriedChains V 1, ((intChains X).d 1 0).hom a = ((intChains X).d 1 0).hom c := by
  -- a point of the subset in every component which it meets
  have h1 : ∀ κ : ConnectedComponents X, ∃ p : X, ∀ x ∈ V, (x : ConnectedComponents X) = κ →
      p ∈ V ∩ connectedComponent x := fun κ => by
    by_cases h : ∃ y ∈ V, (y : ConnectedComponents X) = κ
    · obtain ⟨y, hy, rfl⟩ := h
      exact ⟨y, fun x _ hx => ⟨hy, ConnectedComponents.coe_eq_coe'.1 hx.symm⟩⟩
    · obtain ⟨y, -⟩ := ConnectedComponents.surjective_coe κ
      exact ⟨y, fun x hx hxκ => (h ⟨x, hx, hxκ⟩).elim⟩
  choose p hp using h1
  have h2 : ∀ x : X, ∃ γ : C(stdSimplex ℝ (Fin 2), X), x ∈ V → range γ ⊆ V ∧
      γ (stdSimplex.vertex 0) = p x ∧ γ (stdSimplex.vertex 1) = x := fun x => by
    by_cases hx : x ∈ V
    · have := isPathConnected_iff_pathConnectedSpace.1 (hV x hx)
      obtain ⟨γ, hγ, h⟩ := exists_simplex_joining (V ∩ connectedComponent x) (hp x x hx rfl)
        ⟨hx, mem_connectedComponent⟩
      exact ⟨γ, fun _ => ⟨hγ.trans inter_subset_left, h⟩⟩
    · exact ⟨ContinuousMap.const _ x, fun h => (hx h).elim⟩
  choose γ hγ using h2
  -- the points of a one-chain are moved to the chosen points
  let Q : (intChains X).X 0 →ₗ[ℤ] (intChains X).X 0 := (simplexChainBasis X 0).constr ℕ fun τ =>
    pointChain (p (τ (stdSimplex.vertex 0)))
  have hQ : ∀ x, Q (pointChain x) = pointChain (p x) := fun x =>
    (congrArg Q (simplexChainBasis_apply _).symm).trans (Module.Basis.constr_basis _ _ _ _)
  have hQd : Q.comp ((intChains X).d 1 0).hom = 0 := simplexChain_linearMap_ext fun σ => by
    have h : (σ (stdSimplex.vertex 1) : ConnectedComponents X) = σ (stdSimplex.vertex 0) :=
      ConnectedComponents.coe_eq_coe'.2 ((isPreconnected_range
        σ.continuous).subset_connectedComponent ⟨_, rfl⟩ ⟨_, rfl⟩)
    rw [LinearMap.comp_apply, d_simplexChain_one, map_sub, hQ, hQ, h, sub_self,
      LinearMap.zero_apply]
  have hsupp : ∀ {i : ℕ} (g : X → (intChains X).X i),
      (Function.support fun x => m x • g x).Finite := fun g =>
    hm.subset fun x hx h => hx (by simp [h])
  have hQc : ∑ᶠ x, m x • pointChain (p x) = 0 := by
    have h := LinearMap.congr_fun hQd c
    rw [LinearMap.comp_apply, hc, map_finsum _ (hsupp _), LinearMap.zero_apply] at h
    rw [← h]
    exact finsum_congr fun x => by rw [map_zsmul, hQ]
  refine ⟨∑ᶠ x, m x • simplexChain (γ x), finsum_induction (· ∈ carriedChains V 1) (zero_mem _)
    (fun _ _ => add_mem) fun x => ?_, ?_⟩
  · by_cases hx : m x = 0
    · rw [hx, zero_smul]
      exact zero_mem _
    · exact zsmul_mem (simplexChain_mem_carriedChains (hγ x (hmV hx)).1) _
  · rw [map_finsum _ (hsupp _), hc, ← sub_zero (∑ᶠ x, m x • pointChain x), ← hQc,
      ← finsum_sub_distrib (hsupp _) (hsupp _)]
    refine finsum_congr fun x => ?_
    by_cases hx : m x = 0
    · simp [hx]
    · obtain ⟨-, h3, h4⟩ := hγ x (hmV hx)
      rw [map_zsmul, d_simplexChain_one, h3, h4, zsmul_sub]

end AlgebraicTopology

namespace EulerVect

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

include I in
/-- The interior of an embedded closed ball of full dimension is connected. -/
theorem isConnected_interior_range {φ : Metric.closedBall (0 : E) 1 → M} (hφ : IsEmbedding φ) :
    IsConnected (interior (range φ)) := by
  obtain ⟨ψ, hψ, hψr⟩ := Manifold.exists_isOpenEmbedding_range_eq_image_ball I hφ
  have h1 : range ψ ⊆ interior (range φ) :=
    interior_maximal (hψr.subset.trans (image_subset_range _ _)) hψ.isOpen_range
  refine ⟨⟨ψ 0, h1 ⟨0, rfl⟩⟩, (isPreconnected_range hψ.continuous).subset_closure h1 ?_⟩
  have h2 : closure {z : Metric.closedBall (0 : E) 1 | ‖(z : E)‖ < 1} = univ := by
    refine eq_univ_of_forall fun z => closure_subtype.2 ?_
    have h3 : Subtype.val '' {z : Metric.closedBall (0 : E) 1 | ‖(z : E)‖ < 1} =
        Metric.ball (0 : E) 1 := by
      ext y
      simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_left, exists_prop,
        mem_ball_zero_iff]
      exact ⟨fun ⟨_, h, _, rfl⟩ => h, fun h => ⟨y, h, by simpa using h.le, rfl⟩⟩
    rw [h3, closure_ball _ one_ne_zero]
    exact z.2
  rw [hψr]
  exact interior_subset.trans ((image_univ.symm.trans (by rw [h2])).subset.trans
    (image_closure_subset_closure_image hφ.continuous))

/-- **The balls.**  Finitely many points of a manifold of dimension at least two lie in a set which
meets every component in the interior of an embedded closed ball. -/
theorem exists_balls (hE : 1 < finrank ℝ E) [T2Space M] [IsManifold I ∞ M] {F : Set M}
    (hF : F.Finite) : ∃ B : Set M, F ⊆ B ∧ ∀ x : M, ∃ φ : Metric.closedBall (0 : E) 1 → M,
      IsEmbedding φ ∧ B ∩ connectedComponent x = interior (range φ) := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
  let r : ConnectedComponents M → M := Function.surjInv ConnectedComponents.surjective_coe
  have hr : ∀ x : M, connectedComponent (r x) = connectedComponent x := fun x =>
    ConnectedComponents.coe_eq_coe.1 (Function.surjInv_eq ConnectedComponents.surjective_coe _)
  choose φ hφ hφF hφC using fun a : ConnectedComponents M => exists_isEmbedding_closedBall hE I
    isOpen_connectedComponent isPreconnected_connectedComponent ⟨r a, mem_connectedComponent⟩
    (hF.subset (inter_subset_left (t := connectedComponent (r a)))) inter_subset_right
  refine ⟨{x | x ∈ interior (range (φ x))}, fun x hx => hφF x ⟨hx, (hr x).symm ▸
    mem_connectedComponent⟩, fun x => ⟨φ x, hφ x, ?_⟩⟩
  ext y
  constructor
  · rintro ⟨hy, hyx⟩
    rwa [mem_ofPred_eq, ConnectedComponents.coe_eq_coe'.2 hyx] at hy
  · intro hy
    have hyx : y ∈ connectedComponent x := hr x ▸ hφC x (interior_subset hy)
    refine ⟨?_, hyx⟩
    rwa [mem_ofPred_eq, ConnectedComponents.coe_eq_coe'.2 hyx]

variable {B : Set M} (hB : ∀ x : M, ∃ φ : Metric.closedBall (0 : E) 1 → M, IsEmbedding φ ∧
  B ∩ connectedComponent x = interior (range φ))

include hB

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A set which meets every component in the interior of an embedded ball is open. -/
theorem isOpen_of_balls [LocallyConnectedSpace M] : IsOpen B := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  obtain ⟨φ, -, hφ⟩ := hB x
  have h1 : IsOpen (B ∩ connectedComponent x) := hφ ▸ isOpen_interior
  exact mem_of_superset (h1.mem_nhds ⟨hx, mem_connectedComponent⟩) inter_subset_left

include I

/-- A set which meets every component in the interior of an embedded ball meets it in a
path-connected set. -/
theorem isPathConnected_of_balls (x : M) : IsPathConnected (B ∩ connectedComponent x) := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
  obtain ⟨φ, hφ, hφB⟩ := hB x
  rw [hφB]
  exact isOpen_interior.isConnected_iff_isPathConnected.1 (isConnected_interior_range I hφ)

/-- The interior points of the manifold in such a set form a path-connected set in every
component. -/
theorem isPathConnected_inter_interior_of_balls [IsManifold I 1 M] (x : M) :
    IsPathConnected (B ∩ I.interior M ∩ connectedComponent x) := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
  have h1 := (isOpen_of_balls hB).inter (isOpen_connectedComponent (x := x))
  have h2 := (isPathConnected_of_balls I hB x).isConnected
  rw [inter_right_comm]
  exact (h1.inter (ModelWithCorners.isOpen_interior one_ne_zero)).isConnected_iff_isPathConnected.1
    ⟨(ModelWithCorners.dense_interior (I := I)).inter_open_nonempty _ h1 h2.nonempty,
      isPreconnected_inter_interior h1 h2.isPreconnected⟩

end EulerVect
