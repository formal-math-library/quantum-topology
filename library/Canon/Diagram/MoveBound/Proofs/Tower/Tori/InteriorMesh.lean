/-
Nested stages in the interior of a polyhedron carry an edge within an explicit length.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Tori.EdgesCarried
import Canon.Lemmas.LowDimensionalTopology.Tower.InnerComplex
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# Meshes in the interior of a polyhedron

A smooth manifold homeomorphic to the interior of a polyhedron of space is diffeomorphic to it, as
smooth structures in dimension three are unique.  So a complex inside the polyhedron is a mesh
without holes in it, and nested stages there that carry no edge have a length bounded by the size
of the polyhedron.

## Main results

* `LowDimensionalTopology.Tower.exists_isMesh_interior`: the mesh around a compact set.
* `LowDimensionalTopology.Tower.exists_lt_edgesCarried`: **the bound for nested stages**.
-/

open Set Function Topology Geometry
open scoped Manifold ContDiff

noncomputable section

namespace LowDimensionalTopology.Tower

open Canon Canon.Chartwise NormalSurfaces.TorusFiniteness

variable {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {t : ℕ} {M : Set (EuclideanSpace ℝ (Fin 3))}

/-- **A mesh of bounded size.**  In a manifold homeomorphic to the interior of a polyhedron of
size `t` a compact set lies in the interior of a mesh with at most `(384 t + 2) ^ 12` faces,
whose image holds each compact set whose frontier it holds. -/
theorem exists_isMesh_interior (hM : IsPolyhedronWith t M) (e : N ≃ₜ interior M) [Nonempty N]
    {C : Set N} (hC : IsCompact C) :
    ∃ (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) (φ : EuclideanSpace ℝ (Fin 3) → N),
      IsMesh K φ ∧ K.faces.ncard ≤ (384 * t + 2) ^ 12 ∧ C ⊆ interior (φ '' K.space) ∧
        ∀ A, IsCompact A → frontier A ⊆ φ '' K.space → A ⊆ φ '' K.space := by
  let O : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) := ⟨interior M, isOpen_interior⟩
  have e' : N ≃ₜ O := e
  obtain ⟨Φ⟩ := Manifold3.munkresWhitehead_nonempty_diffeomorph_proved e'
  let ψ : N → EuclideanSpace ℝ (Fin 3) := fun z => (Φ z : EuclideanSpace ℝ (Fin 3))
  let φ : EuclideanSpace ℝ (Fin 3) → N :=
    extend (Subtype.val : O → _) Φ.symm fun _ => Classical.arbitrary N
  have hφ : ∀ z : O, φ z = Φ.symm z := fun z => Subtype.val_injective.extend_apply _ _ z
  have hψo : IsOpenEmbedding ψ :=
    isOpen_interior.isOpenEmbedding_subtypeVal.comp Φ.toHomeomorph.isOpenEmbedding
  have hψr : range ψ ⊆ interior M := range_subset_iff.2 fun z => (Φ z).2
  have hψφ : ∀ x ∈ interior M, ψ (φ x) = x := fun x hx => by
    show ((Φ (φ x) : O) : EuclideanSpace ℝ (Fin 3)) = x
    rw [hφ ⟨x, hx⟩, Φ.apply_symm_apply]
  have hφψ : ∀ z, φ (ψ z) = z := fun z => by rw [show φ (ψ z) = _ from hφ (Φ z), Φ.symm_apply_apply]
  have hψd : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ ψ :=
    contMDiff_subtype_val.comp Φ.contMDiff
  have hφd : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ φ (interior M) := fun x hx => by
    have h : φ ∘ (Subtype.val : O → _) = Φ.symm := funext hφ
    have h' := Φ.symm.contMDiff (⟨x, hx⟩ : O)
    rw [← h] at h'
    exact (contMDiffAt_subtype_iff.1 h').contMDiffWithinAt
  obtain ⟨K, hKf, hKn, hCK, hKM, hKB⟩ :=
    hM.exists_complex_inside (hC.image hψd.continuous) ((image_subset_range ψ C).trans hψr)
  have himg : φ '' K.space = ψ ⁻¹' K.space := by
    ext z
    exact ⟨fun ⟨x, hx, hxz⟩ => hxz ▸ (mem_preimage.2 ((hψφ x (hKM hx)).symm ▸ hx)),
      fun hz => ⟨ψ z, hz, hφψ z⟩⟩
  refine ⟨K, φ, ⟨hKf, fun x hx y hy h => ?_, ⟨_, isOpen_interior, hKM, hφd⟩, fun s hs x hx w _ h =>
    ?_⟩, hKn, ?_, fun A hA hfr => ?_⟩
  · rw [← hψφ x (hKM hx), h, hψφ y (hKM hy)]
  · have hxM : x ∈ interior M := hKM (K.convexHull_subset_space hs hx)
    have hcomp := mfderiv_comp x (hψd.mdifferentiableAt (by simp) : MDifferentiableAt _ _ ψ (φ x))
      (((hφd x hxM).contMDiffAt (isOpen_interior.mem_nhds hxM)).mdifferentiableAt (by simp))
    have hid : ψ ∘ φ =ᶠ[𝓝 x] id :=
      Filter.eventuallyEq_of_mem (isOpen_interior.mem_nhds hxM) hψφ
    rw [hid.mfderiv_eq, mfderiv_id] at hcomp
    exact (congrFun (congrArg DFunLike.coe hcomp) w).trans
      ((congrArg (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ψ (φ x)) h).trans (map_zero _))
  · rw [himg, ← hψo.isOpenMap.preimage_interior_eq_interior_preimage hψd.continuous]
    exact image_subset_iff.1 hCK
  · rw [himg] at hfr ⊢
    refine image_subset_iff.1 (hKB _ (hA.image hψd.continuous)
      ((image_subset_range ψ A).trans hψr) fun y hy => ?_)
    obtain ⟨z, hz, rfl⟩ := (hA.image hψd.continuous).isClosed.frontier_subset hy
    refine hfr ?_
    rw [← hψo.injective.preimage_image (s := A),
      ← hψo.isOpenMap.preimage_frontier_eq_frontier_preimage hψd.continuous]
    exact hy

/-- **Nested stages are short.**  In a manifold homeomorphic to the interior of a polyhedron of
size `t`, where spheres bound balls, nested stages of length at least `6 (384 t + 2) ^ 36` carry an
edge into the one before it. -/
theorem exists_lt_edgesCarried (hM : IsPolyhedronWith t M) (e : N ≃ₜ interior M)
    (hB : SpheresBoundBalls (univ : Set N)) {h : ℕ → N → ℝ} {n : ℕ}
    (hn : 6 * (384 * t + 2) ^ 36 ≤ n) (hc : IsNestedStages univ h n) : ∃ j < n, EdgesCarried h j := by
  have : Nonempty N := ⟨(hc.isConnected 0 n.zero_le).nonempty.some⟩
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨K, φ, hK, hKn, hCK, hKB⟩ :=
    exists_isMesh_interior hM e (hc.isCompactSide 0 n.zero_le).isCompact
  refine exists_lt_edgesCarried_of_isMesh hB hK hKB (le_trans ?_ hn) hc hCK
  have ht : 0 < t := by
    obtain ⟨s, hs, _, hsM⟩ := id hM
    obtain ⟨i, -⟩ := mem_iUnion.1 (hsM.subset (interior_subset (e (Classical.arbitrary N)).2))
    exact i.pos.trans_le hs
  have ha : 20 ≤ (384 * t + 2) ^ 12 :=
    le_trans (by omega : 20 ≤ 384 * t + 2) (Nat.le_self_pow (by norm_num) _)
  rw [show (36 : ℕ) = 12 * 3 from rfl, pow_mul]
  refine (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left (Nat.add_le_add_right hKn 1) 3)).trans ?_
  generalize (384 * t + 2) ^ 12 = a at ha
  nlinarith [Nat.mul_le_mul_right (a * a) ha, Nat.mul_le_mul_right a ha]

end LowDimensionalTopology.Tower
