/-
Turning a triangulated sphere upright.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.LevelSphere
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Standard
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.GroupTheory.CosetCover

/-!
# Upright position

Some rotation puts finitely many points at different heights, and a rotation changes neither being
a standard sphere nor being a triangulated sphere.

## Main statements

* `LowDimensionalTopology.Tower.exists_isometry_injOn_height`.
* `LowDimensionalTopology.Tower.IsStandardSphere.of_linearIsometry`.
* `LowDimensionalTopology.Tower.nonempty_homeomorph_triangles`.
-/

open Set Metric Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A linear isometry after which finitely many given points have different heights. -/
theorem exists_isometry_injOn_height (s : Finset Space3) :
    ∃ L : Space3 ≃ₗᵢ[ℝ] Space3, InjOn (fun x : Space3 => L x 2) (s : Set Space3) := by
  classical
  -- a direction orthogonal to no difference
  set P : Finset (Subspace ℝ Space3) := (s.offDiag).image fun p =>
    LinearMap.ker (innerₛₗ ℝ (p.1 - p.2))
  have hP : (⊤ : Subspace ℝ Space3) ∉ P := by
    simp only [P, Finset.mem_image, Finset.mem_offDiag, not_exists, not_and]
    rintro ⟨x, y⟩ ⟨-, -, hxy⟩ h
    have h0 : x - y ∈ LinearMap.ker (innerₛₗ ℝ (x - y)) := h ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, innerₛₗ_apply_apply] at h0
    exact hxy (sub_eq_zero.1 (inner_self_eq_zero.1 h0))
  obtain ⟨w, hw⟩ := (ne_univ_iff_exists_notMem _).1 (Subspace.biUnion_ne_univ_of_top_notMem
    (s := insert ⊥ P) (by simp [hP]))
  simp only [mem_iUnion, exists_prop, not_exists, not_and, Finset.mem_insert,
    forall_eq_or_imp] at hw
  have hw0 : w ≠ 0 := fun h => hw.1 (by simp [h])
  set u := ‖w‖⁻¹ • w with hu
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
    (E := Space3) (ι := Fin 3) (by simp) (v := fun _ => u) (s := {2}) (by
      refine ⟨fun i => ?_, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
      simp [domRestrict, hu, norm_smul, hw0])
  refine ⟨b.repr, fun x hx y hy h => ?_⟩
  by_contra hxy
  refine hw.2 _ (Finset.mem_image.2 ⟨(x, y), Finset.mem_offDiag.2 ⟨hx, hy, hxy⟩, rfl⟩) ?_
  have h' : inner ℝ (b 2) (x - y) = (0 : ℝ) := by
    rw [inner_sub_right, ← b.repr_apply_apply, ← b.repr_apply_apply, sub_eq_zero]
    exact h
  rw [hb 2 (mem_singleton _), hu, real_inner_smul_left, mul_eq_zero] at h'
  rw [SetLike.mem_coe, LinearMap.mem_ker, innerₛₗ_apply_apply, real_inner_comm]
  exact h'.resolve_left (by simp [hw0])

/-- A set that an isometry carries onto a standard sphere is standard. -/
theorem IsStandardSphere.of_linearIsometry {K : ℕ} {S : Set Space3} (L : Space3 ≃ₗᵢ[ℝ] Space3)
    (h : IsStandardSphere K (L '' S)) : IsStandardSphere K S := by
  obtain ⟨g, b, hg, hgb, hS⟩ := h
  set A := L.symm.toLinearEquiv.toAffineEquiv with hA
  let c : AffineBasis (Fin 4) ℝ Space3 := ⟨A ∘ b, b.ind.map' A.toAffineMap A.injective, by
    rw [range_comp]
    exact (AffineEquiv.span_eq_top_iff A).1 b.tot⟩
  refine ⟨(L.toHomeomorph.trans g).trans L.symm.toHomeomorph, c, ?_, ?_, ?_⟩
  · have h₁ : HasPieces 1 L.symm := hasPieces_one L.symm.toLinearEquiv.toLinearMap.toAffineMap
    have h₂ : HasPieces 1 L := hasPieces_one L.toLinearEquiv.toLinearMap.toAffineMap
    have := h₁.comp (hg.comp h₂)
    rw [one_mul, mul_one] at this
    exact this
  · refine (L.symm.isometry.lipschitz.isBounded_image hgb).subset fun x hx => ⟨L x, ?_, by simp⟩
    intro h
    exact hx (by simp [h])
  · have hrange : range c = L.symm '' range b := by
      rw [← range_comp]
      rfl
    rw [hrange, show L.symm '' range b = L.symm.toLinearEquiv.toLinearMap '' range b from rfl,
      ← LinearMap.image_convexHull,
      show L.symm.toLinearEquiv.toLinearMap '' convexHull ℝ (range b) =
        L.symm.toHomeomorph '' convexHull ℝ (range b) from rfl,
      ← Homeomorph.image_frontier, ← hS, image_image, image_image]
    rfl

/-- The union of the triangles of a realised closed connected surface of Euler characteristic two
is a sphere. -/
theorem nonempty_homeomorph_triangles {T : Finset (Finset Space3)}
    (hind : ∀ t ∈ T, AffineIndependent ℝ ((↑) : t → Space3))
    (hint : ∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (s : Set Space3) ∩ convexHull ℝ (t : Set Space3) ⊆
      convexHull ℝ ((s : Set Space3) ∩ t))
    (hS : IsSurface T) (hb : boundary T = ∅) (hc : Canon.TriangleSurface.IsConnected T)
    (hchi : eulerChar T = 2) :
    Nonempty (↥(⋃ t ∈ T, convexHull ℝ (t : Set Space3)) ≃ₜ sphere (0 : Space3) 1) := by
  classical
  obtain ⟨j, hj⟩ := Canon.Ends.exists_bijOn_plSphere_of_realised (g := id) hS hb hc hchi
    (fun t ht => hind t ht) fun s hs t ht => by
      simpa using hint s hs t ht
  simp only [image_id] at hj
  set U := ⋃ t ∈ T, convexHull ℝ (t : Set Space3)
  have : CompactSpace (Canon.plSphere 2) :=
    isCompact_iff_compactSpace.1 (Canon.isCompact_plSphere 2)
  have hcont : Continuous (hj.bijOn.mapsTo.restrict j _ U) :=
    hj.isPiecewiseAffineOn.1.mapsToRestrict _
  let φ : Canon.plSphere 2 ≃ₜ U := hcont.homeoOfEquivCompactToT2 (f := hj.bijOn.equiv j)
  let M : (Fin 3 → ℝ) ≃L[ℝ] Space3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have hball : Convex ℝ (M '' closedBall 0 1) :=
    (convex_closedBall (0 : Fin 3 → ℝ) 1).linear_image M.toLinearEquiv.toLinearMap
  have hint' : (interior (M '' closedBall (0 : Fin 3 → ℝ) 1)).Nonempty := by
    rw [← ContinuousLinearEquiv.coe_toHomeomorph, ← Homeomorph.image_interior]
    exact (interior_closedBall (0 : Fin 3 → ℝ) one_ne_zero ▸ nonempty_ball.2 one_pos).image _
  obtain ⟨e, -, -, he⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hball
    hint' ((isCompact_closedBall _ _).image M.continuous).isBounded
  refine ⟨φ.symm.trans (((M.toHomeomorph.trans e).image _).trans (Homeomorph.setCongr ?_))⟩
  rw [← he, ← ContinuousLinearEquiv.coe_toHomeomorph, ← Homeomorph.image_frontier,
    frontier_closedBall _ one_ne_zero, Canon.plSphere_eq_sphere, image_image]
  rfl

end LowDimensionalTopology.Tower
