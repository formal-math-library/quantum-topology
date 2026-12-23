/-
The canonical correspondence of Euler structures on the solid torus.
-/
import Canon.Lemmas.ComplementaryLemmas.HopfExterior.SolidCells
import Canon.Lemmas.EulerStructure.AnnulusCanonical

/-!
# The canonical correspondence on the solid torus

Over the end of an edge of the triangle the singular field of the triangulated solid torus has a
negative component along the circle, and so is nowhere opposite to the backward field.  The
remainder of the solid torus is an open ball, which touches the boundary.

* `ComplementaryLemmas.HopfExterior.exists_isCanonical_backwardField`: the class of the backward field
  corresponds to a combinatorial Euler structure.
-/

open Set Metric Topology AbstractSimplicialComplex Manifold.FlatTorus
open Topology.CWComplex SmoothEulerStructure
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas.HopfExterior

/-- The product of the interior of an embedded closed ball and the disc is the interior of an
embedded closed ball. -/
theorem exists_closedBall_prod_disc {E N : Type*} [NormedAddCommGroup E] [TopologicalSpace N]
    {ψ : closedBall (0 : E) 1 → N} (hψ : IsEmbedding ψ) :
    ∃ Φ : closedBall (0 : E × ℂ) 1 → N × Disc, IsEmbedding Φ ∧
      interior (range Φ) = interior (range ψ) ×ˢ univ := by
  let e : closedBall (0 : E × ℂ) 1 ≃ₜ closedBall (0 : E) 1 × Disc :=
    (Homeomorph.setCongr (closedBall_prod_same 0 0 1).symm).trans (Homeomorph.Set.prod _ _)
  refine ⟨Prod.map ψ id ∘ e, (hψ.prodMap .id).comp e.isEmbedding, ?_⟩
  rw [e.surjective.range_comp, range_prodMap, interior_prod_eq, range_id, interior_univ]

/-- On the triangulated solid torus the class of the backward field corresponds to a combinatorial
Euler structure. -/
theorem exists_isCanonical_backwardField :
    letI := solidTriangulation.cwComplex
    haveI := solidTriangulation.finite_cwComplex
    ∃ e : EulerStructure SolidTorus, IsCanonical solidModel solidTriangulation e
      (mk backwardField isRelativeVectorField_backwardField) := by
  let _ := solidTriangulation.cwComplex
  have := solidTriangulation.finite_cwComplex
  have hcircle : ConnectedSpace (Manifold.FlatTorus 1) :=
    proj_surjective.connectedSpace continuous_proj
  have hdisc : PathConnectedSpace Disc := isPathConnected_iff_pathConnectedSpace.1
    ((convex_closedBall (0 : ℂ) 1).isPathConnected ⟨0, mem_closedBall_self zero_le_one⟩)
  -- the ball
  obtain ⟨ψ, hψ, hψr⟩ := Manifold.FlatTorus.exists_closedBall_arc (13 / 16)
    (r := 47 / 96) (by norm_num) (by norm_num)
  obtain ⟨Φ, hΦ, hΦr⟩ := exists_closedBall_prod_disc hψ
  rw [hψr] at hΦr
  set B := (angle '' Ioo (13 / 16 - 47 / 96 : ℝ) (13 / 16 + 47 / 96)) ×ˢ (univ : Set Disc)
  -- outside the ball the singular field has a negative component along the circle
  obtain ⟨v, -, hv⟩ := isOfClass_solidTriangulation.exists_continuous_isCanonicalFieldOn
  have hout : ∀ x ∉ B, ∃ a : ℝ, a < 0 ∧ (v x).1 = a • torusFrame (0 : Fin 1) x.1 := by
    rintro ⟨q, d⟩ hx
    obtain ⟨θ, hθ, rfl⟩ : ∃ θ ∈ Ioo (7 / 24 : ℝ) (1 / 3), angle θ = q := by
      obtain ⟨θ', rfl⟩ := angle_surjective q
      have h1 := Int.floor_le (θ' - 5 / 16)
      have h2 := Int.lt_floor_add_one (θ' - 5 / 16)
      have hn : ∀ n : ℤ, angle (θ' - n) = angle θ' := fun n => by
        rw [sub_eq_add_neg, ← Int.cast_neg, angle_add_intCast]
      have h3 : θ' - ⌊θ' - 5 / 16⌋ ∉ Ioo (13 / 16 - 47 / 96 : ℝ) (13 / 16 + 47 / 96) := fun h =>
        hx ⟨⟨_, h, hn _⟩, trivial⟩
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at h3
      rcases h3 with h3 | h3
      · exact ⟨_, ⟨by linarith, by linarith⟩, hn ⌊θ' - 5 / 16⌋⟩
      · refine ⟨_, ⟨?_, ?_⟩, hn (⌊θ' - 5 / 16⌋ + 1)⟩ <;> push_cast <;> linarith
    exact exists_neg_fst_eq_smul_torusFrame hv hθ trivial
  have hbary : ∀ s (hs : s ∈ solidTriangulation.faces),
      solidTriangulation.barycentre s hs ∈ B := by
    intro s hs
    by_contra hx
    obtain ⟨a, ha, h⟩ := hout _ hx
    obtain ⟨g, hg, hgc, -⟩ := isOfClass_solidTriangulation.2 s hs
    have hy := TriangulationB.barycentre_mem_closedFace (solidTriangulation.nonempty_of_mem s hs)
    have hval := hv s hs g hg (solidTriangulation.barycentreCoord s hs) hy trivial _
      ((hgc _ hy).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
    have h0 := hval.trans ((congrArg _ (Manifold.mul_sum_sq_sub_barycentre s)).trans (map_zero _))
    have h1 : a • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) = 0 :=
      h.symm.trans (congrArg Prod.fst h0)
    simp [ha.ne] at h1
  have hP : PathConnectedSpace ↥B := isPathConnected_iff_pathConnectedSpace.1
    (IsPathConnected.prod (((convex_Ioo _ _).isPathConnected (nonempty_Ioo.2 (by norm_num))).image
      continuous_angle) isPathConnected_univ)
  obtain ⟨ξ, hξ, ζ, hζ⟩ := solidTriangulation.exists_eulerChain_barycentre
    signedCellSum_one_solid B hbary
  refine ⟨EulerStructure.mk ξ, isOfClass_solidTriangulation, ?_, ?_, ξ, rfl, ?_, B,
    fun x => ⟨Φ, hΦ, ?_⟩, ⟨ζ, hζ⟩, backwardField, v, isRelativeVectorField_backwardField, rfl,
    fun s hs g hg y hy _ => hv s hs g hg y hy trivial, fun x hx h => ?_⟩
  · rintro n ⟨s⟩
    exact ⟨s.1, s.2.1, s.2.2, TriangulationB.closedCell_cwComplex s⟩
  · intro s hs
    have hcard := Finset.card_pos.2 (solidTriangulation.nonempty_of_mem s hs)
    exact ⟨s.card - 1, ULift.up ⟨s, hs, (Nat.sub_add_cancel hcard).symm⟩,
      (Nat.sub_add_cancel hcard).symm, TriangulationB.closedCell_cwComplex _⟩
  · rintro ⟨n, ⟨t⟩⟩ s hs hcell
    obtain rfl : t.1 = s := TriangulationB.eq_of_simplex_eq t.2.1 hs
      ((TriangulationB.closedCell_cwComplex t).symm.trans hcell)
    exact ⟨solidTriangulation.barycentreCoord t.1 t.2.1, fun i => rfl, (hξ ⟨n, ⟨t⟩⟩).symm⟩
  · rw [PreconnectedSpace.connectedComponent_eq_univ, inter_univ, hΦr]
  · obtain ⟨a, ha, hva⟩ := hout x hx
    have h1 : SameRay ℝ ((-1 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)))
        (-(a • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)))) :=
      hva ▸ h.map (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) ℂ)
    rw [neg_one_smul, sameRay_neg_iff, sameRay_smul_right_iff] at h1
    simp [ha.not_ge] at h1

end ComplementaryLemmas.HopfExterior
