import Canon.Bridge.Proofs.Knot.CircleTube
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Manifold.SolidTorusLevel
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideManifold

/-!
# The exterior of a tube of a link as a smooth manifold with boundary

The product of the level functions of the solid tori is a smooth function on the 3-sphere whose
non-negative side is the exterior and whose zero set, the boundary tori, is regular.  So the
exterior is a smooth 3-manifold with boundary, smoothly included, with smooth retractions.

## Main results

* `Knot.Tube.exists_exteriorLevel`: the level function;
* `Knot.Tube.exists_linkExteriorAtlas`: the atlas.
-/

noncomputable section

open Set Topology Metric
open scoped Manifold ContDiff

namespace Knot.Tube

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The exterior of a tube of a link of the 3-sphere is the non-negative side of a smooth function
whose zero set, the boundary tori, is regular. -/
theorem exists_exteriorLevel (T : Tube L) :
    ∃ G : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ,
      Canon.Chartwise.IsCompactSide G ∧ {y | 0 ≤ G y} = T.exterior ∧
      ∀ y, G y = 0 ↔ ∃ i, ∃ p : Circle × ℂ, ‖p.2‖ = 1 ∧ T.circleTube i p = y := by
  have hlev := fun i => Manifold.exists_solidTorusLevel (T.isOpenEmbedding_circleTube i)
    (T.isLocalDiffeomorph_circleTube i)
  choose H hH hreg hzero hneg' using hlev
  have hneg : ∀ i y, ¬ 0 ≤ H i y ↔ ∃ p : Circle × ℂ, ‖p.2‖ < 1 ∧ T.circleTube i p = y :=
    fun i y => not_le.trans (hneg' i y)
  have hmem : ∀ y, y ∈ T.exterior ↔ ∀ i, 0 ≤ H i y := by
    intro y
    refine ⟨fun hy i => not_not.1 fun h => ?_, fun h hy => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := (hneg i y).1 h
      exact hy (T.apply_mem_openTube_iff.2 hp)
    · obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hy
      exact (hneg i _).2 ⟨(Circle.exp t, w), mem_ball_zero_iff.1 hw, by simp⟩ (h i)
  -- only one level function is non-positive at a point
  have hothers : ∀ i y, H i y ≤ 0 → ∀ j ≠ i, 0 < H j y := by
    intro i y hy j hji
    have hin : ∀ {k}, H k y ≤ 0 → y ∈ range (T.circleTube k) := fun {k} hk => by
      rcases hk.eq_or_lt with h | h
      · obtain ⟨p, -, hp⟩ := (hzero k y).1 h
        exact ⟨p, hp⟩
      · obtain ⟨p, -, hp⟩ := (hneg k y).1 (not_le.2 h)
        exact ⟨p, hp⟩
    exact not_le.1 fun hle =>
      Set.disjoint_left.1 (T.disjoint_range_circleTube hji) (hin hle) (hin hy)
  set G : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ := fun y => ∏ i, H i y with hG
  have hrest : ∀ i y, H i y ≤ 0 → 0 < ∏ j ∈ Finset.univ.erase i, H j y := fun i y hy =>
    Finset.prod_pos fun j hj => hothers i y hy j (Finset.ne_of_mem_erase hj)
  have hsplit : ∀ i y, G y = H i y * ∏ j ∈ Finset.univ.erase i, H j y := fun i y =>
    (Finset.mul_prod_erase Finset.univ (fun j => H j y) (Finset.mem_univ i)).symm
  have hset : {y | 0 ≤ G y} = T.exterior := by
    ext y
    rw [mem_ofPred_eq, hmem]
    refine ⟨fun h i => not_lt.1 fun hi => ?_, fun h => Finset.prod_nonneg fun i _ => h i⟩
    rw [hsplit i] at h
    exact absurd (mul_neg_of_neg_of_pos hi (hrest i y hi.le)) (not_lt.2 h)
  have hGs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G := contMDiff_finsetProd fun i _ => hH i
  have hGreg : ∀ y, G y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y ≠ 0 := fun y hy => by
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 hy
    have hR : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
        fun y => ∏ j ∈ Finset.univ.erase i, H j y := contMDiff_finsetProd fun j _ => hH j
    have hd := (((hH i) y).mdifferentiableAt (by simp)).hasMFDerivAt.mul
      ((hR y).mdifferentiableAt (by simp)).hasMFDerivAt
    intro h0
    refine hreg i y hi ?_
    have hG' := hd.congr_of_eventuallyEq (f₁ := G) (Filter.Eventually.of_forall (hsplit i))
    rw [hG'.mfderiv] at h0
    ext v
    let A : TangentSpace (𝓡 3) y →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (H i) y
    let B : TangentSpace (𝓡 3) y →L[ℝ] ℝ :=
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => ∏ j ∈ Finset.univ.erase i, H j y) y
    have hv : H i y * B v + (∏ j ∈ Finset.univ.erase i, H j y) * A v = 0 :=
      DFunLike.congr_fun h0 v
    rw [hi, zero_mul, zero_add] at hv
    exact (mul_eq_zero.1 hv).resolve_left (hrest i y hi.le).ne'
  refine ⟨G, ⟨hGs, hGreg, by rw [hset]; exact T.isCompact_exterior⟩, hset, fun y => ?_⟩
  simp only [hG, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, hzero]

/-- The exterior of a tube of a link of the 3-sphere is a smooth manifold with boundary, smoothly
included, and every retraction onto it is smooth on it. -/
theorem exists_linkExteriorAtlas (T : Tube L) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace 3) ↥T.exterior, IsManifold (𝓡∂ 3) ∞ ↥T.exterior ∧
      ContMDiff (𝓡∂ 3) (𝓡 3) ∞
        (Subtype.val : ↥T.exterior → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      ∀ r : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ↥T.exterior,
        (∀ x : ↥T.exterior, r x = x) → ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r T.exterior := by
  obtain ⟨G, hside, hset, -⟩ := T.exists_exteriorLevel
  rw [← hset]
  obtain ⟨cs, hM, hval, -, hret⟩ := hside.exists_sideManifold
  exact ⟨cs, hM, hval, hret⟩

end Knot.Tube
