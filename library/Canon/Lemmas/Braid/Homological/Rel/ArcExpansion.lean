import Canon.Lemmas.Braid.Homological.Rel.DipCells
import Canon.Lemmas.Braid.Homological.Rel.FarCells
import Canon.Lemmas.SingularHomology.CoveringPrism

/-!
# The half twist next to an edge: expansion of the triangle cell

For the disc with its standard punctures `p_0 < ⋯ < p_{n-1}`, the half twist `σ_{a+1}` that
exchanges `p_{a+1}` and `p_{a+2}` carries the edge from `p_a` to `p_{a+1}` to an arc from `p_a`
to `p_{a+2}` that passes below `p_{a+1}`.  Accordingly the map induced on the relative homology
of the covering space `LKCover` by the lift of `σ_{a+1}` carries the triangle cell `T_a` of the
pairs of points of that edge to the sum `T_a + Q_{a,a+1} + T_{a+1}` of the cells of the pairs
of points of the two edges from `p_a` to `p_{a+2}`
(`Braid.LKCover.relMap_lift_halfTwist_triCell_succ`).

The proof lifts the isotopy of arcs `Braid.arcIsotopy` to the cover: the pairs of points of the
arc at the time `t` form a homotopy of configurations, whose lift starts at the lower section
along the pairs of points of the dipped arc and ends at the image of the cell under the lift of
the half twist, because the two agree at the first corner of the truncated triangle, where
nothing moves.  The three edges of the triangle stay above the bad set during the homotopy, so
the two lifted triangles have the same class, and the class of the first one is computed in
`Canon.Lemmas.Braid.Homological.Rel.DipCells`.

## Main definitions

* `Braid.PairConfig.ofPaths`: a continuous family of configurations.
* `Braid.LKCover.arcPairs`: the homotopy of the pairs of points of the arcs of the isotopy.

## Main results

* `Braid.LKCover.relMap_lift_halfTwist_triCell_eq_arc`: the twisted cell is the class of the
  triangle of the pairs of points of the arc at the time `0`.
* `Braid.LKCover.relMap_lift_halfTwist_triCell_succ`: the expansion
  `σ_{a+1} T_a = T_a + Q_{a,a+1} + T_{a+1}`.
-/

open Metric AlgebraicTopology unitInterval

namespace Braid

/-- The standard puncture `p_a` lies three half gaps to the left of the midpoint of `p_{a+1}`
and `p_{a+2}`. -/
theorem standardCoord_eq_standardMid_succ_sub (n a : ℕ) :
    standardCoord n a = standardMid n (a + 1) - 3 * (2 / ((n : ℝ) + 1)) / 2 := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [standardCoord, standardMid]
  push_cast
  field_simp
  ring

/-- The standard puncture `p_{a+2}` lies half a gap to the right of the midpoint of `p_{a+1}`
and `p_{a+2}`. -/
theorem standardCoord_add_two_eq_standardMid_succ_add (n a : ℕ) :
    standardCoord n (a + 2) = standardMid n (a + 1) + 2 / ((n : ℝ) + 1) / 2 := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [standardCoord, standardMid]
  push_cast
  field_simp
  ring

namespace PairConfig

variable {P : Finset (Metric.ball (0 : ℂ) 1)}

/-- The configuration `{x, y}` depends only on the two points. -/
theorem mk_congr {x y x' y' : Metric.closedBall (0 : ℂ) 1} (hx : (x : ℂ) ∉ punctures P)
    (hy : (y : ℂ) ∉ punctures P) (hxy : x ≠ y) (hx' : (x' : ℂ) ∉ punctures P)
    (hy' : (y' : ℂ) ∉ punctures P) (hxy' : x' ≠ y') (ex : (x : ℂ) = x') (ey : (y : ℂ) = y') :
    PairConfig.mk P x y hx hy hxy = PairConfig.mk P x' y' hx' hy' hxy' := by
  obtain rfl : x = x' := Subtype.ext ex
  obtain rfl : y = y' := Subtype.ext ey
  rfl

/-- A continuous family of configurations, from two continuous families of distinct unmarked
points of the closed unit disc. -/
noncomputable def ofPaths {Z : Type*} [TopologicalSpace Z] (u v : C(Z, ℂ))
    (hu : ∀ z, ‖u z‖ ≤ 1) (hv : ∀ z, ‖v z‖ ≤ 1) (hu' : ∀ z, u z ∉ punctures P)
    (hv' : ∀ z, v z ∉ punctures P) (huv : ∀ z, u z ≠ v z) : C(Z, PairConfig P) where
  toFun z := PairConfig.mk P ⟨u z, mem_closedBall_zero_iff.2 (hu z)⟩
    ⟨v z, mem_closedBall_zero_iff.2 (hv z)⟩ (hu' z) (hv' z)
    (fun h => huv z (congrArg Subtype.val h))
  continuous_toFun := by
    have h1 : Continuous fun z => (⟨(⟨u z, mem_closedBall_zero_iff.2 (hu z)⟩,
        ⟨v z, mem_closedBall_zero_iff.2 (hv z)⟩),
        PairConfig.mem_orderedConfig P (hu' z) (hv' z)
          (fun h => huv z (congrArg Subtype.val h))⟩ : orderedConfig P) :=
      Continuous.subtype_mk ((u.continuous.subtype_mk _).prodMk (v.continuous.subtype_mk _)) _
    exact continuous_quotient_mk'.comp h1

/-- The value at `z` of the family `ofPaths u v` is the configuration of the two points `u z` and `v
z`. -/
theorem ofPaths_apply {Z : Type*} [TopologicalSpace Z] (u v : C(Z, ℂ))
    (hu : ∀ z, ‖u z‖ ≤ 1) (hv : ∀ z, ‖v z‖ ≤ 1) (hu' : ∀ z, u z ∉ punctures P)
    (hv' : ∀ z, v z ∉ punctures P) (huv : ∀ z, u z ≠ v z) (z : Z) :
    ofPaths u v hu hv hu' hv' huv z = PairConfig.mk P ⟨u z, mem_closedBall_zero_iff.2 (hu z)⟩
      ⟨v z, mem_closedBall_zero_iff.2 (hv z)⟩ (hu' z) (hv' z)
      (fun h => huv z (congrArg Subtype.val h)) :=
  rfl

end PairConfig

namespace LKCover

variable {n a : ℕ} {η : ℝ}

/-- The truncated triangle lies in the cell of the pairs on the edge. -/
theorem triDom_subset_cellDom (ha : a + 1 < n) (hη : 0 < η) : triDom n a η ⊆ cellDom n a a := by
  rintro z ⟨h1, h2, h3⟩
  have h4 := abs_lt.1 (abs_standardCoord_lt (n := n) (j := a) (by omega))
  have h5 := abs_lt.1 (abs_standardCoord_lt (n := n) (j := a + 1) (by omega))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [h4.1, h4.2, h5.1, h5.2]

/-- The coordinates of a pair of the truncated triangle, in terms of the midpoint of the next
two punctures. -/
theorem triDom_bounds {z : ℝ × ℝ} (hz : z ∈ triDom n a η) (hη : 0 < η) :
    (standardMid n (a + 1) - 3 * (2 / ((n : ℝ) + 1)) / 2 + η ≤ z.1 ∧
        z.1 ≤ standardMid n (a + 1) - 2 / ((n : ℝ) + 1) / 2 - η) ∧
      standardMid n (a + 1) - 3 * (2 / ((n : ℝ) + 1)) / 2 + η ≤ z.2 ∧
        z.2 ≤ standardMid n (a + 1) - 2 / ((n : ℝ) + 1) / 2 - η := by
  obtain ⟨h1, h2, h3⟩ := hz
  rw [← standardCoord_eq_standardMid_succ_sub, standardMid_succ_sub]
  refine ⟨⟨h1, ?_⟩, ?_, h3⟩ <;> linarith

/-- The inclusion of the truncated triangle into the cell. -/
noncomputable def triDomIncl (ha : a + 1 < n) (hη : 0 < η) :
    C(triDom n a η, cellDom n a a) :=
  ⟨fun z => ⟨z.1, triDom_subset_cellDom ha hη z.2⟩,
    Continuous.subtype_mk continuous_subtype_val _⟩

/-! ### The family of configurations on the arcs -/

/-- The homotopy of configurations given by the isotopy of arcs: at the time `t` the pair
`(x, y)` of the truncated triangle goes to the pair of the points with the parameters `x` and
`y` of the arc at the time `t`. -/
noncomputable def arcPairs (ha : a + 2 < n) (hη : 0 < η) (hd : 2 * η < 2 / ((n : ℝ) + 1)) :
    C(I × triDom n a η, PairConfig (standardPunctures n)) :=
  PairConfig.ofPaths
    ⟨fun p => arcIsotopy (standardMid n (a + 1)) (2 / ((n : ℝ) + 1)) η (p.1 : ℝ)
        (p.2 : ℝ × ℝ).1,
      (continuous_arcIsotopy _ _ _).comp (by fun_prop :
        Continuous fun p : I × triDom n a η => ((p.1 : ℝ), (p.2 : ℝ × ℝ).1))⟩
    ⟨fun p => arcIsotopy (standardMid n (a + 1)) (2 / ((n : ℝ) + 1)) η (p.1 : ℝ)
        (p.2 : ℝ × ℝ).2,
      (continuous_arcIsotopy _ _ _).comp (by fun_prop :
        Continuous fun p : I × triDom n a η => ((p.1 : ℝ), (p.2 : ℝ × ℝ).2))⟩
    (fun p => norm_arcIsotopy_standard_le_one (by omega) hη.le hd p.1.2.1 p.1.2.2
      (triDom_bounds p.2.2 hη).1.1 (triDom_bounds p.2.2 hη).1.2)
    (fun p => norm_arcIsotopy_standard_le_one (by omega) hη.le hd p.1.2.1 p.1.2.2
      (triDom_bounds p.2.2 hη).2.1 (triDom_bounds p.2.2 hη).2.2)
    (fun p => arcIsotopy_notMem_punctures a hη hd p.1.2.1 p.1.2.2
      (triDom_bounds p.2.2 hη).1.1 (triDom_bounds p.2.2 hη).1.2)
    (fun p => arcIsotopy_notMem_punctures a hη hd p.1.2.1 p.1.2.2
      (triDom_bounds p.2.2 hη).2.1 (triDom_bounds p.2.2 hη).2.2)
    (fun p h => by
      have h1 := injOn_arcIsotopy hη.le hd p.1.2.2 (triDom_bounds p.2.2 hη).1.2
        (triDom_bounds p.2.2 hη).2.2 h
      have h2 := p.2.2.2.1
      linarith)

/-- If `16 η ≤ d` and `20 √(d η) < δ` then `80 η < δ`. -/
theorem eighty_mul_lt_of_sqrt_lt {d δ : ℝ} (hη : 0 < η) (hd : 16 * η ≤ d)
    (hδ : 20 * √(d * η) < δ) : 80 * η < δ := by
  have h1 : (4 * η) ^ 2 ≤ d * η := by nlinarith
  have h2 : 4 * η ≤ √(d * η) := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 4 * η by linarith)]
    exact Real.sqrt_le_sqrt h1
  linarith

/-- The lift by the lower section of the pairs of points of the arc at the time `0` of the
isotopy, on the truncated triangle of the pairs of parameters. -/
noncomputable def arcZeroMap (ha : a + 2 < n) (hη : 0 < η) (hd : 2 * η < 2 / ((n : ℝ) + 1)) :
    C(triDom n a η, LKCover (standardPunctures n)) :=
  lowerSecMap
    ⟨fun z => arcIsotopy (standardMid n (a + 1)) (2 / ((n : ℝ) + 1)) η 0 (z : ℝ × ℝ).1,
      (continuous_arcIsotopy _ _ _).comp (by fun_prop :
        Continuous fun z : triDom n a η => ((0 : ℝ), (z : ℝ × ℝ).1))⟩
    ⟨fun z => arcIsotopy (standardMid n (a + 1)) (2 / ((n : ℝ) + 1)) η 0 (z : ℝ × ℝ).2,
      (continuous_arcIsotopy _ _ _).comp (by fun_prop :
        Continuous fun z : triDom n a η => ((0 : ℝ), (z : ℝ × ℝ).2))⟩
    fun z => isLowerPair_arcIsotopy_zero ha hη hd z.2

/-- The value of `arcZeroMap` at a pair of parameters is the point of the lower section at the pair
of points of the arc at the time `0` of the isotopy. -/
theorem arcZeroMap_apply (ha : a + 2 < n) (hη : 0 < η) (hd : 2 * η < 2 / ((n : ℝ) + 1))
    (z : triDom n a η) :
    arcZeroMap ha hη hd z = lowerSec (isLowerPair_arcIsotopy_zero ha hη hd z.2) :=
  rfl

/-! ### The lift of the isotopy -/

section Lift

variable (ha : a + 2 < n) (hη : 0 < η) (hη' : 3 * η < 2 / ((n : ℝ) + 1))
  (hd : 16 * η ≤ 2 / ((n : ℝ) + 1)) {δ δ' : ℝ}

include hd in
/-- **The twisted triangle cell as a cell of pairs of points of an arc.**  The map induced by
the lift of the half twist `σ_{a+1}` carries the triangle cell of the edge from `p_a` to
`p_{a+1}` to the class of the truncated triangle lifted by the lower section along the pairs
of points of the arc at the time `0` of the isotopy `arcIsotopy`: the isotopy of arcs lifts to
the cover, keeps the three edges above the bad set, and is constant at the first corner. -/
theorem relMap_lift_halfTwist_triCell_eq_arc (hδ : 20 * √(2 / ((n : ℝ) + 1) * η) < δ)
    (hηδ' : η < δ')
    (hB : Set.MapsTo (lift (standardPunctures n) (halfTwist n ⟨a + 1, by omega⟩))
      (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ'))
      (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))) :
    relMap (standardPunctures n)
        ((lift (standardPunctures n) (halfTwist n ⟨a + 1, by omega⟩) :
          LKCover (standardPunctures n) ≃ₜ LKCover (standardPunctures n)) :
          C(LKCover (standardPunctures n), LKCover (standardPunctures n)))
        (lift_deck (standardPunctures n) (halfTwist n ⟨a + 1, by omega⟩)) hB 2
        (triCell n ⟨a, by omega⟩ δ' hη hη') =
      relativeHomology.ofTriangle ℤ (convex_triDom n a η) Set.univ
        (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))
        (Set.subset_univ _) (arcZeroMap ha hη (by linarith))
        ⟨(standardCoord n a + η, standardCoord n a + 2 * η), (triDomCorner_mem hη'.le).1⟩
        ⟨(standardCoord n (a + 1) - 2 * η, standardCoord n (a + 1) - η),
          (triDomCorner_mem hη'.le).2.1⟩
        ⟨(standardCoord n a + η, standardCoord n (a + 1) - η),
          (triDomCorner_mem hη'.le).2.2⟩ := by
  have hd2 : 2 * η < 2 / ((n : ℝ) + 1) := by linarith
  have hd0 : (0 : ℝ) < 2 / ((n : ℝ) + 1) := by positivity
  have h80 := eighty_mul_lt_of_sqrt_lt hη hd hδ
  have e0 := standardCoord_eq_standardMid_succ_sub n a
  have e1 := (standardMid_succ_sub n a).symm
  have e2 := standardCoord_add_two_eq_standardMid_succ_add n a
  rw [relMap_triCell n ⟨a, by omega⟩ hη hη' _ _ hB hηδ']
  -- the three corners
  set cA : triDom n a η :=
    ⟨(standardCoord n a + η, standardCoord n a + 2 * η), (triDomCorner_mem hη'.le).1⟩ with hcA
  set cB : triDom n a η :=
    ⟨(standardCoord n (a + 1) - 2 * η, standardCoord n (a + 1) - η),
      (triDomCorner_mem hη'.le).2.1⟩ with hcB
  set cC : triDom n a η :=
    ⟨(standardCoord n a + η, standardCoord n (a + 1) - η), (triDomCorner_mem hη'.le).2.2⟩
    with hcC
  -- the lift of the twisted cell on the truncated triangle
  set e₁ : C(triDom n a η, LKCover (standardPunctures n)) :=
    (((lift (standardPunctures n) (halfTwist n ⟨a + 1, by omega⟩) :
      LKCover (standardPunctures n) ≃ₜ LKCover (standardPunctures n)) :
      C(LKCover (standardPunctures n), LKCover (standardPunctures n))).comp
        (cellMap n a a)).comp (triDomIncl (by omega) hη) with he₁
  have hstep : relativeHomology.ofTriangle ℤ (convex_cellDom n a a) Set.univ
      (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))
      (Set.subset_univ _)
      (((lift (standardPunctures n) (halfTwist n ⟨a + 1, by omega⟩) :
        LKCover (standardPunctures n) ≃ₜ LKCover (standardPunctures n)) :
        C(LKCover (standardPunctures n), LKCover (standardPunctures n))).comp (cellMap n a a))
      (triA n ⟨a, by omega⟩ hη hη') (triB n ⟨a, by omega⟩ hη hη') (triC n ⟨a, by omega⟩ hη hη') =
      relativeHomology.ofTriangle ℤ (convex_triDom n a η) Set.univ
        (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))
        (Set.subset_univ _) e₁ cA cB cC :=
    relativeHomology.ofTriangle_congr_of_convex ℤ (Set.subset_univ _) (convex_cellDom n a a)
      (convex_triDom n a η) (K := Set.univ) convex_univ
      (fun z₁ z₂ hz _ => by
        rw [he₁]
        have e : z₁ = triDomIncl (by omega) hη z₂ := Subtype.ext hz
        rw [e]
        rfl)
      rfl rfl rfl trivial trivial trivial
  rw [hstep]
  symm
  -- the data of the lifted homotopy
  have hAle : ((cA : triDom n a η) : ℝ × ℝ).1 ≤ standardMid n (a + 1) - 2 / ((n : ℝ) + 1) := by
    show standardCoord n a + η ≤ _
    linarith
  have hAle' : ((cA : triDom n a η) : ℝ × ℝ).2 ≤ standardMid n (a + 1) - 2 / ((n : ℝ) + 1) := by
    show standardCoord n a + 2 * η ≤ _
    linarith
  have hlowA : IsLowerPair (standardPunctures n) (((cA : triDom n a η) : ℝ × ℝ).1 : ℂ)
      (((cA : triDom n a η) : ℝ × ℝ).2 : ℂ) :=
    isLowerPair_of_mem_cellDom (triDom_subset_cellDom (by omega) hη cA.2)
  refine relativeHomology.ofTriangle_eq_of_liftHomotopy (isCoveringMap_proj (standardPunctures n))
    ℤ (convex_triDom n a η) (PairConfig.badSet (standardPunctures n) 2 δ) (arcPairs ha hη hd2)
    (arcZeroMap ha hη hd2) e₁ ?_ ?_ ?_ ?_ ?_ cA (ContinuousMap.const _ (lowerSec hlowA)) ?_ ?_ ?_
  · -- the start of the homotopy
    intro x
    rw [arcZeroMap_apply, proj_lowerSec, arcPairs, PairConfig.ofPaths_apply]
    exact PairConfig.mk_congr _ _ _ _ _ _ rfl rfl
  · -- the end of the homotopy
    intro x
    have hx := triDom_bounds x.2 hη
    have hlow : IsLowerPair (standardPunctures n) ((x : ℝ × ℝ).1 : ℂ) ((x : ℝ × ℝ).2 : ℂ) :=
      isLowerPair_of_mem_cellDom (triDom_subset_cellDom (by omega) hη x.2)
    show proj (standardPunctures n)
      (lift (standardPunctures n) (halfTwist n ⟨a + 1, by omega⟩) (lowerSec hlow)) = _
    rw [proj_lift_mk (halfTwist n ⟨a + 1, by omega⟩) hlow.left_notMem hlow.right_notMem
      (fun hxy => hlow.ne (congrArg Subtype.val hxy)) (lowerSec hlow) (proj_lowerSec hlow),
      arcPairs, PairConfig.ofPaths_apply]
    refine PairConfig.mk_congr _ _ _ _ _ _ ?_ ?_
    · exact (arcIsotopy_one _ _ _ (by linarith [hx.1.2])).symm
    · exact (arcIsotopy_one _ _ _ (by linarith [hx.2.2])).symm
  · -- the edge on the diagonal
    intro t x hx
    have hx' := triDom_bounds x.2 hη
    have h3 : IsLinearMap ℝ (fun z : ℝ × ℝ => z.2 - z.1) :=
      ⟨fun x y => by simp only [Prod.fst_add, Prod.snd_add]; ring,
        fun c x => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring⟩
    have hdiag : (x : ℝ × ℝ).2 - (x : ℝ × ℝ).1 ≤ η :=
      (convex_halfSpace_le h3 η).segment_subset
        (show (standardCoord n a + 2 * η) - (standardCoord n a + η) ≤ η by linarith)
        (show (standardCoord n (a + 1) - η) - (standardCoord n (a + 1) - 2 * η) ≤ η by linarith)
        hx
    have hxy : |(x : ℝ × ℝ).1 - (x : ℝ × ℝ).2| ≤ η := by
      rw [abs_le]
      constructor <;> linarith [x.2.2.1]
    have h4 := norm_arcIsotopy_sub_arcIsotopy_le (m := standardMid n (a + 1)) hη hd t.2.1 t.2.2
      hx'.1.1 hx'.1.2 hx'.2.1 hx'.2.2
    have h5 : √(2 / ((n : ℝ) + 1) * |(x : ℝ × ℝ).1 - (x : ℝ × ℝ).2|) ≤
        √(2 / ((n : ℝ) + 1) * η) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hxy hd0.le)
    refine PairConfig.mk_mem_badSet_of_norm_sub_lt_of_norm_lt ?_ ?_
    · show ‖arcIsotopy _ _ _ _ _ - arcIsotopy _ _ _ _ _‖ < δ
      linarith
    · show ‖(arcIsotopy (standardMid n (a + 1)) (2 / ((n : ℝ) + 1)) η t (x : ℝ × ℝ).1 +
        arcIsotopy (standardMid n (a + 1)) (2 / ((n : ℝ) + 1)) η t (x : ℝ × ℝ).2) / 2‖ < 2
      have h6 := norm_arcIsotopy_standard_le_one (n := n) (a := a) (by omega) hη.le hd2 t.2.1
        t.2.2 hx'.1.1 hx'.1.2
      have h7 := norm_arcIsotopy_standard_le_one (n := n) (a := a) (by omega) hη.le hd2 t.2.1
        t.2.2 hx'.2.1 hx'.2.2
      rw [norm_div]
      have := norm_add_le
        (arcIsotopy (standardMid n (a + 1)) (2 / ((n : ℝ) + 1)) η t (x : ℝ × ℝ).1)
        (arcIsotopy (standardMid n (a + 1)) (2 / ((n : ℝ) + 1)) η t (x : ℝ × ℝ).2)
      norm_num
      linarith
  · -- the edge at the right end
    intro t x hx
    have h2 : IsLinearMap ℝ (fun z : ℝ × ℝ => z.2) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    have hge : standardCoord n (a + 1) - η ≤ (x : ℝ × ℝ).2 :=
      (convex_halfSpace_ge h2 (standardCoord n (a + 1) - η)).segment_subset
        (show standardCoord n (a + 1) - η ≤ standardCoord n (a + 1) - η from le_rfl)
        (show standardCoord n (a + 1) - η ≤ standardCoord n (a + 1) - η from le_rfl) hx
    have hx2 : (x : ℝ × ℝ).2 = standardMid n (a + 1) - 2 / ((n : ℝ) + 1) / 2 - η := by
      linarith [x.2.2.2]
    obtain ⟨p, hp, hpj⟩ := exists_mem_standardPunctures ha
    refine PairConfig.mk_mem_badSet_of_norm_sub_lt hp (Or.inr ?_)
    show ‖arcIsotopy (standardMid n (a + 1)) (2 / ((n : ℝ) + 1)) η t (x : ℝ × ℝ).2 - (p : ℂ)‖ < δ
    rw [hpj, hx2, e2]
    have h4 := norm_arcIsotopy_right_sub_le (m := standardMid n (a + 1)) hη hd t.2.1 t.2.2
    linarith [Real.sqrt_nonneg (2 / ((n : ℝ) + 1) * η)]
  · -- the edge at the left end
    intro t x hx
    have h1 : IsLinearMap ℝ (fun z : ℝ × ℝ => z.1) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    have hle : (x : ℝ × ℝ).1 ≤ standardCoord n a + η :=
      (convex_halfSpace_le h1 (standardCoord n a + η)).segment_subset
        (show standardCoord n a + η ≤ standardCoord n a + η from le_rfl)
        (show standardCoord n a + η ≤ standardCoord n a + η from le_rfl) hx
    have hx1 : (x : ℝ × ℝ).1 = standardCoord n a + η := le_antisymm hle x.2.1
    obtain ⟨p, hp, hpj⟩ := exists_mem_standardPunctures (show a < n by omega)
    refine PairConfig.mk_mem_badSet_of_norm_sub_lt hp (Or.inl ?_)
    show ‖arcIsotopy (standardMid n (a + 1)) (2 / ((n : ℝ) + 1)) η t (x : ℝ × ℝ).1 - (p : ℂ)‖ < δ
    rw [hpj, arcIsotopy_of_le hd0 hd2.le _ (by rw [hx1]; linarith), hx1, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hη]
    linarith
  · -- the anchor
    intro t
    show proj (standardPunctures n) (lowerSec hlowA) = _
    rw [proj_lowerSec, arcPairs, PairConfig.ofPaths_apply]
    refine PairConfig.mk_congr _ _ _ _ _ _ ?_ ?_
    · exact (arcIsotopy_of_le hd0 hd2.le _ hAle).symm
    · exact (arcIsotopy_of_le hd0 hd2.le _ hAle').symm
  · show lowerSec hlowA = lowerSec (isLowerPair_arcIsotopy_zero ha hη hd2 cA.2)
    exact lowerSec_congr _ _ (arcIsotopy_of_le hd0 hd2.le _ hAle).symm
      (arcIsotopy_of_le hd0 hd2.le _ hAle').symm
  · show lowerSec hlowA =
      lift (standardPunctures n) (halfTwist n ⟨a + 1, by omega⟩) (lowerSec hlowA)
    refine (lift_halfTwist_lowerSec_of_le _ hlowA ?_ ?_).symm
    · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by show _ - standardMid n (a + 1) ≤ 0; linarith)]
      show _ ≤ -(_ - standardMid n (a + 1))
      linarith
    · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by show _ - standardMid n (a + 1) ≤ 0; linarith)]
      show _ ≤ -(_ - standardMid n (a + 1))
      linarith

include hd in
/-- **The half twist next to an edge.**  The map induced by the lift of the half twist
`σ_{a+1}`, which exchanges the punctures `p_{a+1}` and `p_{a+2}`, carries the triangle cell of
the edge from `p_a` to `p_{a+1}` to the sum of the triangle cell of that edge, of the square
cell of the two edges from `p_a` to `p_{a+2}` and of the triangle cell of the edge from
`p_{a+1}` to `p_{a+2}`: the image of the first edge is an arc from `p_a` to `p_{a+2}` that
passes below `p_{a+1}`.  Here the truncation `η` of the cells is small with respect to the
distance of the punctures and to the scale `δ` of the bad set of the target, and less than
the scale `δ'` of the bad set of the source. -/
theorem relMap_lift_halfTwist_triCell_succ (hδ : 20 * √(2 / ((n : ℝ) + 1) * η) < δ)
    (hηδ' : η < δ')
    (hB : Set.MapsTo (lift (standardPunctures n) (halfTwist n ⟨a + 1, by omega⟩))
      (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ'))
      (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))) :
    relMap (standardPunctures n)
        ((lift (standardPunctures n) (halfTwist n ⟨a + 1, by omega⟩) :
          LKCover (standardPunctures n) ≃ₜ LKCover (standardPunctures n)) :
          C(LKCover (standardPunctures n), LKCover (standardPunctures n)))
        (lift_deck (standardPunctures n) (halfTwist n ⟨a + 1, by omega⟩)) hB 2
        (triCell n ⟨a, by omega⟩ δ' hη hη') =
      triCell n ⟨a, by omega⟩ δ hη hη' +
          sqCell n (a := ⟨a, by omega⟩) (b := ⟨a + 1, by omega⟩)
            (Fin.mk_lt_mk.2 (Nat.lt_succ_self a)) δ hη hη' +
        triCell n ⟨a + 1, by omega⟩ δ hη hη' := by
  have h80 := eighty_mul_lt_of_sqrt_lt hη hd hδ
  rw [relMap_lift_halfTwist_triCell_eq_arc ha hη hη' hd hδ hηδ' hB]
  have hd2 : 2 * η < 2 / ((n : ℝ) + 1) := by linarith
  exact ofTriangle_eq_cells_of_arcIsotopy_zero n a ha hη (by linarith) (by linarith)
    (convex_triDom n a η) (arcZeroMap ha hη hd2)
    (fun z hz => ⟨isLowerPair_arcIsotopy_zero ha hη hd2 hz, rfl⟩) rfl rfl rfl

end Lift

end LKCover

end Braid
