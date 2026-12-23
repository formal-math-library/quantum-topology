import Canon.Lemmas.Braid.Homological.Rel.ArcIsotopy
import Canon.Lemmas.Braid.Homological.Rel.RigidCells
import Canon.Lemmas.SingularHomology.AffineRelativeCrossCut

/-!
# The pairs of points of an arc that dips below a puncture

For the disc with its standard punctures `p_0 < ⋯ < p_{n-1}`, let `γ` be the arc that runs
along the real axis from `p_a` to `p_{a+2}` except near `p_{a+1}`, where it passes below the
puncture along a tent of height `η` (`Braid.dipPath`).  The pairs of points of `γ`, lifted to
the covering space `LKCover` by the lower section, form a triangle.  After truncation at `η`
its class in the relative homology modulo the part above `PairConfig.badSet _ 2 δ` is the sum
of the classes of the triangle of the pairs on the edge from `p_a` to `p_{a+1}`, of the
rectangle of the pairs with one point on each of the two edges, and of the triangle of the
pairs on the edge from `p_{a+1}` to `p_{a+2}` (`Braid.LKCover.ofTriangle_dipMap`): the pairs
with a point on the tent lie above the bad set, and the rest of the triangle consists of these
three cells.

The arc at the time `0` of the isotopy `Braid.arcIsotopy` is `γ`, traversed with the piecewise
affine parameter `Braid.arcStretch`; the straight-line homotopy to the affine parameter gives
the same decomposition for the triangle of the pairs of points of that arc
(`Braid.LKCover.ofTriangle_eq_cells_of_arcIsotopy_zero`).

## Main definitions

* `Braid.dipPath c η`: the path `s ↦ s + i · arcDip c η s`.
* `Braid.LKCover.dipDom n a`: the pairs `(x, y)` of real numbers with `p_a < x < y < p_{a+2}`.
* `Braid.LKCover.dipMap`: the lift by the lower section of the pairs of points of the arc.
-/

open Metric AlgebraicTopology

namespace Braid

/-! ### The path -/

/-- The path along the real axis that passes below the point `c` along a tent of height `η`:
the point with the parameter `s` is `s + i · arcDip c η s`. -/
noncomputable def dipPath (c η s : ℝ) : ℂ :=
  (s : ℂ) + (arcDip c η s : ℝ) * Complex.I

/-- The real part of the point of the path `dipPath c η` with the parameter `s` is `s`. -/
@[simp]
theorem dipPath_re (c η s : ℝ) : (dipPath c η s).re = s := by
  simp [dipPath]

/-- The imaginary part of the point of `dipPath c η` with the parameter `s` is `arcDip c η s`. -/
@[simp]
theorem dipPath_im (c η s : ℝ) : (dipPath c η s).im = arcDip c η s := by
  simp [dipPath]

/-- Away from the tent the path is the real axis. -/
theorem dipPath_of_le {c η s : ℝ} (h : η ≤ |s - c|) : dipPath c η s = s := by
  rw [dipPath, arcDip_of_le h]
  simp

/-- The path `dipPath c η` is continuous. -/
theorem continuous_dipPath (c η : ℝ) : Continuous (dipPath c η) := by
  have h := continuous_arcDip c η
  unfold dipPath
  fun_prop

/-- On the tent the path stays within `η` of the point `c`. -/
theorem norm_dipPath_sub_le {c η s : ℝ} (h : |s - c| ≤ η) : ‖dipPath c η s - c‖ ≤ η := by
  have h1 : dipPath c η s - c = ((s - c : ℝ) : ℂ) + (arcDip c η s : ℝ) * Complex.I := by
    rw [dipPath]
    push_cast
    ring
  have h2 : |arcDip c η s| = η - |s - c| := by
    rw [arcDip, abs_neg, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
  calc ‖dipPath c η s - c‖
      ≤ ‖((s - c : ℝ) : ℂ)‖ + ‖((arcDip c η s : ℝ) : ℂ) * Complex.I‖ := by
        rw [h1]
        exact norm_add_le _ _
    _ = |s - c| + |arcDip c η s| := by
        rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ = η := by
        rw [h2]
        ring

/-- The path is Lipschitz with the constant `2`. -/
theorem norm_dipPath_sub_dipPath_le (c η s s' : ℝ) :
    ‖dipPath c η s - dipPath c η s'‖ ≤ 2 * |s - s'| := by
  have h1 : dipPath c η s - dipPath c η s' =
      ((s - s' : ℝ) : ℂ) + ((arcDip c η s - arcDip c η s' : ℝ) : ℂ) * Complex.I := by
    simp only [dipPath]
    push_cast
    ring
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs]
  linarith [abs_arcDip_sub_le c η s s']

namespace LKCover

/-! ### The lift of the pairs of points of the arc -/

/-- The real pairs `(x, y)` with `p_a < x < y < p_{a+2}`, where `p_j` is the `j`-th standard
coordinate. -/
def dipDom (n a : ℕ) : Set (ℝ × ℝ) :=
  {z | standardCoord n a < z.1 ∧ z.1 < z.2 ∧ z.2 < standardCoord n (a + 2)}

/-- A pair `z` of real numbers lies in `dipDom n a` if and only if `p_a < z.1 < z.2 < p_{a+2}`,
where `p_j` is the `j`-th standard coordinate. -/
theorem mem_dipDom {n a : ℕ} {z : ℝ × ℝ} :
    z ∈ dipDom n a ↔ standardCoord n a < z.1 ∧ z.1 < z.2 ∧ z.2 < standardCoord n (a + 2) :=
  Iff.rfl

/-- The set `dipDom n a` is convex. -/
theorem convex_dipDom (n a : ℕ) : Convex ℝ (dipDom n a) := by
  have h1 : IsLinearMap ℝ (fun z : ℝ × ℝ => z.1) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have h2 : IsLinearMap ℝ (fun z : ℝ × ℝ => z.2) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have h3 : IsLinearMap ℝ (fun z : ℝ × ℝ => z.2 - z.1) :=
    ⟨fun x y => by simp only [Prod.fst_add, Prod.snd_add]; ring,
      fun c x => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring⟩
  have e : dipDom n a = {z : ℝ × ℝ | standardCoord n a < z.1} ∩
      {z : ℝ × ℝ | 0 < z.2 - z.1} ∩ {z : ℝ × ℝ | z.2 < standardCoord n (a + 2)} := by
    ext z
    simp only [mem_dipDom, Set.mem_inter_iff, Set.mem_ofPred_eq, sub_pos]
    tauto
  rw [e]
  exact ((convex_halfSpace_gt h1 _).inter (convex_halfSpace_gt h3 0)).inter
    (convex_halfSpace_lt h2 _)

/-- A point of the arc below the puncture `p_{a+1}`, with its parameter between `p_a` and
`p_{a+2}`, lies in the closed unit disc. -/
theorem norm_dipPath_le_one {n a : ℕ} (ha : a + 2 < n) {η : ℝ}
    (hη' : η ≤ 2 / ((n : ℝ) + 1)) {s : ℝ} (h1 : standardCoord n a < s)
    (h2 : s < standardCoord n (a + 2)) : ‖dipPath (standardCoord n (a + 1)) η s‖ ≤ 1 := by
  have e1 := standardCoord_succ n a
  have e2 : standardCoord n (a + 2) = standardCoord n (a + 1) + 2 / ((n : ℝ) + 1) :=
    standardCoord_succ n (a + 1)
  have b1 := abs_lt.1 (abs_standardCoord_lt (n := n) (j := a) (by omega))
  have b2 := abs_lt.1 (abs_standardCoord_lt (n := n) (j := a + 2) ha)
  rcases le_total η |s - standardCoord n (a + 1)| with h | h
  · rw [dipPath_of_le h, Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [b1.1], by linarith [b2.2]⟩
  · have h3 := norm_dipPath_sub_le h
    have h4 : ‖((standardCoord n (a + 1) : ℝ) : ℂ)‖ ≤ 1 - 2 / ((n : ℝ) + 1) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [b1.1], by linarith [b2.2]⟩
    calc ‖dipPath (standardCoord n (a + 1)) η s‖
        = ‖(dipPath (standardCoord n (a + 1)) η s - (standardCoord n (a + 1) : ℝ)) +
            ((standardCoord n (a + 1) : ℝ) : ℂ)‖ := by rw [sub_add_cancel]
      _ ≤ ‖dipPath (standardCoord n (a + 1)) η s - (standardCoord n (a + 1) : ℝ)‖ +
            ‖((standardCoord n (a + 1) : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 := by linarith

/-- A point of the arc below the puncture `p_{a+1}`, with its parameter between `p_a` and
`p_{a+2}`, does not lie on the closed vertical ray going up from a puncture. -/
theorem dipPath_off_ray {n a : ℕ} {η : ℝ} (hη : 0 < η) {s : ℝ}
    (h1 : standardCoord n a < s) (h2 : s < standardCoord n (a + 2))
    {p : Metric.ball (0 : ℂ) 1} (hp : p ∈ standardPunctures n) :
    ¬((dipPath (standardCoord n (a + 1)) η s - (p : ℂ)).re = 0 ∧
      0 ≤ (dipPath (standardCoord n (a + 1)) η s - (p : ℂ)).im) := by
  obtain ⟨j, hj⟩ := mem_punctures_standardPunctures.1 ⟨p, hp, rfl⟩
  rintro ⟨h3, h4⟩
  rw [← hj, Complex.sub_re, dipPath_re, Complex.ofReal_re] at h3
  rw [← hj, Complex.sub_im, dipPath_im, Complex.ofReal_im, sub_zero] at h4
  have hs : s = standardCoord n j := by linarith
  have hja : (j : ℕ) = a + 1 := by
    rcases Nat.lt_or_ge a (j : ℕ) with h5 | h5
    · rcases Nat.lt_or_ge (j : ℕ) (a + 2) with h6 | h6
      · omega
      · have := standardCoord_le_standardCoord n h6
        linarith
    · have := standardCoord_le_standardCoord n h5
      linarith
  rw [hs, hja, arcDip_self _ hη.le] at h4
  linarith

/-- The pairs of points of the arc below the puncture `p_{a+1}` are lower pairs. -/
theorem isLowerPair_dipPath {n a : ℕ} (ha : a + 2 < n) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 2 / ((n : ℝ) + 1)) {z : ℝ × ℝ} (hz : z ∈ dipDom n a) :
    IsLowerPair (standardPunctures n) (dipPath (standardCoord n (a + 1)) η z.1)
      (dipPath (standardCoord n (a + 1)) η z.2) where
  norm_left := norm_dipPath_le_one ha hη' hz.1 (hz.2.1.trans hz.2.2)
  norm_right := norm_dipPath_le_one ha hη' (hz.1.trans hz.2.1) hz.2.2
  left_off _ hp := dipPath_off_ray hη hz.1 (hz.2.1.trans hz.2.2) hp
  right_off _ hp := dipPath_off_ray hη (hz.1.trans hz.2.1) hz.2.2 hp
  re_ne := by
    rw [dipPath_re, dipPath_re]
    exact hz.2.1.ne

/-- The lift to the cover, by the lower section, of the pairs of points of the arc that runs
from `p_a` to `p_{a+2}` and passes below `p_{a+1}` along a tent of height `η`: the pair
`(x, y)` of parameters goes to the point of the cover above the pair of the points of the arc
with these parameters. -/
noncomputable def dipMap (n a : ℕ) (ha : a + 2 < n) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 2 / ((n : ℝ) + 1)) : C(dipDom n a, LKCover (standardPunctures n)) :=
  lowerSecMap
    ⟨fun z => dipPath (standardCoord n (a + 1)) η (z : ℝ × ℝ).1,
      (continuous_dipPath _ _).comp (continuous_fst.comp continuous_subtype_val)⟩
    ⟨fun z => dipPath (standardCoord n (a + 1)) η (z : ℝ × ℝ).2,
      (continuous_dipPath _ _).comp (continuous_snd.comp continuous_subtype_val)⟩
    fun z => isLowerPair_dipPath ha hη hη' z.2

/-- The value of `dipMap` at a pair of parameters is the lower section `lowerSec` of the pair of the
points of the arc with these parameters. -/
theorem dipMap_apply (n a : ℕ) (ha : a + 2 < n) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 2 / ((n : ℝ) + 1)) (z : dipDom n a) :
    dipMap n a ha hη hη' z = lowerSec (isLowerPair_dipPath ha hη hη' z.2) :=
  rfl

/-- Where both parameters are away from the tent, the lift of the pairs of points of the arc
is the lift of a cell. -/
theorem dipMap_eq_cellMap {n a : ℕ} (ha : a + 2 < n) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 2 / ((n : ℝ) + 1)) {b c : ℕ} (z : dipDom n a) (z' : cellDom n b c)
    (hzz' : (z : ℝ × ℝ) = z') (h1 : η ≤ |(z : ℝ × ℝ).1 - standardCoord n (a + 1)|)
    (h2 : η ≤ |(z : ℝ × ℝ).2 - standardCoord n (a + 1)|) :
    dipMap n a ha hη hη' z = cellMap n b c z' := by
  rw [dipMap_apply, cellMap_apply]
  exact lowerSec_congr _ _ (by rw [dipPath_of_le h1, hzz']) (by rw [dipPath_of_le h2, hzz'])

/-! ### The pairs above the bad set -/

/-- A standard coordinate is a puncture. -/
theorem exists_mem_standardPunctures {n j : ℕ} (hj : j < n) :
    ∃ p ∈ standardPunctures n, (p : ℂ) = (standardCoord n j : ℂ) := by
  obtain ⟨p, hp, hpj⟩ := mem_punctures_standardPunctures.2 ⟨⟨j, hj⟩, rfl⟩
  exact ⟨p, hp, hpj⟩

section Regions

variable {n a : ℕ} (ha : a + 2 < n) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 2 / ((n : ℝ) + 1)) {δ : ℝ}

include ha in
/-- The pairs whose first parameter is within `η` of `p_a` lie above the bad set. -/
theorem dipMap_mem_of_fst_le (hη₃ : 3 * η ≤ 2 / ((n : ℝ) + 1)) (hηδ : η < δ) (z : dipDom n a)
    (hz : (z : ℝ × ℝ).1 ≤ standardCoord n a + η) :
    dipMap n a ha hη hη' z ∈
      over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ) := by
  have e1 := standardCoord_succ n a
  obtain ⟨p, hp, hp'⟩ := exists_mem_standardPunctures (n := n) (j := a) (by omega)
  have h0 := z.2.1
  have h1 : η ≤ |(z : ℝ × ℝ).1 - standardCoord n (a + 1)| :=
    le_trans (by linarith) (neg_le_abs _)
  rw [dipMap_apply]
  refine lowerSec_mem_over_badSet_of_norm_sub_lt _ hp (Or.inl ?_)
  rw [dipPath_of_le h1, hp', ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith)]
  linarith

include ha in
/-- The pairs whose second parameter is within `η` of `p_{a+2}` lie above the bad set. -/
theorem dipMap_mem_of_le_snd (hη₃ : 3 * η ≤ 2 / ((n : ℝ) + 1)) (hηδ : η < δ) (z : dipDom n a)
    (hz : standardCoord n (a + 2) - η ≤ (z : ℝ × ℝ).2) :
    dipMap n a ha hη hη' z ∈
      over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ) := by
  have e2 : standardCoord n (a + 2) = standardCoord n (a + 1) + 2 / ((n : ℝ) + 1) :=
    standardCoord_succ n (a + 1)
  obtain ⟨p, hp, hp'⟩ := exists_mem_standardPunctures (n := n) (j := a + 2) ha
  have h0 := z.2.2.2
  have h1 : η ≤ |(z : ℝ × ℝ).2 - standardCoord n (a + 1)| :=
    le_trans (by linarith) (le_abs_self _)
  rw [dipMap_apply]
  refine lowerSec_mem_over_badSet_of_norm_sub_lt _ hp (Or.inr ?_)
  rw [dipPath_of_le h1, hp', ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_neg (by linarith)]
  linarith

/-- The pairs of parameters at distance at most `r` lie above the bad set, for `2 r < δ`. -/
theorem dipMap_mem_of_sub_le {r : ℝ} (hr : 2 * r < δ) (z : dipDom n a)
    (hz : (z : ℝ × ℝ).2 - (z : ℝ × ℝ).1 ≤ r) :
    dipMap n a ha hη hη' z ∈
      over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ) := by
  have h0 := z.2.2.1
  rw [dipMap_apply]
  refine lowerSec_mem_over_badSet_of_norm_sub_lt' _ ?_
  have h1 := norm_dipPath_sub_dipPath_le (standardCoord n (a + 1)) η (z : ℝ × ℝ).1
    (z : ℝ × ℝ).2
  rw [abs_of_neg (by linarith)] at h1
  linarith

include ha in
/-- The pairs whose first point is on the tent lie above the bad set. -/
theorem dipMap_mem_of_abs_fst_le (hηδ : η < δ) (z : dipDom n a)
    (hz : |(z : ℝ × ℝ).1 - standardCoord n (a + 1)| ≤ η) :
    dipMap n a ha hη hη' z ∈
      over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ) := by
  obtain ⟨p, hp, hp'⟩ := exists_mem_standardPunctures (n := n) (j := a + 1) (by omega)
  rw [dipMap_apply]
  refine lowerSec_mem_over_badSet_of_norm_sub_lt _ hp (Or.inl ?_)
  rw [hp']
  linarith [norm_dipPath_sub_le hz]

include ha in
/-- The pairs whose second point is on the tent lie above the bad set. -/
theorem dipMap_mem_of_abs_snd_le (hηδ : η < δ) (z : dipDom n a)
    (hz : |(z : ℝ × ℝ).2 - standardCoord n (a + 1)| ≤ η) :
    dipMap n a ha hη hη' z ∈
      over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ) := by
  obtain ⟨p, hp, hp'⟩ := exists_mem_standardPunctures (n := n) (j := a + 1) (by omega)
  rw [dipMap_apply]
  refine lowerSec_mem_over_badSet_of_norm_sub_lt _ hp (Or.inr ?_)
  rw [hp']
  linarith [norm_dipPath_sub_le hz]

end Regions

/-! ### The decomposition into cells -/

/-- The three corners of the truncated triangle of the pairs of parameters of the arc lie in
its domain. -/
theorem dipCorner_mem {n a : ℕ} {η : ℝ} (hη : 0 < η) (hη' : 3 * η < 2 / ((n : ℝ) + 1)) :
    (standardCoord n a + η, standardCoord n a + 2 * η) ∈ dipDom n a ∧
      (standardCoord n (a + 2) - 2 * η, standardCoord n (a + 2) - η) ∈ dipDom n a ∧
      (standardCoord n a + η, standardCoord n (a + 2) - η) ∈ dipDom n a := by
  have e1 := standardCoord_succ n a
  have e2 : standardCoord n (a + 2) = standardCoord n (a + 1) + 2 / ((n : ℝ) + 1) :=
    standardCoord_succ n (a + 1)
  simp only [mem_dipDom]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> linarith

/-- **The pairs of points of the arc that dips below a puncture, in cells.**  The class of
the truncated triangle of the pairs of points of the arc from `p_a` to `p_{a+2}` that passes
below `p_{a+1}`, lifted by the lower section, is the sum of the triangle cell of the edge from
`p_a` to `p_{a+1}`, of the square cell of the two edges and of the triangle cell of the edge
from `p_{a+1}` to `p_{a+2}`, in the relative homology modulo the part above
`PairConfig.badSet _ 2 δ`, for `2 η < δ`. -/
theorem ofTriangle_dipMap (n a : ℕ) (ha : a + 2 < n) {η δ : ℝ} (hη : 0 < η)
    (hη' : 3 * η < 2 / ((n : ℝ) + 1)) (hηδ : 2 * η < δ) :
    relativeHomology.ofTriangle ℤ (convex_dipDom n a) Set.univ
        (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))
        (Set.subset_univ _) (dipMap n a ha hη (by linarith))
        ⟨(standardCoord n a + η, standardCoord n a + 2 * η), (dipCorner_mem hη hη').1⟩
        ⟨(standardCoord n (a + 2) - 2 * η, standardCoord n (a + 2) - η),
          (dipCorner_mem hη hη').2.1⟩
        ⟨(standardCoord n a + η, standardCoord n (a + 2) - η), (dipCorner_mem hη hη').2.2⟩ =
      triCell n ⟨a, by omega⟩ δ hη hη' +
          sqCell n (a := ⟨a, by omega⟩) (b := ⟨a + 1, by omega⟩)
            (Fin.mk_lt_mk.2 (Nat.lt_succ_self a)) δ hη hη' +
        triCell n ⟨a + 1, by omega⟩ δ hη hη' := by
  have e1 := standardCoord_succ n a
  have e2 : standardCoord n (a + 2) = standardCoord n (a + 1) + 2 / ((n : ℝ) + 1) :=
    standardCoord_succ n (a + 1)
  have hη'' : η ≤ 2 / ((n : ℝ) + 1) := by linarith
  have hQ' : ∀ x y : ℝ, standardCoord n a < x → x < y → y < standardCoord n (a + 2) →
      (x, y) ∈ dipDom n a := fun x y h1 h2 h3 => ⟨h1, h2, h3⟩
  refine (relativeHomology.ofTriangle_planeCut (convex_dipDom n a) ℤ (Set.subset_univ _)
    (fun _ => Set.mem_univ _) hη (by linarith) (by linarith) hQ'
    (dipMap_mem_of_fst_le ha hη hη'' (by linarith) (by linarith))
    (dipMap_mem_of_le_snd ha hη hη'' (by linarith) (by linarith))
    (dipMap_mem_of_sub_le ha hη hη'' hηδ)
    (dipMap_mem_of_abs_fst_le ha hη hη'' (by linarith))
    (dipMap_mem_of_abs_snd_le ha hη hη'' (by linarith))).trans ?_
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine relativeHomology.ofTriangle_congr_of_convex ℤ (Set.subset_univ _) (convex_dipDom n a)
      (convex_cellDom n a a)
      (K := (LinearMap.fst ℝ ℝ ℝ) ⁻¹' Set.Iic (standardCoord n (a + 1) - η) ∩
        (LinearMap.snd ℝ ℝ ℝ) ⁻¹' Set.Iic (standardCoord n (a + 1) - η))
      (((convex_Iic _).linear_preimage _).inter ((convex_Iic _).linear_preimage _))
      (fun z z' hzz' hz => dipMap_eq_cellMap ha hη hη'' z z' hzz'
        (le_trans (by linarith [show (z : ℝ × ℝ).1 ≤ standardCoord n (a + 1) - η from hz.1])
          (neg_le_abs _))
        (le_trans (by linarith [show (z : ℝ × ℝ).2 ≤ standardCoord n (a + 1) - η from hz.2])
          (neg_le_abs _))) rfl rfl rfl ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · show standardCoord n a + η ≤ standardCoord n (a + 1) - η
      linarith
    · show standardCoord n a + 2 * η ≤ standardCoord n (a + 1) - η
      linarith
    · show standardCoord n (a + 1) - 2 * η ≤ standardCoord n (a + 1) - η
      linarith
    · show standardCoord n (a + 1) - η ≤ standardCoord n (a + 1) - η
      linarith
    · show standardCoord n a + η ≤ standardCoord n (a + 1) - η
      linarith
    · show standardCoord n (a + 1) - η ≤ standardCoord n (a + 1) - η
      linarith
  · refine relativeHomology.ofSquare_congr_of_convex ℤ (Set.subset_univ _) (convex_dipDom n a)
      (convex_cellDom n a (a + 1)) (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
      (K := (LinearMap.fst ℝ ℝ ℝ) ⁻¹' Set.Iic (standardCoord n (a + 1) - η) ∩
        (LinearMap.snd ℝ ℝ ℝ) ⁻¹' Set.Ici (standardCoord n (a + 1) + η))
      (((convex_Iic _).linear_preimage _).inter ((convex_Ici _).linear_preimage _))
      (fun z z' hzz' hz => dipMap_eq_cellMap ha hη hη'' z z' hzz'
        (le_trans (by linarith [show (z : ℝ × ℝ).1 ≤ standardCoord n (a + 1) - η from hz.1])
          (neg_le_abs _))
        (le_trans (by linarith [show standardCoord n (a + 1) + η ≤ (z : ℝ × ℝ).2 from hz.2])
          (le_abs_self _))) rfl rfl rfl rfl ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · show standardCoord n a + η ≤ standardCoord n (a + 1) - η
      linarith
    · show standardCoord n (a + 1) + η ≤ standardCoord n (a + 1) + η
      linarith
    · show standardCoord n (a + 1) - η ≤ standardCoord n (a + 1) - η
      linarith
    · show standardCoord n (a + 1) + η ≤ standardCoord n (a + 1) + η
      linarith
    · show standardCoord n (a + 1) - η ≤ standardCoord n (a + 1) - η
      linarith
    · show standardCoord n (a + 1) + η ≤ standardCoord n (a + 2) - η
      linarith
    · show standardCoord n a + η ≤ standardCoord n (a + 1) - η
      linarith
    · show standardCoord n (a + 1) + η ≤ standardCoord n (a + 2) - η
      linarith
  · refine relativeHomology.ofTriangle_congr_of_convex ℤ (Set.subset_univ _) (convex_dipDom n a)
      (convex_cellDom n (a + 1) (a + 1))
      (K := (LinearMap.fst ℝ ℝ ℝ) ⁻¹' Set.Ici (standardCoord n (a + 1) + η) ∩
        (LinearMap.snd ℝ ℝ ℝ) ⁻¹' Set.Ici (standardCoord n (a + 1) + η))
      (((convex_Ici _).linear_preimage _).inter ((convex_Ici _).linear_preimage _))
      (fun z z' hzz' hz => dipMap_eq_cellMap ha hη hη'' z z' hzz'
        (le_trans (by linarith [show standardCoord n (a + 1) + η ≤ (z : ℝ × ℝ).1 from hz.1])
          (le_abs_self _))
        (le_trans (by linarith [show standardCoord n (a + 1) + η ≤ (z : ℝ × ℝ).2 from hz.2])
          (le_abs_self _))) rfl rfl rfl ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · show standardCoord n (a + 1) + η ≤ standardCoord n (a + 1) + η
      linarith
    · show standardCoord n (a + 1) + η ≤ standardCoord n (a + 1) + 2 * η
      linarith
    · show standardCoord n (a + 1) + η ≤ standardCoord n (a + 2) - 2 * η
      linarith
    · show standardCoord n (a + 1) + η ≤ standardCoord n (a + 2) - η
      linarith
    · show standardCoord n (a + 1) + η ≤ standardCoord n (a + 1) + η
      linarith
    · show standardCoord n (a + 1) + η ≤ standardCoord n (a + 2) - η
      linarith

/-! ### The arc at the time `0` of the isotopy -/

/-- The puncture `p_{a+1}` lies half a step to the left of the midpoint of `p_{a+1}` and
`p_{a+2}`. -/
theorem standardMid_succ_sub (n a : ℕ) :
    standardMid n (a + 1) - 2 / ((n : ℝ) + 1) / 2 = standardCoord n (a + 1) := by
  have h := two_mul_standardMid n (a + 1)
  have e2 := standardCoord_succ n (a + 1)
  linarith

/-- The closed truncated triangle of the pairs of parameters on the edge from `p_a` to
`p_{a+1}`: the pairs `(x, y)` with `p_a + η ≤ x`, `x + η ≤ y` and `y ≤ p_{a+1} - η`. -/
def triDom (n a : ℕ) (η : ℝ) : Set (ℝ × ℝ) :=
  {z | standardCoord n a + η ≤ z.1 ∧ z.1 + η ≤ z.2 ∧ z.2 ≤ standardCoord n (a + 1) - η}

/-- A pair `z` of real numbers lies in `triDom n a η` if and only if it satisfies `p_a + η ≤ z.1`,
`z.1 + η ≤ z.2` and `z.2 ≤ p_{a+1} - η`, where `p_j` is the `j`-th standard coordinate. -/
theorem mem_triDom {n a : ℕ} {η : ℝ} {z : ℝ × ℝ} :
    z ∈ triDom n a η ↔
      standardCoord n a + η ≤ z.1 ∧ z.1 + η ≤ z.2 ∧ z.2 ≤ standardCoord n (a + 1) - η :=
  Iff.rfl

/-- The set `triDom n a η` is convex. -/
theorem convex_triDom (n a : ℕ) (η : ℝ) : Convex ℝ (triDom n a η) := by
  have h1 : IsLinearMap ℝ (fun z : ℝ × ℝ => z.1) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have h2 : IsLinearMap ℝ (fun z : ℝ × ℝ => z.2) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have h3 : IsLinearMap ℝ (fun z : ℝ × ℝ => z.2 - z.1) :=
    ⟨fun x y => by simp only [Prod.fst_add, Prod.snd_add]; ring,
      fun c x => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring⟩
  have e : triDom n a η = {z : ℝ × ℝ | standardCoord n a + η ≤ z.1} ∩
      {z : ℝ × ℝ | η ≤ z.2 - z.1} ∩ {z : ℝ × ℝ | z.2 ≤ standardCoord n (a + 1) - η} := by
    ext z
    simp only [mem_triDom, Set.mem_inter_iff, Set.mem_ofPred_eq, le_sub_iff_add_le']
    tauto
  rw [e]
  exact ((convex_halfSpace_ge h1 _).inter (convex_halfSpace_ge h3 _)).inter
    (convex_halfSpace_le h2 _)

/-- The three corners of the truncated triangle. -/
theorem triDomCorner_mem {n a : ℕ} {η : ℝ} (hη' : 3 * η ≤ 2 / ((n : ℝ) + 1)) :
    (standardCoord n a + η, standardCoord n a + 2 * η) ∈ triDom n a η ∧
      (standardCoord n (a + 1) - 2 * η, standardCoord n (a + 1) - η) ∈ triDom n a η ∧
      (standardCoord n a + η, standardCoord n (a + 1) - η) ∈ triDom n a η := by
  have e1 := standardCoord_succ n a
  simp only [mem_triDom]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> linarith

/-- On the left edge of the truncated triangle the first parameter is `p_a + η`. -/
theorem fst_eq_of_mem_segment_triDom {n a : ℕ} {η : ℝ} (z : triDom n a η)
    (hz : (z : ℝ × ℝ) ∈ segment ℝ
      ((standardCoord n a + η, standardCoord n a + 2 * η) : ℝ × ℝ)
      (standardCoord n a + η, standardCoord n (a + 1) - η)) :
    (z : ℝ × ℝ).1 = standardCoord n a + η :=
  le_antisymm
    (((convex_Iic (standardCoord n a + η)).linear_preimage (LinearMap.fst ℝ ℝ ℝ)).segment_subset
      (le_refl (standardCoord n a + η)) (le_refl (standardCoord n a + η)) hz) z.2.1

/-- On the upper edge of the truncated triangle the second parameter is `p_{a+1} - η`. -/
theorem snd_eq_of_mem_segment_triDom {n a : ℕ} {η : ℝ} (z : triDom n a η)
    (hz : (z : ℝ × ℝ) ∈ segment ℝ
      ((standardCoord n (a + 1) - 2 * η, standardCoord n (a + 1) - η) : ℝ × ℝ)
      (standardCoord n a + η, standardCoord n (a + 1) - η)) :
    (z : ℝ × ℝ).2 = standardCoord n (a + 1) - η :=
  le_antisymm z.2.2.2
    (((convex_Ici (standardCoord n (a + 1) - η)).linear_preimage
      (LinearMap.snd ℝ ℝ ℝ)).segment_subset (le_refl (standardCoord n (a + 1) - η))
      (le_refl (standardCoord n (a + 1) - η)) hz)

/-- On the diagonal edge of the truncated triangle the two parameters differ by `η`. -/
theorem snd_eq_fst_add_of_mem_segment_triDom {n a : ℕ} {η : ℝ} (z : triDom n a η)
    (hz : (z : ℝ × ℝ) ∈ segment ℝ
      ((standardCoord n a + η, standardCoord n a + 2 * η) : ℝ × ℝ)
      (standardCoord n (a + 1) - 2 * η, standardCoord n (a + 1) - η)) :
    (z : ℝ × ℝ).2 = (z : ℝ × ℝ).1 + η := by
  have h1 : (z : ℝ × ℝ).2 - (z : ℝ × ℝ).1 ≤ η :=
    ((convex_Iic η).linear_preimage (LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ)).segment_subset
      (show standardCoord n a + 2 * η - (standardCoord n a + η) ≤ η by linarith)
      (show standardCoord n (a + 1) - η - (standardCoord n (a + 1) - 2 * η) ≤ η by linarith) hz
  linarith [z.2.2.1]

/-- The reparametrisation `arcStretch` maps the pairs of the truncated triangle of the edge
from `p_a` to `p_{a+1}` to pairs of parameters of the arc from `p_a` to `p_{a+2}`. -/
theorem arcStretch_mem_dipDom {n a : ℕ} {η : ℝ} (hη : 0 < η) (hη' : 2 * η < 2 / ((n : ℝ) + 1))
    {z : ℝ × ℝ} (hz : z ∈ triDom n a η) :
    (arcStretch (standardMid n (a + 1)) (2 / ((n : ℝ) + 1)) η z.1,
      arcStretch (standardMid n (a + 1)) (2 / ((n : ℝ) + 1)) η z.2) ∈ dipDom n a := by
  have hd : (0 : ℝ) < 2 / ((n : ℝ) + 1) := by positivity
  have e1 := standardCoord_succ n a
  have e2 : standardCoord n (a + 2) = standardCoord n (a + 1) + 2 / ((n : ℝ) + 1) :=
    standardCoord_succ n (a + 1)
  have em := standardMid_succ_sub n a
  have hS := strictMono_arcStretch (m := standardMid n (a + 1)) hd.le hη'
  obtain ⟨h1, h2, h3⟩ := hz
  have hlo : arcStretch (standardMid n (a + 1)) (2 / ((n : ℝ) + 1)) η (standardCoord n a + η) =
      standardCoord n a + η := arcStretch_of_le (by linarith)
  have hhi : arcStretch (standardMid n (a + 1)) (2 / ((n : ℝ) + 1)) η
      (standardCoord n (a + 1) - η) = standardCoord n (a + 2) - η := by
    have h := arcStretch_right (m := standardMid n (a + 1)) hη'
    have e : standardCoord n (a + 1) - η =
        standardMid n (a + 1) - 2 / ((n : ℝ) + 1) / 2 - η := by linarith
    rw [e, h]
    linarith
  refine ⟨?_, hS (by linarith [hη]), ?_⟩
  · have := hS.monotone h1
    show standardCoord n a < arcStretch _ _ η z.1
    linarith
  · have := hS.monotone h3
    show arcStretch _ _ η z.2 < standardCoord n (a + 2)
    linarith

/-- The pairs of the truncated triangle of the edge from `p_a` to `p_{a+1}`, reparametrised by
`arcStretch`, as pairs of parameters of the arc from `p_a` to `p_{a+2}`. -/
noncomputable def arcStretchMap (n a : ℕ) {η : ℝ} (hη : 0 < η)
    (hη' : 2 * η < 2 / ((n : ℝ) + 1)) : C(triDom n a η, dipDom n a) where
  toFun z := ⟨_, arcStretch_mem_dipDom hη hη' z.2⟩
  continuous_toFun := by
    have h := continuous_arcStretch (standardMid n (a + 1)) (2 / ((n : ℝ) + 1)) η
    exact Continuous.subtype_mk
      ((h.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (h.comp (continuous_snd.comp continuous_subtype_val))) _

/-- At the time `0` of the isotopy the pairs of points of the arc are lower pairs. -/
theorem isLowerPair_arcIsotopy_zero {n a : ℕ} (ha : a + 2 < n) {η : ℝ} (hη : 0 < η)
    (hη' : 2 * η < 2 / ((n : ℝ) + 1)) {z : ℝ × ℝ} (hz : z ∈ triDom n a η) :
    IsLowerPair (standardPunctures n)
      (arcIsotopy (standardMid n (a + 1)) (2 / ((n : ℝ) + 1)) η 0 z.1)
      (arcIsotopy (standardMid n (a + 1)) (2 / ((n : ℝ) + 1)) η 0 z.2) := by
  have h := isLowerPair_dipPath ha hη (by linarith) (arcStretch_mem_dipDom hη hη' hz)
  rw [arcIsotopy_zero, arcIsotopy_zero, standardMid_succ_sub]
  exact h

/-- **The arc at the time `0` of the isotopy, in cells.**  Let `e₀` be a continuous map to
the cover, defined on a convex set of pairs of parameters, which on the truncated triangle of
the edge from `p_a` to `p_{a+1}` is the lower section at the pairs of points of the arc
`arcIsotopy _ _ η 0`.  Then the class of that triangle through `e₀` is the sum of the triangle
cell of the edge from `p_a` to `p_{a+1}`, of the square cell of the two edges and of the
triangle cell of the edge from `p_{a+1}` to `p_{a+2}`, modulo the part above
`PairConfig.badSet _ 2 δ`, for `8 η < δ`. -/
theorem ofTriangle_eq_cells_of_arcIsotopy_zero (n a : ℕ) (ha : a + 2 < n) {η δ : ℝ}
    (hη : 0 < η) (hη' : 6 * η ≤ 2 / ((n : ℝ) + 1)) (hηδ : 8 * η < δ) {Q : Set (ℝ × ℝ)}
    (hQ : Convex ℝ Q) (e₀ : C(Q, LKCover (standardPunctures n)))
    (he : ∀ z : Q, (z : ℝ × ℝ) ∈ triDom n a η →
      ∃ h : IsLowerPair (standardPunctures n)
          (arcIsotopy (standardMid n (a + 1)) (2 / ((n : ℝ) + 1)) η 0 (z : ℝ × ℝ).1)
          (arcIsotopy (standardMid n (a + 1)) (2 / ((n : ℝ) + 1)) η 0 (z : ℝ × ℝ).2),
        e₀ z = lowerSec h)
    {A B C : Q} (hA : (A : ℝ × ℝ) = (standardCoord n a + η, standardCoord n a + 2 * η))
    (hB : (B : ℝ × ℝ) = (standardCoord n (a + 1) - 2 * η, standardCoord n (a + 1) - η))
    (hC : (C : ℝ × ℝ) = (standardCoord n a + η, standardCoord n (a + 1) - η)) :
    relativeHomology.ofTriangle ℤ hQ Set.univ
        (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))
        (Set.subset_univ _) e₀ A B C =
      triCell n ⟨a, by omega⟩ δ hη (by linarith) +
          sqCell n (a := ⟨a, by omega⟩) (b := ⟨a + 1, by omega⟩)
            (Fin.mk_lt_mk.2 (Nat.lt_succ_self a)) δ hη (by linarith) +
        triCell n ⟨a + 1, by omega⟩ δ hη (by linarith) := by
  have hd : (0 : ℝ) < 2 / ((n : ℝ) + 1) := by positivity
  have e1 := standardCoord_succ n a
  have e2 : standardCoord n (a + 2) = standardCoord n (a + 1) + 2 / ((n : ℝ) + 1) :=
    standardCoord_succ n (a + 1)
  have em := standardMid_succ_sub n a
  have hη₁ : η ≤ 2 / ((n : ℝ) + 1) := by linarith
  have hη₂ : 2 * η < 2 / ((n : ℝ) + 1) := by linarith
  have hη₃ : 3 * η < 2 / ((n : ℝ) + 1) := by linarith
  have hT := convex_triDom n a η
  have hc := triDomCorner_mem (n := n) (a := a) hη₃.le
  -- the arc, its pairs, and the two parametrisations
  have hS := strictMono_arcStretch (m := standardMid n (a + 1)) hd.le hη₂
  have hSlo : arcStretch (standardMid n (a + 1)) (2 / ((n : ℝ) + 1)) η (standardCoord n a + η) =
      standardCoord n a + η := arcStretch_of_le (by linarith)
  have hShi : arcStretch (standardMid n (a + 1)) (2 / ((n : ℝ) + 1)) η
      (standardCoord n (a + 1) - η) = standardCoord n (a + 2) - η := by
    have h := arcStretch_right (m := standardMid n (a + 1)) hη₂
    have e : standardCoord n (a + 1) - η =
        standardMid n (a + 1) - 2 / ((n : ℝ) + 1) / 2 - η := by linarith
    rw [e, h]
    linarith
  have hSlip : ∀ x x' : ℝ, x ≤ x' →
      arcStretch (standardMid n (a + 1)) (2 / ((n : ℝ) + 1)) η x' -
        arcStretch (standardMid n (a + 1)) (2 / ((n : ℝ) + 1)) η x ≤ 4 * (x' - x) := by
    intro x x' hxx'
    have h1 := abs_arcStretch_sub_le (m := standardMid n (a + 1)) hd.le hη₂ x' x
    have h2 : 2 * (2 / ((n : ℝ) + 1)) / (2 / ((n : ℝ) + 1) - 2 * η) ≤ 3 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    rw [abs_of_nonneg (sub_nonneg.2 hxx')] at h1
    have h3 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 hxx')
    linarith [le_abs_self (arcStretch (standardMid n (a + 1)) (2 / ((n : ℝ) + 1)) η x' -
      arcStretch (standardMid n (a + 1)) (2 / ((n : ℝ) + 1)) η x)]
  obtain ⟨κ, hκ0, hκ⟩ : ∃ κ : ℝ, 0 ≤ κ ∧
      κ * (2 / ((n : ℝ) + 1) - 3 * η) = 2 * (2 / ((n : ℝ) + 1)) - 3 * η :=
    ⟨(2 * (2 / ((n : ℝ) + 1)) - 3 * η) / (2 / ((n : ℝ) + 1) - 3 * η),
      div_nonneg (by linarith) (by linarith), div_mul_cancel₀ _ (by linarith)⟩
  have hgmem : ∀ z : triDom n a η,
      (standardCoord n a + η + κ * ((z : ℝ × ℝ).1 - (standardCoord n a + η)),
        standardCoord n a + 2 * η + κ * ((z : ℝ × ℝ).2 - (standardCoord n a + 2 * η))) ∈
        dipDom n a := by
    intro z
    obtain ⟨h1, h2, h3⟩ := z.2
    have k1 := mul_nonneg hκ0 (sub_nonneg.2 h1)
    have k2 := mul_nonneg hκ0 (sub_nonneg.2 h2)
    have k3 := mul_le_mul_of_nonneg_left
      (show (z : ℝ × ℝ).2 - (standardCoord n a + 2 * η) ≤ 2 / ((n : ℝ) + 1) - 3 * η by linarith)
      hκ0
    refine ⟨?_, ?_, ?_⟩
    · show standardCoord n a < standardCoord n a + η + κ * ((z : ℝ × ℝ).1 - (standardCoord n a + η))
      linarith
    · show standardCoord n a + η + κ * ((z : ℝ × ℝ).1 - (standardCoord n a + η)) <
        standardCoord n a + 2 * η + κ * ((z : ℝ × ℝ).2 - (standardCoord n a + 2 * η))
      linarith
    · show standardCoord n a + 2 * η + κ * ((z : ℝ × ℝ).2 - (standardCoord n a + 2 * η)) <
        standardCoord n (a + 2)
      linarith
  obtain ⟨g, hg⟩ : ∃ g : C(triDom n a η, dipDom n a), ∀ z : triDom n a η,
      (g z : ℝ × ℝ) = (standardCoord n a + η + κ * ((z : ℝ × ℝ).1 - (standardCoord n a + η)),
        standardCoord n a + 2 * η + κ * ((z : ℝ × ℝ).2 - (standardCoord n a + 2 * η))) :=
    ⟨⟨fun z => ⟨_, hgmem z⟩, Continuous.subtype_mk (by fun_prop) _⟩, fun _ => rfl⟩
  have hf : ∀ z : triDom n a η, (arcStretchMap n a hη hη₂ z : ℝ × ℝ) =
      (arcStretch (standardMid n (a + 1)) (2 / ((n : ℝ) + 1)) η (z : ℝ × ℝ).1,
        arcStretch (standardMid n (a + 1)) (2 / ((n : ℝ) + 1)) η (z : ℝ × ℝ).2) := fun _ => rfl
  -- step 0: the given map is the lift of the stretched pairs
  have step0 : relativeHomology.ofTriangle ℤ hQ Set.univ
        (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))
        (Set.subset_univ _) e₀ A B C =
      relativeHomology.ofTriangle ℤ hT Set.univ
        (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))
        (Set.subset_univ _) ((dipMap n a ha hη hη₁).comp (arcStretchMap n a hη hη₂))
        ⟨_, hc.1⟩ ⟨_, hc.2.1⟩ ⟨_, hc.2.2⟩ := by
    refine relativeHomology.ofTriangle_congr_of_convex ℤ (Set.subset_univ _) hQ hT hT
      (fun z₁ z₂ h12 hz => ?_) hA hB hC (hA ▸ hc.1) (hB ▸ hc.2.1) (hC ▸ hc.2.2)
    obtain ⟨h, e⟩ := he z₁ hz
    rw [e]
    show lowerSec h = lowerSec (isLowerPair_dipPath ha hη hη₁ (arcStretchMap n a hη hη₂ z₂).2)
    refine lowerSec_congr _ _ ?_ ?_
    · rw [arcIsotopy_zero, em, h12]
      rfl
    · rw [arcIsotopy_zero, em, h12]
      rfl
  -- step 1: from the stretched parameter to the affine one
  have hac : SegmentJointlyMapsTo (dipMap n a ha hη hη₁)
      (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))
      (arcStretchMap n a hη hη₂) g ⟨_, hc.1⟩ ⟨_, hc.2.2⟩ := by
    refine SegmentJointlyMapsTo.of_convex
      (K := (LinearMap.fst ℝ ℝ ℝ) ⁻¹' Set.Iic (standardCoord n a + η))
      ((convex_Iic _).linear_preimage _)
      (dipMap_mem_of_fst_le ha hη hη₁ hη₃.le (by linarith)) (fun z hz => ?_) (fun z hz => ?_)
    · show (arcStretchMap n a hη hη₂ z : ℝ × ℝ).1 ≤ standardCoord n a + η
      rw [hf, fst_eq_of_mem_segment_triDom z hz, hSlo]
    · show (g z : ℝ × ℝ).1 ≤ standardCoord n a + η
      rw [hg, fst_eq_of_mem_segment_triDom z hz]
      linarith
  have hbc : SegmentJointlyMapsTo (dipMap n a ha hη hη₁)
      (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))
      (arcStretchMap n a hη hη₂) g ⟨_, hc.2.1⟩ ⟨_, hc.2.2⟩ := by
    refine SegmentJointlyMapsTo.of_convex
      (K := (LinearMap.snd ℝ ℝ ℝ) ⁻¹' Set.Ici (standardCoord n (a + 2) - η))
      ((convex_Ici _).linear_preimage _)
      (dipMap_mem_of_le_snd ha hη hη₁ hη₃.le (by linarith)) (fun z hz => ?_) (fun z hz => ?_)
    · show standardCoord n (a + 2) - η ≤ (arcStretchMap n a hη hη₂ z : ℝ × ℝ).2
      rw [hf, snd_eq_of_mem_segment_triDom z hz, hShi]
    · show standardCoord n (a + 2) - η ≤ (g z : ℝ × ℝ).2
      rw [hg, snd_eq_of_mem_segment_triDom z hz]
      have : standardCoord n (a + 1) - η - (standardCoord n a + 2 * η) =
          2 / ((n : ℝ) + 1) - 3 * η := by linarith
      show standardCoord n (a + 2) - η ≤ standardCoord n a + 2 * η +
        κ * (standardCoord n (a + 1) - η - (standardCoord n a + 2 * η))
      rw [this, hκ]
      linarith
  have hab : SegmentJointlyMapsTo (dipMap n a ha hη hη₁)
      (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))
      (arcStretchMap n a hη hη₂) g ⟨_, hc.1⟩ ⟨_, hc.2.1⟩ := by
    refine SegmentJointlyMapsTo.of_convex
      (K := (LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ) ⁻¹' Set.Iic (4 * η))
      ((convex_Iic _).linear_preimage _)
      (fun ω hω => dipMap_mem_of_sub_le ha hη hη₁ (r := 4 * η) (by linarith) ω hω)
      (fun z hz => ?_) (fun z hz => ?_)
    · have hz3 := snd_eq_fst_add_of_mem_segment_triDom z hz
      show (arcStretchMap n a hη hη₂ z : ℝ × ℝ).2 - (arcStretchMap n a hη hη₂ z : ℝ × ℝ).1 ≤
        4 * η
      rw [hf]
      have := hSlip (z : ℝ × ℝ).1 (z : ℝ × ℝ).2 (by linarith)
      show arcStretch _ _ η (z : ℝ × ℝ).2 - arcStretch _ _ η (z : ℝ × ℝ).1 ≤ 4 * η
      linarith
    · show (g z : ℝ × ℝ).2 - (g z : ℝ × ℝ).1 ≤ 4 * η
      rw [hg, snd_eq_fst_add_of_mem_segment_triDom z hz]
      show standardCoord n a + 2 * η + κ * ((z : ℝ × ℝ).1 + η - (standardCoord n a + 2 * η)) -
        (standardCoord n a + η + κ * ((z : ℝ × ℝ).1 - (standardCoord n a + η))) ≤ 4 * η
      have : κ * ((z : ℝ × ℝ).1 + η - (standardCoord n a + 2 * η)) =
          κ * ((z : ℝ × ℝ).1 - (standardCoord n a + η)) := by ring
      linarith
  have step1 := relativeHomology.ofTriangle_comp_eq_of_convex hT ℤ (Set.subset_univ
      (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ)))
    (convex_dipDom n a) (dipMap n a ha hη hη₁) (fun _ => Set.mem_univ _)
    (arcStretchMap n a hη hη₂) g hab hbc hac
  -- step 2: the affine parameter carries the triangle to the big one
  have step2 := relativeHomology.ofTriangle_eq_of_affine hT (convex_dipDom n a) ℤ
    (Set.subset_univ (over (standardPunctures n)
      (PairConfig.badSet (standardPunctures n) 2 δ)))
    (Φ := (dipMap n a ha hη hη₁).comp g) (Ψ := dipMap n a ha hη hη₁) (fun _ => Set.mem_univ _) g
    (κ • LinearMap.id)
    (standardCoord n a + η - κ * (standardCoord n a + η),
      standardCoord n a + 2 * η - κ * (standardCoord n a + 2 * η))
    (fun z => by
      rw [hg]
      refine Prod.ext ?_ ?_
      · show _ = κ * (z : ℝ × ℝ).1 + (standardCoord n a + η - κ * (standardCoord n a + η))
        ring
      · show _ = κ * (z : ℝ × ℝ).2 +
          (standardCoord n a + 2 * η - κ * (standardCoord n a + 2 * η))
        ring)
    (fun _ => rfl) ⟨_, hc.1⟩ ⟨_, hc.2.1⟩ ⟨_, hc.2.2⟩
  have k1 : standardCoord n (a + 1) - 2 * η - (standardCoord n a + η) =
      2 / ((n : ℝ) + 1) - 3 * η := by linarith
  have k2 : standardCoord n (a + 1) - η - (standardCoord n a + 2 * η) =
      2 / ((n : ℝ) + 1) - 3 * η := by linarith
  have gA : g ⟨_, hc.1⟩ = ⟨(standardCoord n a + η, standardCoord n a + 2 * η),
      (dipCorner_mem hη hη₃).1⟩ := by
    apply Subtype.ext
    rw [hg]
    refine Prod.ext ?_ ?_
    · show standardCoord n a + η + κ * (standardCoord n a + η - (standardCoord n a + η)) = _
      ring
    · show standardCoord n a + 2 * η +
        κ * (standardCoord n a + 2 * η - (standardCoord n a + 2 * η)) = _
      ring
  have gB : g ⟨_, hc.2.1⟩ = ⟨(standardCoord n (a + 2) - 2 * η, standardCoord n (a + 2) - η),
      (dipCorner_mem hη hη₃).2.1⟩ := by
    apply Subtype.ext
    rw [hg]
    refine Prod.ext ?_ ?_
    · show standardCoord n a + η +
        κ * (standardCoord n (a + 1) - 2 * η - (standardCoord n a + η)) = _
      rw [k1, hκ]
      show _ = standardCoord n (a + 2) - 2 * η
      linarith
    · show standardCoord n a + 2 * η +
        κ * (standardCoord n (a + 1) - η - (standardCoord n a + 2 * η)) = _
      rw [k2, hκ]
      show _ = standardCoord n (a + 2) - η
      linarith
  have gC : g ⟨_, hc.2.2⟩ = ⟨(standardCoord n a + η, standardCoord n (a + 2) - η),
      (dipCorner_mem hη hη₃).2.2⟩ := by
    apply Subtype.ext
    rw [hg]
    refine Prod.ext ?_ ?_
    · show standardCoord n a + η + κ * (standardCoord n a + η - (standardCoord n a + η)) = _
      ring
    · show standardCoord n a + 2 * η +
        κ * (standardCoord n (a + 1) - η - (standardCoord n a + 2 * η)) = _
      rw [k2, hκ]
      show _ = standardCoord n (a + 2) - η
      linarith
  rw [step0, step1, step2, gA, gB, gC]
  exact ofTriangle_dipMap n a ha hη hη₃ (by linarith)

end LKCover

end Braid
