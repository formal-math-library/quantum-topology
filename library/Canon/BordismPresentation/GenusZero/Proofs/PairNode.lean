/-
A node of two neighbouring holes, and the half twist at it.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ModelHomeo
import Canon.Lemmas.BordismPresentation.GenusZero.TreeGeometry
import Canon.Surface.LegoGraph.Witnesses.FusionCharts

/-!
# The node of two neighbouring holes

Some bracketing has a node whose blocks are the holes `i` and `i + 1`.  Every other node either
avoids the disc of this node or contains it in one of its blocks.  The half twist of the standard
pair of pants, read at the node, translates the two holes onto each other; read through the
radial node map it is the half twist `adjacentTwist`.

## Main results

* `BordismPresentation.GenusZero.exists_pair_mem_pieces`: the bracketing.
* `BordismPresentation.GenusZero.disjoint_pair_of_mem_pieces`: other nodes avoid the disc.
* `BordismPresentation.GenusZero.isModelHomeo_nodeTwist`: the half twist at the node.
* `BordismPresentation.GenusZero.adjacentTwist_eq`: `adjacentTwist` is a conjugate of the half
  twist by the radial node map.
-/

open scoped ComplexConjugate
open Metric Set Surface

noncomputable section

namespace BordismPresentation.GenusZero

/-! ### The bracketing -/

/-- The comb of a given number of letters. -/
private theorem exists_size_eq {m : ℕ} (hm : 1 ≤ m) : ∃ t : Bracketing Unit, size t = m := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨.leaf (), rfl⟩
  | succ m _ ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨.join t (.leaf ()), by rw [size_join, ht, size_leaf]⟩

/-- Some bracketing has the node of two given neighbouring letters. -/
theorem exists_pair_mem_pieces {k i : ℕ} (hi : i + 1 < k) :
    ∃ t, size t = k ∧ (i, 1, 1) ∈ pieces 0 t := by
  suffices ∀ s, ∃ t, size t = k ∧ (s + i, 1, 1) ∈ pieces s t by
    simpa using this 0
  induction i generalizing k with
  | zero =>
    intro s
    rcases Nat.lt_or_ge 2 k with hk | hk
    · obtain ⟨r, hr⟩ := exists_size_eq (show 1 ≤ k - 2 by omega)
      refine ⟨.join (.join (.leaf ()) (.leaf ())) r, ?_, ?_⟩
      · rw [size_join, size_join, size_leaf, hr]
        omega
      · simp [pieces, size_leaf]
    · refine ⟨.join (.leaf ()) (.leaf ()), ?_, ?_⟩
      · rw [size_join, size_leaf]
        omega
      · simp [pieces, size_leaf]
  | succ i ih =>
    intro s
    obtain ⟨r, hr, hmem⟩ := ih (k := k - 1) (by omega) (s + 1)
    refine ⟨.join (.leaf ()) r, by rw [size_join, size_leaf, hr]; omega, ?_⟩
    simp only [pieces, size_leaf, List.nil_append, List.mem_cons]
    exact Or.inr (by rwa [show s + (i + 1) = s + 1 + i by omega])

/-- The nodes other than that of two neighbours and their circles avoid the open disc of that
node. -/
theorem disjoint_pair_of_mem_pieces {k i : ℕ} {t : Bracketing Unit}
    (hx : (i, 1, 1) ∈ pieces 0 t) {y : ℕ × ℕ × ℕ} (hy : y ∈ pieces 0 t) (hne : y ≠ (i, 1, 1)) :
    Disjoint (nodeClosure k y) (ball (nodeCentre k i 2) (nodeRadius 2)) ∧
      Disjoint (nodeCircle k y) (ball (nodeCentre k i 2) (nodeRadius 2)) := by
  obtain ⟨hp, hq, -, -⟩ := mem_pieces hy
  suffices Disjoint (nodeClosure k y) (ball (nodeCentre k i 2) (nodeRadius 2)) from
    ⟨this, this.mono_left (nodeCircle_subset_nodeClosure hp hq)⟩
  rcases pieces_laminar hx hy with h | h | ⟨h₁, h, h'⟩ | h
  · exact absurd h.symm hne
  · rcases h.subset_child (k := k) le_rfl with ⟨-, h'⟩ | ⟨-, h'⟩
    · exact disjoint_sdiff_left.mono_right (h'.trans subset_union_left)
    · exact disjoint_sdiff_left.mono_right (h'.trans subset_union_right)
  · simp only at h h' h₁
    omega
  · exact (disjoint_closedBall_node_or (k := k) (m := y.2.1 + y.2.2) (m' := 2) (by omega)
      one_le_two (by simp only at h; omega)).mono nodeClosure_subset_closedBall
        ball_subset_closedBall

/-! ### The half twist at the node -/

variable {k i : ℕ}

/-- The half twist of the standard pair of pants read at the node of the holes `i` and `i + 1`. -/
def nodeTwist (k i : ℕ) : ℂ ≃ₜ ℂ :=
  ((nodeMap k i 1 1).symm.trans Planar.halfTwistHomeo).trans (nodeMap k i 1 1)

/-- In the coordinates of the node the twist is the half twist of the standard pair of pants. -/
theorem nodeTwist_nodeMap (z : ℂ) :
    nodeTwist k i (nodeMap k i 1 1 z) = nodeMap k i 1 1 (Planar.halfTwist z) := by
  simp [nodeTwist, Planar.coe_halfTwistHomeo]

/-- The half twist at the node moves only points of the disc of the node. -/
theorem nodeTwist_of_le {z : ℂ} (hz : nodeRadius 2 ≤ ‖z - nodeCentre k i 2‖) :
    nodeTwist k i z = z := by
  obtain ⟨w, rfl⟩ := (nodeMap k i 1 1).surjective z
  rw [nodeTwist_nodeMap, Planar.halfTwist_outer
    ((norm_nodeMap_sub_outer le_rfl le_rfl w).1.1 hz)]

/-- The outside of the model is outside the disc of the node. -/
theorem nodeRadius_two_le {z : ℂ} (hi : i + 1 < k) (hz : nodeRadius k ≤ ‖z‖) :
    nodeRadius 2 ≤ ‖z - nodeCentre k i 2‖ := by
  refine le_of_not_gt fun h => ?_
  have h1 : z ∈ ball (nodeCentre k 0 k) (nodeRadius k) :=
    ball_node_subset one_le_two (Nat.zero_le i) (by omega) (mem_ball_iff_norm.2 h)
  rw [nodeCentre_self, mem_ball_zero_iff] at h1
  linarith

/-- The half twist at the node is a homeomorphism of the model. -/
theorem isModelHomeo_nodeTwist (hi : i + 1 < k) : IsModelHomeo k (nodeTwist k i) := by
  refine ⟨fun z hz => nodeTwist_of_le (nodeRadius_two_le hi hz),
    Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩, fun j z hz => ?_⟩
  rw [holeCentre_eq_nodeCentre, ← nodeRadius_one] at hz
  have hc := holeCentre_succ k i
  obtain ⟨w, rfl⟩ := (nodeMap k i 1 1).surjective z
  rw [nodeTwist_nodeMap]
  by_cases h1 : (j : ℕ) = i
  · rw [h1] at hz
    have hw : ‖w + 1‖ ≤ 1 / 2 := (norm_nodeMap_sub_left le_rfl le_rfl w).1.1 hz
    rw [Planar.halfTwist_left hw, nodeMap_of_left le_rfl le_rfl hw,
      nodeMap_of_right le_rfl le_rfl (by rwa [show w + 2 - 1 = w + 1 by ring]),
      show j = ⟨i, by omega⟩ from Fin.ext h1, Equiv.swap_apply_left]
    simp only [← holeCentre_eq_nodeCentre, nodeRadius_one]
    rw [hc]
    push_cast
    ring
  by_cases h2 : (j : ℕ) = i + 1
  · rw [h2] at hz
    have hw : ‖w - 1‖ ≤ 1 / 2 := (norm_nodeMap_sub_right le_rfl le_rfl w).1.1 hz
    rw [Planar.halfTwist_right hw, nodeMap_of_right le_rfl le_rfl hw,
      nodeMap_of_left le_rfl le_rfl (by rwa [show w - 2 + 1 = w - 1 by ring]),
      show j = ⟨i + 1, hi⟩ from Fin.ext h2, Equiv.swap_apply_right]
    simp only [← holeCentre_eq_nodeCentre, nodeRadius_one]
    rw [hc]
    push_cast
    ring
  rw [Equiv.swap_apply_of_ne_of_ne (fun e => h1 (congrArg Fin.val e))
    (fun e => h2 (congrArg Fin.val e)), sub_self, add_zero, ← nodeTwist_nodeMap]
  refine nodeTwist_of_le ?_
  have h3 : nodeRadius 1 + nodeRadius 2 + (1 / (2 * (1 : ℝ)) + 1 / (2 * 2)) ≤
      ‖nodeCentre k j 1 - nodeCentre k i 2‖ := by
    rcases Nat.lt_or_gt_of_ne h1 with h | h
    · simpa using nodeRadius_add_le (k := k) (m := 1) (m' := 2) (show (j : ℕ) + 1 ≤ i by omega)
    · rw [norm_sub_rev, add_comm (nodeRadius 1), add_comm (1 / (2 * (1 : ℝ)))]
      simpa using nodeRadius_add_le (k := k) (m := 2) (m' := 1) (show i + 2 ≤ (j : ℕ) by omega)
  have h4 := norm_sub_le_norm_sub_add_norm_sub (nodeCentre k j 1) (nodeMap k i 1 1 w)
    (nodeCentre k i 2)
  rw [norm_sub_rev (nodeCentre k j 1) (nodeMap k i 1 1 w)] at h4
  norm_num at h3
  linarith

/-! ### The radial node map -/

/-- The node map of two holes which is radial: the identity up to radius `8/5`, scaled from
radius `2`. -/
def radialMap : ℂ ≃ₜ ℂ :=
  (FusionWitness.stretchHomeo 0 (r₀ := 8 / 5) (r₁ := 64 / 35) (s := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).trans (Homeomorph.mulLeft₀ (7 / 8) (by norm_num))

/-- The radial node map multiplies by a real factor depending on the distance from the origin. -/
theorem radialMap_apply (z : ℂ) :
    radialMap z = ((7 / 8 * FusionWitness.stretchFactor (8 / 5) (64 / 35) 2 ‖z‖ : ℝ) : ℂ) * z := by
  show (7 / 8 : ℂ) * FusionWitness.stretch 0 (8 / 5) (64 / 35) 2 z = _
  simp only [FusionWitness.stretch, sub_zero, zero_add]
  push_cast
  ring

/-- The radial node map is the identity up to radius `8/5`. -/
theorem radialMap_of_le {z : ℂ} (hz : ‖z‖ ≤ 8 / 5) : radialMap z = z := by
  rw [radialMap_apply, FusionWitness.stretchFactor_of_le (by norm_num) (by norm_num) hz]
  norm_num

/-- The radial node map scales from radius `2`. -/
theorem radialMap_of_ge {z : ℂ} (hz : 2 ≤ ‖z‖) : radialMap z = (7 / 8 : ℂ) * z := by
  rw [radialMap_apply, FusionWitness.stretchFactor_of_ge (by norm_num) hz]
  norm_num

/-- The radial node map is a node map. -/
theorem isNodeMap_radialMap : IsNodeMap 1 1 radialMap where
  left z hz := by
    have h : ‖z‖ ≤ 8 / 5 := by
      have := norm_sub_le (z + 1) 1
      rw [add_sub_cancel_right, norm_one] at this
      linarith
    rw [radialMap_of_le h, nodeRadius_one]
    norm_num
  right z hz := by
    have h : ‖z‖ ≤ 8 / 5 := by
      have := norm_add_le (z - 1) 1
      rw [sub_add_cancel, norm_one] at this
      linarith
    rw [radialMap_of_le h, nodeRadius_one]
    norm_num
  outer z hz := by
    rw [radialMap_of_ge hz, show nodeRadius (1 + 1) = 7 / 4 from nodeRadius_two]
    norm_num
  map_conj z := by
    rw [radialMap_apply, radialMap_apply, Complex.norm_conj, map_mul, Complex.conj_ofReal]
  im_pos z hz := by
    rw [radialMap_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos (mul_pos (by norm_num) (FusionWitness.stretchFactor_pos (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) _)) hz

/-- A turn about a translated centre. -/
private theorem turn_add (a c : ℂ) (θ r s : ℝ) (w : ℂ) :
    Planar.turn (c + a) θ r s (c + w) = c + Planar.turn a θ r s w := by
  simp only [Planar.turn, add_sub_add_left_eq_sub]
  ring

/-- The radial node map commutes with a small turn about `1` or `-1`. -/
private theorem radialMap_turn {a : ℂ} (ha : ‖a‖ = 1) (z : ℂ) :
    radialMap (Planar.turn a (-Real.pi) (1 / 2) (3 / 5) z) =
      Planar.turn a (-Real.pi) (1 / 2) (3 / 5) (radialMap z) := by
  have hsmall : ∀ w : ℂ, ‖w - a‖ < 3 / 5 → ‖w‖ ≤ 8 / 5 := fun w hw => by
    have := norm_add_le (w - a) a
    rw [sub_add_cancel] at this
    linarith
  by_cases hz : ‖z - a‖ < 3 / 5
  · rw [radialMap_of_le (hsmall z hz),
      radialMap_of_le (hsmall _ (by rwa [Planar.norm_turn_sub]))]
  · rw [not_lt] at hz
    rw [Planar.turn_of_ge (by norm_num) hz]
    refine (Planar.turn_of_ge (by norm_num) (le_of_not_gt fun h => ?_)).symm
    have h1 := radialMap.injective (radialMap_of_le (hsmall _ h))
    rw [h1] at h
    exact absurd h (not_lt.2 hz)

/-- The radial node map turns the outer turn of the half twist into that of `adjacentTwist`. -/
private theorem radialMap_turn_zero (z : ℂ) :
    radialMap (Planar.turn 0 Real.pi (8 / 5) 2 z) =
      Planar.turn 0 Real.pi (8 / 5) (7 / 4) (radialMap z) := by
  set f : ℝ := 7 / 8 * FusionWitness.stretchFactor (8 / 5) (64 / 35) 2 ‖z‖ with hf
  have hf0 : 0 ≤ f := (mul_pos (by norm_num) (FusionWitness.stretchFactor_pos (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) _)).le
  have hn : ‖(f : ℂ) * z‖ = f * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hf0]
  have hp : Planar.profile (8 / 5) (7 / 4) (f * ‖z‖) = Planar.profile (8 / 5) 2 ‖z‖ := by
    rcases le_total ‖z‖ (8 / 5) with h | h
    · rw [hf, FusionWitness.stretchFactor_of_le (by norm_num) (by norm_num) h,
        Planar.profile_eq_one (by norm_num) h, Planar.profile_eq_one (by norm_num) (by linarith)]
    rcases le_total ‖z‖ 2 with h' | h'
    · have h'' := FusionWitness.stretchFactor_mul_of_mem (r₀ := 8 / 5) (r₁ := 64 / 35) (s := 2)
        (by norm_num) (by norm_num) h h'
      rw [hf, mul_assoc, h'', Planar.profile, Planar.profile]
      congr 2
      field_simp
      ring
    · rw [hf, FusionWitness.stretchFactor_of_ge (by norm_num) h',
        Planar.profile_eq_zero (by norm_num) h', Planar.profile_eq_zero (by norm_num) (by linarith)]
  have hr : ‖Planar.turn 0 Real.pi (8 / 5) 2 z‖ = ‖z‖ := by
    simpa using Planar.norm_turn_sub 0 Real.pi (8 / 5) 2 z
  rw [radialMap_apply, radialMap_apply, hr, ← hf]
  simp only [Planar.turn, sub_zero, zero_add, hn, hp]
  ring

/-- `adjacentTwist` is the half twist read through the radial node map. -/
theorem adjacentTwist_eq (z : ℂ) :
    adjacentTwist k i (nodeCentre k i 2 + radialMap z) =
      nodeCentre k i 2 + radialMap (Planar.halfTwist z) := by
  show Planar.turn (nodeCentre k i 2) Real.pi (8 / 5) (7 / 4)
    (Planar.turn (holeCentre k i) (-Real.pi) (1 / 2) (3 / 5)
      (Planar.turn (holeCentre k (i + 1)) (-Real.pi) (1 / 2) (3 / 5) _)) = _
  have h1 : holeCentre k (i + 1) = nodeCentre k i 2 + 1 := by
    rw [nodeCentre_two, holeCentre_succ]
    ring
  have h2 : holeCentre k i = nodeCentre k i 2 + -1 := by
    rw [nodeCentre_two]
    ring
  rw [h1, turn_add, ← radialMap_turn norm_one, h2, turn_add,
    ← radialMap_turn (by rw [norm_neg, norm_one])]
  have h3 := turn_add 0 (nodeCentre k i 2) Real.pi (8 / 5) (7 / 4)
    (radialMap (Planar.turn (-1) (-Real.pi) (1 / 2) (3 / 5)
      (Planar.turn 1 (-Real.pi) (1 / 2) (3 / 5) z)))
  rw [add_zero] at h3
  rw [h3, ← radialMap_turn_zero]
  rfl

end BordismPresentation.GenusZero
