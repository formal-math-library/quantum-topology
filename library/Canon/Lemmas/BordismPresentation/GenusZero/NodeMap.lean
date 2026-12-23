/-
Existence of node maps and what they do to the standard pair of pants.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.AxialMap
import Canon.Lemmas.BordismPresentation.GenusZero.Model
import Canon.Lemmas.Topology.LocalDegreeDichotomy

/-!
# Node maps

Node maps exist: they are axial homeomorphisms between two rows of two holes.  A node map carries
the standard pair of pants onto the node, each circle onto its circle, lowest point to lowest
point, and preserves orientation.

## Main results

* `BordismPresentation.GenusZero.exists_isNodeMap`: existence.
* `BordismPresentation.GenusZero.image_nodeMap_open`, `image_nodeMap_closed`: the node.
-/

open scoped Topology ComplexConjugate
open Metric Set Filter Surface

noncomputable section

namespace BordismPresentation.GenusZero

variable {k s p q : ℕ}

/-- The disc of a node contains the discs of its two blocks, which are disjoint. -/
theorem isRow_node (hp : 1 ≤ p) (hq : 1 ≤ q) :
    IsRow 0 (nodeRadius (p + q)) ![-(q : ℝ), (p : ℝ)] ![nodeRadius p, nodeRadius q] := by
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h2 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h3 : ((p : ℝ) + q)⁻¹ < (p : ℝ)⁻¹ := inv_strictAnti₀ (by linarith) (by linarith)
  have h4 : ((p : ℝ) + q)⁻¹ < (q : ℝ)⁻¹ := inv_strictAnti₀ (by linarith) (by linarith)
  have h5 : 0 < (p : ℝ)⁻¹ := by positivity
  have h6 : 0 < (q : ℝ)⁻¹ := by positivity
  refine ⟨nodeRadius_pos (by omega), fun i => ?_, fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact nodeRadius_pos hp
    · exact nodeRadius_pos hq
  all_goals fin_cases i
  all_goals try fin_cases j
  all_goals first
    | exact absurd hij (by decide)
    | (simp [nodeRadius]; linarith)

/-- **Node maps exist.** -/
theorem exists_isNodeMap (hp : 1 ≤ p) (hq : 1 ≤ q) : ∃ μ, IsNodeMap p q μ := by
  have hstd : IsRow 0 2 ![(-1 : ℝ), 1] ![(1 : ℝ) / 2, 1 / 2] := by
    refine ⟨two_pos, fun i => ?_, fun i => ?_, fun i => ?_, fun i j hij => ?_⟩ <;> fin_cases i
    all_goals try fin_cases j
    all_goals first
      | exact absurd hij (by decide)
      | norm_num
  obtain ⟨T, hT, hout, hhole⟩ := exists_axial_map hstd (isRow_node hp hq)
  refine ⟨T, ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, hT.map_conj, fun z => hT.im_pos⟩⟩
  · have h := hhole 0 z (by simpa using hz)
    simp only [Matrix.cons_val_zero] at h
    rw [h]
    push_cast
    ring
  · have h := hhole 1 z (by simpa using hz)
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
    rw [h]
    push_cast
    ring
  · have h := hout z (by simpa using hz)
    rw [h]
    simp

/-- The chosen node map is one. -/
theorem isNodeMap_base (hp : 1 ≤ p) (hq : 1 ≤ q) : IsNodeMap p q (baseNodeMap p q) :=
  isNodeMap_baseNodeMap (exists_isNodeMap hp hq)

/-- A node map preserves orientation. -/
theorem IsNodeMap.isOrientationPreservingAt {μ : ℂ ≃ₜ ℂ} (h : IsNodeMap p q μ) (hp : 1 ≤ p)
    (z : ℂ) : IsOrientationPreservingAt μ z := by
  have hr : 0 < nodeRadius (p + q) / 2 := by linarith [nodeRadius_pos (m := p + q) (by omega)]
  have h3 : IsOrientationPreservingAt μ 3 := by
    refine ((isAxial_axialAffine (q := 0) hr).orientation 3).congr ?_
    filter_upwards [ball_mem_nhds (3 : ℂ) one_pos] with w hw
    rw [axialAffine_apply, Complex.ofReal_zero, add_zero, h.outer w ?_]
    rw [mem_ball, dist_eq_norm] at hw
    have := norm_sub_norm_le (3 : ℂ) w
    rw [norm_sub_rev, Complex.norm_ofNat] at this
    linarith
  exact LocalDegree.isOrientationPreservingAt_of_isPreconnected
    (by rw [Complex.finrank_real_complex]) isOpen_univ μ.continuous.continuousOn μ.injective.injOn
    isPreconnected_univ Subset.rfl (mem_univ _) (mem_univ z) h3

/-- A node map centred at its node preserves orientation. -/
theorem isOrientationPreservingAt_nodeMap (hp : 1 ≤ p) (hq : 1 ≤ q) (z : ℂ) :
    IsOrientationPreservingAt (nodeMap k s p q) z :=
  (isOrientationPreservingAt_add_left _ _).comp
    ((isNodeMap_base hp hq).isOrientationPreservingAt hp z)

theorem nodeCentre_sub_right (k s p q : ℕ) :
    nodeCentre k s (p + q) - q = nodeCentre k s p := by
  simp [nodeCentre]
  ring

theorem nodeCentre_add_left (k s p q : ℕ) :
    nodeCentre k s (p + q) + p = nodeCentre k (s + p) q := by
  simp [nodeCentre]
  ring

/-- The left hole goes onto the disc of the first block. -/
theorem nodeMap_of_left (hp : 1 ≤ p) (hq : 1 ≤ q) {z : ℂ} (hz : ‖z + 1‖ ≤ 1 / 2) :
    nodeMap k s p q z = nodeCentre k s p + (2 * nodeRadius p : ℝ) * (z + 1) := by
  rw [nodeMap_apply, (isNodeMap_base hp hq).left z hz, ← add_assoc, ← sub_eq_add_neg,
    nodeCentre_sub_right]

/-- The right hole goes onto the disc of the second block. -/
theorem nodeMap_of_right (hp : 1 ≤ p) (hq : 1 ≤ q) {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 2) :
    nodeMap k s p q z = nodeCentre k (s + p) q + (2 * nodeRadius q : ℝ) * (z - 1) := by
  rw [nodeMap_apply, (isNodeMap_base hp hq).right z hz, ← add_assoc, nodeCentre_add_left]

/-- The outside is scaled. -/
theorem nodeMap_of_outer (hp : 1 ≤ p) (hq : 1 ≤ q) {z : ℂ} (hz : 2 ≤ ‖z‖) :
    nodeMap k s p q z = nodeCentre k s (p + q) + (nodeRadius (p + q) / 2 : ℝ) * z := by
  rw [nodeMap_apply, (isNodeMap_base hp hq).outer z hz]

/-- An injective map which is a similarity on a disc carries it onto a disc, points inside to
points inside. -/
private theorem norm_sub_le_iff_of_affine (T : ℂ ≃ₜ ℂ) {a b : ℂ} {r l : ℝ} (hl : 0 < l)
    (h : ∀ z, ‖z - a‖ ≤ r → T z = b + (l : ℂ) * (z - a)) (z : ℂ) :
    (‖T z - b‖ ≤ l * r ↔ ‖z - a‖ ≤ r) ∧ (‖T z - b‖ < l * r ↔ ‖z - a‖ < r) := by
  have hn : ∀ z, ‖z - a‖ ≤ r → ‖T z - b‖ = l * ‖z - a‖ := fun z hz => by
    rw [h z hz, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
  have hback : ‖T z - b‖ ≤ l * r → ‖z - a‖ ≤ r := fun hz => by
    set w := a + (T z - b) / (l : ℂ) with hw
    have hwr : ‖w - a‖ ≤ r := by
      rw [hw, add_sub_cancel_left, norm_div, Complex.norm_real, Real.norm_of_nonneg hl.le,
        div_le_iff₀ hl]
      linarith
    have : T w = T z := by
      rw [h w hwr, hw, add_sub_cancel_left, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hl.ne'),
        add_sub_cancel]
    exact T.injective this ▸ hwr
  refine ⟨⟨hback, fun hz => hn z hz ▸ mul_le_mul_of_nonneg_left hz hl.le⟩, ⟨fun hz => ?_,
    fun hz => hn z hz.le ▸ mul_lt_mul_of_pos_left hz hl⟩⟩
  have h' := hback hz.le
  rw [hn z h'] at hz
  exact lt_of_mul_lt_mul_left hz hl.le

/-- An injective map which is a similarity outside a disc carries it onto the outside of a
disc. -/
private theorem le_norm_sub_iff_of_affine (T : ℂ ≃ₜ ℂ) {a b : ℂ} {r l : ℝ} (hl : 0 < l)
    (h : ∀ z, r ≤ ‖z - a‖ → T z = b + (l : ℂ) * (z - a)) (z : ℂ) :
    (l * r ≤ ‖T z - b‖ ↔ r ≤ ‖z - a‖) ∧ (l * r < ‖T z - b‖ ↔ r < ‖z - a‖) := by
  have hn : ∀ z, r ≤ ‖z - a‖ → ‖T z - b‖ = l * ‖z - a‖ := fun z hz => by
    rw [h z hz, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
  have hback : l * r ≤ ‖T z - b‖ → r ≤ ‖z - a‖ := fun hz => by
    set w := a + (T z - b) / (l : ℂ) with hw
    have hwr : r ≤ ‖w - a‖ := by
      rw [hw, add_sub_cancel_left, norm_div, Complex.norm_real, Real.norm_of_nonneg hl.le,
        le_div_iff₀ hl]
      linarith
    have : T w = T z := by
      rw [h w hwr, hw, add_sub_cancel_left, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hl.ne'),
        add_sub_cancel]
    exact T.injective this ▸ hwr
  refine ⟨⟨hback, fun hz => hn z hz ▸ mul_le_mul_of_nonneg_left hz hl.le⟩, ⟨fun hz => ?_,
    fun hz => hn z hz.le ▸ mul_lt_mul_of_pos_left hz hl⟩⟩
  have h' := hback hz.le
  rw [hn z h'] at hz
  exact lt_of_mul_lt_mul_left hz hl.le

/-- The left hole and the disc of the first block correspond. -/
theorem norm_nodeMap_sub_left (hp : 1 ≤ p) (hq : 1 ≤ q) (z : ℂ) :
    (‖nodeMap k s p q z - nodeCentre k s p‖ ≤ nodeRadius p ↔ ‖z + 1‖ ≤ 1 / 2) ∧
      (‖nodeMap k s p q z - nodeCentre k s p‖ < nodeRadius p ↔ ‖z + 1‖ < 1 / 2) := by
  have h := norm_sub_le_iff_of_affine (nodeMap k s p q) (a := -1) (r := 1 / 2)
    (mul_pos two_pos (nodeRadius_pos hp))
    (fun z hz => by rw [sub_neg_eq_add] at hz ⊢; exact nodeMap_of_left hp hq hz) z
  simpa [sub_neg_eq_add, mul_comm, mul_assoc] using h

/-- The right hole and the disc of the second block correspond. -/
theorem norm_nodeMap_sub_right (hp : 1 ≤ p) (hq : 1 ≤ q) (z : ℂ) :
    (‖nodeMap k s p q z - nodeCentre k (s + p) q‖ ≤ nodeRadius q ↔ ‖z - 1‖ ≤ 1 / 2) ∧
      (‖nodeMap k s p q z - nodeCentre k (s + p) q‖ < nodeRadius q ↔ ‖z - 1‖ < 1 / 2) := by
  have h := norm_sub_le_iff_of_affine (nodeMap k s p q) (a := 1) (r := 1 / 2)
    (mul_pos two_pos (nodeRadius_pos hq)) (fun z hz => nodeMap_of_right hp hq hz) z
  simpa [mul_comm, mul_assoc] using h

/-- The outside of the standard pair of pants and the outside of the node correspond. -/
theorem norm_nodeMap_sub_outer (hp : 1 ≤ p) (hq : 1 ≤ q) (z : ℂ) :
    (nodeRadius (p + q) ≤ ‖nodeMap k s p q z - nodeCentre k s (p + q)‖ ↔ 2 ≤ ‖z‖) ∧
      (nodeRadius (p + q) < ‖nodeMap k s p q z - nodeCentre k s (p + q)‖ ↔ 2 < ‖z‖) := by
  have h := le_norm_sub_iff_of_affine (nodeMap k s p q) (a := 0) (r := 2)
    (half_pos (nodeRadius_pos (m := p + q) (by omega)))
    (fun z hz => by rw [sub_zero] at hz ⊢; exact nodeMap_of_outer hp hq hz) z
  simpa using h

/-- The open node: inside the disc of the interval and outside the closed discs of its two
blocks. -/
def nodeRegion (k : ℕ) (x : ℕ × ℕ × ℕ) : Set ℂ :=
  ball (nodeCentre k x.1 (x.2.1 + x.2.2)) (nodeRadius (x.2.1 + x.2.2)) \
    (closedBall (nodeCentre k x.1 x.2.1) (nodeRadius x.2.1) ∪
      closedBall (nodeCentre k (x.1 + x.2.1) x.2.2) (nodeRadius x.2.2))

/-- The closed node. -/
def nodeClosure (k : ℕ) (x : ℕ × ℕ × ℕ) : Set ℂ :=
  closedBall (nodeCentre k x.1 (x.2.1 + x.2.2)) (nodeRadius (x.2.1 + x.2.2)) \
    (ball (nodeCentre k x.1 x.2.1) (nodeRadius x.2.1) ∪
      ball (nodeCentre k (x.1 + x.2.1) x.2.2) (nodeRadius x.2.2))

theorem isOpen_nodeRegion (k : ℕ) (x : ℕ × ℕ × ℕ) : IsOpen (nodeRegion k x) :=
  isOpen_ball.sdiff (isClosed_closedBall.union isClosed_closedBall)

/-- The node map carries the open pair of pants onto the open node. -/
theorem nodeMap_mem_nodeRegion (hp : 1 ≤ p) (hq : 1 ≤ q) {z : ℂ} :
    nodeMap k s p q z ∈ nodeRegion k (s, p, q) ↔
      z ∈ Planar.openHoledDisc 2 Planar.pantsHoles := by
  simp only [nodeRegion, Set.mem_sdiff, mem_union, mem_ball, mem_closedBall, dist_eq_norm,
    Planar.mem_openHoledDisc_pants, not_or, not_le]
  simp only [← not_le]
  rw [(norm_nodeMap_sub_outer hp hq z).1, (norm_nodeMap_sub_left hp hq z).1,
    (norm_nodeMap_sub_right hp hq z).1]

/-- The node map carries the closed pair of pants onto the closed node. -/
theorem nodeMap_mem_nodeClosure (hp : 1 ≤ p) (hq : 1 ≤ q) {z : ℂ} :
    nodeMap k s p q z ∈ nodeClosure k (s, p, q) ↔
      z ∈ Planar.holedDisc 2 Planar.pantsHoles := by
  simp only [nodeClosure, Set.mem_sdiff, mem_union, mem_ball, mem_closedBall, dist_eq_norm,
    Planar.holedDisc, Planar.pantsHoles, Finset.mem_insert, Finset.mem_singleton, mem_iUnion,
    exists_prop, exists_eq_or_imp, exists_eq_left, sub_zero, sub_neg_eq_add, not_or]
  simp only [← not_lt]
  rw [(norm_nodeMap_sub_outer hp hq z).2, (norm_nodeMap_sub_left hp hq z).2,
    (norm_nodeMap_sub_right hp hq z).2]

theorem image_nodeMap_open (hp : 1 ≤ p) (hq : 1 ≤ q) :
    nodeMap k s p q '' Planar.openHoledDisc 2 Planar.pantsHoles = nodeRegion k (s, p, q) := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (nodeMap_mem_nodeRegion hp hq).2 hz
  · intro hw
    exact ⟨_, (nodeMap_mem_nodeRegion hp hq).1 (by rwa [Homeomorph.apply_symm_apply]),
      (nodeMap k s p q).apply_symm_apply w⟩

theorem image_nodeMap_closed (hp : 1 ≤ p) (hq : 1 ≤ q) :
    nodeMap k s p q '' Planar.holedDisc 2 Planar.pantsHoles = nodeClosure k (s, p, q) := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (nodeMap_mem_nodeClosure hp hq).2 hz
  · intro hw
    exact ⟨_, (nodeMap_mem_nodeClosure hp hq).1 (by rwa [Homeomorph.apply_symm_apply]),
      (nodeMap k s p q).apply_symm_apply w⟩

theorem image_nodeMap_leftCircle (hp : 1 ≤ p) (hq : 1 ≤ q) :
    nodeMap k s p q '' sphere (-1) (1 / 2) = sphere (nodeCentre k s p) (nodeRadius p) := by
  rw [Homeomorph.image_eq_preimage_symm]
  ext w
  obtain ⟨z, rfl⟩ := (nodeMap k s p q).surjective w
  simp only [mem_preimage, Homeomorph.symm_apply_apply, mem_sphere_iff_norm, sub_neg_eq_add,
    eq_iff_le_not_lt]
  rw [(norm_nodeMap_sub_left hp hq z).1, (norm_nodeMap_sub_left hp hq z).2]

theorem image_nodeMap_rightCircle (hp : 1 ≤ p) (hq : 1 ≤ q) :
    nodeMap k s p q '' sphere 1 (1 / 2) = sphere (nodeCentre k (s + p) q) (nodeRadius q) := by
  rw [Homeomorph.image_eq_preimage_symm]
  ext w
  obtain ⟨z, rfl⟩ := (nodeMap k s p q).surjective w
  simp only [mem_preimage, Homeomorph.symm_apply_apply, mem_sphere_iff_norm,
    eq_iff_le_not_lt]
  rw [(norm_nodeMap_sub_right hp hq z).1, (norm_nodeMap_sub_right hp hq z).2]

theorem image_nodeMap_outerCircle (hp : 1 ≤ p) (hq : 1 ≤ q) :
    nodeMap k s p q '' sphere 0 2 = sphere (nodeCentre k s (p + q)) (nodeRadius (p + q)) := by
  rw [Homeomorph.image_eq_preimage_symm]
  ext w
  obtain ⟨z, rfl⟩ := (nodeMap k s p q).surjective w
  simp only [mem_preimage, Homeomorph.symm_apply_apply, mem_sphere_iff_norm, sub_zero,
    eq_comm (b := nodeRadius (p + q)), eq_comm (b := (2 : ℝ)), eq_iff_le_not_lt]
  rw [(norm_nodeMap_sub_outer hp hq z).1, (norm_nodeMap_sub_outer hp hq z).2]

theorem nodeMap_leftPoint (hp : 1 ≤ p) (hq : 1 ≤ q) :
    nodeMap k s p q Planar.leftPoint = nodeCentre k s p - nodeRadius p * Complex.I := by
  rw [nodeMap_of_left hp hq (by
    rw [show Planar.leftPoint + 1 = -(Complex.I / 2) by rw [Planar.leftPoint]; ring]
    simp), Planar.leftPoint]
  push_cast
  ring

theorem nodeMap_rightPoint (hp : 1 ≤ p) (hq : 1 ≤ q) :
    nodeMap k s p q Planar.rightPoint =
      nodeCentre k (s + p) q - nodeRadius q * Complex.I := by
  rw [nodeMap_of_right hp hq (by simp [Planar.rightPoint]), Planar.rightPoint]
  push_cast
  ring

theorem nodeMap_outerPoint (hp : 1 ≤ p) (hq : 1 ≤ q) :
    nodeMap k s p q Planar.outerPoint =
      nodeCentre k s (p + q) - nodeRadius (p + q) * Complex.I := by
  rw [nodeMap_of_outer hp hq (by simp [Planar.outerPoint]), Planar.outerPoint]
  push_cast
  ring

end BordismPresentation.GenusZero
