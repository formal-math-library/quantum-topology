/-
The standard fusion of a four-holed sphere, transported to three blocks of holes of the model.
-/
import Canon.BordismPresentation.GenusZero.Witnesses.FourHoles
import Canon.BordismPresentation.GenusZero.Witnesses.FusionChart
import Canon.Lemmas.BordismPresentation.GenusZero.TreeRotation
import Canon.Surface.LegoGraph.Witnesses.FusionMove

/-!
# The fusion of three blocks

Two homeomorphisms of the plane carry the standard four-holed sphere onto the sphere of three
consecutive blocks of holes `a`, `b`, `c`.  The first takes the standard marking to the nodes of
`((a b) c)`, the second takes its mirror image to those of `(a (b c))`, and they agree off the
open four-holed sphere.

## Main results

* `BordismPresentation.GenusZero.exists_isFusionPair`.
-/

open scoped ComplexConjugate Topology
open Metric Set Surface Filter

noncomputable section

namespace BordismPresentation.GenusZero

variable {k s p q r : ℕ}

/-- The inverse of a homeomorphism which commutes with conjugation and keeps the upper half plane
does so too. -/
theorem symm_conj_im_pos {g : ℂ ≃ₜ ℂ} (hc : ∀ z, g (conj z) = conj (g z))
    (hi : ∀ z : ℂ, 0 < z.im → 0 < (g z).im) :
    (∀ z, g.symm (conj z) = conj (g.symm z)) ∧ ∀ z : ℂ, 0 < z.im → 0 < (g.symm z).im := by
  refine ⟨fun z => by rw [Homeomorph.symm_apply_eq, hc, g.apply_symm_apply], fun z hz => ?_⟩
  rcases lt_trichotomy (g.symm z).im 0 with h | h | h
  · have h' := hi (conj (g.symm z)) (by simpa using h)
    rw [hc, g.apply_symm_apply, Complex.conj_im] at h'
    linarith
  · have h' := hc (g.symm z)
    rw [Complex.conj_eq_iff_im.2 h, g.apply_symm_apply, eq_comm, Complex.conj_eq_iff_im] at h'
    linarith
  · exact h

/-- Two homeomorphisms which agree on a circle and carry its disc onto one disc glue to a
homeomorphism: the first inside, the second outside. -/
theorem exists_glue (f g : ℂ ≃ₜ ℂ) {a b : ℂ} {R T : ℝ} (hS : ∀ z, ‖z - a‖ = R → f z = g z)
    (hf : ∀ z, (‖f z - b‖ ≤ T ↔ ‖z - a‖ ≤ R) ∧ (‖f z - b‖ < T ↔ ‖z - a‖ < R))
    (hg : ∀ z, ‖g z - b‖ ≤ T ↔ ‖z - a‖ ≤ R) :
    ∃ G : ℂ ≃ₜ ℂ, (∀ z, ‖z - a‖ ≤ R → G z = f z) ∧ ∀ z, R ≤ ‖z - a‖ → G z = g z := by
  have hS' : ∀ w, ‖w - b‖ = T → f.symm w = g.symm w := fun w hw => by
    obtain ⟨z, rfl⟩ := f.surjective w
    have hz : ‖z - a‖ = R := le_antisymm ((hf z).1.1 hw.le)
      (le_of_not_gt fun h => absurd ((hf z).2.2 h) (not_lt.2 hw.ge))
    rw [f.symm_apply_apply, hS z hz, g.symm_apply_apply]
  let G : ℂ ≃ₜ ℂ :=
    { toFun := fun z => if ‖z - a‖ ≤ R then f z else g z
      invFun := fun w => if ‖w - b‖ ≤ T then f.symm w else g.symm w
      left_inv := fun z => by
        dsimp only
        by_cases h : ‖z - a‖ ≤ R
        · rw [if_pos h, if_pos ((hf z).1.2 h), f.symm_apply_apply]
        · rw [if_neg h, if_neg (mt (hg z).1 h), g.symm_apply_apply]
      right_inv := fun w => by
        dsimp only
        by_cases h : ‖w - b‖ ≤ T
        · rw [if_pos h, if_pos ((hf _).1.1 (by rwa [f.apply_symm_apply])), f.apply_symm_apply]
        · rw [if_neg h, if_neg fun h' => h (by simpa using (hg _).2 h'), g.apply_symm_apply]
      continuous_toFun := f.continuous.if_le g.continuous
        (continuous_id.sub continuous_const).norm continuous_const hS
      continuous_invFun := f.symm.continuous.if_le g.symm.continuous
        (continuous_id.sub continuous_const).norm continuous_const hS' }
  refine ⟨G, fun z hz => if_pos hz, fun z hz => ?_⟩
  by_cases h : ‖z - a‖ ≤ R
  · exact (if_pos h).trans (hS z (le_antisymm h hz))
  · exact if_neg h

/-- A map which is a similarity on a sphere carries it onto a sphere. -/
theorem image_sphere_of_similarity {G : ℂ → ℂ} {a b : ℂ} {r l : ℝ} (hl : 0 < l)
    (h : ∀ z ∈ sphere a r, G z = b + (l : ℂ) * (z - a)) :
    G '' sphere a r = sphere b (l * r) := by
  refine (image_congr h).trans (subset_antisymm ?_ fun w hw => ?_)
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hl.le, mem_sphere_iff_norm.1 hz]
  · have hl' : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
    refine ⟨a + (w - b) / (l : ℂ), mem_sphere_iff_norm.2 ?_, ?_⟩
    · rw [add_sub_cancel_left, norm_div, Complex.norm_real, Real.norm_of_nonneg hl.le,
        mem_sphere_iff_norm.1 hw]
      field_simp
    · show b + (l : ℂ) * (a + (w - b) / (l : ℂ) - a) = w
      rw [add_sub_cancel_left, mul_div_cancel₀ _ hl', add_sub_cancel]

/-- The node maps commute with conjugation and keep the upper half plane. -/
theorem nodeMap_conj_im_pos (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (∀ z, nodeMap k s p q (conj z) = conj (nodeMap k s p q z)) ∧
      ∀ z : ℂ, 0 < z.im → 0 < (nodeMap k s p q z).im := by
  refine ⟨fun z => ?_, fun z hz => ?_⟩
  · rw [nodeMap_apply, nodeMap_apply, (isNodeMap_base hp hq).map_conj, map_add, nodeCentre,
      Complex.conj_ofReal]
  · rw [nodeMap_apply, Complex.add_im, nodeCentre, Complex.ofReal_im, zero_add]
    exact (isNodeMap_base hp hq).im_pos z hz

/-- The closed four-holed sphere is the open one and its circles. -/
theorem exists_circle_of_notMem_open {z : ℂ} (hz : z ∈ Planar.holedDisc 4 Planar.fourHoles)
    (hzo : z ∉ Planar.openHoledDisc 4 Planar.fourHoles) :
    ∃ C ∈ Planar.circles 4 Planar.fourHoles, z ∈ C := by
  rcases (mem_closedBall_zero_iff.1 hz.1).lt_or_eq with h | h
  · obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1
      (not_not.1 fun h' => hzo ⟨mem_ball_zero_iff.2 h, h'⟩)
    exact ⟨_, mem_insert_of_mem _ (mem_image_of_mem _ hc), le_antisymm (mem_closedBall.1 hzc)
      (not_lt.1 fun h' => hz.2 (mem_iUnion₂.2 ⟨c, hc, h'⟩))⟩
  · exact ⟨_, mem_insert _ _, mem_sphere_zero_iff_norm.2 h⟩

/-- The circles of the four-holed sphere of three blocks. -/
def fourCircles (k s p q r : ℕ) : Set (Set ℂ) :=
  {sphere (nodeCentre k s (p + q + r)) (nodeRadius (p + q + r)),
    sphere (nodeCentre k s p) (nodeRadius p),
    sphere (nodeCentre k (s + p) q) (nodeRadius q),
    sphere (nodeCentre k (s + p + q) r) (nodeRadius r)}

/-- The lowest points of the circles of the four-holed sphere of three blocks. -/
def fourPoints (k s p q r : ℕ) : Set ℂ :=
  {nodeCentre k s (p + q + r) - nodeRadius (p + q + r) * Complex.I,
    nodeCentre k s p - nodeRadius p * Complex.I,
    nodeCentre k (s + p) q - nodeRadius q * Complex.I,
    nodeCentre k (s + p + q) r - nodeRadius r * Complex.I}

/-- The pair `G`, `G'` carries the standard fusion onto the three blocks. -/
structure IsFusionPair (k s p q r : ℕ) (G G' : ℂ ≃ₜ ℂ) : Prop where
  /-- The first map preserves orientation. -/
  orientation : ∀ z, IsOrientationPreservingAt G z
  /-- It carries the open four-holed sphere onto that of the blocks. -/
  mem_fourRegion : ∀ z, G z ∈ fourRegion k s p q r ↔ z ∈ Planar.openHoledDisc 4 Planar.fourHoles
  /-- It carries circles to circles. -/
  mem_circles : ∀ C ∈ Planar.circles 4 Planar.fourHoles, G '' C ∈ fourCircles k s p q r
  /-- It carries lowest points to lowest points. -/
  mapsTo_vertices : MapsTo G (Planar.vertices 4 Planar.fourHoles) (fourPoints k s p q r)
  /-- The standard curve goes to the circle between the nodes. -/
  curve : G '' Planar.fusionCurve = nodeCircle k (s, p, q)
  /-- The standard point goes to the point of that circle. -/
  point : G Planar.fusionPoint = nodePoint k (s, p, q)
  /-- The standard seams go to the seams of the two nodes. -/
  seams : (fun A => G '' A) '' Planar.fusionSeams =
    nodeSeams k (s, p + q, r) ∪ nodeSeams k (s, p, q)
  /-- The second map carries the mirror curve to the new circle. -/
  mirror_curve : G' '' (Planar.mirror '' Planar.fusionCurve) = nodeCircle k (s + p, q, r)
  /-- It carries the mirror point to the new point. -/
  mirror_point : G' (Planar.mirror Planar.fusionPoint) = nodePoint k (s + p, q, r)
  /-- It carries the mirror seams to the seams of the two new nodes. -/
  mirror_seams : (fun A => G' '' (Planar.mirror '' A)) '' Planar.fusionSeams =
    nodeSeams k (s, p, q + r) ∪ nodeSeams k (s + p, q, r)
  /-- The maps agree off the open four-holed sphere. -/
  eq_off : ∀ z, z ∉ Planar.openHoledDisc 4 Planar.fourHoles → G' z = G z
  /-- The first map commutes with conjugation. -/
  map_conj : ∀ z, G (conj z) = conj (G z)
  /-- The second map commutes with conjugation. -/
  map_conj' : ∀ z, G' (conj z) = conj (G' z)
  /-- The first map keeps the upper half plane. -/
  im_pos : ∀ z : ℂ, 0 < z.im → 0 < (G z).im
  /-- The second map keeps the upper half plane. -/
  im_pos' : ∀ z : ℂ, 0 < z.im → 0 < (G' z).im

/-- **The fusion of three blocks.** -/
theorem exists_isFusionPair (k s : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) :
    ∃ G G' : ℂ ≃ₜ ℂ, IsFusionPair k s p q r G G' := by
  obtain ⟨ω, hωo, hωc, hωi, hωl, hωr, hωout, hωs⟩ := exists_fusionChart
  have hpq : 1 ≤ p + q := by omega
  have hqr : 1 ≤ q + r := by omega
  -- the inverse of the chart of the outer piece
  have νl : ∀ z : ℂ, ‖z + 1‖ ≤ 2 → ω.symm z = (z - 3) / 4 := fun z hz => by
    rw [Homeomorph.symm_apply_eq, hωl ((z - 3) / 4) ?_]
    · ring
    · rw [show (z - 3) / 4 + 1 = (z + 1) / 4 by ring, norm_div, Complex.norm_ofNat]
      linarith
  have νr : ∀ z : ℂ, ‖z - 2‖ ≤ 1 / 2 → ω.symm z = z - 1 := fun z hz => by
    rw [Homeomorph.symm_apply_eq, hωr (z - 1) (by rwa [show z - 1 - 1 = z - 2 by ring])]
    ring
  have νo : ∀ z : ℂ, 4 ≤ ‖z‖ → ω.symm z = z / 2 := fun z hz => by
    rw [Homeomorph.symm_apply_eq, hωout (z / 2) (by rw [norm_div, Complex.norm_ofNat]; linarith)]
    ring
  have νl' : ∀ z : ℂ, ‖ω.symm z + 1‖ ≤ 1 / 2 ↔ ‖z + 1‖ ≤ 2 := fun z => by
    constructor <;> intro hz
    · rw [← ω.apply_symm_apply z, hωl _ hz,
        show 4 * ω.symm z + 3 + 1 = 4 * (ω.symm z + 1) by ring, norm_mul, Complex.norm_ofNat]
      linarith
    · rw [νl z hz, show (z - 3) / 4 + 1 = (z + 1) / 4 by ring, norm_div, Complex.norm_ofNat]
      linarith
  have νr' : ∀ z : ℂ, ‖ω.symm z - 1‖ ≤ 1 / 2 ↔ ‖z - 2‖ ≤ 1 / 2 := fun z => by
    constructor <;> intro hz
    · rwa [← ω.apply_symm_apply z, hωr _ hz,
        show ω.symm z + 1 - 2 = ω.symm z - 1 by ring]
    · rwa [νr z hz, show z - 1 - 1 = z - 2 by ring]
  have νo' : ∀ z : ℂ, 2 ≤ ‖ω.symm z‖ ↔ 4 ≤ ‖z‖ := fun z => by
    constructor <;> intro hz
    · rw [← ω.apply_symm_apply z, hωout _ hz, norm_mul, Complex.norm_ofNat]
      linarith
    · rw [νo z hz, norm_div, Complex.norm_ofNat]
      linarith
  obtain ⟨νc, νi⟩ := symm_conj_im_pos hωc hωi
  have hmir : ∀ z : ℂ, ‖Planar.mirror z + 1‖ = ‖z - 1‖ := fun z => by
    simpa [Planar.mirror, sub_neg_eq_add] using FusionWitness.norm_mirror_sub z (-1)
  -- the first map
  have hA0 : s + (p + q) = s + p + q := by omega
  obtain ⟨G, hGi, hGo⟩ := exists_glue
    ((Homeomorph.addRight (1 : ℂ)).trans (nodeMap k s p q))
    (ω.symm.trans (nodeMap k s (p + q) r)) (a := -1) (R := 2)
    (b := nodeCentre k s (p + q)) (T := nodeRadius (p + q))
    (fun z hz => by
      rw [sub_neg_eq_add] at hz
      show nodeMap k s p q (z + 1) = nodeMap k s (p + q) r (ω.symm z)
      rw [νl z hz.le, nodeMap_of_outer hp hq hz.ge, nodeMap_of_left hpq hr (by
        rw [show (z - 3) / 4 + 1 = (z + 1) / 4 by ring, norm_div, Complex.norm_ofNat, hz]
        norm_num)]
      push_cast
      ring)
    (fun z => by
      rw [sub_neg_eq_add]
      have h := norm_nodeMap_sub_outer (k := k) (s := s) hp hq (z + 1)
      exact ⟨not_lt.symm.trans ((not_congr h.2).trans not_lt),
        not_le.symm.trans ((not_congr h.1).trans not_le)⟩)
    fun z => by
      rw [sub_neg_eq_add]
      exact (norm_nodeMap_sub_left (k := k) (s := s) hpq hr (ω.symm z)).1.trans (νl' z)
  -- the second map
  obtain ⟨G', hG'i, hG'o⟩ := exists_glue
    ((Homeomorph.addRight (-1 : ℂ)).trans (nodeMap k (s + p) q r))
    (((FusionWitness.mirrorHomeo.trans ω.symm).trans FusionWitness.mirrorHomeo).trans
      (nodeMap k s p (q + r))) (a := 1) (R := 2)
    (b := nodeCentre k (s + p) (q + r)) (T := nodeRadius (q + r))
    (fun z hz => by
      show nodeMap k (s + p) q r (z + -1) =
        nodeMap k s p (q + r) (Planar.mirror (ω.symm (Planar.mirror z)))
      rw [νl _ (by rw [hmir, hz]), ← sub_eq_add_neg, nodeMap_of_outer hq hr hz.ge,
        show Planar.mirror ((Planar.mirror z - 3) / 4) = (z + 3) / 4 by
          simp [Planar.mirror, map_ofNat]; ring,
        nodeMap_of_right hp hqr (by
          rw [show (z + 3) / 4 - 1 = (z - 1) / 4 by ring, norm_div, Complex.norm_ofNat, hz]
          norm_num)]
      push_cast
      ring)
    (fun z => by
      have h := norm_nodeMap_sub_outer (k := k) (s := s + p) hq hr (z + -1)
      rw [← sub_eq_add_neg] at h
      exact ⟨not_lt.symm.trans ((not_congr h.2).trans not_lt),
        not_le.symm.trans ((not_congr h.1).trans not_le)⟩)
    fun z => by
      refine (norm_nodeMap_sub_right (k := k) (s := s) hp hqr _).1.trans ?_
      show ‖Planar.mirror (ω.symm (Planar.mirror z)) - 1‖ ≤ 1 / 2 ↔ _
      rw [← hmir, FusionWitness.mirror_mirror, νl', hmir]
  have G_in : ∀ z, ‖z + 1‖ ≤ 2 → G z = nodeMap k s p q (z + 1) := fun z hz =>
    hGi z (by rwa [sub_neg_eq_add])
  have G_out : ∀ z, 2 ≤ ‖z + 1‖ → G z = nodeMap k s (p + q) r (ω.symm z) := fun z hz =>
    hGo z (by rwa [sub_neg_eq_add])
  have G'_in : ∀ z, ‖z - 1‖ ≤ 2 → G' z = nodeMap k (s + p) q r (z - 1) := fun z hz =>
    (hG'i z hz).trans (by rw [Homeomorph.trans_apply, sub_eq_add_neg]; rfl)
  have G'_out : ∀ z, 2 ≤ ‖z - 1‖ →
      G' z = nodeMap k s p (q + r) (Planar.mirror (ω.symm (Planar.mirror z))) := hG'o
  -- distances from the centres of the standard holes
  have n1 : ∀ z : ℂ, ‖z‖ ≤ ‖z + 1‖ + 1 := fun z => by simpa using norm_sub_le (z + 1) 1
  have n2 : ∀ z : ℂ, ‖z + 1‖ ≤ ‖z + 2‖ + 1 := fun z => by
    simpa [show z + 2 - 1 = z + 1 by ring] using norm_sub_le (z + 2) 1
  have n3 : ∀ z : ℂ, ‖z + 1‖ ≤ ‖z‖ + 1 := fun z => by simpa using norm_add_le z 1
  have n4 : ∀ z : ℂ, 3 ≤ ‖z + 1‖ + ‖z - 2‖ := fun z => by
    simpa [show z + 1 - (z - 2) = 3 by ring] using norm_sub_le (z + 1) (z - 2)
  have m2 : ∀ z : ℂ, ‖z - 1‖ ≤ ‖z - 2‖ + 1 := fun z => by
    simpa [show z - 2 + 1 = z - 1 by ring] using norm_add_le (z - 2) 1
  have m3 : ∀ z : ℂ, ‖z - 1‖ ≤ ‖z‖ + 1 := fun z => by simpa using norm_sub_le z 1
  have m4 : ∀ z : ℂ, 3 ≤ ‖z + 2‖ + ‖z - 1‖ := fun z => by
    simpa [show z + 2 - (z - 1) = 3 by ring] using norm_sub_le (z + 2) (z - 1)
  have m1 : ∀ z : ℂ, ‖z‖ ≤ ‖z - 1‖ + 1 := fun z => by simpa using norm_add_le (z - 1) 1
  -- formulas on the four circles and outside
  have f1 : ∀ z : ℂ, 4 ≤ ‖z‖ → G z = nodeCentre k s (p + q + r) +
      ((nodeRadius (p + q + r) / 4 : ℝ) : ℂ) * z := fun z hz => by
    rw [G_out z (by linarith [n1 z]), νo z hz,
      nodeMap_of_outer hpq hr (by rw [norm_div, Complex.norm_ofNat]; linarith)]
    push_cast
    ring
  have f2 : ∀ z : ℂ, ‖z + 2‖ ≤ 1 / 2 → G z = nodeCentre k s p +
      ((2 * nodeRadius p : ℝ) : ℂ) * (z + 2) := fun z hz => by
    rw [G_in z (by linarith [n2 z]), nodeMap_of_left hp hq (by
      rwa [show z + 1 + 1 = z + 2 by ring])]
    ring
  have f3 : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → G z = nodeCentre k (s + p) q +
      ((2 * nodeRadius q : ℝ) : ℂ) * z := fun z hz => by
    rw [G_in z (by linarith [n3 z]), nodeMap_of_right hp hq (by rwa [add_sub_cancel_right])]
    ring
  have f4 : ∀ z : ℂ, ‖z - 2‖ ≤ 1 / 2 → G z = nodeCentre k (s + p + q) r +
      ((2 * nodeRadius r : ℝ) : ℂ) * (z - 2) := fun z hz => by
    rw [G_out z (by linarith [n4 z]), νr z hz,
      nodeMap_of_right hpq hr (by rwa [show z - 1 - 1 = z - 2 by ring]), hA0]
    ring
  -- lowest points
  have hI : ‖Complex.I / 2‖ = 1 / 2 := by simp
  have hG' : ∀ z, ‖z - 1‖ ≤ 2 → ‖Planar.mirror z + 1‖ ≤ 2 := fun z hz => by rwa [hmir]
  refine ⟨G, G', ⟨fun z => ?_, fun z => ?_, fun C hC => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun z hz => ?_,    fun z => ?_, fun z => ?_, fun z hz => ?_, fun z hz => ?_⟩⟩
  · -- orientation
    have h5 : IsOrientationPreservingAt G 5 := by
      have hν := (hωo (ω.symm 5)).of_leftInverse (ω.symm_apply_apply _)
        (Eventually.of_forall fun _ => ω.symm.continuous.continuousAt)
        (Eventually.of_forall ω.apply_symm_apply)
      rw [ω.apply_symm_apply] at hν
      refine ((isOrientationPreservingAt_nodeMap (k := k) (s := s) hpq hr _).comp hν).congr ?_
      filter_upwards [ball_mem_nhds (5 : ℂ) one_pos] with w hw
      rw [mem_ball, dist_eq_norm] at hw
      refine (G_out w ?_).symm
      have := norm_sub_norm_le (5 : ℂ) w
      rw [norm_sub_rev, Complex.norm_ofNat] at this
      linarith [n1 w]
    exact LocalDegree.isOrientationPreservingAt_of_isPreconnected
      (by rw [Complex.finrank_real_complex]) isOpen_univ G.continuous.continuousOn
      G.injective.injOn isPreconnected_univ Subset.rfl (mem_univ _) (mem_univ z) h5
  · -- the open four-holed sphere
    have hbig : closedBall (nodeCentre k s (p + q)) (nodeRadius (p + q)) ⊆
        ball (nodeCentre k s (p + q + r)) (nodeRadius (p + q + r)) :=
      closedBall_node_subset_ball hpq (by omega) le_rfl (by omega)
    have hd : Disjoint (closedBall (nodeCentre k s (p + q)) (nodeRadius (p + q)))
        (closedBall (nodeCentre k (s + p + q) r) (nodeRadius r)) :=
      disjoint_closedBall_node hpq (by omega)
    have ha : closedBall (nodeCentre k s p) (nodeRadius p) ⊆
        closedBall (nodeCentre k s (p + q)) (nodeRadius (p + q)) :=
      closedBall_node_subset hp le_rfl (by omega)
    have hb : closedBall (nodeCentre k (s + p) q) (nodeRadius q) ⊆
        closedBall (nodeCentre k s (p + q)) (nodeRadius (p + q)) :=
      closedBall_node_subset hq (by omega) (by omega)
    rw [FusionWitness.mem_openHoledDisc_iff]
    simp only [fourRegion, Set.mem_sdiff, mem_union, not_or, mem_ball, mem_closedBall,
      dist_eq_norm, not_le]
    rcases le_or_gt ‖z + 1‖ 2 with h | h
    · have h0 : ‖G z - nodeCentre k s (p + q)‖ ≤ nodeRadius (p + q) := by
        rw [G_in z h]
        exact not_lt.1 (mt (norm_nodeMap_sub_outer hp hq (z + 1)).2.1 (not_lt.2 h))
      have hin := hbig (mem_closedBall_iff_norm.2 h0)
      rw [mem_ball, dist_eq_norm] at hin
      have hout := disjoint_left.1 hd (mem_closedBall_iff_norm.2 h0)
      rw [mem_closedBall, dist_eq_norm, not_le] at hout
      have e1 := (norm_nodeMap_sub_left (k := k) (s := s) hp hq (z + 1)).1
      have e2 := (norm_nodeMap_sub_right (k := k) (s := s) hp hq (z + 1)).1
      rw [← G_in z h, show z + 1 + 1 = z + 2 by ring] at e1
      rw [← G_in z h, add_sub_cancel_right] at e2
      simp only [← not_le, e1, e2]
      simp only [not_le]
      exact ⟨fun ⟨_, ⟨u, v⟩, _⟩ => ⟨by linarith [n1 z], u, v, by linarith [n4 z]⟩,
        fun ⟨_, u, v, _⟩ => ⟨hin, ⟨u, v⟩, hout⟩⟩
    · have e1 := (norm_nodeMap_sub_outer (k := k) (s := s) hpq hr (ω.symm z)).1
      have e2 := (norm_nodeMap_sub_right (k := k) (s := s) hpq hr (ω.symm z)).1
      have e3 := (norm_nodeMap_sub_left (k := k) (s := s) hpq hr (ω.symm z)).1
      rw [← G_out z h.le, νo'] at e1
      rw [← G_out z h.le, νr', hA0] at e2
      rw [← G_out z h.le, νl'] at e3
      have hnB : G z ∉ closedBall (nodeCentre k s (p + q)) (nodeRadius (p + q)) := fun h' =>
        not_le.2 h (e3.1 (mem_closedBall_iff_norm.1 h'))
      have ha' := mt (@ha (G z)) hnB
      have hb' := mt (@hb (G z)) hnB
      rw [mem_closedBall, dist_eq_norm, not_le] at ha' hb'
      simp only [← not_le, e1, e2]
      simp only [not_le]
      exact ⟨fun ⟨u, _, v⟩ => ⟨u, by linarith [n2 z], by linarith [n3 z], v⟩,
        fun ⟨u, _, _, v⟩ => ⟨u, ⟨ha', hb'⟩, v⟩⟩
  · -- circles
    rw [FusionWitness.circles_four] at hC
    simp only [mem_insert_iff, mem_singleton_iff] at hC
    rcases hC with rfl | rfl | rfl | rfl <;> simp only [fourCircles, mem_insert_iff,
      mem_singleton_iff]
    · refine Or.inl ((image_sphere_of_similarity (b := nodeCentre k s (p + q + r))
        (div_pos (nodeRadius_pos (m := p + q + r) (by omega)) four_pos) fun z hz => ?_).trans
          (by rw [div_mul_cancel₀ _ four_ne_zero]))
      rw [f1 z (mem_sphere_zero_iff_norm.1 hz).ge, sub_zero]
    · refine Or.inr (Or.inl ((image_sphere_of_similarity (mul_pos two_pos (nodeRadius_pos hp))
        fun z hz => ?_).trans (by congr 1; ring)))
      rw [mem_sphere_iff_norm, sub_neg_eq_add] at hz
      rw [f2 z hz.le, sub_neg_eq_add]
    · refine Or.inr (Or.inr (Or.inl ((image_sphere_of_similarity
        (mul_pos two_pos (nodeRadius_pos hq)) fun z hz => ?_).trans (by congr 1; ring))))
      rw [f3 z (mem_sphere_zero_iff_norm.1 hz).le, sub_zero]
    · refine Or.inr (Or.inr (Or.inr ((image_sphere_of_similarity
        (mul_pos two_pos (nodeRadius_pos hr)) fun z hz => ?_).trans (by congr 1; ring))))
      rw [f4 z (mem_sphere_iff_norm.1 hz).le]
  · -- lowest points
    rw [FusionWitness.vertices_four]
    rintro z (rfl | rfl | rfl | rfl) <;> simp only [fourPoints, mem_insert_iff, mem_singleton_iff]
    · refine Or.inl ?_
      rw [f1 _ (by simp)]
      push_cast
      ring
    · refine Or.inr (Or.inl ?_)
      rw [f2 _ (by rw [show -2 - Complex.I / 2 + 2 = -(Complex.I / 2) by ring]; simp)]
      push_cast
      ring
    · refine Or.inr (Or.inr (Or.inl ?_))
      rw [f3 _ (by simp)]
      push_cast
      ring
    · refine Or.inr (Or.inr (Or.inr ?_))
      rw [f4 _ (by simp)]
      push_cast
      ring
  · -- the curve
    refine (image_sphere_of_similarity (a := -1) (half_pos (nodeRadius_pos hpq))
      (b := nodeCentre k s (p + q)) fun z hz => ?_).trans ?_
    · rw [mem_sphere_iff_norm, sub_neg_eq_add] at hz
      rw [G_in z hz.le, nodeMap_of_outer hp hq hz.ge, sub_neg_eq_add]
    · rw [div_mul_cancel₀ _ two_ne_zero]
      rfl
  · -- the point
    have h : ‖Planar.fusionPoint + 1‖ = 2 := by
      rw [show Planar.fusionPoint + 1 = -(2 * Complex.I) by rw [Planar.fusionPoint]; ring]
      simp
    rw [G_in _ h.le, show Planar.fusionPoint + 1 = Planar.outerPoint by
      simp [Planar.fusionPoint, Planar.outerPoint]; ring, nodeMap_outerPoint hp hq]
    rfl
  · -- seams
    have hsub : ∀ A ∈ Planar.standardSeams, A ⊆ Planar.holedDisc 2 Planar.pantsHoles :=
      fun A hA => PantsModel.carrier_eq ▸
        (PantsModel.seams_subset Planar.isPantsSeams_standardSeams hA).1
    rw [FusionWitness.fusionSeams_eq, image_union, union_comm, image_image, image_image]
    have hout : (fun A => FusionWitness.outerChart '' A) '' FusionWitness.outerSeams =
        (fun A => ω '' A) '' Planar.standardSeams := by
      rw [hωs, FusionWitness.outerSeams]
      simp only [image_insert_eq, image_singleton, image_image, Homeomorph.apply_symm_apply,
        image_id']
    rw [← image_image (fun A => G '' A) (fun A => FusionWitness.outerChart '' A), hout, image_image]
    refine congr_arg₂ _ (image_congr fun A hA => ?_) (image_congr fun A hA => ?_) <;>
      rw [image_image] <;> refine image_congr fun x hx => ?_
    · have hx' := hsub A hA hx
      rw [G_out (ω x) ?_, ω.symm_apply_apply]
      refine le_of_not_gt fun h => hx'.2 (mem_iUnion₂.2 ⟨-1, by simp [Planar.pantsHoles], ?_⟩)
      rw [mem_ball, dist_eq_norm, sub_neg_eq_add]
      have h' := (νl' (ω x)).2 h.le
      rw [ω.symm_apply_apply] at h'
      rcases h'.lt_or_eq with h'' | h''
      · exact h''
      · rw [hωl x h''.le, show 4 * x + 3 + 1 = 4 * (x + 1) by ring, norm_mul, h''] at h
        norm_num at h
    · have hx' := hsub A hA hx
      have : ‖x‖ ≤ 2 := by simpa using hx'.1
      rw [show FusionWitness.innerChart x = x + -1 from rfl, G_in _ (by simpa using this),
        neg_add_cancel_right]
  · -- the mirror curve
    rw [Planar.fusionCurve, FusionWitness.mirror_image_sphere,
      show Planar.mirror (-1) = 1 by simp [Planar.mirror]]
    refine (image_sphere_of_similarity (half_pos (nodeRadius_pos hqr))
      (b := nodeCentre k (s + p) (q + r)) fun z hz => ?_).trans ?_
    · rw [mem_sphere_iff_norm] at hz
      rw [G'_in z hz.le, nodeMap_of_outer hq hr hz.ge]
    · rw [div_mul_cancel₀ _ two_ne_zero]
      rfl
  · -- the mirror point
    have e : Planar.mirror Planar.fusionPoint - 1 = Planar.outerPoint := by
      simp [Planar.mirror, Planar.fusionPoint, Planar.outerPoint, map_ofNat]
    rw [G'_in _ (by rw [e]; simp [Planar.outerPoint]), e, nodeMap_outerPoint hq hr]
    rfl
  · -- the mirror seams
    have hsub : ∀ A ∈ Planar.standardSeams, A ⊆ Planar.holedDisc 2 Planar.pantsHoles :=
      fun A hA => PantsModel.carrier_eq ▸
        (PantsModel.seams_subset Planar.isPantsSeams_standardSeams hA).1
    have hnode : ∀ x : ℕ × ℕ × ℕ, nodeSeams k x = (fun A => nodeMap k x.1 x.2.1 x.2.2 ''
        (Planar.mirror '' A)) '' Planar.standardSeams := fun x => by
      rw [nodeSeams]
      conv_lhs => rw [← image_mirror_standardSeams, image_image]
    rw [FusionWitness.fusionSeams_eq, image_union, union_comm, hnode, hnode]
    have hout : (fun A => FusionWitness.outerChart '' A) '' FusionWitness.outerSeams =
        (fun A => ω '' A) '' Planar.standardSeams := by
      rw [hωs, FusionWitness.outerSeams]
      simp only [image_insert_eq, image_singleton, image_image, Homeomorph.apply_symm_apply,
        image_id']
    rw [hout, image_image, image_image]
    refine congr_arg₂ _ (image_congr fun A hA => ?_) (image_congr fun A hA => ?_) <;>
      simp only [image_image] <;> refine image_congr fun x hx => ?_
    · have hx' := hsub A hA hx
      have h2 : 2 ≤ ‖ω x + 1‖ := by
        refine le_of_not_gt fun h => hx'.2 (mem_iUnion₂.2 ⟨-1, by simp [Planar.pantsHoles], ?_⟩)
        rw [mem_ball, dist_eq_norm, sub_neg_eq_add]
        have h' := (νl' (ω x)).2 h.le
        rw [ω.symm_apply_apply] at h'
        rcases h'.lt_or_eq with h'' | h''
        · exact h''
        · rw [hωl x h''.le, show 4 * x + 3 + 1 = 4 * (x + 1) by ring, norm_mul, h''] at h
          norm_num at h
      rw [G'_out _ (by rwa [← hmir, FusionWitness.mirror_mirror]), FusionWitness.mirror_mirror,
        ω.symm_apply_apply]
    · have hx' := hsub A hA hx
      have : ‖x‖ ≤ 2 := by simpa using hx'.1
      have e : Planar.mirror (FusionWitness.innerChart x) - 1 = Planar.mirror x := by
        show Planar.mirror (x + -1) - 1 = _
        simp [Planar.mirror]
      rw [G'_in _ (by rw [e]; simpa [Planar.mirror] using this), e]
  · -- agreement off the open four-holed sphere
    rw [FusionWitness.mem_openHoledDisc_iff] at hz
    simp only [not_and_or, not_lt] at hz
    rcases hz with hz | hz | hz | hz
    · have hm : 4 ≤ ‖Planar.mirror z‖ := by simpa [Planar.mirror] using hz
      rw [f1 z hz, G'_out z (by linarith [m1 z]), νo _ hm,
        show Planar.mirror (Planar.mirror z / 2) = z / 2 by
          simp [Planar.mirror, map_ofNat]; ring,
        nodeMap_of_outer hp hqr (by rw [norm_div, Complex.norm_ofNat]; linarith), ← Nat.add_assoc]
      push_cast
      ring
    · have hm : ‖Planar.mirror z - 2‖ ≤ 1 / 2 := by
        rwa [FusionWitness.norm_mirror_sub,
          show Planar.mirror 2 = -2 by simp [Planar.mirror, map_ofNat],
          sub_neg_eq_add]
      rw [f2 z hz, G'_out z (by linarith [m4 z]), νr _ hm,
        show Planar.mirror (Planar.mirror z - 1) = z + 1 by
          simp [Planar.mirror]; ring,
        nodeMap_of_left hp hqr (by rwa [show z + 1 + 1 = z + 2 by ring])]
      ring
    · rw [f3 z hz, G'_in z (by linarith [m3 z]),
        nodeMap_of_left hq hr (by rwa [sub_add_cancel])]
      ring
    · rw [f4 z hz, G'_in z (by linarith [m2 z]),
        nodeMap_of_right hq hr (by rwa [show z - 1 - 1 = z - 2 by ring])]
      ring
  · -- conjugation
    have e : ‖conj z + 1‖ = ‖z + 1‖ := by rw [← Complex.norm_conj (z + 1), map_add, map_one]
    rcases le_total ‖z + 1‖ 2 with h | h
    · rw [G_in z h, G_in _ (e.trans_le h), ← (nodeMap_conj_im_pos hp hq).1,
        (starRingEnd ℂ).map_add, (starRingEnd ℂ).map_one]
    · rw [G_out z h, G_out _ (h.trans_eq e.symm), νc, (nodeMap_conj_im_pos hpq hr).1]
  · have e : ‖conj z - 1‖ = ‖z - 1‖ := by rw [← Complex.norm_conj (z - 1), map_sub, map_one]
    rcases le_total ‖z - 1‖ 2 with h | h
    · rw [G'_in z h, G'_in _ (e.trans_le h), ← (nodeMap_conj_im_pos hq hr).1,
        RingHom.map_sub, (starRingEnd ℂ).map_one]
    · rw [G'_out z h, G'_out _ (h.trans_eq e.symm), (mirror_conj_and_im z).1, νc,
        (mirror_conj_and_im _).1, (nodeMap_conj_im_pos hp hqr).1]
  · rcases le_total ‖z + 1‖ 2 with h | h
    · rw [G_in z h]
      exact (nodeMap_conj_im_pos hp hq).2 _ (by simpa using hz)
    · rw [G_out z h]
      exact (nodeMap_conj_im_pos hpq hr).2 _ (νi z hz)
  · rcases le_total ‖z - 1‖ 2 with h | h
    · rw [G'_in z h]
      exact (nodeMap_conj_im_pos hq hr).2 _ (by simpa using hz)
    · rw [G'_out z h]
      refine (nodeMap_conj_im_pos hp hqr).2 _ ?_
      rw [(mirror_conj_and_im _).2]
      exact νi _ (by rwa [(mirror_conj_and_im _).2])

end BordismPresentation.GenusZero
