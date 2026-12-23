/-
The nodes and rims of a planar block as discs and rectangles.
-/
import Canon.Bridge.Proofs.ShadowStateSum.PlanarBlock.Ends

/-!
# The nodes and rims of a planar block

The node of a finger lies between two graphs over the diameter of its cone: above, the side of the
cone; below, the bottom of the deepened cone, lifted where a used tube enters.  The rim of an arc
is its strip between the liftings at its two ends.  The motion that deepens the cones gives both
halves of a tube the same parameters of the strip, so one chart of a rim serves both sides.

## Main definitions

* `Canon.CraneYetter.slotShare`, `slotDepth`: how far down a node reaches;
* `Canon.CraneYetter.nodeChart`: the node as a disc, relative to its finger;
* `Canon.CraneYetter.rimBox`, `rimPoint`: the rim as a rectangle, by the parameters of the tube.

## Main results

* `Canon.CraneYetter.mem_nodePatch_iff`, `bijOn_nodeChart`: the node;
* `Canon.CraneYetter.usedRim_eq_image`: the rim;
* `Canon.CraneYetter.rimPoint_mem_blockNode`: a rim meets the nodes in its two ends;
* `Canon.CraneYetter.deepen_ribbonTube`: the tube over the rim;
* `Canon.CraneYetter.mem_blockFree_iff`: the free part is the rest of the plane.
-/

open Set Real Topology

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The share of the depth of a cone left under the tubes of the slots `S`. -/
def slotShare (S : Finset (Fin 4)) (x : ℝ) : ℝ :=
  1 - slotHeight S x (383 / 16) / max (capHalf x + capMiddle x) (1 / 100)

/-- How far a node reaches below the bottom of its cone. -/
def slotDepth (S : Finset (Fin 4)) (x : ℝ) : ℝ := capHalf x * slotShare S x

/-- Below the bottoms the tubes of slots are not let off. -/
theorem slotHeight_of_le (S : Finset (Fin 4)) (x : ℝ) {y : ℝ} (hy : y ≤ 383 / 16) :
    slotHeight S x y = slotHeight S x (383 / 16) := by
  have h : ∀ t : ℝ, t ≤ 383 / 16 →
      unitClamp (1000 * (383 / 16 + 1 / 1000 - t)) = 1 := fun t ht => by
    simp only [unitClamp]
    rw [min_eq_left (by linarith)]
    simp
  exact Finset.sum_congr rfl fun m _ => by rw [h y hy, h _ le_rfl]

theorem slotShare_mem (S : Finset (Fin 4)) (x : ℝ) : slotShare S x ∈ Icc (3 / 5 : ℝ) 1 := by
  have h0 := slotHeight_nonneg S x (383 / 16)
  have h1 := slotHeight_le S x (383 / 16)
  have h2 := le_max_right (capHalf x + capMiddle x) (1 / 100)
  have h3 : slotHeight S x (383 / 16) / max (capHalf x + capMiddle x) (1 / 100) ≤ 2 / 5 := by
    rw [div_le_iff₀ (by linarith)]
    simp only [tubeRadius] at h1
    linarith
  exact ⟨by rw [slotShare]; linarith, sub_le_self _ (div_nonneg h0 (by linarith))⟩

theorem slotDepth_nonneg (S : Finset (Fin 4)) (x : ℝ) : 0 ≤ slotDepth S x :=
  mul_nonneg (capHalf_nonneg x) (by linarith [(slotShare_mem S x).1])

theorem slotDepth_le_capHalf (S : Finset (Fin 4)) (x : ℝ) : slotDepth S x ≤ capHalf x :=
  mul_le_of_le_one_right (capHalf_nonneg x) (slotShare_mem S x).2

theorem continuous_slotShare (S : Finset (Fin 4)) : Continuous (slotShare S) := by
  refine continuous_const.sub (Continuous.div ?_ ?_ fun x => ?_)
  · fun_prop
  · exact (continuous_capHalf.add continuous_capMiddle).max continuous_const
  · exact ((show (0 : ℝ) < 1 / 100 by norm_num).trans_le (le_max_right _ _)).ne'

theorem continuous_slotDepth (S : Finset (Fin 4)) : Continuous (slotDepth S) :=
  continuous_capHalf.mul (continuous_slotShare S)

/-- Off the columns of its slots a node reaches the edge of its deepened cone. -/
theorem slotDepth_of_slotHeight_eq_zero {S : Finset (Fin 4)} {x : ℝ}
    (h : slotHeight S x (383 / 16) = 0) : slotDepth S x = capHalf x := by
  simp [slotDepth, slotShare, h]

/-- In a column the depth is that of the one slot. -/
theorem slotDepth_of_mem {S : Finset (Fin 4)} {m : Fin 4} (hm : m ∈ S) {x : ℝ}
    (h : |x - (strandPlace m).1| ≤ tubeRadius) : slotDepth S x = slotDepth {m} x := by
  rw [slotDepth, slotDepth, slotShare, slotShare, slotHeight_of_mem hm h,
    slotHeight_of_mem (Finset.mem_singleton_self m) h]

/-- The deepened cone is seen over the region between the edge of its bottom and its side. -/
theorem capLow_pos_iff (x y : ℝ) : 0 < capLow x y ↔
    |x| < 3 / 80 ∧ 383 / 16 - capHalf x < y ∧ y < 383 / 16 + 5 / 6 * (3 / 80 - |x|) := by
  rcases lt_or_ge |x| (3 / 80) with hx | hx
  swap
  · exact iff_of_false (fun h => ne_of_gt h (cap_eq_zero (.inl hx) false))
      fun h => by linarith [h.1]
  have hw := capHalf_pos hx
  have hwf : 0 < capHalf x + capMiddle x := by linarith [neg_capMiddle_lt hx]
  rw [capLow, mul_pos_iff_of_pos_left hwf]
  simp only [capShare]
  split_ifs with hy
  · rw [lt_max_iff, or_iff_right (lt_irrefl (0 : ℝ)), sub_pos, div_lt_one hw]
    exact ⟨fun h => ⟨hx, by linarith, by linarith⟩, fun h => by linarith [h.2.1]⟩
  · rw [not_le] at hy
    rw [div_pos_iff_of_pos_right hw, sqrt_pos, sub_pos, sq_lt_sq,
      abs_of_nonneg (show 0 ≤ coneRadiusAt y from le_max_left _ _)]
    simp only [coneRadiusAt, lt_max_iff]
    exact ⟨fun h => ⟨hx, by linarith, by rcases h with h | h <;> linarith [abs_nonneg x]⟩,
      fun h => .inr (by linarith [h.2.2])⟩

/-- Where the deepened cone is seen, with the edge. -/
theorem closure_capLow_pos : closure {p : ℝ × ℝ | 0 < capLow p.1 p.2} =
    {p | |p.1| ≤ 3 / 80 ∧ 383 / 16 - capHalf p.1 ≤ p.2 ∧
      p.2 ≤ 383 / 16 + 5 / 6 * (3 / 80 - |p.1|)} := by
  refine Subset.antisymm (closure_minimal (fun p hp => ?_) ?_) ?_
  · obtain ⟨a, b, c⟩ := (capLow_pos_iff _ _).1 hp
    exact ⟨a.le, b.le, c.le⟩
  · exact (isClosed_le continuous_fst.abs continuous_const).inter
      ((isClosed_le (continuous_const.sub (continuous_capHalf.comp continuous_fst))
        continuous_snd).inter (isClosed_le continuous_snd (by fun_prop)))
  rintro ⟨x, y⟩ ⟨hx, hlo, hhi⟩
  simp only at hx hlo hhi
  set f : ℝ → ℝ × ℝ := fun t => ((1 - t) * x, 383 / 16 + (1 - t) * (y - 383 / 16)) with hf
  have hmem : MapsTo f (Ioc 0 1) {p : ℝ × ℝ | 0 < capLow p.1 p.2} := by
    rintro t ⟨ht0, ht1⟩
    refine (capLow_pos_iff _ _).2 ?_
    have hn : 0 ≤ 1 - t := by linarith
    have habs : |(1 - t) * x| = (1 - t) * |x| := by rw [abs_mul, abs_of_nonneg hn]
    simp only [hf, habs]
    have hlt : (1 - t) * |x| < 3 / 80 := by
      nlinarith [mul_le_mul_of_nonneg_left hx hn, abs_nonneg x]
    refine ⟨hlt, ?_, ?_⟩
    · have h1 : (1 - t) * (383 / 16 - y) ≤ (1 - t) * capHalf x :=
        mul_le_mul_of_nonneg_left (by linarith) hn
      have h2 : (1 - t) * capHalf x < capHalf ((1 - t) * x) := by
        refine lt_sqrt_of_sq_lt ?_
        rw [mul_pow, sq_capHalf hx, mul_pow]
        have : (1 - t) ^ 2 < 1 := by nlinarith
        nlinarith
      linarith
    · have := mul_le_mul_of_nonneg_left (show y - 383 / 16 ≤ 5 / 6 * (3 / 80 - |x|) by linarith) hn
      nlinarith
  have := hmem.closure (show Continuous f by rw [hf]; fun_prop) (x := (0 : ℝ))
    (by rw [closure_Ioc zero_ne_one]; exact left_mem_Icc.2 zero_le_one)
  simpa [hf] using this

/-- Where below the bottom the cone spans at most as much as a tube. -/
theorem capLow_le_iff {x y h : ℝ} (hy : y ≤ 383 / 16) (hw : 0 < capHalf x)
    (hwf : 1 / 100 ≤ capHalf x + capMiddle x) (hh : 0 ≤ h) :
    capLow x y ≤ h ↔ y ≤ 383 / 16 - capHalf x * (1 - h / (capHalf x + capMiddle x)) := by
  have hwf' : 0 < capHalf x + capMiddle x := by linarith
  rw [capLow, capShare, if_pos hy, ← le_div_iff₀' hwf']
  constructor
  · intro h'
    have h1 := (le_max_right _ _).trans h'
    rw [sub_le_comm, le_div_iff₀ hw] at h1
    linarith
  · intro h'
    refine max_le (div_nonneg hh hwf'.le) ?_
    rw [sub_le_comm, le_div_iff₀ hw]
    linarith

/-- In a column below the bottom the cone spans at most as much as the tubes up to their depth. -/
theorem capLow_le_slotHeight_iff (S : Finset (Fin 4)) {m : Fin 4} {x y : ℝ}
    (hx : |x - (strandPlace m).1| ≤ tubeRadius) (hy : y ≤ 383 / 16) :
    capLow x y ≤ slotHeight S x y ↔ y ≤ 383 / 16 - slotDepth S x := by
  obtain ⟨hx', hwf⟩ := column_bounds m hx
  rw [slotDepth, slotShare, max_eq_left hwf, slotHeight_of_le S x hy]
  exact capLow_le_iff hy (capHalf_pos (by linarith)) hwf (slotHeight_nonneg _ _ _)

/-- **The node** lies between two graphs over the diameter. -/
theorem mem_nodePatch_iff {S : Finset (Fin 4)} {p : ℝ × ℝ} : p ∈ nodePatch S ↔
    |p.1| ≤ 3 / 80 ∧ 383 / 16 - slotDepth S p.1 ≤ p.2 ∧
      p.2 ≤ 383 / 16 + 5 / 6 * (3 / 80 - |p.1|) := by
  obtain ⟨x, y⟩ := p
  rw [nodePatch, closure_capLow_pos]
  simp only [mem_inter_iff, mem_ofPred_eq]
  rcases le_or_gt (383 / 16) y with hy | hy
  · have := slotDepth_nonneg S x
    have := capHalf_nonneg x
    exact ⟨fun h => ⟨h.1.1, by linarith, h.1.2.2⟩,
      fun h => ⟨⟨h.1, by linarith, h.2.2⟩, slotHeight_le_capLow S x hy⟩⟩
  rcases slotHeight_cases S x (383 / 16) with h0 | ⟨m, hm, hd⟩
  · rw [slotDepth_of_slotHeight_eq_zero h0, slotHeight_of_le S x hy.le, h0]
    exact ⟨fun h => h.1, fun h => ⟨h, capLow_nonneg _ _⟩⟩
  obtain ⟨hx', hwf⟩ := column_bounds m hd.le
  have hw := capHalf_pos (show |x| < 3 / 80 by linarith)
  have key : slotHeight S x y ≤ capLow x y ↔ 383 / 16 - slotDepth S x ≤ y := by
    rw [slotHeight_of_le S x hy.le, slotDepth, slotShare, max_eq_left hwf, capLow, capShare,
      if_pos hy.le, ← div_le_iff₀' (show (0 : ℝ) < capHalf x + capMiddle x by linarith)]
    set r := slotHeight S x (383 / 16) / (capHalf x + capMiddle x) with hr
    have hr0 : 0 ≤ r := div_nonneg (slotHeight_nonneg _ _ _) (by linarith)
    have e : capHalf x * (1 - r) = capHalf x - capHalf x * r := by ring
    constructor
    · intro h
      rcases le_max_iff.1 h with h | h
      · have hpos : 0 < slotHeight S x (383 / 16) := by
          rw [slotHeight_of_mem hm hd.le, show unitClamp (1000 * (383 / 16 + 1 / 1000 - 383 / 16))
            = 1 by norm_num [unitClamp], mul_one]
          refine mul_pos (by norm_num [tubeRadius]) (sqrt_pos.2 (sub_pos.2 ?_))
          rw [sq_lt_one_iff_abs_lt_one, abs_div,
            abs_of_pos (show (0 : ℝ) < tubeRadius by norm_num [tubeRadius]),
            div_lt_one (by norm_num [tubeRadius])]
          exact hd
        linarith [div_pos hpos (show 0 < capHalf x + capMiddle x by linarith)]
      · rw [le_sub_comm, div_le_iff₀ hw] at h
        linarith
    · intro h
      refine le_max_of_le_right ?_
      rw [le_sub_comm, div_le_iff₀ hw]
      linarith
  rw [key]
  have := slotDepth_le_capHalf S x
  exact ⟨fun h => ⟨h.1.1, h.2, h.1.2.2⟩, fun h => ⟨⟨h.1, by linarith, h.2.2⟩, h.2.1⟩⟩

/-- The node as a disc, relative to its finger: the real part runs across the finger, the upper
half goes to the side of the cone. -/
def nodeChart (S : Finset (Fin 4)) (z : ℂ) : ℝ × ℝ :=
  (3 / 80 * z.re, 383 / 16 + 3 / 80 *
    (max z.im 0 * (5 / 6 * √((1 - |z.re|) / (1 + |z.re|))) +
      min z.im 0 * slotShare S (3 / 80 * z.re)))

theorem continuous_nodeChart (S : Finset (Fin 4)) : Continuous (nodeChart S) := by
  have h : Continuous fun z : ℂ => √((1 - |z.re|) / (1 + |z.re|)) :=
    ((continuous_const.sub Complex.continuous_re.abs).div
      (continuous_const.add Complex.continuous_re.abs) fun z => by
        show 1 + |z.re| ≠ 0
        positivity).sqrt
  exact (continuous_const.mul Complex.continuous_re).prodMk (continuous_const.add
    (continuous_const.mul (((Complex.continuous_im.max continuous_const).mul
      (continuous_const.mul h)).add ((Complex.continuous_im.min continuous_const).mul
        ((continuous_slotShare S).comp (continuous_const.mul Complex.continuous_re))))))

theorem abs_im_le_sqrt_iff {z : ℂ} (hz : |z.re| ≤ 1) : |z.im| ≤ √(1 - z.re ^ 2) ↔ ‖z‖ ≤ 1 := by
  have h : 0 ≤ 1 - z.re ^ 2 := sub_nonneg.2 ((sq_le_one_iff_abs_le_one _).2 hz)
  rw [le_sqrt (abs_nonneg _) h, sq_abs, ← sq_le_one_iff₀ (norm_nonneg z), Complex.sq_norm,
    Complex.normSq_apply]
  constructor <;> intro <;> linarith

theorem abs_im_lt_sqrt_iff {z : ℂ} : |z.im| < √(1 - z.re ^ 2) ↔ ‖z‖ < 1 := by
  rw [lt_sqrt (abs_nonneg _), sq_abs, ← sq_lt_one_iff₀ (norm_nonneg z), Complex.sq_norm,
    Complex.normSq_apply]
  constructor <;> intro <;> linarith

/-- The vertical extent of the node over the real part `r` of the disc. -/
theorem nodeChart_extent (S : Finset (Fin 4)) {r : ℝ} (hr : |r| ≤ 1) :
    5 / 6 * (3 / 80 - |3 / 80 * r|) =
        3 / 80 * (√(1 - r ^ 2) * (5 / 6 * √((1 - |r|) / (1 + |r|)))) ∧
      slotDepth S (3 / 80 * r) = 3 / 80 * (√(1 - r ^ 2) * slotShare S (3 / 80 * r)) := by
  refine ⟨?_, ?_⟩
  · have e : √(1 - r ^ 2) * √((1 - |r|) / (1 + |r|)) = 1 - |r| := by
      rw [← sqrt_mul (sub_nonneg.2 ((sq_le_one_iff_abs_le_one _).2 hr)),
        show (1 - r ^ 2) * ((1 - |r|) / (1 + |r|)) = (1 - |r|) ^ 2 by
          rw [← sq_abs r]; field_simp; ring,
        sqrt_sq (by linarith)]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 80), mul_left_comm (√(1 - r ^ 2)), e]
    ring
  · rw [slotDepth, capHalf, show (3 / 80 : ℝ) ^ 2 - (3 / 80 * r) ^ 2 =
      (3 / 80) ^ 2 * (1 - r ^ 2) by ring, sqrt_mul (sq_nonneg _), sqrt_sq (by norm_num)]
    ring

/-- The open node. -/
theorem nodeChart_image_ball (S : Finset (Fin 4)) : nodeChart S '' Metric.ball 0 1 =
    {p | |p.1| < 3 / 80 ∧ 383 / 16 - slotDepth S p.1 < p.2 ∧
      p.2 < 383 / 16 + 5 / 6 * (3 / 80 - |p.1|)} := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_ball_zero_iff] at hz
    have hr : |z.re| < 1 := (Complex.abs_re_le_norm z).trans_lt hz
    obtain ⟨e₁, e₂⟩ := nodeChart_extent S hr.le
    obtain ⟨h₁, h₂⟩ := abs_lt.1 (abs_im_lt_sqrt_iff.2 hz)
    have hk : 0 < √((1 - |z.re|) / (1 + |z.re|)) :=
      sqrt_pos.2 (div_pos (by linarith) (by positivity))
    have hs := (slotShare_mem S (3 / 80 * z.re)).1
    refine ⟨?_, ?_, ?_⟩ <;> simp only [nodeChart]
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 80)]; linarith
    · rw [e₂]
      rcases le_total 0 z.im with h | h
      · rw [max_eq_left h, min_eq_right h]
        nlinarith [mul_nonneg h hk.le]
      · rw [max_eq_right h, min_eq_left h]
        nlinarith
    · rw [e₁]
      rcases le_total 0 z.im with h | h
      · rw [max_eq_left h, min_eq_right h]
        nlinarith
      · rw [max_eq_right h, min_eq_left h]
        nlinarith [mul_nonpos_of_nonpos_of_nonneg h (hs.trans' (by norm_num : (0 : ℝ) ≤ 3 / 5)),
          sqrt_nonneg (1 - z.re ^ 2)]
  · rintro ⟨hx, hlo, hhi⟩
    obtain ⟨x, y⟩ := p
    simp only at hx hlo hhi
    obtain ⟨r, rfl⟩ : ∃ r, 3 / 80 * r = x := ⟨80 / 3 * x, by ring⟩
    have hr : |r| < 1 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 80)] at hx; linarith
    obtain ⟨e₁, e₂⟩ := nodeChart_extent S hr.le
    rw [e₂] at hlo
    rw [e₁] at hhi
    have hk : 0 < √((1 - |r|) / (1 + |r|)) := sqrt_pos.2 (div_pos (by linarith) (by positivity))
    have hs : 0 < slotShare S (3 / 80 * r) := by linarith [(slotShare_mem S (3 / 80 * r)).1]
    have hroot := sqrt_nonneg (1 - r ^ 2)
    rcases le_total (383 / 16) y with hy | hy
    · set t := (y - 383 / 16) / (3 / 80 * (5 / 6 * √((1 - |r|) / (1 + |r|)))) with ht
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (by positivity)
      refine ⟨⟨r, t⟩, mem_ball_zero_iff.2 (abs_im_lt_sqrt_iff.1 ?_), Prod.ext rfl ?_⟩
      · show |t| < √(1 - r ^ 2)
        rw [abs_of_nonneg ht0, ht, div_lt_iff₀ (by positivity)]
        linarith
      · simp only [nodeChart, max_eq_left ht0, min_eq_right ht0, zero_mul, add_zero]
        rw [ht]
        field_simp
        ring
    · set t := (y - 383 / 16) / (3 / 80 * slotShare S (3 / 80 * r)) with ht
      have ht0 : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      refine ⟨⟨r, t⟩, mem_ball_zero_iff.2 (abs_im_lt_sqrt_iff.1 ?_), Prod.ext rfl ?_⟩
      · show |t| < √(1 - r ^ 2)
        rw [abs_of_nonpos ht0, ht, ← neg_div, div_lt_iff₀ (by positivity)]
        linarith
      · simp only [nodeChart, max_eq_right ht0, min_eq_left ht0, zero_mul, zero_add]
        rw [ht]
        generalize slotShare S (3 / 80 * r) = σ at hs ⊢
        field_simp
        ring

/-- **The node is a disc.** -/
theorem bijOn_nodeChart (S : Finset (Fin 4)) :
    BijOn (nodeChart S) (Metric.closedBall 0 1) (nodePatch S) := by
  refine ⟨fun z hz => ?_, fun z hz w hw e => ?_, ?_⟩
  · rw [mem_closedBall_zero_iff] at hz
    have hr : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans hz
    obtain ⟨e₁, e₂⟩ := nodeChart_extent S hr
    obtain ⟨h₁, h₂⟩ := abs_le.1 ((abs_im_le_sqrt_iff hr).2 hz)
    have hk := sqrt_nonneg ((1 - |z.re|) / (1 + |z.re|))
    have hs := (slotShare_mem S (3 / 80 * z.re)).1
    have hroot := sqrt_nonneg (1 - z.re ^ 2)
    refine mem_nodePatch_iff.2 ⟨?_, ?_, ?_⟩ <;> simp only [nodeChart]
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 80)]; linarith
    · rw [e₂]
      rcases le_total 0 z.im with h | h
      · rw [max_eq_left h, min_eq_right h]; nlinarith [mul_nonneg h hk]
      · rw [max_eq_right h, min_eq_left h]; nlinarith
    · rw [e₁]
      rcases le_total 0 z.im with h | h
      · rw [max_eq_left h, min_eq_right h]; nlinarith
      · rw [max_eq_right h, min_eq_left h]
        nlinarith [mul_nonpos_of_nonpos_of_nonneg h (hs.trans' (by norm_num : (0 : ℝ) ≤ 3 / 5))]
  · have e₁ : z.re = w.re := by simpa [nodeChart] using congrArg Prod.fst e
    have e₂ := congrArg Prod.snd e
    simp only [nodeChart, ← e₁] at e₂
    rw [mem_closedBall_zero_iff] at hz hw
    refine Complex.ext e₁ ?_
    have hr : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans hz
    rcases hr.lt_or_eq with hr' | hr'
    · have hA : 0 < 5 / 6 * √((1 - |z.re|) / (1 + |z.re|)) :=
        mul_pos (by norm_num) (sqrt_pos.2 (div_pos (by linarith) (by positivity)))
      have hB : 0 < slotShare S (3 / 80 * z.re) := by linarith [(slotShare_mem S (3 / 80 * z.re)).1]
      have key : ∀ u v : ℝ, u < v →
          max u 0 * (5 / 6 * √((1 - |z.re|) / (1 + |z.re|))) +
              min u 0 * slotShare S (3 / 80 * z.re) <
            max v 0 * (5 / 6 * √((1 - |z.re|) / (1 + |z.re|))) +
              min v 0 * slotShare S (3 / 80 * z.re) := fun u v huv => by
        rcases le_or_gt 0 u with hu | hu
        · rw [max_eq_left hu, min_eq_right hu, max_eq_left (by linarith),
            min_eq_right (by linarith)]
          nlinarith
        · rw [max_eq_right hu.le, min_eq_left hu.le]
          rcases le_or_gt 0 v with hv | hv
          · rw [max_eq_left hv, min_eq_right hv]; nlinarith
          · rw [max_eq_right hv.le, min_eq_left hv.le]; nlinarith
      rcases lt_trichotomy z.im w.im with h | h | h
      · linarith [key _ _ h]
      · exact h
      · linarith [key _ _ h]
    · have hsq : z.re ^ 2 = 1 := by rw [← sq_abs, hr', one_pow]
      have hz' := (abs_im_le_sqrt_iff hr).2 hz
      have hw' := (abs_im_le_sqrt_iff (e₁ ▸ hr)).2 hw
      rw [← e₁, hsq, sub_self, sqrt_zero, abs_nonpos_iff] at hw'
      rw [hsq, sub_self, sqrt_zero, abs_nonpos_iff] at hz'
      rw [hz', hw']
  · intro p hp
    obtain ⟨hx, hlo, hhi⟩ := mem_nodePatch_iff.1 hp
    by_cases hin : p ∈ nodeChart S '' Metric.ball 0 1
    · exact image_mono Metric.ball_subset_closedBall hin
    rw [nodeChart_image_ball] at hin
    obtain ⟨x, y⟩ := p
    simp only at hx hlo hhi
    obtain ⟨r, rfl⟩ : ∃ r, 3 / 80 * r = x := ⟨80 / 3 * x, by ring⟩
    have hr : |r| ≤ 1 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 80)] at hx; linarith
    obtain ⟨e₁, e₂⟩ := nodeChart_extent S hr
    have hroot : 0 ≤ √(1 - r ^ 2) := sqrt_nonneg _
    have hcases : y = 383 / 16 - slotDepth S (3 / 80 * r) ∨
        y = 383 / 16 + 5 / 6 * (3 / 80 - |3 / 80 * r|) := by
      by_contra! h
      rcases hr.lt_or_eq with hr' | hr'
      · refine hin ⟨?_, lt_of_le_of_ne hlo (Ne.symm h.1), lt_of_le_of_ne hhi h.2⟩
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 80)]; linarith
      · have hsq : r ^ 2 = 1 := by rw [← sq_abs, hr', one_pow]
        rw [e₂, hsq, sub_self, sqrt_zero] at hlo h
        rw [e₁, hsq, sub_self, sqrt_zero] at hhi
        exact h.1 (by simp only [mul_zero, zero_mul, sub_zero, add_zero] at hlo hhi ⊢; linarith)
    have hmem : ∀ t : ℝ, |t| = √(1 - r ^ 2) → (⟨r, t⟩ : ℂ) ∈ Metric.closedBall 0 1 := fun t ht =>
      mem_closedBall_zero_iff.2 ((abs_im_le_sqrt_iff (z := ⟨r, t⟩) hr).1 ht.le)
    rcases hcases with h | h
    · refine ⟨⟨r, -√(1 - r ^ 2)⟩, hmem _ (by rw [abs_neg, abs_of_nonneg hroot]), Prod.ext rfl ?_⟩
      rw [h, e₂]
      simp only [nodeChart, max_eq_right (neg_nonpos.2 hroot), min_eq_left (neg_nonpos.2 hroot)]
      ring
    · refine ⟨⟨r, √(1 - r ^ 2)⟩, hmem _ (abs_of_nonneg hroot), Prod.ext rfl ?_⟩
      rw [h, e₁]
      simp only [nodeChart, max_eq_left hroot, min_eq_right hroot]
      ring

/-- A point of the bottom of a node is on the lower half circle. -/
theorem nodeChart_bottom (S : Finset (Fin 4)) {x : ℝ} (hx : |x| ≤ 3 / 80) :
    ∃ z ∈ Metric.sphere (0 : ℂ) 1, z.im ≤ 0 ∧ nodeChart S z = (x, 383 / 16 - slotDepth S x) := by
  obtain ⟨r, rfl⟩ : ∃ r, 3 / 80 * r = x := ⟨80 / 3 * x, by ring⟩
  have hr : |r| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 80)] at hx; linarith
  obtain ⟨-, e₂⟩ := nodeChart_extent S hr
  have hroot := sqrt_nonneg (1 - r ^ 2)
  refine ⟨⟨r, -√(1 - r ^ 2)⟩, ?_, neg_nonpos.2 hroot, Prod.ext rfl ?_⟩
  · rw [mem_sphere_zero_iff_norm, Complex.norm_def, sqrt_eq_one, Complex.normSq_apply, neg_mul_neg,
      Real.mul_self_sqrt (sub_nonneg.2 ((sq_le_one_iff_abs_le_one _).2 hr))]
    ring
  · simp only [nodeChart, max_eq_right (neg_nonpos.2 hroot), min_eq_left (neg_nonpos.2 hroot), e₂]
    ring

/-- The parameters of a rim: along the tube up to the bottoms of the cones, and across. -/
def rimBox : Set (ℝ × ℝ) := Icc (-(23 / 16)) (39 / 16) ×ˢ Icc (-1) 1

/-- How much of a strip the node at one end covers. -/
def rimDepth (B : BlockArcs) (j : Fin 10) (e : Bool) (a : ℝ) : ℝ :=
  slotDepth {(B.endAt j e).2} ((strandPlace (B.endAt j e).2).1 + (strandShift e (a : ℂ)).1)

/-- The parameter of the strip over which the motion that deepens the cones puts the point of the
tube with the parameter `q.1`. -/
def rimTime (B : BlockArcs) (j : Fin 10) (q : ℝ × ℝ) : ℝ :=
  q.1 + rimDepth B j false q.2 * max 0 (1 - 4 * (q.1 + 23 / 16)) -
    rimDepth B j true q.2 * max 0 (1 - 4 * (39 / 16 - q.1))

/-- A point of a rim, by the parameter along the tube and the place across the strip. -/
def rimPoint (B : BlockArcs) (j : Fin 10) (q : ℝ × ℝ) : ℝ × ℝ :=
  stripPoint B j (rimTime B j q, q.2)

variable {B : BlockArcs} {j : Fin 10}

theorem rimDepth_mem (e : Bool) (a : ℝ) : rimDepth B j e a ∈ Icc (0 : ℝ) (3 / 80) :=
  ⟨slotDepth_nonneg _ _, (slotDepth_le_capHalf _ _).trans (capHalf_le _)⟩

theorem continuous_rimDepth (B : BlockArcs) (j : Fin 10) (e : Bool) :
    Continuous (rimDepth B j e) :=
  (continuous_slotDepth _).comp
    (continuous_const.add (by cases e <;> simp [strandShift] <;> fun_prop))

theorem continuous_rimTime (B : BlockArcs) (j : Fin 10) : Continuous (rimTime B j) := by
  exact (continuous_fst.add (((continuous_rimDepth B j false).comp continuous_snd).mul
    (by fun_prop))).sub (((continuous_rimDepth B j true).comp continuous_snd).mul (by fun_prop))

theorem continuous_rimPoint (B : BlockArcs) (j : Fin 10) : Continuous (rimPoint B j) :=
  (continuous_stripPoint B j).comp ((continuous_rimTime B j).prodMk continuous_snd)

theorem strictMono_rimTime (a : ℝ) : StrictMono fun s => rimTime B j (s, a) := fun s t h => by
  obtain ⟨h0, h0'⟩ := rimDepth_mem (B := B) (j := j) false a
  obtain ⟨h1, h1'⟩ := rimDepth_mem (B := B) (j := j) true a
  have a1 : max 0 (1 - 4 * (s + 23 / 16)) ≤ max 0 (1 - 4 * (t + 23 / 16)) + 4 * (t - s) :=
    max_le (by linarith [le_max_left (0 : ℝ) (1 - 4 * (t + 23 / 16))])
      (by linarith [le_max_right (0 : ℝ) (1 - 4 * (t + 23 / 16))])
  have a2 : max 0 (1 - 4 * (39 / 16 - t)) ≤ max 0 (1 - 4 * (39 / 16 - s)) + 4 * (t - s) :=
    max_le (by linarith [le_max_left (0 : ℝ) (1 - 4 * (39 / 16 - s))])
      (by linarith [le_max_right (0 : ℝ) (1 - 4 * (39 / 16 - s))])
  simp only [rimTime]
  nlinarith [mul_le_mul_of_nonneg_left a1 h0, mul_le_mul_of_nonneg_left a2 h1]

/-- The two ends of a rim. -/
theorem rimTime_ends (a : ℝ) :
    rimTime B j (-(23 / 16), a) = uprightParam false (383 / 16 - rimDepth B j false a) ∧
      rimTime B j (39 / 16, a) = uprightParam true (383 / 16 - rimDepth B j true a) := by
  constructor <;> simp only [rimTime, uprightParam, cond_false, cond_true] <;> norm_num <;> ring

theorem mem_Icc_rimTime_iff (a s : ℝ) : s ∈ Icc (-(23 / 16)) (39 / 16) ↔
    rimTime B j (s, a) ∈ Icc (rimTime B j (-(23 / 16), a)) (rimTime B j (39 / 16, a)) :=
  ⟨fun h => ⟨(strictMono_rimTime a).monotone h.1, (strictMono_rimTime a).monotone h.2⟩,
    fun h => ⟨(strictMono_rimTime a).le_iff_le.1 h.1, (strictMono_rimTime a).le_iff_le.1 h.2⟩⟩

theorem rimTime_mem {q : ℝ × ℝ} (hq : q ∈ rimBox) :
    rimTime B j q ∈ Icc (-(23 / 16)) (39 / 16) ∧ (rimTime B j q, q.2) ∈ stripBox := by
  obtain ⟨h1, h2⟩ := (mem_Icc_rimTime_iff (B := B) (j := j) q.2 q.1).1 hq.1
  obtain ⟨e0, e1⟩ := rimTime_ends (B := B) (j := j) q.2
  obtain ⟨d0, -⟩ := rimDepth_mem (B := B) (j := j) false q.2
  obtain ⟨d1, -⟩ := rimDepth_mem (B := B) (j := j) true q.2
  rw [e0] at h1
  rw [e1] at h2
  simp only [uprightParam, cond_false, cond_true, Prod.mk.eta] at h1 h2
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hq.2⟩

/-- Above the height `229/10` a strip is upright. -/
theorem stripPoint_snd_le_of_mem {q : ℝ × ℝ} {y : ℝ} (ha : |q.2| ≤ 1) (hy : 229 / 10 ≤ y)
    (hs : q.1 ∈ Icc (45 / 2 - y) (y - 43 / 2)) : (stripPoint B j q).2 ≤ y := by
  by_contra! h
  obtain ⟨e, he, -, -⟩ := exists_column B (J := Finset.univ) (Finset.mem_univ j)
    (q := q) (by linarith) (by linarith)
  cases e <;> simp only [uprightParam, cond_false, cond_true] at he <;> linarith [hs.1, hs.2]

theorem rimPoint_snd_le {q : ℝ × ℝ} (hq : q ∈ rimBox) : (rimPoint B j q).2 ≤ 383 / 16 := by
  obtain ⟨⟨h1, h2⟩, hbox⟩ := rimTime_mem (B := B) (j := j) hq
  exact stripPoint_snd_le_of_mem (q := (rimTime B j q, q.2)) (abs_le.2 hq.2) (by norm_num)
    ⟨by dsimp only; linarith, by dsimp only; linarith⟩

theorem rimPoint_inj {J : Finset (Fin 10)} (hinj : HasPlanarShadows B J) {i : Fin 10} (hi : i ∈ J)
    (hj : j ∈ J) {p q : ℝ × ℝ} (hp : p ∈ rimBox) (hq : q ∈ rimBox)
    (e : rimPoint B i p = rimPoint B j q) : i = j ∧ p = q := by
  obtain ⟨rfl, h⟩ :=
    hinj i hi j hj _ _ (by linarith [abs_le.2 hp.2]) (by linarith [abs_le.2 hq.2]) e
  obtain ⟨h1, h2 : p.2 = q.2⟩ := Prod.mk.inj h
  refine ⟨rfl, Prod.ext ((strictMono_rimTime (B := B) (j := i) q.2).injective ?_) h2⟩
  show rimTime B i (p.1, q.2) = rimTime B i (q.1, q.2)
  rw [← h2, Prod.mk.eta, h1, h2]

/-- The column of an end, in the coordinates across the finger. -/
theorem abs_endShift_le (e : Bool) {a : ℝ} (ha : |a| ≤ 1) :
    |(strandPlace (B.endAt j e).2).1 + (strandShift e (a : ℂ)).1 -
      (strandPlace (B.endAt j e).2).1| ≤ tubeRadius := by
  rw [add_sub_cancel_left, abs_strandShift_fst]
  exact mul_le_of_le_one_right (by norm_num [tubeRadius]) (by simpa using ha)

/-- In the column of an end the tube spans what it spans along its strip. -/
theorem slotHeight_endShift (e : Bool) {a : ℝ} (ha : |a| ≤ 1) :
    slotHeight {(B.endAt j e).2}
      ((strandPlace (B.endAt j e).2).1 + (strandShift e (a : ℂ)).1) (383 / 16) =
      tubeRadius * √(1 - a ^ 2) := by
  rw [slotHeight_of_mem (Finset.mem_singleton_self _) (abs_endShift_le e ha),
    show unitClamp (1000 * (383 / 16 + 1 / 1000 - 383 / 16)) = 1 by norm_num [unitClamp], mul_one,
    add_sub_cancel_left]
  cases e <;> simp [strandShift, tubeRadius] <;> ring_nf

/-- The two halves of a tube are pushed alike at the bottom of a cone. -/
theorem capDepth_endShift (e b : Bool) {a : ℝ} (ha : |a| ≤ 1) :
    capDepth ((strandPlace (B.endAt j e).2).1 + (strandShift e (a : ℂ)).1)
      ((strandPlace (B.endAt j e).2).2 + sideSign b * (tubeRadius * √(1 - a ^ 2))) =
      rimDepth B j e a := by
  set x := (strandPlace (B.endAt j e).2).1 + (strandShift e (a : ℂ)).1
  have hcol := abs_endShift_le (B := B) (j := j) e ha
  obtain ⟨hx, hwf⟩ := column_bounds _ hcol
  have hh := slotHeight_endShift (B := B) (j := j) e ha
  rw [rimDepth, slotDepth, slotShare, hh, max_eq_left hwf, capDepth, ← capMiddle_strand _ hcol]
  set f := capMiddle x
  set r := tubeRadius * √(1 - a ^ 2)
  have hr0 : 0 ≤ r := mul_nonneg (by norm_num [tubeRadius]) (sqrt_nonneg _)
  have hr1 : r ≤ 1 / 250 := by
    have : √(1 - a ^ 2) ≤ 1 := (sqrt_le_left zero_le_one).2 (by nlinarith)
    simp only [r, tubeRadius]
    linarith
  have hf : f ≤ 0 := capMiddle_nonpos x
  have hw3 : 0 < capHalf x - 3 * f := by
    linarith [capHalf_pos (show |x| < 3 / 80 by linarith)]
  have hq : 0 ≤ r / (capHalf x + f) := div_nonneg hr0 (by linarith)
  have hq1 : r / (capHalf x + f) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  cases b <;> simp only [sideSign, cond_false, cond_true, neg_one_mul, one_mul]
  · rw [show f - (f + -r) = r by ring, show f + -r - f = -r by ring,
      max_eq_left (a := r / (capHalf x + f)) ((min_le_left _ _).trans
        ((div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)).trans hq)),
      max_eq_right (by linarith)]
  · rw [show f - (f + r) = -r by ring, show f + r - f = r by ring,
      min_eq_left (a := r / (capHalf x + f)) ?_,
      max_eq_right ((div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)).trans hq),
      max_eq_right (by linarith)]
    rw [div_le_div_iff₀ (by linarith) hw3]
    nlinarith

variable {K : Finset (Fin 5)} {J : Finset (Fin 10)}

/-- Over a strip the cones span no more than the tube exactly between the ends of its rim. -/
theorem blockCap_le_stripHeight_iff (hJK : ∀ e, (B.endAt j e).1 ∈ K) {q : ℝ × ℝ}
    (hq : q ∈ stripBox) (hy : (stripPoint B j q).2 ≤ 383 / 16) :
    blockCap K false (stripPoint B j q) ≤ stripHeight B j q ↔
      q.1 ∈ Icc (rimTime B j (-(23 / 16), q.2)) (rimTime B j (39 / 16, q.2)) := by
  obtain ⟨e0, e1⟩ := rimTime_ends (B := B) (j := j) q.2
  obtain ⟨d0, d0'⟩ := rimDepth_mem (B := B) (j := j) false q.2
  obtain ⟨d1, d1'⟩ := rimDepth_mem (B := B) (j := j) true q.2
  have ha : |q.2| ≤ 1 := abs_le.2 hq.2
  rw [e0, e1, stripHeight_of_le B j hy]
  simp only [uprightParam, cond_false, cond_true, mem_Icc]
  rcases le_or_gt (stripPoint B j q).2 23 with hlow | hhigh
  · rw [show blockCap K false (stripPoint B j q) = 0 from
      Finset.sum_eq_zero fun k _ => cap_eq_zero (.inr hlow) _]
    refine iff_of_true (mul_nonneg (by norm_num [tubeRadius]) (sqrt_nonneg _)) ⟨?_, ?_⟩
    · by_contra! h
      have := (B.ribbonTube_eq j q.1 (q.2 : ℂ)).1 (by linarith)
      simp [stripPoint, groundPoint, this] at hlow
      linarith
    · by_contra! h
      have := (B.ribbonTube_eq j q.1 (q.2 : ℂ)).2 (by linarith)
      simp [stripPoint, groundPoint, this] at hlow
      linarith
  obtain ⟨e, he, -, -⟩ := exists_column B (J := Finset.univ) (Finset.mem_univ j) (q := q)
    (by linarith) (by linarith)
  have hup := stripPoint_upright B j e (y := (stripPoint B j q).2) (by linarith) q.2
  rw [← he, Prod.mk.eta] at hup
  set y := (stripPoint B j q).2
  set x := (strandPlace (B.endAt j e).2).1 + (strandShift e (q.2 : ℂ)).1 with hx
  have hcol := abs_endShift_le (B := B) (j := j) e ha
  obtain ⟨hx', hwf⟩ := column_bounds _ hcol
  have hrel : (stripPoint B j q).1 - 16 * (((B.endAt j e).1 : ℕ) : ℝ) = x := by
    rw [hup, hx]; ring
  rw [blockCap_of_near (hJK e) (by rw [hrel]; linarith)]
  simp only [cond_false]
  rw [hrel, show tubeRadius * √(1 - q.2 ^ 2) = slotHeight {(B.endAt j e).2} x y by
      rw [slotHeight_of_le _ _ hy, slotHeight_endShift e ha],
    capLow_le_slotHeight_iff _ hcol hy,
    show slotDepth {(B.endAt j e).2} x = rimDepth B j e q.2 from rfl]
  cases e <;> simp only [uprightParam, cond_false, cond_true] at he <;> rw [he]
  · exact ⟨fun h => ⟨by linarith, by linarith⟩, fun h => by linarith [h.1]⟩
  · exact ⟨fun h => ⟨by linarith, by linarith⟩, fun h => by linarith [h.2]⟩

/-- **The rim is a rectangle.** -/
theorem usedRim_eq_image (hJK : ∀ e, (B.endAt j e).1 ∈ K) :
    usedRim B K j = rimPoint B j '' rimBox := by
  ext x
  constructor
  · rintro ⟨hy, q, hq, rfl, hcap⟩
    have hmem := (blockCap_le_stripHeight_iff hJK hq hy).1 hcap
    have hc : Continuous fun s => rimTime B j (s, q.2) :=
      (continuous_rimTime B j).comp (continuous_id.prodMk continuous_const)
    obtain ⟨s, hs, hst⟩ := intermediate_value_Icc
      (by norm_num : (-(23 / 16) : ℝ) ≤ 39 / 16) hc.continuousOn hmem
    exact ⟨(s, q.2), ⟨hs, hq.2⟩, by simp only [rimPoint] at hst ⊢; rw [hst]⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨-, hbox⟩ := rimTime_mem (B := B) (j := j) hq
    exact ⟨rimPoint_snd_le hq, _, hbox, rfl, (blockCap_le_stripHeight_iff hJK hbox
      (rimPoint_snd_le hq)).2 ((mem_Icc_rimTime_iff q.2 q.1).1 hq.1)⟩

/-- An end of a rim, at the bottom of its node. -/
theorem rimPoint_end (hj : j ∈ J) (e : Bool) {a : ℝ} (ha : |a| ≤ 1) :
    rimPoint B j (cond e (39 / 16) (-(23 / 16)), a) =
      (16 * ((B.endAt j e).1 : ℕ) + ((strandPlace (B.endAt j e).2).1 + (strandShift e (a : ℂ)).1),
        383 / 16 - slotDepth (usedSlots B J (B.endAt j e).1)
          ((strandPlace (B.endAt j e).2).1 + (strandShift e (a : ℂ)).1)) := by
  rw [slotDepth_of_mem (S := usedSlots B J (B.endAt j e).1)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, j, hj, e, rfl⟩) (abs_endShift_le e ha)]
  have h0 := (rimDepth_mem (B := B) (j := j) e a).2
  have ht : rimTime B j (cond e (39 / 16) (-(23 / 16)), a) =
      uprightParam e (383 / 16 - rimDepth B j e a) := by
    cases e
    exacts [(rimTime_ends a).1, (rimTime_ends a).2]
  rw [rimPoint, ht, stripPoint_upright B j e (by linarith)]
  simp only [add_assoc]
  rfl

/-- **A rim meets the nodes only in its ends.** -/
theorem rimPoint_mem_blockNode (hj : j ∈ J) {q : ℝ × ℝ} (hq : q ∈ rimBox) {k : Fin 5}
    (h : rimPoint B j q ∈ blockNode B J k) :
    ∃ e, q.1 = cond e (39 / 16) (-(23 / 16)) ∧ (B.endAt j e).1 = k := by
  obtain ⟨hx, hlo, -⟩ := mem_nodePatch_iff.1 h
  have hy := rimPoint_snd_le (B := B) (j := j) hq
  obtain ⟨hT, hbox⟩ := rimTime_mem (B := B) (j := j) hq
  have h23 : 23 ≤ (rimPoint B j q).2 := by
    have := slotDepth_le_capHalf (usedSlots B J k) ((rimPoint B j q).1 - 16 * (k : ℕ))
    have := capHalf_le ((rimPoint B j q).1 - 16 * (k : ℕ))
    simp only at hlo
    linarith
  have ha : |q.2| ≤ 1 := abs_le.2 hq.2
  obtain ⟨e, he, -, -⟩ := exists_column B hj (q := (rimTime B j q, q.2)) (by linarith)
    (by show 229 / 10 ≤ (rimPoint B j q).2; linarith)
  change rimTime B j q = uprightParam e (rimPoint B j q).2 at he
  have hup := stripPoint_upright B j e (y := (rimPoint B j q).2) (by linarith) q.2
  rw [← he, ← rimPoint] at hup
  have hcol := abs_endShift_le (B := B) (j := j) e ha
  obtain ⟨hx', -⟩ := column_bounds _ hcol
  set x := (strandPlace (B.endAt j e).2).1 + (strandShift e (q.2 : ℂ)).1 with hxdef
  have hk : (B.endAt j e).1 = k := by
    refine finger_unique (x := (rimPoint B j q).1) ?_ (hx.trans (by norm_num))
    rw [hup, show (16 * (((B.endAt j e).1 : ℕ) : ℝ) + (strandPlace (B.endAt j e).2).1 +
      (strandShift e (q.2 : ℂ)).1) - 16 * (((B.endAt j e).1 : ℕ) : ℝ) = x by rw [hxdef]; ring]
    linarith
  refine ⟨e, ?_, hk⟩
  have hrel : (rimPoint B j q).1 - 16 * ((k : ℕ) : ℝ) = x := by rw [hup, ← hk, hxdef]; ring
  simp only [hrel] at hlo
  rw [← hk, slotDepth_of_mem (S := usedSlots B J (B.endAt j e).1)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, j, hj, e, rfl⟩) hcol] at hlo
  change 383 / 16 - rimDepth B j e q.2 ≤ _ at hlo
  have hmem := (mem_Icc_rimTime_iff (B := B) (j := j) q.2 q.1).1 hq.1
  refine (strictMono_rimTime (B := B) (j := j) q.2).injective ?_
  obtain ⟨e0, e1⟩ := rimTime_ends (B := B) (j := j) q.2
  show rimTime B j q = _
  cases e <;> simp only [uprightParam, cond_false, cond_true, Prod.mk.eta] at he hmem e0 e1 ⊢
  · linarith [hmem.1]
  · linarith [hmem.2]

/-- **The tube over a rim.**  On either side the motion that deepens the cones puts the tube over
the rim, at the height of the tube over the strip there. -/
theorem deepen_ribbonTube {Ψ : E ≃ₜ E} (hΨ : ∀ p, Ψ p = !₂[p 0, p 1 - fingerPush K p, p 2])
    (hJK : ∀ e, (B.endAt j e).1 ∈ K) {q : ℝ × ℝ} (hq : q ∈ rimBox) (b : Bool) :
    groundPoint (Ψ (ribbonTube (B.arc j) (q.1, ⟨q.2, sideSign b * √(1 - q.2 ^ 2)⟩))) =
        rimPoint B j q ∧
      Ψ (ribbonTube (B.arc j) (q.1, ⟨q.2, sideSign b * √(1 - q.2 ^ 2)⟩)) 2 =
        B.arc j (rimTime B j q) 2 + sideSign b * (tubeRadius * √(1 - q.2 ^ 2)) := by
  obtain ⟨⟨hs, hs'⟩, ha⟩ := hq
  obtain ⟨s, a⟩ := q
  simp only at hs hs' ha ⊢
  have ha' : |a| ≤ 1 := abs_le.2 ha
  set w : ℂ := ⟨a, sideSign b * √(1 - a ^ 2)⟩ with hw
  set P := ribbonTube (B.arc j) (s, w) with hP
  have hP2 : P 2 = B.arc j s 2 + sideSign b * (tubeRadius * √(1 - a ^ 2)) := by
    rw [hP, ribbonTube_apply_two]; simp [hw]; ring
  by_cases hmid : s ∈ Icc (-(19 / 16) : ℝ) (35 / 16)
  · have ht : rimTime B j (s, a) = s := by
      simp only [rimTime]
      rw [max_eq_left (by linarith [hmid.1]), max_eq_left (by linarith [hmid.2])]
      ring
    have hlow : P 1 ≤ 383 / 16 - 1 / 4 := by
      have hg := congrArg Prod.snd (groundPoint_ribbonTube B j s w)
      have := stripPoint_snd_le_of_mem (B := B) (j := j) (q := (s, a)) ha'
        (y := 383 / 16 - 1 / 4) (by norm_num)
        ⟨by dsimp only; linarith [hmid.1], by dsimp only; linarith [hmid.2]⟩
      simp [groundPoint, hw] at hg
      linarith
    have e : Ψ P = P := by
      rw [hΨ, fingerPush_of_low hlow]
      ext i; fin_cases i <;> simp
    rw [e, hP2, rimPoint, ht]
    exact ⟨by rw [hP, groundPoint_ribbonTube], rfl⟩
  -- the upright parts
  obtain ⟨e, hend⟩ : ∃ e, cond e (35 / 16 ≤ s) (s ≤ -(19 / 16)) := by
    rcases not_and_or.1 hmid with h | h
    exacts [⟨false, (not_le.1 h).le⟩, ⟨true, (not_le.1 h).le⟩]
  have hD := rimDepth_mem (B := B) (j := j) e a
  obtain ⟨y, hy⟩ : ∃ y, y = cond e (s + 43 / 2) (45 / 2 - s) := ⟨_, rfl⟩
  have hys : s = uprightParam e y := by
    cases e <;> simp [hy, uprightParam]
  have hyb : 383 / 16 - 1 / 4 ≤ y ∧ y ≤ 383 / 16 := by
    cases e <;> simp only [cond_false, cond_true] at hend hy <;> subst hy <;> constructor <;>
      linarith
  have hup := ribbonTube_upright B j e (y := y) (by linarith) w
  rw [← hys, ← hP] at hup
  have hpush : fingerPush K P = rimDepth B j e a * max 0 (1 - 4 * (383 / 16 - y)) := by
    have hcol := abs_endShift_le (B := B) (j := j) e ha'
    obtain ⟨hx', -⟩ := column_bounds _ hcol
    have h0 : P 0 - 16 * (((B.endAt j e).1 : ℕ) : ℝ) =
        (strandPlace (B.endAt j e).2).1 + (strandShift e (a : ℂ)).1 := by
      rw [hup]; cases e <;> simp [strandShift, hw] <;> ring
    rw [fingerPush_of_near (hJK e) (by rw [h0]; linarith), h0, show P 1 = y by rw [hup]; simp,
      show P 2 = (strandPlace (B.endAt j e).2).2 + sideSign b * (tubeRadius * √(1 - a ^ 2)) by
        rw [hup]; simp [strandShift, hw]; ring,
      capPush, if_pos hyb.2, capDepth_endShift e b ha']
  have ht : rimTime B j (s, a) = uprightParam e (y - fingerPush K P) := by
    rw [hpush]
    cases e <;> simp only [cond_false, cond_true] at hend hy <;> subst hy <;>
      simp only [rimTime, uprightParam, cond_false, cond_true]
    · rw [max_eq_left (a := (0 : ℝ)) (b := 1 - 4 * (39 / 16 - s)) (by linarith)]
      ring_nf
    · rw [max_eq_left (a := (0 : ℝ)) (b := 1 - 4 * (s + 23 / 16)) (by linarith)]
      ring_nf
  have hy' : 45 / 2 ≤ y - fingerPush K P := by
    rw [hpush]
    nlinarith [hD.1, hD.2, le_max_left (0 : ℝ) (1 - 4 * (383 / 16 - y)),
      max_le (zero_le_one : (0 : ℝ) ≤ 1) (show 1 - 4 * (383 / 16 - y) ≤ 1 by linarith)]
  refine ⟨?_, ?_⟩
  · rw [rimPoint, ht, stripPoint_upright B j e hy', hΨ]
    cases e <;> simp [groundPoint, hup, strandShift, hw]
  · rw [hΨ]
    show (!₂[P 0, P 1 - fingerPush K P, P 2] : E) 2 = _
    have harc : ∀ t : ℝ, 45 / 2 ≤ t →
        B.arc j (uprightParam e t) 2 = (strandPlace (B.endAt j e).2).2 := fun t h => by
      have := congrArg (fun v : E => v 2) (ribbonTube_upright B j e h 0)
      simpa [ribbonTube, strandShift] using this
    rw [ht, harc _ hy']
    simp [hP2]
    rw [hys, harc y (by linarith)]

/-- **The free part** is what the open nodes and the open rims leave. -/
theorem mem_blockFree_iff (hJK : ∀ j ∈ J, ∀ e, (B.endAt j e).1 ∈ K) (hinj : HasPlanarShadows B J)
    {x : ℝ × ℝ} : x ∈ blockFree B K J ↔
      (∀ k ∈ K, ∀ z ∈ Metric.ball (0 : ℂ) 1,
        (16 * ((k : ℕ) : ℝ) + (nodeChart (usedSlots B J k) z).1,
          (nodeChart (usedSlots B J k) z).2) ≠ x) ∧
      ∀ j ∈ J, ∀ q ∈ rimBox, |q.2| < 1 → rimPoint B j q ≠ x := by
  have hpos : ∀ j : Fin 10, ∀ q ∈ rimBox, |q.2| < 1 → 0 < stripHeight B j (rimTime B j q, q.2) :=
    fun j q hq ha => by
      rw [stripHeight_of_le B j (q := (rimTime B j q, q.2)) (rimPoint_snd_le hq)]
      refine mul_pos (by norm_num [tubeRadius]) (sqrt_pos.2 (sub_pos.2 ?_))
      exact (sq_lt_one_iff_abs_lt_one _).2 ha
  constructor
  · rintro ⟨hcap, hstrip⟩
    refine ⟨fun k hk z hz e => ?_, fun j hj q hq ha e =>
      (hpos j q hq ha).ne' (hstrip j hj _ (rimTime_mem hq).2 e)⟩
    obtain ⟨h1, h2, h3⟩ : nodeChart (usedSlots B J k) z ∈ {p : ℝ × ℝ | |p.1| < 3 / 80 ∧
        383 / 16 - slotDepth (usedSlots B J k) p.1 < p.2 ∧
          p.2 < 383 / 16 + 5 / 6 * (3 / 80 - |p.1|)} := by
      rw [← nodeChart_image_ball]; exact mem_image_of_mem _ hz
    have hlow : 0 < capLow (x.1 - 16 * (k : ℕ)) x.2 := by
      rw [← e, add_sub_cancel_left]
      exact (capLow_pos_iff _ _).2
        ⟨h1, by linarith [slotDepth_le_capHalf (usedSlots B J k) (nodeChart (usedSlots B J k) z).1],
          h3⟩
    rw [blockCap_of_near hk (by rw [← e, add_sub_cancel_left]; linarith)] at hcap
    exact hlow.ne' hcap
  rintro ⟨hnode, hrim⟩
  have hcap : blockCap K false x = 0 := by
    refine Finset.sum_eq_zero fun k hk => le_antisymm (not_lt.1 fun hlow => ?_) (capLow_nonneg _ _)
    simp only [cond_false] at hlow
    set u := x.1 - 16 * ((k : ℕ) : ℝ)
    set S := usedSlots B J k
    obtain ⟨h1, h2, h3⟩ := (capLow_pos_iff u x.2).1 hlow
    by_cases hd : 383 / 16 - slotDepth S u < x.2
    · obtain ⟨z, hz, e⟩ : (u, x.2) ∈ nodeChart S '' Metric.ball 0 1 := by
        rw [nodeChart_image_ball]; exact ⟨h1, hd, h3⟩
      exact hnode k hk z hz (by rw [e]; exact Prod.ext (by simp [u]) rfl)
    rw [not_lt] at hd
    have hy : x.2 ≤ 383 / 16 := hd.trans (sub_le_self _ (slotDepth_nonneg _ _))
    rcases slotHeight_cases S u (383 / 16) with h0 | ⟨m, hm, hm'⟩
    · rw [slotDepth_of_slotHeight_eq_zero h0] at hd; linarith
    obtain ⟨j, hj, e, he⟩ := (Finset.mem_filter.1 hm).2
    have hx23 : 23 ≤ x.2 := by linarith [capHalf_le u]
    set a := (if e then -1 else 1) * (u - (strandPlace m).1) / tubeRadius
    have ha : |a| < 1 := by
      rw [abs_div, abs_mul, abs_of_pos (show (0 : ℝ) < tubeRadius by norm_num [tubeRadius]),
        div_lt_one (by norm_num [tubeRadius])]
      cases e <;> simpa using hm'
    have hbox := uprightParam_mem_stripBox (e := e) (by linarith : (45 : ℝ) / 2 ≤ x.2)
      (by linarith) ha.le
    have hxq : stripPoint B j (uprightParam e x.2, a) = x := by
      rw [stripPoint_upright B j e (by linarith), he]
      refine Prod.ext ?_ rfl
      cases e <;> simp [a, u, strandShift, tubeRadius] <;> ring
    have hin : x ∈ usedRim B K j := by
      refine ⟨hy, _, hbox, hxq, ?_⟩
      rw [blockCap_of_near hk (show |x.1 - 16 * ((k : ℕ) : ℝ)| ≤ 1 by linarith),
        stripHeight_of_le B j (q := (uprightParam e x.2, a)) (by rw [hxq]; exact hy)]
      refine ((capLow_le_slotHeight_iff _ hm'.le hy).2 hd).trans_eq ?_
      rw [slotHeight_of_mem hm hm'.le, show unitClamp (1000 * (383 / 16 + 1 / 1000 - x.2)) = 1 by
        simp only [unitClamp]; rw [min_eq_left (by linarith)]; simp, mul_one]
      cases e <;> simp [a, tubeRadius]; ring_nf
    rw [usedRim_eq_image (hJK j hj)] at hin
    obtain ⟨q, hq, e'⟩ := hin
    obtain ⟨-, h⟩ := hinj j hj j hj _ _ (by linarith [abs_le.2 hq.2]) (by linarith)
      (e'.trans hxq.symm)
    exact hrim j hj q hq ((congrArg (fun p : ℝ × ℝ => |p.2|) h).trans_lt ha) e'
  refine ⟨hcap, fun j hj q hq e => le_antisymm (not_lt.1 fun hlt => ?_) (stripHeight_nonneg B j q)⟩
  by_cases hy : (stripPoint B j q).2 ≤ 383 / 16
  · have hin : x ∈ usedRim B K j := ⟨e ▸ hy, q, hq, e, hcap.trans_le hlt.le⟩
    rw [usedRim_eq_image (hJK j hj)] at hin
    obtain ⟨p, hp, e'⟩ := hin
    obtain ⟨-, h⟩ := hinj j hj j hj _ _ (by linarith [abs_le.2 hp.2]) (by linarith [abs_le.2 hq.2])
      (e'.trans e.symm)
    refine hrim j hj p hp (lt_of_le_of_ne (abs_le.2 hp.2) fun h1 => hlt.ne' ?_) e'
    have : q.2 ^ 2 = 1 := by rw [← h, ← sq_abs, h1, one_pow]
    simp [stripHeight, this]
  · rw [not_le] at hy
    obtain ⟨e', -, hm, hcol⟩ := exists_column B hj (q := q) (by linarith [abs_le.2 hq.2])
      (by linarith)
    rw [e] at hcol hy
    have hd := hcol.trans_le (mul_le_of_le_one_right (by norm_num [tubeRadius]) (abs_le.2 hq.2))
    have hk := hJK j hj e'
    have hnear : |x.1 - 16 * (((B.endAt j e').1 : ℕ) : ℝ)| ≤ 1 :=
      (abs_slot_lt _ hd).le.trans (by norm_num)
    rw [blockCap_of_near hk hnear] at hcap
    simp only [cond_false] at hcap
    have hle := slotHeight_le_capLow (usedSlots B J (B.endAt j e').1)
      (x.1 - 16 * (((B.endAt j e').1 : ℕ) : ℝ)) hy.le
    rw [hcap, slotHeight_of_mem hm hd] at hle
    rw [stripHeight, e] at hlt
    have hpos' : 0 < unitClamp (1000 * (383 / 16 + 1 / 1000 - x.2)) := by
      by_contra! h0
      rw [le_antisymm h0 (unitClamp_mem _).1, mul_zero] at hlt
      exact lt_irrefl _ hlt
    have hsq : ((x.1 - 16 * (((B.endAt j e').1 : ℕ) : ℝ) - (strandPlace (B.endAt j e').2).1) /
        tubeRadius) ^ 2 = q.2 ^ 2 := by
      rw [← sq_abs, abs_div, hcol, abs_of_pos (show (0 : ℝ) < tubeRadius by norm_num [tubeRadius])]
      field_simp [tubeRadius]
      exact sq_abs _
    rw [hsq] at hle
    linarith

end Canon.CraneYetter

end
