/-
A region is star-shaped about the box of its slots.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.PlaneMove
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.PlaneReferenceRow
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.Model.SlotSqueeze

/-!
# Regions are star-shaped about their slots

The interior of a region has its frontier on four segments, from either apex to the first and to
the last corner.  Seen from a point of the box of the slots the apexes are steep and the two
corners flat, so the four segments subtend separate angles and every ray meets them once: the
interior is star-shaped about the box.  An interior point off the slits of the region's own slots
is inside.

## Main results

* `FieldTheoryResults.Orbifold.segment_subset_interior_regionSet`: the star shape.
* `FieldTheoryResults.Orbifold.mem_regionInside_of_offSlots`: off the slots it is inside.
-/

open Set Filter Topology
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (slots)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n g a : ℕ}

/-- An open bounded set is star-shaped about `y` when every ray from `y` meets its frontier
once. -/
theorem segment_subset_of_ray {O E : Set ℂ} (hO : IsOpen O) (hb : Bornology.IsBounded O)
    (hE : frontier O ⊆ E) {y : ℂ} (hy : y ∉ E)
    (hray : ∀ p ∈ E, ∀ t : ℝ, 1 < t → y + t • (p - y) ∉ E) {z : ℂ} (hz : z ∈ O) :
    segment ℝ y z ⊆ O := by
  rcases eq_or_ne z y with rfl | hne
  · simpa using hz
  have hE' : ∀ p, p ∈ closure O → p ∉ O → p ∈ E := fun p h h' =>
    hE ⟨h, fun hi => h' (interior_subset hi)⟩
  set φ : ℝ → ℂ := fun s => y + s • (z - y) with hφ
  have hφc : Continuous φ := by fun_prop
  set A := φ ⁻¹' O
  have h1 : (1 : ℝ) ∈ A := by simpa [A, hφ] using hz
  have hA : IsOpen A := hO.preimage hφc
  have hzy : 0 < ‖z - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hAb : BddAbove A := by
    obtain ⟨R, hR⟩ := hb.subset_closedBall y
    refine ⟨R / ‖z - y‖, fun s hs => ?_⟩
    have h := hR hs
    rw [Metric.mem_closedBall, dist_eq_norm, hφ, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs] at h
    rw [le_div_iff₀ hzy]
    nlinarith [le_abs_self s]
  -- the ray leaves the set beyond `z`
  have hout : sSup A ∉ A := fun h => by
    obtain ⟨ε, hε, hε'⟩ := Metric.isOpen_iff.1 hA _ h
    have := le_csSup hAb (hε' (show sSup A + ε / 2 ∈ Metric.ball (sSup A) ε by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      linarith))
    linarith
  have hgt : 1 < sSup A := (le_csSup hAb h1).lt_of_ne fun e => hout (e ▸ h1)
  have hfar : φ (sSup A) ∈ E :=
    hE' _ (map_mem_closure hφc (csSup_mem_closure ⟨1, h1⟩ hAb) fun _ h => h) hout
  intro p hp
  rw [segment_eq_image'] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  by_contra htA
  -- and would have entered it
  set B := Icc (0 : ℝ) 1 \ A
  have hBc : IsCompact B := isCompact_Icc.diff hA
  obtain ⟨hs₁, hs₁A⟩ := hBc.sSup_mem ⟨t, ht, htA⟩
  set s₁ := sSup B
  have hlt : s₁ < 1 := hs₁.2.lt_of_ne fun e => hs₁A (e ▸ h1)
  have hnear : φ s₁ ∈ E := by
    refine hE' _ (mem_closure_of_tendsto (f := φ) (b := 𝓝[>] s₁)
      ((hφc.tendsto _).mono_left nhdsWithin_le_nhds) ?_) hs₁A
    filter_upwards [Ioo_mem_nhdsGT hlt] with s hs
    by_contra hsA
    exact absurd (le_csSup hBc.bddAbove
      (show s ∈ B from ⟨⟨hs₁.1.trans hs.1.le, hs.2.le⟩, hsA⟩)) (not_le.2 hs.1)
  rcases hs₁.1.eq_or_lt with h0 | h0
  · exact hy (by simpa [hφ, ← h0] using hnear)
  · refine hray _ hnear (sSup A / s₁) ((one_lt_div h0).2 (hlt.trans hgt)) ?_
    have e : y + (sSup A / s₁) • (φ s₁ - y) = φ (sSup A) := by
      simp only [hφ, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ h0.ne']
    rw [e]
    exact hfar

/-- A sign. -/
def boolSign (b : Bool) : ℝ :=
  if b then 1 else -1

theorem boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> simp [boolSign]

/-- Two steep and two flat directions: the four angles between them are separate. -/
theorem eq_one_of_angles {A C : Bool → ℂ} (hA : ∀ b, 4 * |(A b).re| < boolSign b * (A b).im)
    (hC : ∀ b, |(C b).im| < 4 * (boolSign b * (C b).re)) {b c b' c' : Bool} {u w u' w' t : ℝ}
    (hu : 0 ≤ u) (hw : 0 ≤ w) (huw : u + w = 1) (hu' : 0 ≤ u') (hw' : 0 ≤ w')
    (huw' : u' + w' = 1) (ht : 0 < t) (e : u' • A b' + w' • C c' = t • (u • A b + w • C c)) :
    t = 1 := by
  set X : Bool → Bool → ℝ := fun b c => (A b).re * (C c).im - (A b).im * (C c).re with hX
  have hXlt : ∀ b c, boolSign b * boolSign c * X b c < 0 := fun b c => by
    have key : |(A b).re * (C c).im| < boolSign b * (A b).im * (boolSign c * (C c).re) := by
      have h1 := hA b
      have h2 := hC c
      rw [abs_mul]
      nlinarith [abs_nonneg (A b).re, abs_nonneg (C c).im,
        mul_le_mul_of_nonneg_left h2.le (abs_nonneg (A b).re)]
    obtain ⟨k₁, k₂⟩ := abs_lt.1 key
    cases b <;> cases c <;> simp [boolSign, hX] at k₁ k₂ ⊢ <;> linarith
  have ere := congrArg Complex.re e
  have eim := congrArg Complex.im e
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    at ere eim
  rcases Bool.eq_or_eq_not b' b with rfl | rfl <;> rcases Bool.eq_or_eq_not c' c with rfl | rfl
  · -- one segment
    have h1 : (u' - t * u) * X b' c' = 0 := by
      simp only [hX]
      linear_combination (C c').im * ere - (C c').re * eim
    have h2 : (w' - t * w) * X b' c' = 0 := by
      simp only [hX]
      linear_combination (A b').re * eim - (A b').im * ere
    have hne : X b' c' ≠ 0 := fun h => by
      have := hXlt b' c'
      rw [h, mul_zero] at this
      exact lt_irrefl _ this
    linear_combination huw' - t * huw - (mul_eq_zero.1 h1).resolve_right hne -
      (mul_eq_zero.1 h2).resolve_right hne
  · -- two segments at one apex
    have h1 : w' * (boolSign b' * boolSign c * X b' !c) =
        t * w * (boolSign b' * boolSign c * X b' c) := by
      simp only [hX]
      linear_combination (boolSign b' * boolSign c) * ((A b').re * eim - (A b').im * ere)
    have hp : 0 < boolSign b' * boolSign c * X b' !c := by
      have := hXlt b' !c
      rw [boolSign_not] at this
      linarith
    have hn := hXlt b' c
    have hw0 : w' = 0 := by
      by_contra h
      nlinarith [mul_pos (hw'.lt_of_ne' h) hp, mul_nonneg ht.le hw]
    rw [hw0, zero_mul] at h1
    have hw1 : w = 0 := by
      rcases mul_eq_zero.1 h1.symm with h | h
      · exact (mul_eq_zero.1 h).resolve_left ht.ne'
      · exact absurd h hn.ne
    have hu1 : u = 1 := by linarith
    have hu2 : u' = 1 := by linarith
    subst hw0 hw1 hu1 hu2
    have hAim : (A b').im ≠ 0 := fun h => by
      have := hA b'
      rw [h, mul_zero] at this
      linarith [abs_nonneg (A b').re]
    exact (mul_right_cancel₀ hAim (by linarith)).symm
  · -- two segments at one corner
    have h1 : u' * (boolSign b * boolSign c' * X (!b) c') =
        t * u * (boolSign b * boolSign c' * X b c') := by
      simp only [hX]
      linear_combination (boolSign b * boolSign c') * ((C c').im * ere - (C c').re * eim)
    have hp : 0 < boolSign b * boolSign c' * X (!b) c' := by
      have := hXlt (!b) c'
      rw [boolSign_not] at this
      linarith
    have hn := hXlt b c'
    have hu0 : u' = 0 := by
      by_contra h
      nlinarith [mul_pos (hu'.lt_of_ne' h) hp, mul_nonneg ht.le hu]
    rw [hu0, zero_mul] at h1
    have hu1 : u = 0 := by
      rcases mul_eq_zero.1 h1.symm with h | h
      · exact (mul_eq_zero.1 h).resolve_left ht.ne'
      · exact absurd h hn.ne
    have hw1 : w = 1 := by linarith
    have hw2 : w' = 1 := by linarith
    subst hu0 hu1 hw1 hw2
    have hCre : (C c').re ≠ 0 := fun h => by
      have := hC c'
      rw [h, mul_zero, mul_zero] at this
      linarith [abs_nonneg (C c').im]
    exact (mul_right_cancel₀ hCre (by linarith)).symm
  · -- opposite angles
    exfalso
    have hpos : ∀ b c, 0 < boolSign b * (A b).im + 4 * (boolSign c * (A b).re) ∧
        0 < boolSign b * (C c).im + 4 * (boolSign c * (C c).re) := fun b c => by
      have h1 := hA b
      have h2 := hC c
      obtain ⟨k₁, k₂⟩ := abs_lt.1 h2
      cases b <;> cases c <;> simp [boolSign] at h1 k₁ k₂ ⊢ <;>
        constructor <;> linarith [le_abs_self (A false).re, neg_abs_le (A false).re,
          le_abs_self (A true).re, neg_abs_le (A true).re]
    obtain ⟨p₁, p₂⟩ := hpos b c
    obtain ⟨p₃, p₄⟩ := hpos (!b) (!c)
    rw [boolSign_not, boolSign_not] at p₃ p₄
    have h := congrArg₂ (fun r i => boolSign b * i + 4 * (boolSign c * r)) ere eim
    rcases hu.lt_or_eq with h' | h' <;> nlinarith [mul_pos ht p₁, mul_pos ht p₂,
      mul_nonneg hu' (le_of_lt p₃), mul_nonneg hw' (le_of_lt p₄)]

/-- An apex or, by side, an outer corner of a region. -/
def regionEdgeEnd (g a : ℕ) (c : Bool) : ℂ :=
  shift a + corner (if c then 2 * g + 1 else 0)

/-- The four outer edges of a region. -/
def regionEdges (n g a : ℕ) : Set ℂ :=
  ⋃ b : Bool, ⋃ c : Bool, segment ℝ (shift a + apexAt n a b) (regionEdgeEnd g a c)

/-- The triangles of a region cover it compactly. -/
theorem isCompact_regionSet (h : a + g ≤ n) : IsCompact (regionSet h) :=
  isCompact_iUnion fun x => isCompact_range (by
    unfold regionPoint Model.point
    exact continuous_finsetSum _ fun l _ =>
      ((continuous_apply l).comp continuous_subtype_val).smul continuous_const)

/-- **The frontier of the interior lies on the four edges.** -/
theorem frontier_interior_regionSet (h : a + g ≤ n) (ha : 1 ≤ a) (hn : a + g < n) :
    frontier (interior (regionSet h)) ⊆ regionEdges n g a := by
  rintro p ⟨hp, hp'⟩
  rw [interior_interior] at hp'
  obtain ⟨x, q, rfl⟩ := mem_iUnion.1
    (closure_minimal interior_subset (isCompact_regionSet h).isClosed hp)
  have h₀ := reference_le g
  set w := regionPoint h₀ x q with hw
  have hsum : |quadAcross g (w - 1)| + |quadUp g (w - 1)| = 1 := by
    have hle : w - 1 ∈ referenceQuad g := by
      rw [hw, regionPoint_reference, add_sub_cancel_right]
      exact referencePoint_mem x q
    refine le_antisymm hle
      (not_lt.1 fun hlt => hp' ((mem_interior_regionSet_iff h₀ h ha hn x q).2 ?_))
    rw [← hw, interior_regionSet_reference]
    exact hlt
  set ξ := quadAcross g (w - 1)
  set η := quadUp g (w - 1)
  obtain ⟨hre, him⟩ := re_im_of_quad g (w - 1)
  -- the point on its edge of the reference
  set b : Bool := decide (0 ≤ η)
  set c : Bool := decide (0 ≤ ξ)
  have hη : η = boolSign b * |η| := by
    by_cases h' : 0 ≤ η
    · simp [b, h', boolSign, abs_of_nonneg h']
    · simp [b, h', boolSign, abs_of_neg (not_le.1 h')]
  have hξ : ξ = boolSign c * |ξ| := by
    by_cases h' : 0 ≤ ξ
    · simp [c, h', boolSign, abs_of_nonneg h']
    · simp [c, h', boolSign, abs_of_neg (not_le.1 h')]
  have hb : apexAt (g + 2) 1 b = (⟨regionMiddle g + 1, boolSign b * quadHeight g⟩ : ℂ) := by
    apply Complex.ext <;> cases b <;>
      simp [apexAt, boolSign, regionMiddle, mid, quadHeight] <;> ring
  have hc : corner (if c then 2 * g + 1 else 0) = (⟨regionMiddle g + 1 +
      boolSign c * (quadSide g).re, boolSign c * (quadSide g).im⟩ : ℂ) := by
    cases c
    · rw [if_neg Bool.false_ne_true, show (0 : ℕ) = 2 * 0 from rfl, corner_two_mul]
      apply Complex.ext
      · simp [boolSign, regionMiddle, quadSide, slitDir]
        ring
      · simp [boolSign, quadSide, slitDir]
    · rw [if_pos rfl, corner_two_mul_add_one]
      apply Complex.ext
      · simp [boolSign, regionMiddle, quadSide, slitDir]
        ring
      · simp [boolSign, quadSide, slitDir]
  have ew : w = |η| • apexAt (g + 2) 1 b + |ξ| • corner (if c then 2 * g + 1 else 0) := by
    rw [hb, hc]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero] at hre him
    apply Complex.ext
    · simp
      linear_combination hre + (quadSide g).re * hξ - (regionMiddle g + 1) * hsum
    · simp
      linear_combination him + quadHeight g * hη + (quadSide g).im * hξ
  refine mem_iUnion.2 ⟨b, mem_iUnion.2 ⟨c, |η|, |ξ|, abs_nonneg _, abs_nonneg _,
    by linarith, ?_⟩⟩
  rw [← planeMap_forward h₀ h ha hn, ← hw, ew]
  have hs : ((|η| : ℝ) : ℂ) + ((|ξ| : ℝ) : ℂ) = 1 := by
    exact_mod_cast (add_comm |η| |ξ|).trans hsum
  have hmove : planeMap g (refTop g) (apexAt n a true) (refTop g) (refl g (apexAt n a false))
      (|η| • apexAt (g + 2) 1 b + |ξ| • corner (if c then 2 * g + 1 else 0)) =
      |η| • apexAt n a b + |ξ| • corner (if c then 2 * g + 1 else 0) := by
    rw [apexAt_ref_eq, apexAt_eq (n := n) (g := g) b]
    cases c
    · have := planeMap_triangle (T' := refl g (apexAt n a false)) isFan_refTop
        (isFan_corner ha hn) isFan_refTop b (i := 0) (Nat.succ_pos _) (abs_nonneg η) (abs_nonneg ξ)
        le_rfl (by linarith)
      simpa using this
    · have := planeMap_triangle (T' := refl g (apexAt n a false)) isFan_refTop
        (isFan_corner ha hn) isFan_refTop b (i := 2 * g) (Nat.lt_succ_self _) (abs_nonneg η) le_rfl
        (abs_nonneg ξ) (by linarith)
      simpa using this
  rw [hmove, regionEdgeEnd]
  simp only [Complex.real_smul]
  linear_combination shift a * hs

/-- Seen from the box of the slots the apexes are steep and the outer corners flat. -/
theorem slotBox_directions (ha : 1 ≤ a) (hn : a + g < n) {y : ℂ} (hy : y ∈ slotBox g) (b : Bool) :
    4 * |(shift a + apexAt n a b - ((a : ℂ) + y)).re| <
        boolSign b * (shift a + apexAt n a b - ((a : ℂ) + y)).im ∧
      |(regionEdgeEnd g a b - ((a : ℂ) + y)).im| <
        4 * (boolSign b * (regionEdgeEnd g a b - ((a : ℂ) + y)).re) := by
  obtain ⟨⟨y₁, y₂⟩, y₃, y₄⟩ := hy
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h2 : (a : ℝ) + g + 1 ≤ n := by exact_mod_cast hn
  have h3 : (0 : ℝ) ≤ g := g.cast_nonneg
  have hy' : y.re < (g : ℝ) - 3 / 10 + 1 / 1000 :=
    y₂.trans_le (by
      rw [slotEnd]
      exact max_le (by linarith) (by linarith))
  constructor
  · have hx : |mid n - ((a : ℝ) + y.re)| ≤ 2 * n := by
      rw [mid, abs_le]
      constructor <;> linarith
    have e : (shift a + apexAt n a b - ((a : ℂ) + y)).re = mid n - ((a : ℝ) + y.re) := by
      simp [shift, apexAt]
    rw [e]
    cases b <;> simp [boolSign, shift, apexAt, peak] <;> linarith
  · cases b
    · rw [regionEdgeEnd, if_neg Bool.false_ne_true, show (0 : ℕ) = 2 * 0 from rfl, corner_two_mul]
      simp [boolSign, shift, slitDir]
      rw [abs_lt]
      constructor <;> linarith
    · rw [regionEdgeEnd, if_pos rfl, corner_two_mul_add_one]
      simp [boolSign, shift, slitDir]
      rw [abs_lt]
      constructor <;> linarith

/-- **A region is star-shaped about the box of its slots.** -/
theorem segment_subset_interior_regionSet (h : a + g ≤ n) (ha : 1 ≤ a) (hn : a + g < n) {z y : ℂ}
    (hz : z ∈ interior (regionSet h)) (hy : y ∈ slotBox g) :
    segment ℝ z ((a : ℂ) + y) ⊆ interior (regionSet h) := by
  set A : Bool → ℂ := fun b => shift a + apexAt n a b - ((a : ℂ) + y) with hA
  set C : Bool → ℂ := fun c => regionEdgeEnd g a c - ((a : ℂ) + y) with hC
  have key : ∀ p ∈ regionEdges n g a, ∃ (b c : Bool) (u w : ℝ), 0 ≤ u ∧ 0 ≤ w ∧ u + w = 1 ∧
      p - ((a : ℂ) + y) = u • A b + w • C c := fun p hp => by
    obtain ⟨b, hp⟩ := mem_iUnion.1 hp
    obtain ⟨c, u, w, hu, hw, huw, rfl⟩ := mem_iUnion.1 hp
    refine ⟨b, c, u, w, hu, hw, huw, ?_⟩
    have hs : (u : ℂ) + w = 1 := by exact_mod_cast huw
    simp only [hA, hC, Complex.real_smul]
    linear_combination ((a : ℂ) + y) * hs
  have hdir := fun b => slotBox_directions (n := n) ha hn hy b
  rw [segment_symm]
  refine segment_subset_of_ray isOpen_interior
    ((isCompact_regionSet h).isBounded.subset interior_subset)
    (frontier_interior_regionSet h ha hn) (fun hy' => ?_) (fun p hp t ht hp' => ?_) hz
  · obtain ⟨b, c, u, w, hu, hw, huw, e⟩ := key _ hy'
    rw [sub_self] at e
    have := eq_one_of_angles (A := A) (C := C) (t := 2) (fun b => (hdir b).1) (fun b => (hdir b).2)
      hu hw huw hu hw huw two_pos (by rw [← e, smul_zero])
    norm_num at this
  · obtain ⟨b, c, u, w, hu, hw, huw, e⟩ := key _ hp
    obtain ⟨b', c', u', w', hu', hw', huw', e'⟩ := key _ hp'
    rw [add_sub_cancel_left, e] at e'
    exact ht.ne' (eq_one_of_angles (A := A) (C := C) (fun b => (hdir b).1) (fun b => (hdir b).2)
      hu hw huw hu' hw' huw' (zero_lt_one.trans ht) e'.symm)

/-- The box of the slots is in the interior. -/
theorem add_mem_interior_regionSet (h : a + g ≤ n) (ha : 1 ≤ a) (hn : a + g < n) {y : ℂ}
    (hy : y ∈ slotBox g) : (a : ℂ) + y ∈ interior (regionSet h) := by
  have h₀ := reference_le g
  have hm : (regionMiddle g : ℂ) + 1 ∈ interior (regionSet h₀) := by
    rw [interior_regionSet_reference, mem_ofPred_eq, add_sub_cancel_right]
    simp [quadAcross, quadUp]
  obtain ⟨x, q, e⟩ := mem_iUnion.1 (interior_subset hm)
  exact segment_subset_interior_regionSet h ha hn
    ((mem_interior_regionSet_iff h₀ h ha hn x q).2 (e ▸ hm)) hy (right_mem_segment ℝ _ _)

/-- **An interior point off the slits of the region's own slots is inside.** -/
theorem mem_regionInside_of_offSlots (h : a + g ≤ n) (ha : 1 ≤ a) (hn : a + g < n) {z : ℂ}
    (hz : z ∈ interior (regionSet h))
    (hoff : ∀ k : Fin g, (frame (slots g k) (z - (a : ℂ))).im = 0 →
      1 / 20 < |(frame (slots g k) (z - (a : ℂ))).re|) :
    z ∈ regionInside h := by
  refine ⟨hz, hexSize_lt_one_of_mem_interior h hz, fun κ hκ => ?_⟩
  have hin : ∀ k : Fin g, z ∉ segment ℝ (position (slots n) (.leftEnd ⟨a + k, by omega⟩))
      (position (slots n) (.rightEnd ⟨a + k, by omega⟩)) := fun k hk => by
    obtain ⟨h1, h2⟩ := (Cell.mem_slit_iff _ _ z).1 hk
    have e : frame (slots n ⟨a + k, by omega⟩) z = frame (slots g k) (z - (a : ℂ)) := by
      simp [frame, slots]
      ring
    rw [e] at h1 h2
    exact (hoff k h1).not_ge h2
  obtain ⟨x, q, rfl⟩ := mem_iUnion.1 (interior_subset hz)
  obtain ⟨h0, hc⟩ := regionPoint_mem_slit h ha hn hκ
  have hsum := sum_triOrder x q
  rw [h0, zero_add] at hsum
  have hR : regionPoint h x q = shift a + (q (triOrder x 1) • corner (triPiece x) +
      q (triOrder x 2) • corner (triPiece x + 1)) := by
    rw [regionPoint_eq h ha hn, h0, zero_smul, zero_add]
  have hL : ∀ k : Fin g, position (slots n) (.leftEnd ⟨a + k, by omega⟩) =
      shift a + corner (2 * k.val + 1) := fun k => by
    rw [corner_two_mul_add_one]
    simp [position, slots, shift]
    ring
  have hR' : ∀ k : Fin g, position (slots n) (.rightEnd ⟨a + k, by omega⟩) =
      shift a + corner (2 * (k.val + 1)) := fun k => by
    rw [corner_two_mul]
    simp [position, slots, shift]
    ring
  -- a corner: an outer one is not in the interior, the others are ends of the region's slits
  have hcorner : ∀ j, j ≤ 2 * g + 1 → regionPoint h x q = shift a + corner j → False := by
    intro j hj e
    by_cases hj0 : j = 0 ∨ j = 2 * g + 1
    · have h₀ := reference_le g
      have hw := (mem_interior_regionSet_iff h₀ h ha hn x q).1 hz
      have e₀ : regionPoint h₀ x q = corner j := by
        rw [← planeMap_backward h₀ h ha hn, e, add_sub_cancel_left]
        rcases hj0 with rfl | rfl
        · have := planeMap_triangle (T := refTop g) (T' := refTop g) (isFan_corner ha hn)
            isFan_refTop (isFan_refl_apexAt ha hn) true (i := 0) (Nat.succ_pos (2 * g))
            (α := 0) (β := 1) (γ := 0) le_rfl zero_le_one le_rfl (by norm_num)
          simpa using this
        · have := planeMap_triangle (T := refTop g) (T' := refTop g) (isFan_corner ha hn)
            isFan_refTop (isFan_refl_apexAt ha hn) true (i := 2 * g) (Nat.lt_succ_self _)
            (α := 0) (β := 0) (γ := 1) le_rfl le_rfl zero_le_one (by norm_num)
          simpa using this
      rw [interior_regionSet_reference, mem_ofPred_eq, e₀] at hw
      obtain ⟨hA, hA'⟩ := quadSide_re_im g
      have hne := quadSide_re_pos g
      have key : |quadAcross g (corner j - 1)| = 1 := by
        rcases hj0 with rfl | rfl
        · rw [show corner 0 = corner (2 * 0) from rfl, corner_two_mul, quadAcross,
            show (((0 : ℕ) : ℂ) + (1 / 20 : ℝ) • slitDir - 1).re - regionMiddle g =
              -(quadSide g).re by simp [regionMiddle, quadSide, slitDir]; ring,
            neg_div, div_self hne.ne', abs_neg, abs_one]
        · rw [corner_two_mul_add_one, quadAcross,
            show ((g : ℂ) + 1 - (1 / 20 : ℝ) • slitDir - 1).re - regionMiddle g =
              (quadSide g).re by simp [regionMiddle, quadSide, slitDir]; ring,
            div_self hne.ne', abs_one]
      linarith [abs_nonneg (quadUp g (corner j - 1))]
    · push Not at hj0
      rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
      · refine hin ⟨k - 1, by omega⟩ ?_
        rw [e, hR' ⟨k - 1, by omega⟩, show k - 1 + 1 = k by omega]
        exact right_mem_segment ℝ _ _
      · refine hin ⟨k, by omega⟩ ?_
        rw [e, hL ⟨k, by omega⟩]
        exact left_mem_segment ℝ _ _
  have hlt := triPiece_lt x
  rcases hc with h1 | h2 | hodd
  · rw [h1, zero_add] at hsum
    exact hcorner (triPiece x + 1) (by omega) (by rw [hR, h1, hsum, zero_smul, one_smul, zero_add])
  · rw [h2, add_zero] at hsum
    exact hcorner _ hlt.le (by rw [hR, h2, hsum, zero_smul, one_smul, add_zero])
  · obtain ⟨k, hk⟩ := hodd
    refine hin ⟨k, by omega⟩ ⟨q (triOrder x 1), q (triOrder x 2), stdSimplex.zero_le q _,
      stdSimplex.zero_le q _, hsum, ?_⟩
    rw [hR, hL ⟨k, by omega⟩, hR' ⟨k, by omega⟩, hk, show 2 * k + 1 + 1 = 2 * (k + 1) by ring]
    simp only [Complex.real_smul]
    have hs : (q (triOrder x 1) : ℂ) + q (triOrder x 2) = 1 := by exact_mod_cast hsum
    linear_combination shift a * hs

end FieldTheoryResults.Orbifold

end
