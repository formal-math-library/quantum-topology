/-
The sweep of the planar region onto the shadow of the spine.
-/
import Canon.Homfly.GraphBasis.Proofs.Existence.PlaneCore
import Canon.Homfly.GraphBasis.Proofs.Existence.SolidSweep
import Mathlib.Analysis.Complex.Circle

/-!
# The sweep of the planar region

Outside all lenses the region is swept by straight segments from the outer circle: vertical ones
over and under the core, and those to the two extreme vertices beside it.  Inside a lens it is
swept by the radial segments from the circle of the hole.

## Main definitions

* `SkeinStructure.GraphBasis.planeFlow`: the segments.
* `SkeinStructure.GraphBasis.planeSweep`: the sweep.

## Main results

* `SkeinStructure.GraphBasis.sheetProfile_planeFlow_zero`,
  `SkeinStructure.GraphBasis.sheetProfile_planeFlow_pos`.
-/

open Set Function Topology
open scoped unitInterval

noncomputable section

namespace SkeinStructure.GraphBasis

variable (G n : ℕ)

/-- The point of the outer rim in the direction `z`. -/
def outerPoint (z : Circle) : ℝ × ℝ :=
  (√(discSq G) * (z : ℂ).re, √(discSq G) * (z : ℂ).im)

/-- The disc has positive radius. -/
theorem discSq_pos : 0 < discSq G := by
  nlinarith [lt_discSq G, Nat.cast_nonneg (α := ℝ) G]

/-- The points of the outer rim are on the rim. -/
theorem sq_outerPoint (z : Circle) :
    (outerPoint G z).1 ^ 2 + (outerPoint G z).2 ^ 2 = discSq G := by
  simp only [outerPoint, mul_pow, Real.sq_sqrt (discSq_pos G).le, ← mul_add, Canon.sq_re_add_sq_im,
    mul_one]

/-- The directions number the points of the rim. -/
theorem injective_outerPoint : Injective (outerPoint G) := fun z w h => by
  have hr := (Real.sqrt_pos.2 (discSq_pos G)).ne'
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Circle.ext (Complex.ext (mul_left_cancel₀ hr h1) (mul_left_cancel₀ hr h2))

/-- Every point of the rim has a direction. -/
theorem exists_outerPoint_eq {b : ℝ × ℝ} (hb : b.1 ^ 2 + b.2 ^ 2 = discSq G) :
    ∃ z, outerPoint G z = b := by
  have hr := Real.sqrt_pos.2 (discSq_pos G)
  have hm : (⟨b.1 / √(discSq G), b.2 / √(discSq G)⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := by
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [← Real.sqrt_one, Complex.norm_def, Complex.normSq_apply]
    congr 1
    field_simp
    rw [Real.sq_sqrt (discSq_pos G).le]
    linarith
  exact ⟨⟨_, hm⟩, Prod.ext (mul_div_cancel₀ _ hr.ne') (mul_div_cancel₀ _ hr.ne')⟩

/-- The span of the vertices is an interval. -/
theorem spine_range_le : -(3 / 4) ≤ spineEnd G n := by linarith [spineEnd_nonneg G n]

/-- The nearest abscissa over the core. -/
def clampAbscissa (x : ℝ) : ℝ := projIcc (-(3 / 4)) (spineEnd G n) (spine_range_le G n) x

/-- The nearest abscissa is continuous. -/
theorem continuous_clampAbscissa : Continuous (clampAbscissa G n) :=
  continuous_subtype_val.comp continuous_projIcc

/-- The nearest abscissa is over the core. -/
theorem clampAbscissa_mem (x : ℝ) : clampAbscissa G n x ∈ Icc (-(3 / 4)) (spineEnd G n) :=
  (projIcc _ _ (spine_range_le G n) x).2

/-- An abscissa over the core is its own nearest one. -/
theorem clampAbscissa_eq {x : ℝ} (hx : x ∈ Icc (-(3 / 4)) (spineEnd G n)) :
    clampAbscissa G n x = x :=
  congrArg Subtype.val (projIcc_of_mem _ hx)

/-- Left of the core the nearest abscissa is the first vertex. -/
theorem clampAbscissa_of_le {x : ℝ} (hx : x ≤ -(3 / 4)) : clampAbscissa G n x = -(3 / 4) :=
  congrArg Subtype.val (projIcc_of_le_left _ hx)

/-- Right of the core the nearest abscissa is the last vertex. -/
theorem clampAbscissa_of_ge {x : ℝ} (hx : spineEnd G n ≤ x) :
    clampAbscissa G n x = spineEnd G n :=
  congrArg Subtype.val (projIcc_of_right_le _ hx)

/-- The end on the core of the segment from the point `b` of the outer rim. -/
def outerTarget (b : ℝ × ℝ) : ℝ × ℝ :=
  (clampAbscissa G n b.1,
    if -(3 / 2) ≤ b.2 then roof G n (clampAbscissa G n b.1)
    else rail G n (clampAbscissa G n b.1))

/-- The segments from the rim end on the core. -/
theorem outerTarget_mem_core (b : ℝ × ℝ) : outerTarget G n b ∈ core G n := by
  unfold outerTarget
  split_ifs
  · exact roof_mem_core G n (clampAbscissa_mem G n _)
  · exact rail_mem_core G n (clampAbscissa_mem G n _)

/-- The core is inside the disc. -/
theorem sq_core_lt {q : ℝ × ℝ} (hq : q ∈ core G n) : q.1 ^ 2 + q.2 ^ 2 < discSq G :=
  ((mem_flat_iff G).1 (core_subset_flat G n hq)).1.trans (lt_discSq G)

/-- Points of the disc over the core abscissas. -/
theorem sq_add_lt {a : ℝ} (ha : a ∈ Icc (-(3 / 4)) (spineEnd G n)) :
    a ^ 2 + (3 / 2) ^ 2 < discSq G := by
  refine ((sq_lt_of_mem_box G n (q := (a, -(3 / 2))) ha ⟨le_rfl, by norm_num⟩
    fun _ => by norm_num).trans (lt_discSq G)).trans_le' ?_
  norm_num

/-- On the rim over the core abscissas the two sides are told apart by the sign. -/
theorem rim_cases {b : ℝ × ℝ} (hb : b.1 ^ 2 + b.2 ^ 2 = discSq G)
    (ha : b.1 ∈ Icc (-(3 / 4)) (spineEnd G n)) :
    (-(3 / 2) ≤ b.2 ∧ roof G n b.1 < b.2) ∨ (b.2 < -(3 / 2) ∧ b.2 < rail G n b.1) := by
  have h1 := sq_core_lt G n (roof_mem_core G n ha)
  have h2 := sq_add_lt G n ha
  have h3 : (3 / 2) ^ 2 < b.2 ^ 2 := by linarith
  rcases le_or_gt (-(3 / 2)) b.2 with h | h
  · refine Or.inl ⟨h, ?_⟩
    have hpos : 3 / 2 < b.2 := by nlinarith
    exact lt_of_abs_lt (abs_lt_of_sq_lt_sq (by simp only at h1; linarith) (by linarith))
  · exact Or.inr ⟨h, h.trans_le (rail_mem G n _).1⟩

/-- From beside the core the segments end at a vertex on the side. -/
theorem outerTarget_eq_of_outside {b : ℝ × ℝ} (hb : b.1 ≤ -(3 / 4) ∨ spineEnd G n ≤ b.1) :
    outerTarget G n b = (clampAbscissa G n b.1, -(3 / 2)) := by
  have h : clampAbscissa G n b.1 ≤ -(3 / 4) ∨ spineEnd G n ≤ clampAbscissa G n b.1 :=
    hb.imp (fun h => (clampAbscissa_of_le G n h).le) fun h => (clampAbscissa_of_ge G n h).ge
  obtain ⟨h1, h2⟩ := roof_of_end G n h
  simp [outerTarget, h1, h2]

/-- The end of the segment depends continuously on the direction. -/
theorem continuous_outerTarget : Continuous fun z => outerTarget G n (outerPoint G z) := by
  have hp : Continuous (outerPoint G) := by unfold outerPoint; fun_prop
  have hc := (continuous_clampAbscissa G n).comp (continuous_fst.comp hp)
  refine hc.prodMk (continuous_if_le continuous_const (continuous_snd.comp hp)
    ((continuous_roof G n).comp hc).continuousOn ((continuous_rail G n).comp hc).continuousOn
    fun z hz => ?_)
  by_cases ha : (outerPoint G z).1 ∈ Icc (-(3 / 4)) (spineEnd G n)
  · exfalso
    have := sq_add_lt G n ha
    have h2 := sq_outerPoint G z
    rw [← hz, neg_sq] at h2
    linarith
  · simp only [Set.mem_Icc, not_and_or, not_le] at ha
    obtain ⟨h1, h2⟩ := roof_of_end G n (a := clampAbscissa G n (outerPoint G z).1)
      (ha.imp (fun h => (clampAbscissa_of_le G n h.le).le)
        fun h => (clampAbscissa_of_ge G n h.le).ge)
    exact h1.trans h2.symm

/-- The time at which the ray from the centre of the hole `j` in the direction `z` meets the
edges of its lens. -/
theorem exists_lensTime (j : ℕ) (z : Circle) :
    ∃ t ∈ Icc (0 : ℝ) 4, (centre j + t * (z : ℂ).re, t * (z : ℂ).im) ∈ lensBoundary G n j := by
  set u := (z : ℂ).re
  set v := (z : ℂ).im
  let g : ℝ → ℝ := fun t => max (|t * u| - 7 / 5)
    (max (t * v - vault j (centre j + t * u)) (rail G n (centre j + t * u) - t * v))
  have hg : Continuous g := by
    have := continuous_vault j
    have := continuous_rail G n
    fun_prop
  have h0 : g 0 < 0 := by
    obtain ⟨-, h2, h3⟩ := mem_lens_of_sq_le G n (j := j) (q := (centre j, 0)) (by norm_num)
    simp only [g, zero_mul, add_zero, abs_zero, zero_sub, sub_zero, max_lt_iff]
    exact ⟨by norm_num, by linarith, h2⟩
  have h4 : 0 ≤ g 4 := by
    by_contra h
    simp only [g, not_le, max_lt_iff] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hu : (4 * u) ^ 2 < (7 / 5) ^ 2 :=
      sq_lt_sq' (by linarith [neg_abs_le (4 * u)]) (by linarith [le_abs_self (4 * u)])
    have hv : (4 * v) ^ 2 ≤ 2 ^ 2 := sq_le_sq'
      (by linarith [(rail_mem G n (centre j + 4 * u)).1])
      (by linarith [vault_le j (centre j + 4 * u)])
    nlinarith [Canon.sq_re_add_sq_im z]
  obtain ⟨t, ht, h⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 4) hg.continuousOn
    ⟨h0.le, h4⟩
  refine ⟨t, ht, ?_⟩
  have h1 : g t ≤ 0 := h.le
  simp only [g, max_le_iff] at h1
  have hc : (centre j + t * u, t * v) ∈ closedLens G n j :=
    ⟨by simpa using h1.1, by linarith [h1.2.2], by linarith [h1.2.1]⟩
  refine (mem_lens_or_mem_boundary G n hc).resolve_left fun hl => h.ge.not_gt ?_
  obtain ⟨k1, k2, k3⟩ := hl
  simp only [add_sub_cancel_left] at k1 k2 k3
  simp only [g, max_lt_iff]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The edges round a hole are outside the lens. -/
theorem notMem_lens_of_boundary {j : ℕ} (hj : j < G) {q : ℝ × ℝ}
    (h : q ∈ lensBoundary G n j) : q ∉ lens G n j := fun hl =>
  notMem_core_of_mem_lens G n hj hl (lensBoundary_subset_core G n hj h)

/-- Below the time of the boundary a ray is in the lens. -/
theorem mem_lens_of_lt {j : ℕ} (hj : j < G) {z : Circle} {s t : ℝ}
    (ht : (centre j + t * (z : ℂ).re, t * (z : ℂ).im) ∈ closedLens G n j) (hs : 0 ≤ s)
    (hst : s < t) : (centre j + s * (z : ℂ).re, s * (z : ℂ).im) ∈ lens G n j := by
  have ht0 : 0 < t := hs.trans_lt hst
  have := mem_lens_of_mem_closedLens G n hj ht (div_nonneg hs ht0.le) ((div_lt_one ht0).2 hst)
  rwa [← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ ht0.ne'] at this

/-- The times of the boundary of the lens. -/
def lensTime (j : Fin G) (z : Circle) : ℝ := (exists_lensTime G n j z).choose

/-- The times of the boundary are between `0` and `4`. -/
theorem lensTime_mem (j : Fin G) (z : Circle) : lensTime G n j z ∈ Icc (0 : ℝ) 4 :=
  (exists_lensTime G n j z).choose_spec.1

/-- At its time a ray from the centre meets the boundary of the lens. -/
theorem lensTime_spec (j : Fin G) (z : Circle) :
    (centre j + lensTime G n j z * (z : ℂ).re, lensTime G n j z * (z : ℂ).im) ∈
      lensBoundary G n j :=
  (exists_lensTime G n j z).choose_spec.2

/-- A ray from the centre meets the boundary only once. -/
theorem lensTime_unique (j : Fin G) {z : Circle} {t : ℝ} (ht : 0 ≤ t)
    (h : (centre j + t * (z : ℂ).re, t * (z : ℂ).im) ∈ lensBoundary G n j) :
    t = lensTime G n j z := by
  rcases lt_trichotomy t (lensTime G n j z) with h' | h' | h'
  · exact absurd (mem_lens_of_lt G n j.2 (lensBoundary_subset_closedLens G n j.2
      (lensTime_spec G n j z)) ht h') (notMem_lens_of_boundary G n j.2 h)
  · exact h'
  · exact absurd (mem_lens_of_lt G n j.2 (lensBoundary_subset_closedLens G n j.2 h)
      (lensTime_mem G n j z).1 h') (notMem_lens_of_boundary G n j.2 (lensTime_spec G n j z))

/-- The hole is inside the lens. -/
theorem holeRadius_lt_lensTime (j : Fin G) (z : Circle) :
    √(holeSq G) < lensTime G n j z := by
  by_contra h
  refine notMem_lens_of_boundary G n j.2 (lensTime_spec G n j z) (mem_lens_of_sq_le G n ?_)
  have h1 : lensTime G n j z ^ 2 ≤ holeSq G := by
    rw [← Real.sq_sqrt (show 0 ≤ holeSq G by linarith [(holeSq_mem G).1])]
    exact pow_le_pow_left₀ (lensTime_mem G n j z).1 (not_lt.1 h) 2
  simp only [add_sub_cancel_left, mul_pow, ← mul_add, Canon.sq_re_add_sq_im, mul_one]
  linarith [(holeSq_mem G).2]

/-- The time of the boundary depends continuously on the direction. -/
theorem continuous_lensTime (j : Fin G) : Continuous (lensTime G n j) := by
  let pos : Circle × Icc (0 : ℝ) 4 → ℝ × ℝ :=
    fun p => (centre j + (p.2 : ℝ) * (p.1 : ℂ).re, (p.2 : ℝ) * (p.1 : ℂ).im)
  have hpos : Continuous pos := by fun_prop
  have hclosed : IsClosed (lensBoundary G n j) := by
    have : lensBoundary G n j = {q : ℝ × ℝ | |q.1 - centre j| ≤ 7 / 5} ∩
        ({q | q.2 = rail G n q.1} ∪ {q | q.2 = vault j q.1}) := rfl
    rw [this]
    exact (isClosed_le (by fun_prop) continuous_const).inter
      ((isClosed_eq continuous_snd ((continuous_rail G n).comp continuous_fst)).union
        (isClosed_eq continuous_snd ((continuous_vault j).comp continuous_fst)))
  have : CompactSpace (pos ⁻¹' lensBoundary G n j) :=
    isCompact_iff_compactSpace.1 (hclosed.preimage hpos).isCompact
  let f : (pos ⁻¹' lensBoundary G n j) → Circle := fun p => p.1.1
  have hf : Bijective f := by
    refine ⟨fun p q h => ?_, fun z => ⟨⟨(z, ⟨_, lensTime_mem G n j z⟩), lensTime_spec G n j z⟩,
      rfl⟩⟩
    obtain ⟨⟨z, t⟩, hp⟩ := p
    obtain ⟨⟨w, s⟩, hq⟩ := q
    obtain rfl : z = w := h
    exact Subtype.ext (Prod.ext rfl (Subtype.ext ((lensTime_unique G n j t.2.1 hp).trans
      (lensTime_unique G n j s.2.1 hq).symm)))
  let e : (pos ⁻¹' lensBoundary G n j) ≃ₜ Circle :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
      (continuous_fst.comp continuous_subtype_val)
  have he : lensTime G n j = fun z => ((e.symm z).1.2 : ℝ) := by
    funext z
    have h := (e.symm z).2
    have hz : (e.symm z).1.1 = z := e.apply_symm_apply z
    exact ((lensTime_unique G n j (e.symm z).1.2.2.1 (by
      simpa only [pos, hz, mem_preimage] using h))).symm
  rw [he]
  exact continuous_subtype_val.comp (continuous_snd.comp
    (continuous_subtype_val.comp e.symm.continuous))

/-- The distance from the centre of the hole along a radial segment at the time `s`. -/
def radialTime (j : Fin G) (z : Circle) (s : I) : ℝ :=
  (1 - (s : ℝ)) * √(holeSq G) + s * lensTime G n j z

/-- The fibres of the region. -/
abbrev Fibre : Type := Circle ⊕ (Fin G × Circle)

/-- The segment with the index `b`. -/
def planeFlow : Fibre G → I → ℝ × ℝ
  | Sum.inl z, s => (1 - (s : ℝ)) • outerPoint G z + (s : ℝ) • outerTarget G n (outerPoint G z)
  | Sum.inr (j, z), s =>
    (centre j + radialTime G n j z s * (z : ℂ).re, radialTime G n j z s * (z : ℂ).im)

/-- The segments vary continuously. -/
theorem continuous_planeFlow : Continuous (uncurry (planeFlow G n)) := by
  have h1 : Continuous fun p : Circle × I => planeFlow G n (Sum.inl p.1) p.2 := by
    have : Continuous (outerPoint G) := by unfold outerPoint; fun_prop
    have hs : Continuous fun p : Circle × I => (p.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.sub hs).smul (‹Continuous (outerPoint G)›.comp continuous_fst)).add
      (hs.smul ((continuous_outerTarget G n).comp continuous_fst))
  have h2 : Continuous fun p : (Fin G × Circle) × I => planeFlow G n (Sum.inr p.1) p.2 := by
    have hT : Continuous fun p : (Fin G × Circle) × I => lensTime G n p.1.1 p.1.2 :=
      (show Continuous fun p : Fin G × Circle => lensTime G n p.1 p.2 from
        continuous_prod_of_discrete_left.2 fun j => continuous_lensTime G n j).comp continuous_fst
    have hc : Continuous fun p : (Fin G × Circle) × I => centre (p.1.1 : ℕ) :=
      (continuous_of_discreteTopology (f := fun j : Fin G => centre (j : ℕ))).comp
        (continuous_fst.comp continuous_fst)
    show Continuous fun p : (Fin G × Circle) × I =>
      (centre (p.1.1 : ℕ) + radialTime G n p.1.1 p.1.2 p.2 * (p.1.2 : ℂ).re,
        radialTime G n p.1.1 p.1.2 p.2 * (p.1.2 : ℂ).im)
    unfold radialTime
    fun_prop
  exact ((h1.sumElim h2).comp Homeomorph.sumProdDistrib.continuous).congr
    fun ⟨b, s⟩ => by rcases b with z | ⟨j, z⟩ <;> rfl

/-- The radial segments run from the rim of the hole to the boundary of the lens. -/
theorem radialTime_mem (j : Fin G) (z : Circle) (s : I) :
    radialTime G n j z s ∈ Icc √(holeSq G) (lensTime G n j z) ∧
      ((s : ℝ) < 1 → radialTime G n j z s < lensTime G n j z) ∧
      (0 < (s : ℝ) → √(holeSq G) < radialTime G n j z s) := by
  have h := holeRadius_lt_lensTime G n j z
  simp only [radialTime, Set.mem_Icc]
  refine ⟨⟨?_, ?_⟩, fun hs => ?_, fun hs => ?_⟩ <;> nlinarith [s.2.1, s.2.2]

/-- The radial segments stay in the closed lens. -/
theorem hole_mem_closedLens (j : Fin G) (z : Circle) (s : I) :
    planeFlow G n (Sum.inr (j, z)) s ∈ closedLens G n j := by
  obtain ⟨⟨h0, h1⟩, -, -⟩ := radialTime_mem G n j z s
  rcases h1.eq_or_lt with h | h
  · show (centre j + _, _) ∈ _
    rw [h]
    exact lensBoundary_subset_closedLens G n j.2 (lensTime_spec G n j z)
  · have := mem_lens_of_lt G n j.2 (lensBoundary_subset_closedLens G n j.2
      (lensTime_spec G n j z)) ((Real.sqrt_nonneg _).trans h0) h
    exact ⟨this.1.le, this.2.1.le, this.2.2.le⟩

/-- Before their ends the radial segments are in the lens. -/
theorem hole_mem_lens (j : Fin G) (z : Circle) {s : I} (hs : (s : ℝ) < 1) :
    planeFlow G n (Sum.inr (j, z)) s ∈ lens G n j := by
  obtain ⟨⟨h0, -⟩, h1, -⟩ := radialTime_mem G n j z s
  exact mem_lens_of_lt G n j.2 (lensBoundary_subset_closedLens G n j.2
    (lensTime_spec G n j z)) ((Real.sqrt_nonneg _).trans h0) (h1 hs)

/-- The closed lens is inside the disc. -/
theorem sq_lt_of_mem_closedLens {j : ℕ} (hj : j < G) {q : ℝ × ℝ}
    (hq : q ∈ closedLens G n j) : q.1 ^ 2 + q.2 ^ 2 < discSq G := by
  obtain ⟨h1, h2, h3⟩ := hq
  rw [abs_le] at h1
  refine (sq_lt_of_mem_box G n ⟨by linarith [three_le_centre j],
    by linarith [centre_add_le_spineEnd G n hj]⟩ ⟨(rail_mem G n _).1.trans h2,
      h3.trans (vault_le j _)⟩ fun h => ?_).trans (lt_discSq G)
  linarith [three_le_centre j]

/-- The clamped abscissa is constant along an outer segment. -/
theorem clampAbscissa_segment (x : ℝ) (s : I) :
    clampAbscissa G n ((1 - (s : ℝ)) * x + s * clampAbscissa G n x) = clampAbscissa G n x := by
  have h0 := s.2.1
  have h1 := s.2.2
  rcases le_or_gt x (-(3 / 4)) with h | h
  · rw [clampAbscissa_of_le G n h, clampAbscissa_of_le G n (by nlinarith)]
  rcases le_or_gt (spineEnd G n) x with h' | h'
  · rw [clampAbscissa_of_ge G n h', clampAbscissa_of_ge G n (by nlinarith)]
  · rw [clampAbscissa_eq G n ⟨h.le, h'.le⟩, show (1 - (s : ℝ)) * x + s * x = x by ring,
      clampAbscissa_eq G n ⟨h.le, h'.le⟩]

/-- The abscissa along a segment from the outer rim. -/
theorem outer_fst (z : Circle) (s : I) :
    (planeFlow G n (Sum.inl z) s).1 =
      (1 - (s : ℝ)) * (outerPoint G z).1 + s * clampAbscissa G n (outerPoint G z).1 :=
  rfl

/-- An outer segment before its end is above the roof or below the rail, or beside the core. -/
theorem outer_position (z : Circle) {s : I} (hs : (s : ℝ) < 1) :
    let p := planeFlow G n (Sum.inl z) s
    (p.1 ∈ Icc (-(3 / 4)) (spineEnd G n) ∧
        ((-(3 / 2) ≤ (outerPoint G z).2 ∧ roof G n p.1 < p.2) ∨
          ((outerPoint G z).2 < -(3 / 2) ∧ p.2 < rail G n p.1))) ∨
      (((outerPoint G z).1 < -(3 / 4) ∨ spineEnd G n < (outerPoint G z).1) ∧
        (p.1 < -(3 / 4) ∨ spineEnd G n < p.1)) := by
  intro p
  by_cases ha : (outerPoint G z).1 ∈ Icc (-(3 / 4)) (spineEnd G n)
  · refine Or.inl ?_
    have hp1 : p.1 = (outerPoint G z).1 := by
      simp only [p, outer_fst, clampAbscissa_eq G n ha]; ring
    refine ⟨hp1.symm ▸ ha, ?_⟩
    rw [hp1]
    have hp2 : p.2 = (1 - (s : ℝ)) * (outerPoint G z).2 +
        s * (outerTarget G n (outerPoint G z)).2 := rfl
    rcases rim_cases G n (sq_outerPoint G z) ha with ⟨h, h'⟩ | ⟨h, h'⟩
    · refine Or.inl ⟨h, ?_⟩
      rw [hp2, show (outerTarget G n (outerPoint G z)).2 = roof G n (outerPoint G z).1 by
        simp [outerTarget, if_pos h, clampAbscissa_eq G n ha]]
      nlinarith [h', s.2.1]
    · refine Or.inr ⟨h, ?_⟩
      rw [hp2, show (outerTarget G n (outerPoint G z)).2 = rail G n (outerPoint G z).1 by
        simp [outerTarget, if_neg (not_le.2 h), clampAbscissa_eq G n ha]]
      nlinarith [h', s.2.1]
  · refine Or.inr ?_
    simp only [Set.mem_Icc, not_and_or, not_le] at ha
    refine ⟨ha, ha.imp (fun h => ?_) fun h => ?_⟩
    · simp only [p, outer_fst, clampAbscissa_of_le G n h.le]; nlinarith [s.2.1]
    · simp only [p, outer_fst, clampAbscissa_of_ge G n h.le]; nlinarith [s.2.1]

/-- An outer segment is above the roof or below the rail. -/
theorem outer_outside (z : Circle) (s : I) :
    roof G n (planeFlow G n (Sum.inl z) s).1 ≤ (planeFlow G n (Sum.inl z) s).2 ∨
      (planeFlow G n (Sum.inl z) s).2 ≤ rail G n (planeFlow G n (Sum.inl z) s).1 := by
  rcases s.2.2.eq_or_lt with hs | hs
  · have e : planeFlow G n (Sum.inl z) s = outerTarget G n (outerPoint G z) := by
      simp [planeFlow, hs]
    rw [e]
    unfold outerTarget
    split_ifs
    exacts [Or.inl le_rfl, Or.inr le_rfl]
  rcases outer_position G n z hs with ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ | ⟨-, h⟩
  · exact Or.inl h.le
  · exact Or.inr h.le
  · obtain ⟨h1, h2⟩ := roof_of_end G n (h.imp le_of_lt le_of_lt)
    rw [h1, h2]
    exact le_total _ _

/-- Convexity of the disc. -/
theorem sq_segment_le (p q : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ((1 - s) • p + s • q).1 ^ 2 + ((1 - s) • p + s • q).2 ^ 2 ≤
      (1 - s) * (p.1 ^ 2 + p.2 ^ 2) + s * (q.1 ^ 2 + q.2 ^ 2) := by
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.snd_add, Prod.smul_snd]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hs.2) hs.1) (sq_nonneg (p.1 - q.1)),
    mul_nonneg (mul_nonneg (sub_nonneg.2 hs.2) hs.1) (sq_nonneg (p.2 - q.2))]

/-- After their starts the segments are inside the region. -/
theorem sheetProfile_planeFlow_pos (b : Fibre G) (s : I) (hs : 0 < (s : ℝ)) :
    0 < sheetProfile G (planeFlow G n b s) := by
  have hh : 0 ≤ holeSq G := by linarith [(holeSq_mem G).1]
  rw [sheetProfile_pos_iff]
  rcases b with z | ⟨j, z⟩
  · refine ⟨lt_of_le_of_lt (sq_segment_le _ _ s.2) ?_, fun i hi =>
      (holeSq_mem G).2.trans (lt_sq_of_outside G n hi (outer_outside G n z s))⟩
    rw [sq_outerPoint]
    nlinarith [sq_core_lt G n (outerTarget_mem_core G n (outerPoint G z))]
  · refine ⟨sq_lt_of_mem_closedLens G n j.2 (hole_mem_closedLens G n j z s), fun i _ => ?_⟩
    by_cases hij : i = (j : ℕ)
    · subst hij
      have := pow_lt_pow_left₀ ((radialTime_mem G n j z s).2.2 hs) (Real.sqrt_nonneg _)
        two_ne_zero
      simp only [planeFlow, add_sub_cancel_left, mul_pow, ← mul_add, Canon.sq_re_add_sq_im, mul_one]
      rwa [Real.sq_sqrt hh] at this
    · exact (holeSq_mem G).2.trans (lt_sq_of_mem_closedLens G n hij (hole_mem_closedLens G n j z s))

/-- The segments start on the boundary of the region. -/
theorem sheetProfile_planeFlow_zero (b : Fibre G) : sheetProfile G (planeFlow G n b 0) = 0 := by
  have hh : 0 ≤ holeSq G := by linarith [(holeSq_mem G).1]
  refine le_antisymm (not_lt.1 fun h => ?_) ((sheetProfile_nonneg_iff G).2 ?_)
  · obtain ⟨h1, h2⟩ := (sheetProfile_pos_iff G).1 h
    rcases b with z | ⟨j, z⟩
    · simp [planeFlow, sq_outerPoint] at h1
    · have := h2 j j.2
      simp [planeFlow, radialTime, mul_pow, ← mul_add, Canon.sq_re_add_sq_im,
        Real.sq_sqrt hh] at this
  · rcases b with z | ⟨j, z⟩
    · exact ⟨by simp [planeFlow, sq_outerPoint], fun i hi =>
        ((holeSq_mem G).2.trans (lt_sq_of_outside G n hi (outer_outside G n z 0))).le⟩
    · refine ⟨(sq_lt_of_mem_closedLens G n j.2 (hole_mem_closedLens G n j z 0)).le, fun i _ => ?_⟩
      by_cases hij : i = (j : ℕ)
      · subst hij
        simp [planeFlow, radialTime, mul_pow, ← mul_add, Canon.sq_re_add_sq_im, Real.sq_sqrt hh]
      · exact ((holeSq_mem G).2.trans
          (lt_sq_of_mem_closedLens G n hij (hole_mem_closedLens G n j z 0))).le

/-- The segments meet the core exactly at their ends. -/
theorem planeFlow_mem_core_iff (b : Fibre G) (s : I) :
    planeFlow G n b s ∈ core G n ↔ (s : ℝ) = 1 := by
  refine ⟨fun h => ?_, fun hs => ?_⟩
  · by_contra hne
    have hs : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 hne
    rcases b with z | ⟨j, z⟩
    · rcases outer_position G n z hs with ⟨-, h'⟩ | ⟨-, h'⟩
      · have hle := rail_le_roof G n (planeFlow G n (Sum.inl z) s).1
        rcases eq_rail_or_roof_of_mem_core G n h with e | e <;>
          rcases h' with ⟨-, h'⟩ | ⟨-, h'⟩ <;> linarith
      · obtain ⟨h1, h2⟩ := abscissa_mem_of_mem_core G n h
        rcases h' with h' | h' <;> linarith
    · exact notMem_core_of_mem_lens G n j.2 (hole_mem_lens G n j z hs) h
  · rcases b with z | ⟨j, z⟩
    · simpa [planeFlow, hs] using outerTarget_mem_core G n (outerPoint G z)
    · simpa [planeFlow, radialTime, hs] using
        lensBoundary_subset_core G n j.2 (lensTime_spec G n j z)

/-- Segments from the outer rim and from a hole do not meet. -/
theorem outer_ne_hole (z : Circle) (s : I) (j : Fin G) (w : Circle) {t : I} (ht : (t : ℝ) < 1) :
    planeFlow G n (Sum.inl z) s ≠ planeFlow G n (Sum.inr (j, w)) t := fun h => by
  obtain ⟨h1, h2, h3⟩ := hole_mem_lens G n j w ht
  rcases outer_outside G n z s with h' | h' <;> rw [h] at h'
  · rw [roof_eq_vault G n j.2 h1.le] at h'
    linarith
  · linarith

/-- Segments from the rim that meet have one end. -/
theorem outer_target_eq {z w : Circle} {s t : I} (hs : (s : ℝ) < 1) (ht : (t : ℝ) < 1)
    (h : planeFlow G n (Sum.inl z) s = planeFlow G n (Sum.inl w) t) :
    outerTarget G n (outerPoint G z) = outerTarget G n (outerPoint G w) := by
  have hc : clampAbscissa G n (outerPoint G z).1 = clampAbscissa G n (outerPoint G w).1 := by
    rw [← clampAbscissa_segment G n (outerPoint G z).1 s,
      ← clampAbscissa_segment G n (outerPoint G w).1 t, ← outer_fst, ← outer_fst, h]
  have hp := outer_position G n z hs
  have hq := outer_position G n w ht
  rw [h] at hp
  refine Prod.ext hc ?_
  show (if _ then _ else _) = (if _ then _ else _)
  rcases hp with ⟨ha, hp⟩ | ⟨hz, hp⟩ <;> rcases hq with ⟨ha', hq⟩ | ⟨hw, hq⟩
  · have hle := rail_le_roof G n (planeFlow G n (Sum.inl w) t).1
    rw [← hc]
    rcases hp with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> rcases hq with ⟨q1, q2⟩ | ⟨q1, q2⟩
    · rw [if_pos p1, if_pos q1]
    · linarith
    · linarith
    · rw [if_neg (not_le.2 p1), if_neg (not_le.2 q1)]
  · rcases hq with hq | hq <;> linarith [ha.1, ha.2]
  · rcases hp with hp | hp <;> linarith [ha'.1, ha'.2]
  · have h1 : ∀ {b : ℝ × ℝ}, (b.1 < -(3 / 4) ∨ spineEnd G n < b.1) →
        (outerTarget G n b).2 = -(3 / 2) := fun hb => by
      rw [outerTarget_eq_of_outside G n (hb.imp le_of_lt le_of_lt)]
    exact (h1 hz).trans (h1 hw).symm

/-- Of two such segments through one point, the longer starts inside the disc. -/
theorem rim_inside {b c e : ℝ × ℝ} (hc : c.1 ^ 2 + c.2 ^ 2 = discSq G)
    (he : e.1 ^ 2 + e.2 ^ 2 < discSq G) {s t : ℝ} (ht1 : t < 1) (hst : t < s) (hs1 : s ≤ 1)
    (h : (1 - s) • c + s • e = (1 - t) • b + t • e) : b.1 ^ 2 + b.2 ^ 2 < discSq G := by
  have ht : 0 < 1 - t := sub_pos.2 ht1
  have hl : (s - t) / (1 - t) ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.2 hst) ht, (div_le_one ht).2 (by linarith)⟩
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.snd_add, Prod.smul_snd] at h1 h2
  have hb : b = (1 - (s - t) / (1 - t)) • c + ((s - t) / (1 - t)) • e := by
    refine Prod.ext ?_ ?_ <;>
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.snd_add, Prod.smul_snd] <;>
      field_simp <;> linarith
  rw [hb]
  refine (sq_segment_le c e ⟨hl.1.le, hl.2⟩).trans_lt ?_
  rw [hc]
  nlinarith [hl.1]

/-- Distinct segments meet only at their ends. -/
theorem planeFlow_inj (b b' : Fibre G) (s s' : I) (hs : (s : ℝ) < 1)
    (h : planeFlow G n b s = planeFlow G n b' s') : b = b' ∧ s = s' := by
  have hs' : (s' : ℝ) < 1 := lt_of_le_of_ne s'.2.2 fun e =>
    hs.ne ((planeFlow_mem_core_iff G n b s).1 (h ▸ (planeFlow_mem_core_iff G n b' s').2 e))
  rcases b with z | ⟨j, z⟩ <;> rcases b' with w | ⟨i, w⟩
  · have ht := outer_target_eq G n hs hs' h
    set e := outerTarget G n (outerPoint G z) with he
    have he' := sq_core_lt G n (outerTarget_mem_core G n (outerPoint G z))
    have hflow : (1 - (s : ℝ)) • outerPoint G z + (s : ℝ) • e =
        (1 - (s' : ℝ)) • outerPoint G w + (s' : ℝ) • e := by
      refine (show (1 - (s : ℝ)) • outerPoint G z + (s : ℝ) • e = _ from h).trans ?_
      rw [ht]
      rfl
    rcases lt_trichotomy (s' : ℝ) s with hlt | heq | hlt
    · exact absurd (sq_outerPoint G w)
        (rim_inside G (sq_outerPoint G z) he' hs' hlt s.2.2 hflow).ne
    · rw [heq] at hflow
      have := smul_right_injective (ℝ × ℝ) (sub_pos.2 hs).ne' (add_right_cancel hflow)
      exact ⟨congrArg Sum.inl (injective_outerPoint G this), Subtype.ext heq.symm⟩
    · exact absurd (sq_outerPoint G z)
        (rim_inside G (sq_outerPoint G w) he' hs hlt s'.2.2 hflow.symm).ne
  · exact absurd h (outer_ne_hole G n z s i w hs')
  · exact absurd h.symm (outer_ne_hole G n w s' j z hs)
  · have hij : j = i := by
      by_contra hne
      have h1 := (hole_mem_lens G n j z hs).1
      have h2 := (hole_mem_lens G n i w hs').1
      rw [h] at h1
      linarith [centre_far (i := (j : ℕ)) (j := (i : ℕ)) (fun e => hne (Fin.ext e))
        (planeFlow G n (Sum.inr (i, w)) s').1]
    subst hij
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [planeFlow, add_right_inj] at h1 h2
    have hp := (radialTime_mem G n j z s).1.1
    have hq := (radialTime_mem G n j w s').1.1
    have hr : 0 < √(holeSq G) := Real.sqrt_pos.2 (by linarith [(holeSq_mem G).1])
    have hρ : radialTime G n j z s = radialTime G n j w s' := by
      have e : radialTime G n j z s ^ 2 = radialTime G n j w s' ^ 2 := by
        calc _ = radialTime G n j z s ^ 2 * ((z : ℂ).re ^ 2 + (z : ℂ).im ^ 2) := by
              rw [Canon.sq_re_add_sq_im, mul_one]
          _ = radialTime G n j w s' ^ 2 * ((w : ℂ).re ^ 2 + (w : ℂ).im ^ 2) := by
              rw [mul_add, mul_add, ← mul_pow, ← mul_pow, h1, h2, mul_pow, mul_pow]
          _ = _ := by rw [Canon.sq_re_add_sq_im, mul_one]
      exact (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).1 e
    rw [← hρ] at h1 h2
    have hne : radialTime G n j z s ≠ 0 := (hr.trans_le hp).ne'
    obtain rfl : z = w :=
      Circle.ext (Complex.ext (mul_left_cancel₀ hne h1) (mul_left_cancel₀ hne h2))
    refine ⟨rfl, Subtype.ext ?_⟩
    simp only [radialTime] at hρ
    nlinarith [holeRadius_lt_lensTime G n j z]

/-- A point on a segment from the rim is reached. -/
theorem exists_outer_eq {q e : ℝ × ℝ} {z : Circle} (he : outerTarget G n (outerPoint G z) = e)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : (1 - s) • outerPoint G z + s • e = q) :
    q ∈ range (uncurry (planeFlow G n)) := by
  subst he
  exact ⟨(Sum.inl z, ⟨s, hs⟩), h⟩

/-- The points above and below the core are reached. -/
theorem exists_planeFlow_of_vertical {q : ℝ × ℝ} (ha : q.1 ∈ Icc (-(3 / 4)) (spineEnd G n))
    (hd : q.1 ^ 2 + q.2 ^ 2 ≤ discSq G)
    (hq : roof G n q.1 ≤ q.2 ∨ q.2 ≤ rail G n q.1) : q ∈ range (uncurry (planeFlow G n)) := by
  have hroot : 0 ≤ discSq G - q.1 ^ 2 := by nlinarith
  have hy := Real.abs_le_sqrt (show q.2 ^ 2 ≤ discSq G - q.1 ^ 2 by linarith)
  rw [abs_le] at hy
  have hr := Real.sq_sqrt hroot
  have h32 : 3 / 2 < √(discSq G - q.1 ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith [sq_add_lt G n ha]
  rcases hq with hq | hq
  · obtain ⟨z, hz⟩ := exists_outerPoint_eq G (b := (q.1, √(discSq G - q.1 ^ 2)))
      (show q.1 ^ 2 + √(discSq G - q.1 ^ 2) ^ 2 = _ by rw [hr]; ring)
    have he : outerTarget G n (outerPoint G z) = (q.1, roof G n q.1) := by
      rw [hz]
      simp [outerTarget, if_pos (show -(3 / 2 : ℝ) ≤ √(discSq G - q.1 ^ 2) by linarith),
        clampAbscissa_eq G n ha]
    have hlt : roof G n q.1 < √(discSq G - q.1 ^ 2) := by
      refine lt_of_abs_lt (abs_lt_of_sq_lt_sq ?_ (Real.sqrt_nonneg _))
      rw [hr]
      have := sq_core_lt G n (roof_mem_core G n ha)
      simp only at this
      linarith
    have hpos : 0 < √(discSq G - q.1 ^ 2) - roof G n q.1 := sub_pos.2 hlt
    refine exists_outer_eq G n he (s := (√(discSq G - q.1 ^ 2) - q.2) /
      (√(discSq G - q.1 ^ 2) - roof G n q.1)) ⟨div_nonneg (by linarith [hy.2]) hpos.le,
        (div_le_one hpos).2 (by linarith)⟩ ?_
    rw [hz]
    refine Prod.ext ?_ ?_ <;>
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.snd_add, Prod.smul_snd] <;>
      field_simp <;> ring
  · obtain ⟨z, hz⟩ := exists_outerPoint_eq G (b := (q.1, -√(discSq G - q.1 ^ 2)))
      (show q.1 ^ 2 + (-√(discSq G - q.1 ^ 2)) ^ 2 = _ by rw [neg_sq, hr]; ring)
    have he : outerTarget G n (outerPoint G z) = (q.1, rail G n q.1) := by
      rw [hz]
      simp only [outerTarget, clampAbscissa_eq G n ha]
      rw [if_neg (show ¬ -(3 / 2 : ℝ) ≤ -√(discSq G - q.1 ^ 2) by linarith)]
    have hpos : 0 < rail G n q.1 + √(discSq G - q.1 ^ 2) := by
      linarith [(rail_mem G n q.1).1]
    refine exists_outer_eq G n he (s := (q.2 + √(discSq G - q.1 ^ 2)) /
      (rail G n q.1 + √(discSq G - q.1 ^ 2))) ⟨div_nonneg (by linarith [hy.1]) hpos.le,
        (div_le_one hpos).2 (by linarith)⟩ ?_
    rw [hz]
    refine Prod.ext ?_ ?_ <;>
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.snd_add, Prod.smul_snd] <;>
      field_simp <;> ring

/-- The points beside the core are reached. -/
theorem exists_planeFlow_of_beside {q : ℝ × ℝ} (hd : q.1 ^ 2 + q.2 ^ 2 ≤ discSq G)
    (ha : q.1 < -(3 / 4) ∨ spineEnd G n < q.1) : q ∈ range (uncurry (planeFlow G n)) := by
  set a := clampAbscissa G n q.1
  have hne : q.1 - a ≠ 0 := by
    rcases ha with h | h
    · rw [show a = _ from clampAbscissa_of_le G n h.le]; linarith
    · rw [show a = _ from clampAbscissa_of_ge G n h.le]; linarith
  set M := max 1 ((√(discSq G) + |a|) / |q.1 - a|) with hM
  let g : ℝ → ℝ := fun u => (a + u * (q.1 - a)) ^ 2 + (-(3 / 2) + u * (q.2 + 3 / 2)) ^ 2
  have hg : Continuous g := by fun_prop
  have hgM : discSq G ≤ g M := by
    have h1 : √(discSq G) + |a| ≤ M * |q.1 - a| := by
      rw [← div_le_iff₀ (abs_pos.2 hne)]; exact le_max_right _ _
    have h2 : √(discSq G) ≤ |a + M * (q.1 - a)| := by
      have h3 := abs_sub_abs_le_abs_sub (M * (q.1 - a)) (-a)
      rw [abs_neg, sub_neg_eq_add, abs_mul, abs_of_nonneg (show 0 ≤ M from
        zero_le_one.trans (le_max_left _ _)), add_comm] at h3
      linarith
    have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    rw [Real.sq_sqrt (discSq_pos G).le, sq_abs] at h4
    exact h4.trans (le_add_of_nonneg_right (sq_nonneg _))
  obtain ⟨u, hu, hgu⟩ := intermediate_value_Icc (le_max_left 1 _ : 1 ≤ M) hg.continuousOn
    ⟨(show g 1 ≤ _ by simpa [g] using hd), hgM⟩
  have hu0 : 0 < u := zero_lt_one.trans_le hu.1
  obtain ⟨z, hz⟩ := exists_outerPoint_eq G
    (b := (a + u * (q.1 - a), -(3 / 2) + u * (q.2 + 3 / 2))) hgu
  have hout : a + u * (q.1 - a) ≤ -(3 / 4) ∨ spineEnd G n ≤ a + u * (q.1 - a) := by
    refine ha.imp (fun h => ?_) fun h => ?_
    · have := clampAbscissa_of_le G n h.le
      simp only [show a = -(3 / 4) from this]
      nlinarith
    · have := clampAbscissa_of_ge G n h.le
      simp only [show a = spineEnd G n from this]
      nlinarith
  have he : outerTarget G n (outerPoint G z) = (a, -(3 / 2)) := by
    rw [hz, outerTarget_eq_of_outside G n hout]
    refine Prod.ext ?_ rfl
    show clampAbscissa G n (a + u * (q.1 - a)) = a
    rcases ha with h | h
    · have := clampAbscissa_of_le G n h.le
      rw [show a = -(3 / 4) from this, clampAbscissa_of_le G n (by nlinarith)]
    · have := clampAbscissa_of_ge G n h.le
      rw [show a = spineEnd G n from this, clampAbscissa_of_ge G n (by nlinarith)]
  have hinv : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu.1
  refine exists_outer_eq G n he (s := 1 - u⁻¹) ⟨sub_nonneg.2 hinv,
    sub_le_self _ (inv_pos.2 hu0).le⟩ ?_
  rw [hz]
  refine Prod.ext ?_ ?_ <;>
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.snd_add, Prod.smul_snd] <;>
    field_simp <;> ring

/-- The segments fill the region. -/
theorem range_planeFlow :
    range (uncurry (planeFlow G n)) = {q | 0 ≤ sheetProfile G q} := by
  refine Subset.antisymm ?_ fun q hq => ?_
  · rintro _ ⟨⟨b, s⟩, rfl⟩
    show 0 ≤ sheetProfile G (planeFlow G n b s)
    rcases s.2.1.eq_or_lt with h | h
    · rw [show s = 0 from Subtype.ext h.symm, sheetProfile_planeFlow_zero]
    · exact (sheetProfile_planeFlow_pos G n b s h).le
  obtain ⟨hd, hh⟩ := (sheetProfile_nonneg_iff G).1 hq
  by_cases hl : ∃ j : Fin G, q ∈ closedLens G n j
  · obtain ⟨j, hj⟩ := hl
    set ρ := √((q.1 - centre j) ^ 2 + q.2 ^ 2) with hρdef
    have hρ2 : ρ ^ 2 = (q.1 - centre j) ^ 2 + q.2 ^ 2 := Real.sq_sqrt (by positivity)
    have hr0 : √(holeSq G) ≤ ρ := Real.sqrt_le_sqrt (hh j j.2)
    have hρ : 0 < ρ := (Real.sqrt_pos.2 (by linarith [(holeSq_mem G).1])).trans_le hr0
    have hm : (⟨(q.1 - centre j) / ρ, q.2 / ρ⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := by
      refine mem_sphere_zero_iff_norm.2 ?_
      rw [← Real.sqrt_one, Complex.norm_def, Complex.normSq_apply]
      congr 1
      field_simp
      linarith
    set z : Circle := ⟨_, hm⟩
    have hz1 : centre j + ρ * (z : ℂ).re = q.1 := by
      show centre j + ρ * ((q.1 - centre j) / ρ) = _
      rw [mul_div_cancel₀ _ hρ.ne']; ring
    have hz2 : ρ * (z : ℂ).im = q.2 := mul_div_cancel₀ _ hρ.ne'
    have hle : ρ ≤ lensTime G n j z := by
      by_contra h
      exact notMem_lens_of_boundary G n j.2 (lensTime_spec G n j z) (mem_lens_of_lt G n j.2
        (show (centre j + ρ * (z : ℂ).re, ρ * (z : ℂ).im) ∈ _ by rwa [hz1, hz2])
        (lensTime_mem G n j z).1 (not_le.1 h))
    have hT := sub_pos.2 (holeRadius_lt_lensTime G n j z)
    refine ⟨(Sum.inr (j, z), ⟨(ρ - √(holeSq G)) / (lensTime G n j z - √(holeSq G)),
      div_nonneg (sub_nonneg.2 hr0) hT.le, (div_le_one hT).2 (by linarith)⟩), ?_⟩
    show (centre j + _, _) = q
    have e : radialTime G n j z ⟨(ρ - √(holeSq G)) / (lensTime G n j z - √(holeSq G)),
        div_nonneg (sub_nonneg.2 hr0) hT.le, (div_le_one hT).2 (by linarith)⟩ = ρ := by
      simp only [radialTime]
      field_simp
      ring
    rw [e, hz1, hz2]
  · by_cases ha : q.1 ∈ Icc (-(3 / 4)) (spineEnd G n)
    · refine exists_planeFlow_of_vertical G n ha hd ?_
      by_contra h
      simp only [not_or, not_le] at h
      by_cases hj : ∃ j < G, |q.1 - centre j| ≤ 7 / 5
      · obtain ⟨j, hj, hjq⟩ := hj
        exact hl ⟨⟨j, hj⟩, hjq, h.2.le, (roof_eq_vault G n hj hjq) ▸ h.1.le⟩
      · push Not at hj
        rw [roof_eq_rail G n fun j hj' => (hj j hj').le] at h
        linarith [h.1, h.2]
    · simp only [Set.mem_Icc, not_and_or, not_le] at ha
      exact exists_planeFlow_of_beside G n hd ha

/-- **The sweep of the region onto the shadow of the spine.** -/
def planeSweep : PlanarSweep (Fibre G) {q | 0 ≤ sheetProfile G q} (core G n) where
  flow := planeFlow G n
  continuous_flow := continuous_planeFlow G n
  range_flow := range_planeFlow G n
  mem_core_iff := planeFlow_mem_core_iff G n
  flow_inj := planeFlow_inj G n

end SkeinStructure.GraphBasis

end
