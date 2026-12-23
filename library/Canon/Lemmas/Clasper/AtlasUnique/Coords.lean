/-
Coordinates around the pieces of a surface with an atlas of star charts, and the parts of the
plane over which the standard tubes lie.
-/
import Canon.Lemmas.Clasper.AtlasUnique.Shapes
import Canon.Lemmas.Clasper.TreeCount
import Canon.Lemmas.Clasper.DiskLeafRetract
import Canon.Lemmas.Clasper.ChartOpen

/-!
# Coordinates around the pieces of a surface with an atlas

A star chart is injective on its core, the part of its domain short of the middles of the bands,
and around each band there is a coordinate box in which the two symmetries of the band are linear.
In these coordinates it is said which points lie on which pieces of the surface, and over which
parts of the plane the standard tubes lie.

## Main definitions and results

* `Clasper.coreDomain`, `Clasper.piecePlane`, `Clasper.holePlane`: the core of a chart domain and
  the planar piece in it.
* `Clasper.bandBox`, `Clasper.bandSwap`, `Clasper.bandChart`: coordinates around a band.
* `Clasper.tubePlane`: the part of the plane over which the tubes at a constituent lie.
* `Clasper.IsAtlas.chart_eq_bandChart`, `Clasper.IsAtlas.chart_mem_piece_iff`,
  `Clasper.IsAtlas.chart_mem_edge_iff`: coincidences and incidences in these coordinates.
-/

open Set Function Filter Metric Complex Manifold
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace Clasper

variable {nl nd nn : ℕ}

/-! ### The cores of the chart domains -/

/-- The part of the domain of a star chart short of the middles of all bands. -/
def coreDomain (c : Fin nl ⊕ Fin nd ⊕ Fin nn) : Set (ℝ × ℂ) :=
  {p | p ∈ chartDomain c ∧ ∀ k, slotCoord k p.2 < 13 / 5}

/-- The core is open. -/
theorem isOpen_coreDomain (c : Fin nl ⊕ Fin nd ⊕ Fin nn) : IsOpen (coreDomain c) := by
  simp only [coreDomain, ofPred_and, ofPred_forall]
  exact (isOpen_chartDomain c).inter (isOpen_iInter_of_finite fun k =>
    isOpen_lt ((slotCoord k).continuous.comp continuous_snd) continuous_const)

/-- The core of a constituent lies in the domain of its chart. -/
theorem coreDomain_subset (c : Fin nl ⊕ Fin nd ⊕ Fin nn) : coreDomain c ⊆ chartDomain c :=
  fun _ hp => hp.1

/-- The piece of the plane at a constituent. -/
def piecePlane : Fin nl ⊕ Fin nd ⊕ Fin nn → Set ℂ :=
  Sum.elim (fun _ => discPlane \ ball 0 (1 / 2)) (fun _ => discPlane)

/-- The closed hole in the piece of the plane at a constituent. -/
def holePlane : Fin nl ⊕ Fin nd ⊕ Fin nn → Set ℂ :=
  Sum.elim (fun _ => closedBall 0 (1 / 2)) (fun _ => ∅)

/-- The standard piece is the piece of the plane at height `0`. -/
theorem mem_stdPiece_iff (c : Fin nl ⊕ Fin nd ⊕ Fin nn) (p : ℝ × ℂ) :
    p ∈ stdPiece c ↔ p.1 = 0 ∧ p.2 ∈ piecePlane c := by
  rcases c with l | d | v <;>
    simp [stdPiece, piecePlane, stdAnnulus, stdDisc, discPlane, slotCoord, and_assoc]

/-- The standard piece of a constituent lies in the standard disc. -/
theorem piecePlane_subset (c : Fin nl ⊕ Fin nd ⊕ Fin nn) : piecePlane c ⊆ discPlane := by
  rcases c with l | d | v
  · exact sdiff_subset
  all_goals exact subset_rfl

/-- The piece of the plane is compact. -/
theorem isCompact_piecePlane (c : Fin nl ⊕ Fin nd ⊕ Fin nn) : IsCompact (piecePlane c) := by
  rcases c with l | d | v
  · exact isCompact_discPlane.diff isOpen_ball
  all_goals exact isCompact_discPlane

/-- The interior of the piece of the plane is the interior of the disc without the hole. -/
theorem interior_piecePlane (c : Fin nl ⊕ Fin nd ⊕ Fin nn) :
    interior (piecePlane c) = interior discPlane \ holePlane c := by
  rcases c with l | d | v
  · simp only [piecePlane, holePlane, Sum.elim_inl, Set.sdiff_eq, interior_inter, interior_compl]
    rw [closure_ball _ (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  all_goals simp [piecePlane, holePlane]

/-- The hole of a constituent is closed in the plane. -/
theorem isClosed_holePlane (c : Fin nl ⊕ Fin nd ⊕ Fin nn) : IsClosed (holePlane c) := by
  rcases c with l | d | v
  · exact isClosed_closedBall
  all_goals exact isClosed_empty

/-- The hole of a constituent lies in the disc of radius `1/2`. -/
theorem holePlane_subset (c : Fin nl ⊕ Fin nd ⊕ Fin nn) : holePlane c ⊆ closedBall 0 (1 / 2) := by
  rcases c with l | d | v
  · exact subset_rfl
  all_goals exact empty_subset _

/-- The piece at height `0` lies in the core. -/
theorem mk_zero_mem_coreDomain {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {z : ℂ} (hz : z ∈ piecePlane c) :
    ((0 : ℝ), z) ∈ coreDomain c :=
  ⟨stdPiece_subset_chartDomain c ((mem_stdPiece_iff c _).2 ⟨rfl, hz⟩), fun k =>
    lt_of_le_of_lt ((piecePlane_subset c hz).2 k) (by norm_num)⟩

/-! ### Boxes around the bands -/

/-- The box around the band, centred at its middle. -/
def bandBox : Set (ℝ × ℂ) := {b | |b.1| < 1 ∧ |b.2.re| < 9 / 10 ∧ |b.2.im| < 11 / 5}

/-- The box is open. -/
theorem isOpen_bandBox : IsOpen bandBox :=
  (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
    ((isOpen_lt (continuous_abs.comp (continuous_re.comp continuous_snd)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (continuous_im.comp continuous_snd)) continuous_const))

/-- The shift from the middle of the band into the model of the star chart. -/
def bandShift (b : ℝ × ℂ) : ℝ × ℂ := (b.1, b.2 + 13 / 5)

/-- The two symmetries of the band about its middle. -/
def bandSwap (t : Bool) (b : ℝ × ℂ) : ℝ × ℂ := if t then (-b.1, -conj b.2) else (b.1, -b.2)

/-- In band coordinates the change between the two ends of an edge is the symmetry of the band. -/
theorem stdFlip_bandShift (t : Bool) (b : ℝ × ℂ) :
    stdFlip t (bandShift b) = bandShift (bandSwap t b) := by
  cases t <;> refine Prod.ext (by simp [stdFlip, bandShift, bandSwap]) ?_ <;>
    simp [stdFlip, bandShift, bandSwap, map_add, map_div₀, Complex.conj_ofNat] <;> ring

/-- A symmetry of the band reverses the coordinate along the band. -/
theorem bandSwap_re (t : Bool) (b : ℝ × ℂ) : (bandSwap t b).2.re = -b.2.re := by
  cases t <;> simp [bandSwap]

/-- A symmetry of the band keeps the box around it. -/
theorem bandSwap_mem_bandBox (t : Bool) {b : ℝ × ℂ} (hb : b ∈ bandBox) :
    bandSwap t b ∈ bandBox := by
  cases t <;> simpa [bandSwap, bandBox] using hb

/-- The passage from band coordinates to the standard model is smooth. -/
theorem contDiff_bandShift : ContDiff ℝ ∞ bandShift :=
  contDiff_fst.prodMk (contDiff_snd.add contDiff_const)

/-- The passage from band coordinates to the standard model is injective. -/
theorem bandShift_injective : Injective bandShift := fun a b h => by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext h1 (add_right_cancel h2)

/-- The box around the band corresponds to the box on which the charts at the two ends overlap. -/
theorem bandShift_mem_stdOverlap_iff (b : ℝ × ℂ) : bandShift b ∈ stdOverlap ↔ b ∈ bandBox := by
  simp only [bandShift, bandBox, stdOverlap, mem_ofPred_eq, abs_lt, add_re, add_im,
    show ((13 : ℂ) / 5) = ((13 / 5 : ℝ) : ℂ) by norm_num, ofReal_re, ofReal_im, add_zero]
  constructor <;> intro h <;> refine ⟨h.1, ?_⟩
  · exact ⟨⟨by linarith [h.2.1], by linarith [h.2.2.1]⟩, h.2.2.2⟩
  · exact ⟨by linarith [h.2.1.1], by linarith [h.2.1.2], h.2.2⟩

/-- The standard band in band coordinates. -/
theorem stdBand_eq_image : stdBand = bandShift '' {b | b.1 = 0 ∧ b.2 ∈ bandPlane} := by
  ext p
  simp only [stdBand, bandPlane, mem_image, mem_ofPred_eq, abs_le]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨(p.1, p.2 - 13 / 5), ⟨h1, ⟨by simp; linarith, by simp; linarith⟩, by simpa using h4⟩,
      Prod.ext rfl (by simp [bandShift])⟩
  · rintro ⟨b, ⟨h1, ⟨h2, h3⟩, h4⟩, rfl⟩
    exact ⟨h1, by simp [bandShift]; linarith, by simp [bandShift]; linarith,
      by simpa [bandShift] using h4⟩

/-- The band lies in the box around it. -/
theorem mem_bandBox_of_mem_bandPlane {z : ℂ} (hz : z ∈ bandPlane) : ((0 : ℝ), z) ∈ bandBox :=
  ⟨by simp, lt_of_le_of_lt hz.1 (by norm_num), lt_of_le_of_lt hz.2 (by norm_num)⟩

/-- The box around a band, rotated to its slot, lies in the chart domain. -/
theorem slotRot_bandShift_mem_chartDomain (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) {b : ℝ × ℂ}
    (hb : b ∈ bandBox) : slotRot (endSlot x) (bandShift b) ∈ chartDomain (endConstituent x) := by
  obtain ⟨h1, h2, h3, h4⟩ := (bandShift_mem_stdOverlap_iff b).2 hb
  have hs : bandShift b ∈ stdStrip := ⟨h1, by linarith, h3, h4⟩
  rcases x with l | d | ⟨v, k⟩
  · change slotRot 0 (bandShift b) ∈ leafDomain
    rw [slotRot_zero]
    exact ⟨Or.inr hs, by linarith [Complex.re_le_norm (bandShift b).2]⟩
  · change slotRot 0 (bandShift b) ∈ diskLeafDomain
    rw [slotRot_zero]
    exact Or.inr hs
  · exact Or.inr (mem_iUnion.2 ⟨k, mem_image_of_mem _ hs⟩)

/-- The coordinate towards a slot of a rotated point is the real part of the point. -/
theorem slotCoord_slotRot (k : Fin 3) (q : ℝ × ℂ) : slotCoord k (slotRot k q).2 = q.2.re :=
  slotCoord_mul_self k q.2

/-- The coordinate towards a slot of a point given in band coordinates. -/
theorem slotCoord_slotRot_bandShift (k : Fin 3) (b : ℝ × ℂ) :
    slotCoord k (slotRot k (bandShift b)).2 = b.2.re + 13 / 5 := by
  rw [slotCoord_slotRot]
  simp [bandShift]

/-- In the box around a band the coordinates towards the other slots are small. -/
theorem slotCoord_other_bandShift {j k : Fin 3} (hj : j ≠ k) {b : ℝ × ℂ} (hb : b ∈ bandBox) :
    slotCoord j (slotRot k (bandShift b)).2 < 11 / 10 := by
  have h := slotCoord_other k (b.2.re + 13 / 5) b.2.im hj
  have e : slotDir k * (((b.2.re + 13 / 5 : ℝ) : ℂ) + b.2.im * Complex.I) =
      (slotRot k (bandShift b)).2 := by
    show _ = slotDir k * (b.2 + 13 / 5)
    congr 1
    apply Complex.ext <;> simp
  rw [e] at h
  obtain ⟨-, h2⟩ := abs_le.1 h.le
  obtain ⟨hr, -⟩ := abs_lt.1 hb.2.1
  nlinarith [mul_le_mul sqrt_three_bounds.2.le hb.2.2.le (abs_nonneg b.2.im) (by norm_num)]

/-- Where a point in the box around a band lies in the core. -/
theorem slotRot_bandShift_mem_coreDomain_iff (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) {b : ℝ × ℂ}
    (hb : b ∈ bandBox) :
    slotRot (endSlot x) (bandShift b) ∈ coreDomain (endConstituent x) ↔ b.2.re < 0 := by
  refine ⟨fun h => ?_, fun h => ⟨slotRot_bandShift_mem_chartDomain x hb, fun j => ?_⟩⟩
  · have := h.2 (endSlot x)
    rw [slotCoord_slotRot_bandShift] at this
    linarith
  · rcases eq_or_ne j (endSlot x) with rfl | hj
    · rw [slotCoord_slotRot_bandShift]; linarith
    · linarith [slotCoord_other_bandShift hj hb]

/-! ### The parts of the plane under the tubes -/

/-- The ring over which the tube at slot `0` lies. -/
def ringPlane : Set ℂ := {z | 195 / 100 ≤ ‖z - 1‖ ∧ ‖z - 1‖ ≤ 205 / 100}

/-- The part of the two rings over the band, in the coordinates about its middle. -/
def bandRings : Set ℂ :=
  bandPlane ∩ ({z | z + 13 / 5 ∈ ringPlane} ∪ {z | -z + 13 / 5 ∈ ringPlane})

/-- The part of the plane over which the tubes at a constituent lie. -/
def tubePlane (c : Fin nl ⊕ Fin nd ⊕ Fin nn) : Set ℂ :=
  ⋃ x : {x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 // endConstituent x = c},
    (fun z => slotDir (endSlot x.1) * z) '' (ringPlane ∩ {z | z.re ≤ 2}) ∪
      (fun z => slotDir (endSlot x.1) * (z + 13 / 5)) '' bandRings

/-- The projection of a standard tube is compact. -/
theorem isCompact_ringPlane : IsCompact ringPlane := by
  refine (isCompact_closedBall (1 : ℂ) (205 / 100)).of_isClosed_subset ?_
    fun z hz => by simpa [dist_eq_norm] using hz.2
  exact (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
    (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)

/-- The part of the band under the tubes is compact. -/
theorem isCompact_bandRings : IsCompact bandRings :=
  isCompact_bandPlane.inter_right
    ((isCompact_ringPlane.isClosed.preimage (continuous_add_const _)).union
      (isCompact_ringPlane.isClosed.preimage (continuous_neg.add continuous_const)))

/-- The part of the plane under the tubes at a constituent is compact. -/
theorem isCompact_tubePlane (c : Fin nl ⊕ Fin nd ⊕ Fin nn) : IsCompact (tubePlane c) :=
  isCompact_iUnion fun _ =>
    ((isCompact_ringPlane.inter_right (isClosed_le continuous_re continuous_const)).image
      (continuous_const_mul _)).union
      (isCompact_bandRings.image (continuous_const.mul (continuous_add_const _)))

/-- The ring inside the disc, rotated to a slot. -/
theorem ring_inner_coords {z : ℂ} (hz : z ∈ ringPlane) (h2 : z.re ≤ 2) (k : Fin 3) :
    ‖slotDir k * z‖ ≤ 27 / 10 ∧ 95 / 100 ≤ ‖slotDir k * z‖ ∧
      slotCoord k (slotDir k * z) = z.re ∧
      (∀ j, j ≠ k → slotCoord j (slotDir k * z) ≤ 31 / 20) ∧ (z.re = 2 → |z.im| ≤ 19 / 10) := by
  obtain ⟨hl, hu⟩ := hz
  have hsq : (z.re - 1) ^ 2 + z.im ^ 2 ≤ (205 / 100) ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hu 2
    rw [Complex.sq_norm, normSq_apply] at this
    simp at this
    linarith
  rw [norm_mul, norm_slotDir, one_mul]
  refine ⟨?_, ?_, slotCoord_mul_self k z, fun j hj => ?_, fun h => ?_⟩
  · have : ‖z‖ ^ 2 ≤ (27 / 10) ^ 2 := by rw [Complex.sq_norm, normSq_apply]; nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) this
  · have := norm_sub_le z 1
    rw [norm_one] at this
    linarith
  · have h := slotCoord_other k z.re z.im hj
    rw [re_add_im] at h
    have hm : -((z.re - 1) / 2) + Real.sqrt 3 / 2 * |z.im| ≤ 205 / 100 := by
      refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
      have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
      nlinarith [sq_nonneg (Real.sqrt 3 * ((z.re - 1) / 2) + |z.im| / 2), sq_abs z.im,
        mul_comm (Real.sqrt 3) |z.im|]
    linarith [(abs_le.1 h.le).2]
  · exact abs_le_of_sq_le_sq (by nlinarith) (by norm_num)

/-- The part of the rings over the band meets the sides of the band in their middles only. -/
theorem bandRings_frontier {z : ℂ} (hz : z ∈ bandRings) (hfr : z ∈ frontier bandPlane) :
    |z.re| = 3 / 5 ∧ |z.im| ≤ 19 / 10 := by
  obtain ⟨⟨hre, him⟩, hring⟩ := hz
  obtain ⟨h1, h2⟩ := abs_le.1 hre
  have key : ∀ w : ℂ, |w.re| ≤ 3 / 5 → w + 13 / 5 ∈ ringPlane → w.im ^ 2 ≤ (18 / 10) ^ 2 := by
    intro w hw hw'
    have := pow_le_pow_left₀ (norm_nonneg _) hw'.2 2
    rw [Complex.sq_norm, normSq_apply] at this
    simp at this
    nlinarith [(abs_le.1 hw).1]
  have hsq : z.im ^ 2 ≤ (18 / 10) ^ 2 := by
    rcases hring with h | h
    · exact key z hre h
    · simpa using key (-z) (by simpa using hre) h
  have him' : |z.im| ≤ 19 / 10 := abs_le_of_sq_le_sq (by linarith) (by norm_num)
  rw [isCompact_bandPlane.isClosed.frontier_eq, interior_bandPlane] at hfr
  exact ⟨le_antisymm hre (not_lt.1 fun h => hfr.2 ⟨h, by linarith⟩), him'⟩

/-- A point of the standard tube lies over the part of the plane under the tubes. -/
theorem stdTube_mem_tubePlane (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (t : ℝ) {w : ℂ}
    (hw : ‖w‖ ≤ 1) :
    |(slotRot (endSlot x) (stdTube (t, w))).1| ≤ 3 / 10 ∧
      (slotRot (endSlot x) (stdTube (t, w))).2 ∈ tubePlane (endConstituent x) := by
  obtain ⟨a1, a2, a3⟩ := stdTube_coords t w
  obtain ⟨r1, r2⟩ := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  obtain ⟨i1, i2⟩ := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  have hring : (stdTube (t, w)).2 ∈ ringPlane := by
    have h : ‖(stdTube (t, w)).2 - 1‖ = 2 + w.re / 20 := by
      simp only [stdTube, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_nonneg (by linarith)
    exact ⟨by rw [h]; linarith, by rw [h]; linarith⟩
  refine ⟨?_, ?_⟩
  · change |(stdTube (t, w)).1| ≤ 3 / 10
    rw [a1, abs_le]
    constructor <;> linarith [Real.neg_one_le_sin (3 * t), Real.sin_le_one (3 * t)]
  refine mem_iUnion.2 ⟨⟨x, rfl⟩, ?_⟩
  rcases le_or_gt (stdTube (t, w)).2.re 2 with h | h
  · exact Or.inl ⟨_, ⟨hring, h⟩, rfl⟩
  · refine Or.inr ⟨(stdTube (t, w)).2 - 13 / 5, ⟨?_, Or.inl (by simpa using hring)⟩, by
      simp [slotRot]⟩
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hring.2 2
    rw [Complex.sq_norm, normSq_apply] at hsq
    simp only [sub_re, sub_im, one_re, one_im, sub_zero] at hsq
    refine ⟨abs_le.2 ⟨?_, ?_⟩, ?_⟩
    · simp; linarith
    · simp
      have : (stdTube (t, w)).2.re - 1 ≤ 205 / 100 :=
        (abs_le_of_sq_le_sq' (by nlinarith [mul_self_nonneg (stdTube (t, w)).2.im])
          (by norm_num)).2
      linarith
    · simpa using abs_le_of_sq_le_sq (show (stdTube (t, w)).2.im ^ 2 ≤ (21 / 10) ^ 2 by nlinarith)
        (by norm_num)

/-! ### Coincidences in an atlas -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}
  {ne : ℕ} {leaf : Fin nl → Set M}
  {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- The star chart at a place, read in the box around its band. -/
def bandChart (χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (b : ℝ × ℂ) : M :=
  χ (endConstituent x) (slotRot (endSlot x) (bandShift b))

/-- The piece of a constituent. -/
def atlasPiece (leaf : Fin nl → Set M) (diskLeaf : Fin nd → Set M) (node : Fin nn → Set M) :
    Fin nl ⊕ Fin nd ⊕ Fin nn → Set M :=
  Sum.elim leaf (Sum.elim diskLeaf node)

variable (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)

include h

/-- A piece of the surface is the image of the standard piece under its chart. -/
theorem IsAtlas.piece_eq (c : Fin nl ⊕ Fin nd ⊕ Fin nn) :
    atlasPiece leaf diskLeaf node c = χ c '' stdPiece c := by
  rcases c with l | d | v
  · exact h.2.2.1 l
  · exact h.2.2.2.1 d
  · exact h.2.2.2.2.1 v

/-- The two descriptions of the box around a band agree. -/
theorem IsAtlas.bandChart_bandSwap {x y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} (hne : x ≠ y)
    (hxy : (ends x).1 = (ends y).1) {b : ℝ × ℂ} (hb : b ∈ bandBox) :
    bandChart χ x b = bandChart χ y (bandSwap (twist (ends x).1) b) := by
  refine (h.2.2.2.2.2.2.1 _ _ _ _ (slotRot_bandShift_mem_chartDomain x hb)
    (slotRot_bandShift_mem_chartDomain y (bandSwap_mem_bandBox _ hb))).2
    (Or.inr ⟨x, y, hne, hxy, rfl, rfl, bandShift b, (bandShift_mem_stdOverlap_iff b).2 hb, rfl, ?_⟩)
  rw [stdFlip_bandShift]

/-- **Coincidences with the box around a band.** -/
theorem IsAtlas.chart_eq_bandChart (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) {b : ℝ × ℂ}
    (hb : b ∈ bandBox) {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {p : ℝ × ℂ} (hp : p ∈ chartDomain c)
    (he : χ c p = bandChart χ x b) :
    (c = endConstituent x ∧ p = slotRot (endSlot x) (bandShift b)) ∨
      ∃ y, y ≠ x ∧ (ends y).1 = (ends x).1 ∧ endConstituent y = c ∧
        p = slotRot (endSlot y) (bandShift (bandSwap (twist (ends x).1) b)) := by
  rcases (h.2.2.2.2.2.2.1 _ _ _ _ (slotRot_bandShift_mem_chartDomain x hb) hp).1 he.symm with
    ⟨hc, hp'⟩ | ⟨x', y, hne, hedge, hcx, hcy, q, hq, e1, e2⟩
  · exact Or.inl ⟨hc.symm, hp'.symm⟩
  · have hk : endSlot x = endSlot x' :=
      slot_eq_of_slotRot_eq ((bandShift_mem_stdOverlap_iff b).2 hb) hq e1
    obtain rfl : x' = x := eq_of_endConstituent_eq_of_endSlot_eq hcx hk.symm
    obtain rfl : bandShift b = q := slotRot_injective _ e1
    exact Or.inr ⟨y, hne.symm, hedge.symm, hcy, e2.trans (by rw [stdFlip_bandShift])⟩

/-- Coincidences between the boxes around two bands. -/
theorem IsAtlas.bandChart_eq_bandChart {x x' : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} {b b' : ℝ × ℂ}
    (hb : b ∈ bandBox) (hb' : b' ∈ bandBox) (he : bandChart χ x' b' = bandChart χ x b) :
    (x' = x ∧ b' = b) ∨
      (x' ≠ x ∧ (ends x').1 = (ends x).1 ∧ b' = bandSwap (twist (ends x).1) b) := by
  have h1 := (bandShift_mem_stdOverlap_iff b').2 hb'
  rcases h.chart_eq_bandChart x hb (slotRot_bandShift_mem_chartDomain x' hb') he with
    ⟨hc, hp⟩ | ⟨y, hyx, hedge, hc, hp⟩
  · have hk := slot_eq_of_slotRot_eq h1 ((bandShift_mem_stdOverlap_iff b).2 hb) hp
    obtain rfl := eq_of_endConstituent_eq_of_endSlot_eq hc hk
    exact Or.inl ⟨rfl, bandShift_injective (slotRot_injective _ hp)⟩
  · have hk := slot_eq_of_slotRot_eq h1
      ((bandShift_mem_stdOverlap_iff _).2 (bandSwap_mem_bandBox _ hb)) hp
    obtain rfl := eq_of_endConstituent_eq_of_endSlot_eq hc.symm hk
    exact Or.inr ⟨hyx, hedge, bandShift_injective (slotRot_injective _ hp)⟩

/-- The chart of a band is injective on the box around the band. -/
theorem IsAtlas.injOn_bandChart (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    InjOn (bandChart χ x) bandBox := fun _ hb _ hb' he =>
  ((h.bandChart_eq_bandChart hb' hb he).resolve_right fun h' => h'.1 rfl).2

/-- Two points of cores have the same image only if they are the same point. -/
theorem IsAtlas.core_eq {c c' : Fin nl ⊕ Fin nd ⊕ Fin nn} {p p' : ℝ × ℂ} (hp : p ∈ coreDomain c)
    (hp' : p' ∈ coreDomain c') (he : χ c p = χ c' p') : c = c' ∧ p = p' := by
  rcases (h.2.2.2.2.2.2.1 _ _ _ _ hp.1 hp'.1).1 he with h1 | ⟨x, y, -, -, -, -, q, -, rfl, rfl⟩
  · exact h1
  · exfalso
    have h1 := hp.2 (endSlot x)
    have h2 := hp'.2 (endSlot y)
    rw [slotCoord_slotRot] at h1 h2
    rw [re_snd_stdFlip] at h2
    linarith

/-- A star chart is injective on the core of its domain. -/
theorem IsAtlas.injOn_coreDomain (c : Fin nl ⊕ Fin nd ⊕ Fin nn) : InjOn (χ c) (coreDomain c) :=
  fun _ hp _ hp' he => (h.core_eq hp hp' he).2

/-- A point of a core lies on a piece only at height `0` over its own piece. -/
theorem IsAtlas.chart_mem_piece_iff {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {p : ℝ × ℂ}
    (hp : p ∈ coreDomain c) (c' : Fin nl ⊕ Fin nd ⊕ Fin nn) :
    χ c p ∈ atlasPiece leaf diskLeaf node c' ↔ c' = c ∧ p.1 = 0 ∧ p.2 ∈ piecePlane c := by
  rw [h.piece_eq]
  constructor
  · rintro ⟨p', hp', he⟩
    obtain ⟨h1, h2⟩ := (mem_stdPiece_iff c' p').1 hp'
    have hp'' : p' ∈ coreDomain c' := by
      obtain ⟨a, z⟩ := p'
      simp only at h1
      subst h1
      exact mk_zero_mem_coreDomain h2
    obtain ⟨rfl, rfl⟩ := h.core_eq hp'' hp he
    exact ⟨rfl, h1, h2⟩
  · rintro ⟨rfl, h1, h2⟩
    exact ⟨p, (mem_stdPiece_iff _ p).2 ⟨h1, h2⟩, rfl⟩

/-- An edge is the image of the band in band coordinates at either of its ends. -/
theorem IsAtlas.edge_eq (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    edge (ends x).1 = bandChart χ x '' {b | b.1 = 0 ∧ b.2 ∈ bandPlane} := by
  rw [h.2.2.2.2.2.1 x, stdBand_eq_image, image_image, image_image]
  rfl

/-- A point of a chart domain lies on an edge only in the band of the edge at a slot. -/
theorem IsAtlas.chart_mem_edge_iff {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {p : ℝ × ℂ}
    (hp : p ∈ chartDomain c) (e : Fin ne) :
    χ c p ∈ edge e ↔ ∃ x, endConstituent x = c ∧ (ends x).1 = e ∧
      ∃ z ∈ bandPlane, p = slotRot (endSlot x) (bandShift (0, z)) := by
  constructor
  · intro hmem
    have hx : (ends (ends.symm (e, false))).1 = e := by rw [Equiv.apply_symm_apply]
    revert hx
    generalize ends.symm (e, false) = x
    intro hx
    rw [← hx, h.edge_eq x] at hmem
    obtain ⟨⟨a, z⟩, ⟨ha, hz⟩, he⟩ := hmem
    simp only at ha hz
    subst ha
    rcases h.chart_eq_bandChart x (mem_bandBox_of_mem_bandPlane hz) hp he.symm with
      ⟨rfl, hp'⟩ | ⟨y, -, hy, hc, hp'⟩
    · exact ⟨x, rfl, hx, z, hz, hp'⟩
    · refine ⟨y, hc, hy.trans hx, (bandSwap (twist (ends x).1) (0, z)).2, ?_, ?_⟩
      · cases twist (ends x).1 <;> simpa [bandSwap, bandPlane] using hz
      · rw [hp']
        congr 2
        refine Prod.ext ?_ rfl
        cases twist (ends x).1 <;> simp [bandSwap]
  · rintro ⟨x, rfl, rfl, z, hz, rfl⟩
    rw [h.edge_eq x]
    exact ⟨(0, z), ⟨rfl, hz⟩, rfl⟩

end Clasper
