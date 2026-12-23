/-
The ball of a pillow inserted on a face.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.System
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.Flatten

/-!
# The pillow ball

One compact set of space carries two systems.  The first is one positive tetrahedron, whose face
opposite its second vertex is lifted over the plane of height `0`.  The second has the same three
other faces, and on the face in question two flattened tetrahedra, mirror images in that plane,
glued along their three faces through the last vertex.  The free faces of the two systems are
equal.

## Main definitions

* `DefectTQFT.Pillow.space`: the set.
* `DefectTQFT.Pillow.plain`, `DefectTQFT.Pillow.split`: the two systems.
-/

open Set Function RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.Pillow

open Flatten

/-! ### The profile of the vertical -/

/-- The height of the top of the pillow, as a part of the flattened height. -/
def thin : ℝ :=
  1 / 4096

/-- The weight that restores the vertical from `u = 1` downwards, keeping it up to `u = 1 / 2`. -/
def restore (u : ℝ) : ℝ :=
  Real.smoothTransition (2 * u - 1)

/-- A vertical over a point where the pillow has the height `g`, moved at its top up or down to
`± thin * g` with the slope `thin`, and fixed from the depth `g / 256` on. -/
def lift (up : Bool) (g w : ℝ) : ℝ :=
  (1 - restore (-256 * w / g)) * (outward up * thin * g + thin * w) +
    restore (-256 * w / g) * w

theorem lift_zero (up : Bool) (g : ℝ) : lift up g 0 = outward up * thin * g := by
  simp [lift, restore, Real.smoothTransition.zero_of_nonpos]

theorem lift_of_le (up : Bool) {g w : ℝ} (hg : 0 < g) (hw : 256 * w ≤ -g) : lift up g w = w := by
  rw [lift, restore, Real.smoothTransition.one_of_one_le]
  · ring
  · rw [le_sub_iff_add_le]
    have : 1 ≤ -256 * w / g := (le_div_iff₀ hg).2 (by linarith)
    linarith

theorem lift_of_ge (up : Bool) {g w : ℝ} (hg : 0 < g) (hw : -g ≤ 512 * w) :
    lift up g w = outward up * thin * g + thin * w := by
  rw [lift, restore, Real.smoothTransition.zero_of_nonpos]
  · ring
  · have : -256 * w / g ≤ 1 / 2 := (div_le_iff₀ hg).2 (by linarith)
    linarith

theorem abs_lift_le (up : Bool) {g : ℝ} (hg : 0 ≤ g) (w : ℝ) :
    |lift up g w| ≤ thin * g + |w| := by
  have h0 := Real.smoothTransition.nonneg (2 * (-256 * w / g) - 1)
  have h1 := Real.smoothTransition.le_one (2 * (-256 * w / g) - 1)
  have hw : -|w| ≤ w ∧ w ≤ |w| := ⟨neg_abs_le w, le_abs_self w⟩
  cases up <;> simp only [lift, restore, outward, thin, Bool.false_eq_true, if_true, if_false] <;>
    rw [abs_le] <;> constructor <;> nlinarith

theorem strictMonoOn_lift (up : Bool) {g : ℝ} (hg : 0 < g) :
    StrictMonoOn (lift up g) (Iic 0) := by
  intro w hw w' hw' h
  have hu : -256 * w' / g < -256 * w / g := div_lt_div_of_pos_right (by linarith) hg
  have ht : restore (-256 * w' / g) ≤ restore (-256 * w / g) :=
    Real.smoothTransition.monotone (by linarith)
  have h0' := Real.smoothTransition.nonneg (2 * (-256 * w' / g) - 1)
  have h1' := Real.smoothTransition.le_one (2 * (-256 * w' / g) - 1)
  rcases (Real.smoothTransition.nonneg (2 * (-256 * w / g) - 1)).eq_or_lt with e | e
  · have e' : restore (-256 * w / g) = 0 := e.symm
    have e'' : restore (-256 * w' / g) = 0 := le_antisymm (e' ▸ ht) h0'
    simp only [lift, e', e'', thin]
    linarith
  · have hu' : 1 / 2 < -256 * w / g := by
      by_contra hle
      rw [Real.smoothTransition.zero_of_nonpos (by linarith [not_lt.1 hle])] at e
      exact lt_irrefl _ e
    rw [lt_div_iff₀ hg] at hu'
    have ha : 0 ≤ outward up * thin * g + thin * w - w := by
      cases up <;> simp only [outward, thin, Bool.false_eq_true, if_true, if_false] <;> linarith
    have hb : 0 < (1 - restore (-256 * w' / g)) * (thin * (w' - w)) +
        restore (-256 * w' / g) * (w' - w) := by
      rcases h0'.eq_or_lt with k | k
      · rw [show restore (-256 * w' / g) = 0 from k.symm]
        simp only [thin]
        linarith
      · exact add_pos_of_nonneg_of_pos
          (mul_nonneg (by unfold restore; linarith)
            (by simp only [thin]; linarith)) (mul_pos k (by linarith))
    have := mul_nonneg (sub_nonneg.2 ht) ha
    simp only [lift]
    nlinarith

/-! ### The cells -/

/-- The point of the face opposite the second vertex below a point, as a point over the plane. -/
def faceBelow (b : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![b 0 + b 1 / 3, b 2 + b 1 / 3, b 3 + b 1 / 3, 0]

/-- The cell of the tetrahedron below the plane, with its upper face moved up or down. -/
def baseCell (up : Bool) (b : Fin 4 → ℝ) : ℝ × ℝ × ℝ :=
  ((ground (faceBelow b)).1, (ground (faceBelow b)).2,
    lift up (height (faceBelow b)) (-b 1 / 3))

/-- A cell of the pillow, above or below the plane. -/
def pillowCell (up : Bool) (b : Fin 4 → ℝ) : ℝ × ℝ × ℝ :=
  ((ground b).1, (ground b).2, outward up * thin * height b)

variable {b : Fin 4 → ℝ}

theorem faceBelow_mem (hb : b ∈ stdSimplex ℝ (Fin 4)) : faceBelow b ∈ stdSimplex ℝ (Fin 4) := by
  refine ⟨fun i => ?_, ?_⟩
  · have := hb.1
    fin_cases i <;> simp [faceBelow] <;> linarith [this 0, this 1, this 2, this 3]
  · have := hb.2
    simp [Fin.sum_univ_four, faceBelow] at this ⊢
    linarith

theorem faceBelow_last (b : Fin 4 → ℝ) : faceBelow b (Fin.last 3) = 0 :=
  rfl

theorem third_le_least (hb : b ∈ stdSimplex ℝ (Fin 4)) : b 1 / 3 ≤ least (face (faceBelow b)) := by
  simp only [least, face, Function.comp_apply, faceBelow]
  refine le_min ?_ (le_min ?_ ?_) <;> simp <;> linarith [hb.1 0, hb.1 2, hb.1 3]

theorem least_face_le_height (hb : b ∈ stdSimplex ℝ (Fin 4)) : least (face b) ≤ height b := by
  have h : ∀ i, 0 ≤ excess (face b) i := fun i => (least_excess _).ge.trans (least_le _ i)
  have := mul_nonneg (footWeight_mem (least (face b))).1 (add_nonneg (h 0) (h 2))
  simp only [height, Flatten.level]
  linarith

theorem height_le_mul (hb : b ∈ stdSimplex ℝ (Fin 4)) : height b ≤ 101 * least (face b) := by
  have hm := least_face_nonneg hb
  simp only [height, Flatten.level]
  rcases le_or_gt (least (face b)) (1 / 200) with h | h
  · rw [footWeight_eq_zero h]
    linarith
  · have hs := hb.2
    simp only [Fin.sum_univ_four] at hs
    have he : (excess (face b) 0 + excess (face b) 2) / 2 ≤ 1 / 2 := by
      simp only [excess, face, Function.comp_apply]
      change (b 0 - least (face b) + (b 2 - least (face b))) / 2 ≤ 1 / 2
      linarith [hb.1 1, hb.1 3]
    have hc : ∀ i, 0 ≤ excess (face b) i := fun i => (least_excess _).ge.trans (least_le _ i)
    have := mul_le_mul (footWeight_mem (least (face b))).2 he
      (by linarith [hc 0, hc 2]) zero_le_one
    linarith

theorem height_nonneg (hb : b ∈ stdSimplex ℝ (Fin 4)) : 0 ≤ height b :=
  (least_face_nonneg hb).trans (least_face_le_height hb)

theorem height_eq_zero_iff (hb : b ∈ stdSimplex ℝ (Fin 4)) :
    height b = 0 ↔ least (face b) = 0 :=
  ⟨fun h => le_antisymm (h ▸ least_face_le_height hb) (least_face_nonneg hb),
    fun h => le_antisymm (by simpa [h] using height_le_mul hb) (height_nonneg hb)⟩

theorem height_pos (hb : b ∈ stdSimplex ℝ (Fin 4)) (hm : 0 < least (face b)) : 0 < height b :=
  hm.trans_le (least_face_le_height hb)

theorem baseCell_top (up : Bool) (h : b 1 = 0) :
    baseCell up b = pillowCell up (faceBelow b) := by
  simp [baseCell, pillowCell, h, lift_zero]

/-- At the bottom of the vertical the two cells agree. -/
theorem lift_neg_least (up : Bool) (hb : b ∈ stdSimplex ℝ (Fin 4)) :
    lift up (height b) (-least (face b)) = -least (face b) := by
  rcases (height_nonneg hb).eq_or_lt with h | h
  · rw [← h, (height_eq_zero_iff hb).1 h.symm]
    simp [lift]
  · exact lift_of_le up h (by linarith [height_le_mul hb, least_face_nonneg hb])

theorem continuous_face_comp {X : Type*} [TopologicalSpace X] {f : X → Fin 4 → ℝ}
    (hf : Continuous f) : Continuous fun x => least (face (f x)) := by
  refine continuous_least.comp (continuous_pi fun i => ?_)
  exact (continuous_apply _).comp hf

theorem continuous_faceBelow : Continuous faceBelow := by
  unfold faceBelow
  fun_prop

theorem continuousOn_baseCell (up : Bool) :
    ContinuousOn (baseCell up) (stdSimplex ℝ (Fin 4)) := by
  have hG : Continuous fun b => height (faceBelow b) :=
    continuous_height.comp continuous_faceBelow
  have hP : Continuous fun b => ground (faceBelow b) :=
    continuous_ground.comp continuous_faceBelow
  refine hP.fst.continuousOn.prodMk (hP.snd.continuousOn.prodMk fun b hb => ?_)
  rcases (height_nonneg (faceBelow_mem hb)).eq_or_lt with h | h
  · have hb1 : b 1 = 0 := le_antisymm (by
      have := third_le_least hb
      rw [(height_eq_zero_iff (faceBelow_mem hb)).1 h.symm] at this
      linarith) (hb.1 1)
    rw [ContinuousWithinAt, ← h, hb1, neg_zero, zero_div, lift_zero, mul_zero]
    refine squeeze_zero_norm' (a := fun b => thin * height (faceBelow b) + |-b 1 / 3|) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with b hb
      exact abs_lift_le up (height_nonneg (faceBelow_mem hb)) _
    · have : Continuous fun b : Fin 4 → ℝ => thin * height (faceBelow b) + |-b 1 / 3| := by
        fun_prop
      have := (this.tendsto b).mono_left (nhdsWithin_le_nhds (s := stdSimplex ℝ (Fin 4)))
      simpa [← h, hb1] using this
  · have hw : Continuous fun b : Fin 4 → ℝ => -b 1 / 3 := by fun_prop
    have hu : ContinuousAt (fun b : Fin 4 → ℝ =>
        restore (-256 * (-b 1 / 3) / height (faceBelow b))) b :=
      Real.smoothTransition.continuous.continuousAt.comp
        ((((continuous_const.mul hw).continuousAt.div hG.continuousAt h.ne').const_mul 2).sub
          continuousAt_const)
    exact (((continuousAt_const.sub hu).mul ((continuous_const.mul hG).add
      (continuous_const.mul hw)).continuousAt).add (hu.mul hw.continuousAt)).continuousWithinAt

theorem continuous_pillowCell (up : Bool) : Continuous (pillowCell up) :=
  continuous_ground.fst.prodMk
    (continuous_ground.snd.prodMk (continuous_const.mul continuous_height))

/-! ### The set -/

/-- The face over the plane of the pillow. -/
def topFace : Set (Fin 4 → ℝ) :=
  stdSimplex ℝ (Fin 4) ∩ {b | b (Fin.last 3) = 0}

/-- The triangle. -/
def triangle : Set (ℝ × ℝ) :=
  {p | ∑ i, planeExcess p i ≤ 1}

/-- The point of the top face over a point of the triangle. -/
def topPoint (p : ℝ × ℝ) : Fin 4 → ℝ :=
  invFunOn ground topFace p

/-- The set of the two systems. -/
def space : Set (ℝ × ℝ × ℝ) :=
  baseCell true '' stdSimplex ℝ (Fin 4)

theorem isCompact_space : IsCompact space :=
  (isCompact_stdSimplex _ _).image_of_continuousOn (continuousOn_baseCell true)

theorem isCompact_topFace : IsCompact topFace :=
  (isCompact_stdSimplex _ _).inter_right (isClosed_eq (continuous_apply _) continuous_const)

theorem mapsTo_ground : MapsTo ground (stdSimplex ℝ (Fin 4)) triangle := fun b hb => by
  have h := (strictMonoOn_fibreMass (least_planeExcess (ground b))).monotoneOn self_mem_Ici
    (least_face_nonneg hb) (least_face_nonneg hb)
  rw [fibreMass_zero (least_planeExcess _), fibreMass_ground hb] at h
  show ∑ i, planeExcess (ground b) i ≤ 1
  linarith [hb.1 (Fin.last 3)]

theorem injOn_ground_topFace : InjOn ground topFace := fun _ h _ h' e =>
  eq_of_ground_eq_of_last_eq_zero h.1 h'.1 h.2 h'.2 e

theorem topPoint_spec {p : ℝ × ℝ} (hp : p ∈ triangle) :
    topPoint p ∈ topFace ∧ ground (topPoint p) = p := by
  obtain ⟨t, ht, ht3, e⟩ := exists_ground_eq hp
  exact ⟨invFunOn_mem ⟨t, ⟨ht, ht3⟩, e⟩, invFunOn_eq ⟨t, ⟨ht, ht3⟩, e⟩⟩

theorem topPoint_ground {t : Fin 4 → ℝ} (ht : t ∈ topFace) : topPoint (ground t) = t :=
  injOn_ground_topFace.leftInvOn_invFunOn ht

theorem continuousOn_topPoint : ContinuousOn topPoint triangle := by
  refine continuousOn_iff_isClosed.2 fun S hS => ⟨ground '' (topFace ∩ S),
    ((isCompact_topFace.inter_right hS).image continuous_ground).isClosed, ?_⟩
  ext p
  constructor
  · rintro ⟨hS', hp⟩
    exact ⟨⟨topPoint p, ⟨(topPoint_spec hp).1, hS'⟩, (topPoint_spec hp).2⟩, hp⟩
  · rintro ⟨⟨t, ⟨ht, htS⟩, rfl⟩, hp⟩
    exact ⟨by rwa [mem_preimage, topPoint_ground ht], hp⟩

theorem topPoint_ground_faceBelow (hb : b ∈ stdSimplex ℝ (Fin 4)) :
    topPoint (ground (faceBelow b)) = faceBelow b :=
  topPoint_ground ⟨faceBelow_mem hb, faceBelow_last b⟩

/-- The top of the pillow over a point. -/
def roof (p : ℝ × ℝ) : ℝ :=
  thin * height (topPoint p)

/-- The depth of the set under a point. -/
def floor (p : ℝ × ℝ) : ℝ :=
  -least (face (topPoint p))

theorem baseCell_bounds (up : Bool) (hb : b ∈ stdSimplex ℝ (Fin 4)) :
    ((baseCell up b).1, (baseCell up b).2.1) ∈ triangle ∧
      (baseCell up b).2.2 ∈ Icc (floor ((baseCell up b).1, (baseCell up b).2.1))
        (outward up * roof ((baseCell up b).1, (baseCell up b).2.1)) := by
  have ht := faceBelow_mem hb
  refine ⟨mapsTo_ground ht, ?_⟩
  show lift up _ _ ∈ Icc (floor (ground (faceBelow b))) (_ * roof (ground (faceBelow b)))
  rw [floor, roof, topPoint_ground_faceBelow hb]
  rcases (height_nonneg ht).eq_or_lt with h | h
  · have hm := (height_eq_zero_iff ht).1 h.symm
    have hb1 : b 1 = 0 := le_antisymm (by linarith [third_le_least hb]) (hb.1 1)
    simp [← h, hm, hb1, lift_zero]
  · have h1 := third_le_least hb
    have hm := (strictMonoOn_lift up h).monotoneOn
    constructor
    · rw [← lift_neg_least up ht]
      exact hm (by simpa using least_face_nonneg ht) (by simpa using by linarith [hb.1 1])
        (by linarith)
    · rw [← mul_assoc, ← lift_zero up]
      exact hm (by simpa using by linarith [hb.1 1]) self_mem_Iic (by linarith [hb.1 1])

theorem exists_baseCell_eq (up : Bool) {p : ℝ × ℝ} (hp : p ∈ triangle) {w : ℝ}
    (hw : w ∈ Icc (floor p) (outward up * roof p)) :
    ∃ b ∈ stdSimplex ℝ (Fin 4), baseCell up b = (p.1, p.2, w) := by
  obtain ⟨⟨ht, ht3⟩, hg⟩ := topPoint_spec hp
  set t := topPoint p with e
  have hm := least_face_nonneg ht
  have hle := fun i => least_le (face t) i
  let point : ℝ → Fin 4 → ℝ := fun w => ![t 0 + w, -3 * w, t 1 + w, t 2 + w]
  have hmem : ∀ w ∈ Icc (-least (face t)) 0, point w ∈ stdSimplex ℝ (Fin 4) := fun w hw => by
    have hs := ht.2
    simp only [Fin.sum_univ_four, show t 3 = 0 from ht3] at hs
    refine ⟨fun i => ?_, by simp [Fin.sum_univ_four, point]; linarith⟩
    have h0 : least (face t) ≤ t 0 := hle 0
    have h1 : least (face t) ≤ t 1 := hle 1
    have h2 : least (face t) ≤ t 2 := hle 2
    fin_cases i <;> simp [point] <;> linarith [hw.1, hw.2]
  have hbelow : ∀ w, faceBelow (point w) = t := fun w => by
    funext i
    fin_cases i <;> simp [faceBelow, point] <;> [ring; ring; ring; exact ht3.symm]
  have hz : ∀ w ∈ Icc (-least (face t)) 0,
      baseCell up (point w) = (p.1, p.2, lift up (height t) w) := fun w _ => by
    simp only [baseCell, hbelow, hg]
    simp [point]
  have hc : ContinuousOn (fun w => (baseCell up (point w)).2.2) (Icc (-least (face t)) 0) := by
    refine ((continuous_snd.comp continuous_snd).comp_continuousOn
      ((continuousOn_baseCell up).comp ?_ hmem))
    exact (Continuous.continuousOn (by simp only [point]; fun_prop))
  obtain ⟨v, hv, he⟩ := intermediate_value_Icc (by linarith) hc (show w ∈ Icc _ _ by
    rw [hz _ (left_mem_Icc.2 (by linarith)), hz _ (right_mem_Icc.2 (by linarith))]
    simpa [lift_neg_least up ht, lift_zero, floor, roof, ← e, mul_assoc] using hw)
  exact ⟨point v, hmem v hv, by
    simp only [hz v hv] at he
    rw [hz v hv, he]⟩

theorem mem_space_iff {x : ℝ × ℝ × ℝ} :
    x ∈ space ↔ (x.1, x.2.1) ∈ triangle ∧
      x.2.2 ∈ Icc (floor (x.1, x.2.1)) (roof (x.1, x.2.1)) := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    simpa [outward] using baseCell_bounds true hb
  · rintro ⟨hp, hw⟩
    obtain ⟨b, hb, e⟩ := exists_baseCell_eq true hp (by simpa [outward] using hw)
    exact ⟨b, hb, e⟩

theorem roof_nonneg {p : ℝ × ℝ} (hp : p ∈ triangle) : 0 ≤ roof p :=
  mul_nonneg (by norm_num [thin]) (height_nonneg (topPoint_spec hp).1.1)

theorem floor_le {p : ℝ × ℝ} (hp : p ∈ triangle) : floor p ≤ -roof p := by
  have ht := (topPoint_spec hp).1.1
  simp only [floor, roof, thin]
  linarith [height_le_mul ht, least_face_nonneg ht]

theorem baseCell_mem (up : Bool) (hb : b ∈ stdSimplex ℝ (Fin 4)) : baseCell up b ∈ space := by
  obtain ⟨hp, hw⟩ := baseCell_bounds up hb
  refine mem_space_iff.2 ⟨hp, hw.1, hw.2.trans ?_⟩
  have := roof_nonneg hp
  cases up <;> simp [outward] <;> linarith

theorem height_le_top (hb : b ∈ stdSimplex ℝ (Fin 4)) :
    height b ≤ height (topPoint (ground b)) ∧
      (height b = height (topPoint (ground b)) ↔ b (Fin.last 3) = 0) := by
  obtain ⟨⟨ht, ht3⟩, hg⟩ := topPoint_spec (mapsTo_ground hb)
  have hmass := fibreMass_ground ht
  rw [hg, ht3, sub_zero] at hmass
  have hle : least (face b) ≤ least (face (topPoint (ground b))) := by
    refine ((strictMonoOn_fibreMass (least_planeExcess (ground b))).le_iff_le
      (least_face_nonneg hb) (least_face_nonneg ht)).1 ?_
    rw [hmass, fibreMass_ground hb]
    linarith [hb.1 (Fin.last 3)]
  constructor
  · rw [← fibreLevel_ground hb, ← fibreLevel_ground ht, hg]
    exact (strictMonoOn_fibreLevel (least_planeExcess _)).monotoneOn (least_face_nonneg hb)
      (least_face_nonneg ht) hle
  · constructor
    · intro e
      rw [eq_of_height_eq_of_ground_eq hb ht e hg.symm]
      exact ht3
    · intro h
      rw [topPoint_ground ⟨hb, h⟩]

theorem pillowCell_mem (up : Bool) (hb : b ∈ stdSimplex ℝ (Fin 4)) : pillowCell up b ∈ space := by
  have hp := mapsTo_ground hb
  have h1 := mul_le_mul_of_nonneg_left (height_le_top hb).1 (show 0 ≤ thin by norm_num [thin])
  have h0 : 0 ≤ thin * height b := mul_nonneg (by norm_num [thin]) (height_nonneg hb)
  refine mem_space_iff.2 ⟨hp, ?_⟩
  have h2 := floor_le hp
  have h3 := roof_nonneg hp
  show outward up * thin * height b ∈ Icc (floor (ground b)) (roof (ground b))
  cases up <;> simp only [outward, roof, Bool.false_eq_true, if_true, if_false] at * <;>
    constructor <;> linarith

theorem baseCell_injOn (up : Bool) : InjOn (baseCell up) (stdSimplex ℝ (Fin 4)) := by
  intro b hb b' hb' e
  have hg : ground (faceBelow b) = ground (faceBelow b') :=
    Prod.ext (congrArg (fun x : ℝ × ℝ × ℝ => x.1) e) (congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) e)
  have hf := eq_of_ground_eq_of_last_eq_zero (faceBelow_mem hb) (faceBelow_mem hb')
    (faceBelow_last b) (faceBelow_last b') hg
  have h1 : b 1 = b' 1 := by
    rcases (height_nonneg (faceBelow_mem hb)).eq_or_lt with h | h
    · have hm := (height_eq_zero_iff (faceBelow_mem hb)).1 h.symm
      linarith [third_le_least hb, hb.1 1, hb'.1 1, hf ▸ third_le_least hb']
    · have e2 : lift up _ _ = lift up _ _ := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) e
      rw [← hf] at e2
      have := (strictMonoOn_lift up h).injOn (by simpa using by linarith [hb.1 1])
        (by simpa using by linarith [hb'.1 1]) e2
      linarith
  funext i
  have h0 := congrFun hf 0
  have h2 := congrFun hf 1
  have h3 := congrFun hf 2
  simp [faceBelow] at h0 h2 h3
  fin_cases i <;> simp <;> linarith

theorem pillowCell_injOn (up : Bool) : InjOn (pillowCell up) (stdSimplex ℝ (Fin 4)) := by
  intro b hb b' hb' e
  refine eq_of_height_eq_of_ground_eq hb hb' ?_
    (Prod.ext (congrArg (fun x : ℝ × ℝ × ℝ => x.1) e) (congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) e))
  have := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) e
  cases up <;> simpa [pillowCell, outward, thin] using this

/-! ### The frontier -/

/-- A point with one barycentric coordinate zero at most. -/
def IsFacePoint (b : Fin 4 → ℝ) : Prop :=
  (Finset.univ.filter fun i => b i = 0).card ≤ 1

theorem IsFacePoint.eq {b : Fin 4 → ℝ} (h : IsFacePoint b) {i j : Fin 4} (hi : b i = 0)
    (hj : b j = 0) : i = j :=
  Finset.card_le_one.1 h i (by simp [hi]) j (by simp [hj])

theorem IsFacePoint.least_faceBelow_pos (h : IsFacePoint b) (hb : b ∈ stdSimplex ℝ (Fin 4)) :
    0 < least (face (faceBelow b)) := by
  have key : ∀ i : Fin 4, i ≠ 1 → 0 < b i + b 1 / 3 := fun i hi => by
    rcases (hb.1 i).eq_or_lt with e | e
    · have : 0 < b 1 := (hb.1 1).lt_of_ne' fun e' => hi (h.eq e.symm e')
      linarith
    · linarith [hb.1 1]
  simp only [least, face, Function.comp_apply, faceBelow]
  exact lt_min (key 0 (by decide)) (lt_min (key 2 (by decide)) (key 3 (by decide)))

theorem IsFacePoint.sum_planeExcess_lt (h : IsFacePoint b) (hb : b ∈ stdSimplex ℝ (Fin 4)) :
    ∑ i, planeExcess (ground b) i < 1 := by
  have hn := least_planeExcess (ground b)
  rw [← fibreMass_zero hn]
  have hm := least_face_nonneg hb
  have hmass := fibreMass_ground hb
  rcases hm.eq_or_lt with e | e
  · obtain ⟨i, hi⟩ := exists_eq_least (face b)
    have : 0 < b (Fin.last 3) := (hb.1 _).lt_of_ne' fun e' =>
      (Fin.castSucc_lt_last i).ne (h.eq (hi.trans e.symm) e')
    rw [← e] at hmass
    linarith
  · have := strictMonoOn_fibreMass hn self_mem_Ici hm e
    linarith [hb.1 (Fin.last 3)]

theorem IsFacePoint.sum_planeExcess_faceBelow_lt (h : IsFacePoint b)
    (hb : b ∈ stdSimplex ℝ (Fin 4)) : ∑ i, planeExcess (ground (faceBelow b)) i < 1 := by
  have ht := faceBelow_mem hb
  have hn := least_planeExcess (ground (faceBelow b))
  rw [← fibreMass_zero hn]
  have := strictMonoOn_fibreMass hn self_mem_Ici (least_face_nonneg ht)
    (h.least_faceBelow_pos hb)
  rwa [fibreMass_ground ht, faceBelow_last, sub_zero] at this

theorem roof_pos {p : ℝ × ℝ} (hp : ∑ i, planeExcess p i < 1) : 0 < roof p := by
  obtain ⟨⟨ht, ht3⟩, hg⟩ := topPoint_spec (p := p) hp.le
  refine mul_pos (by norm_num [thin]) (height_pos ht ((least_face_nonneg ht).lt_of_ne' fun e => ?_))
  have := fibreMass_ground ht
  rw [hg, e, fibreMass_zero (least_planeExcess p), ht3, sub_zero] at this
  linarith

/-- Over the open triangle the frontier of the set consists of the roof and the floor. -/
theorem mem_frontier_iff {x : ℝ × ℝ × ℝ} (hx : x ∈ space)
    (hs : ∑ i, planeExcess (x.1, x.2.1) i < 1) :
    x ∈ frontier space ↔
      x.2.2 = roof (x.1, x.2.1) ∨ x.2.2 = floor (x.1, x.2.1) := by
  obtain ⟨hp, hw⟩ := mem_space_iff.1 hx
  constructor
  · intro hf
    by_contra hne
    rw [not_or] at hne
    refine hf.2 (mem_interior.2 ⟨{y | ∑ i, planeExcess (y.1, y.2.1) i < 1 ∧
      floor (y.1, y.2.1) < y.2.2 ∧ y.2.2 < roof (y.1, y.2.1)}, ?_, ?_, hs,
      hw.1.lt_of_ne' hne.2, hw.2.lt_of_ne hne.1⟩)
    · exact fun y hy => mem_space_iff.2 ⟨hy.1.le, hy.2.1.le, hy.2.2.le⟩
    · have hπ : Continuous fun y : ℝ × ℝ × ℝ => (y.1, y.2.1) := by fun_prop
      have hU : IsOpen {p : ℝ × ℝ | ∑ i, planeExcess p i < 1} :=
        isOpen_lt (continuous_finsetSum _ fun i _ =>
          (continuous_apply i).comp continuous_planeExcess) continuous_const
      have htop : ContinuousOn topPoint {p : ℝ × ℝ | ∑ i, planeExcess p i < 1} :=
        continuousOn_topPoint.mono fun p (h : ∑ i, planeExcess p i < 1) => h.le
      have hr : ContinuousOn roof {p : ℝ × ℝ | ∑ i, planeExcess p i < 1} :=
        continuousOn_const.mul (continuous_height.comp_continuousOn htop)
      have hf : ContinuousOn floor {p : ℝ × ℝ | ∑ i, planeExcess p i < 1} :=
        ((continuous_face_comp continuous_id).comp_continuousOn htop).neg
      have hV := hU.preimage hπ
      exact ((hf.comp hπ.continuousOn fun _ h => h).prodMk
        (hr.comp hπ.continuousOn fun _ h => h) |>.prodMk
        (continuous_snd.comp continuous_snd).continuousOn).isOpen_inter_preimage hV
          (t := {q : (ℝ × ℝ) × ℝ | q.1.1 < q.2 ∧ q.2 < q.1.2})
          ((isOpen_lt (continuous_fst.comp continuous_fst) continuous_snd).inter
            (isOpen_lt continuous_snd (continuous_snd.comp continuous_fst)))
  · intro h
    refine ⟨subset_closure hx, fun hi => ?_⟩
    have hl : Filter.Tendsto (fun e : ℝ => (x.1, x.2.1, x.2.2 + e)) (𝓝 0) (𝓝 x) := by
      have : Continuous fun e : ℝ => (x.1, x.2.1, x.2.2 + e) := by fun_prop
      simpa using this.tendsto 0
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
      (hl.eventually (isOpen_interior.mem_nhds hi))
    rcases h with h | h
    · have := (mem_space_iff.1 (interior_subset (@hball (δ / 2) (by
        simp [abs_of_pos hδ]; linarith)))).2.2
      simp only at this
      linarith
    · have := (mem_space_iff.1 (interior_subset (@hball (-(δ / 2)) (by
        simp [abs_of_pos hδ]; linarith)))).2.1
      simp only at this
      linarith

theorem baseCell_mem_frontier_iff (up : Bool) (hb : b ∈ stdSimplex ℝ (Fin 4))
    (h : IsFacePoint b) : baseCell up b ∈ frontier space ↔
      (b 0 = 0 ∨ b 2 = 0 ∨ b 3 = 0) ∨ up = true ∧ b 1 = 0 := by
  have ht := faceBelow_mem hb
  have hg := height_pos ht (h.least_faceBelow_pos hb)
  have hm := (strictMonoOn_lift up hg).injOn
  have h1 := third_le_least hb
  have hsum := h.sum_planeExcess_faceBelow_lt hb
  rw [mem_frontier_iff (baseCell_mem up hb) hsum]
  show lift up _ _ = roof (ground (faceBelow b)) ∨ lift up _ _ = floor (ground (faceBelow b)) ↔ _
  rw [roof, floor, topPoint_ground_faceBelow hb, ← lift_neg_least up ht,
    hm.eq_iff (by simpa using by linarith [hb.1 1]) (by simpa using least_face_nonneg ht)]
  have hfl : -b 1 / 3 = -least (face (faceBelow b)) ↔ b 0 = 0 ∨ b 2 = 0 ∨ b 3 = 0 := by
    constructor
    · intro e
      obtain ⟨i, hi⟩ := exists_eq_least (face (faceBelow b))
      fin_cases i <;> simp [face, faceBelow] at hi e ⊢ <;>
        first | exact Or.inl (by linarith) | exact Or.inr (Or.inl (by linarith)) |
          exact Or.inr (Or.inr (by linarith))
    · intro e
      have hle := fun i => least_le (face (faceBelow b)) i
      have l0 : least (face (faceBelow b)) ≤ b 0 + b 1 / 3 := hle 0
      have l2 : least (face (faceBelow b)) ≤ b 2 + b 1 / 3 := hle 1
      have l3 : least (face (faceBelow b)) ≤ b 3 + b 1 / 3 := hle 2
      rcases e with e | e | e <;> linarith
  rw [hfl, or_comm]
  refine or_congr_right ?_
  cases up
  · simp only [Bool.false_eq_true, false_and, iff_false]
    intro e
    have := (strictMonoOn_lift false hg).monotoneOn
      (show -b 1 / 3 ∈ Iic (0 : ℝ) by simpa using by linarith [hb.1 1]) self_mem_Iic
      (by linarith [hb.1 1])
    rw [lift_zero] at this
    simp only [outward, thin, Bool.false_eq_true, if_false] at *
    linarith
  · rw [← one_mul (thin * _), show (1 : ℝ) = outward true by simp [outward], ← mul_assoc,
      ← lift_zero, hm.eq_iff (by simpa using by linarith [hb.1 1]) self_mem_Iic]
    exact ⟨fun e => ⟨rfl, by linarith⟩, fun e => by rw [e.2]; simp⟩

theorem pillowCell_mem_frontier_iff (up : Bool) (hb : b ∈ stdSimplex ℝ (Fin 4))
    (hsum : ∑ i, planeExcess (ground b) i < 1) :
    pillowCell up b ∈ frontier space ↔ up = true ∧ b 3 = 0 := by
  rw [mem_frontier_iff (pillowCell_mem up hb) hsum]
  show outward up * thin * height b = roof (ground b) ∨
    outward up * thin * height b = floor (ground b) ↔ _
  have h1 := (height_le_top hb).1
  have h2 := floor_le hsum.le
  have h3 := roof_pos hsum
  have ht := (topPoint_spec (p := ground b) hsum.le).1.1
  have h4 := least_face_le_height ht
  have h0 := height_nonneg hb
  have h5 := height_le_mul ht
  rw [← show Fin.last 3 = (3 : Fin 4) from rfl, ← (height_le_top hb).2]
  cases up <;> simp only [outward, roof, floor, thin, Bool.false_eq_true, if_true, if_false,
    true_and, false_and, iff_false, not_or] at *
  · exact ⟨fun e => by linarith, fun e => by linarith⟩
  · exact ⟨fun e => by rcases e with e | e <;> linarith, fun e => Or.inl (by linarith)⟩

/-! ### The systems -/

/-- A map of the standard tetrahedron into the set. -/
def toSpace (f : (Fin 4 → ℝ) → ℝ × ℝ × ℝ) (hc : ContinuousOn f (stdSimplex ℝ (Fin 4)))
    (hm : ∀ b ∈ stdSimplex ℝ (Fin 4), f b ∈ space) : C(stdSimplex ℝ (Fin 4), space) :=
  ⟨fun y => ⟨f y, hm y y.2⟩, (continuousOn_iff_continuous_domRestrict.1 hc).subtype_mk _⟩

/-- The first system: one tetrahedron, its face lifted. -/
def plain : TetraSystem space (Subtype.val ⁻¹' frontier space) where
  card := 1
  cell := fun _ => toSpace (baseCell true) (continuousOn_baseCell true) fun _ => baseCell_mem true
  positive := fun _ => true
  mate := fun _ => none
  mate_symm := fun _ _ h => nomatch h
  mate_ne := fun _ h => nomatch h
  cell_face := fun _ _ h => nomatch h
  direction := fun _ _ h => nomatch h
  cell_injective := fun t t' y y' _ e =>
    Or.inl ⟨Subsingleton.elim _ _,
      Subtype.ext (baseCell_injOn true y.2 y'.2 (congrArg Subtype.val e))⟩
  cell_surjective := fun ⟨x, b, hb, e⟩ => ⟨0, ⟨b, hb⟩, Subtype.ext e⟩
  mem_boundary := fun t y hy => by
    refine (baseCell_mem_frontier_iff true y.2 hy).trans ⟨?_, ?_⟩
    · rintro ((e | e | e) | ⟨-, e⟩)
      exacts [⟨0, e, rfl⟩, ⟨2, e, rfl⟩, ⟨3, e, rfl⟩, ⟨1, e, rfl⟩]
    · rintro ⟨j, e, -⟩
      fin_cases j
      exacts [Or.inl (Or.inl e), Or.inr ⟨rfl, e⟩, Or.inl (Or.inr (Or.inl e)),
        Or.inl (Or.inr (Or.inr e))]

/-- The gluing of the second system: the base to the lower cell of the pillow by the face in
question, the two cells of the pillow by their faces through the last vertex. -/
def splitMate : Fin 3 × Fin 4 → Option (Fin 3 × Fin 4) := fun a =>
  if a.1 = 0 then (if a.2 = 1 then some (1, 3) else none)
  else if a.1 = 1 then (if a.2 = 3 then some (0, 1) else some (2, a.2))
  else if a.2 = 3 then none else some (1, a.2)

/-- The three cells of the second system. -/
def splitCell (t : Fin 3) : (Fin 4 → ℝ) → ℝ × ℝ × ℝ :=
  if t = 0 then baseCell false else pillowCell (decide (t = 2))

theorem splitCell_mem (t : Fin 3) (hb : b ∈ stdSimplex ℝ (Fin 4)) : splitCell t b ∈ space := by
  fin_cases t
  exacts [baseCell_mem false hb, pillowCell_mem false hb, pillowCell_mem true hb]

theorem continuousOn_splitCell (t : Fin 3) :
    ContinuousOn (splitCell t) (stdSimplex ℝ (Fin 4)) := by
  fin_cases t
  exacts [continuousOn_baseCell false, (continuous_pillowCell false).continuousOn,
    (continuous_pillowCell true).continuousOn]

theorem pillowCell_of_height_eq_zero (up : Bool) (h : height b = 0) :
    pillowCell up b = ((ground b).1, (ground b).2, 0) := by
  simp [pillowCell, h]

theorem base_ne_upper {b' : Fin 4 → ℝ} (hb : b ∈ stdSimplex ℝ (Fin 4))
    (hb' : b' ∈ stdSimplex ℝ (Fin 4)) (h : IsFacePoint b ∨ IsFacePoint b') :
    baseCell false b ≠ pillowCell true b' := by
  intro e
  have hp : ground (faceBelow b) = ground b' :=
    Prod.ext (congrArg (fun x : ℝ × ℝ × ℝ => x.1) e) (congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) e)
  have hs : ∑ i, planeExcess (ground b') i < 1 :=
    h.elim (fun h => hp ▸ h.sum_planeExcess_faceBelow_lt hb) fun h => h.sum_planeExcess_lt hb'
  have h1 : (baseCell false b).2.2 ≤ _ := (baseCell_bounds false hb).2.2
  rw [e] at h1
  have h2 := roof_pos hs
  have h3 := height_nonneg hb'
  simp only [pillowCell, outward, thin, Bool.false_eq_true, if_true, if_false] at h1
  change _ ≤ -1 * roof (ground b') at h1
  linarith

theorem base_eq_lower {b' : Fin 4 → ℝ} (hb : b ∈ stdSimplex ℝ (Fin 4))
    (hb' : b' ∈ stdSimplex ℝ (Fin 4))
    (e : baseCell false b = pillowCell false b') : b 1 = 0 ∧ b' 3 = 0 ∧ faceBelow b = b' := by
  have ht := faceBelow_mem hb
  have hp : ground (faceBelow b) = ground b' :=
    Prod.ext (congrArg (fun x : ℝ × ℝ × ℝ => x.1) e) (congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) e)
  obtain ⟨hle, htop⟩ := height_le_top hb'
  have ew : lift false (height (faceBelow b)) (-b 1 / 3) = outward false * thin * height b' :=
    congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) e
  rw [← hp, topPoint_ground_faceBelow hb] at hle htop
  have heq : height b' = height (faceBelow b) ∧ b 1 = 0 := by
    rcases (height_nonneg ht).eq_or_lt with h | hg
    · refine ⟨le_antisymm hle (h.ge.trans (height_nonneg hb')), le_antisymm ?_ (hb.1 1)⟩
      linarith [third_le_least hb, (height_eq_zero_iff ht).1 h.symm]
    · have h1 : (-b 1 / 3 : ℝ) ≤ 0 := by linarith [hb.1 1]
      have hmono := (strictMonoOn_lift false hg).monotoneOn (mem_Iic.2 h1) self_mem_Iic h1
      rw [ew, lift_zero] at hmono
      have heq : height b' = height (faceBelow b) := by
        simp only [outward, thin, Bool.false_eq_true, if_false] at hmono
        linarith
      rw [heq, ← lift_zero] at ew
      have := (strictMonoOn_lift false hg).injOn (mem_Iic.2 h1) self_mem_Iic ew
      exact ⟨heq, by linarith⟩
  exact ⟨heq.2, htop.1 heq.1,
    eq_of_ground_eq_of_last_eq_zero ht hb' (faceBelow_last b) (htop.1 heq.1) hp⟩

theorem lower_eq_upper {b' : Fin 4 → ℝ} (hb : b ∈ stdSimplex ℝ (Fin 4))
    (hb' : b' ∈ stdSimplex ℝ (Fin 4)) (e : pillowCell false b = pillowCell true b') :
    b = b' ∧ ∃ j : Fin 4, j ≠ 3 ∧ b j = 0 := by
  have ew := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) e
  simp only [pillowCell, outward, thin, Bool.false_eq_true, if_true, if_false] at ew
  have h0 := height_nonneg hb
  have h1 := height_nonneg hb'
  have e0 : height b = 0 := by linarith
  have e1 : height b' = 0 := by linarith
  refine ⟨eq_of_height_eq_of_ground_eq hb hb' (e0.trans e1.symm)
    (Prod.ext (congrArg (fun x : ℝ × ℝ × ℝ => x.1) e) (congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) e)), ?_⟩
  obtain ⟨i, hi⟩ := exists_eq_least (face b)
  exact ⟨i.castSucc, (Fin.castSucc_lt_last i).ne, hi.trans ((height_eq_zero_iff hb).1 e0)⟩

theorem splitCell_face (a c : Fin 3 × Fin 4) (h : splitMate a = some c)
    (q : stdSimplex ℝ (Fin 3)) :
    splitCell a.1 (stdSimplex.map a.2.succAbove q) =
      splitCell c.1 (stdSimplex.map c.2.succAbove q) := by
  have key : ∀ (j : Fin 4) (i : Fin 4), (stdSimplex.map j.succAbove q : Fin 4 → ℝ) i =
      if h : ∃ k, j.succAbove k = i then q (Classical.choose h) else 0 := fun j i => by
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    split_ifs with hk
    · rw [Finset.sum_eq_single (Classical.choose hk)]
      · intro k hk' hne
        exact absurd (Fin.succAbove_right_injective ((by simpa using hk' : _ = i).trans
          (Classical.choose_spec hk).symm)) hne
      · exact fun h' => absurd (by simp [Classical.choose_spec hk]) h'
    · exact Finset.sum_eq_zero fun k hk' => absurd ⟨k, by simpa using hk'⟩ hk
  have zero : ∀ j : Fin 4, (stdSimplex.map j.succAbove q : Fin 4 → ℝ) j = 0 := fun j => by
    rw [key, dif_neg fun ⟨k, hk⟩ => Fin.succAbove_ne j k hk]
  have succ : ∀ (j : Fin 4) (k : Fin 3),
      (stdSimplex.map j.succAbove q : Fin 4 → ℝ) (j.succAbove k) = q k := fun j k => by
    rw [key, dif_pos ⟨k, rfl⟩]
    exact congrArg q (Fin.succAbove_right_injective (Classical.choose_spec (p := fun x =>
      j.succAbove x = j.succAbove k) ⟨k, rfl⟩))
  have hb : faceBelow (stdSimplex.map (1 : Fin 4).succAbove q : Fin 4 → ℝ) =
      (stdSimplex.map (3 : Fin 4).succAbove q : Fin 4 → ℝ) := by
    have z := zero 1
    funext i
    fin_cases i
    · simp [faceBelow, z, -stdSimplex.map_coe]
      exact (succ 1 0).trans (succ 3 0).symm
    · simp [faceBelow, z, -stdSimplex.map_coe]
      exact (succ 1 1).trans (succ 3 1).symm
    · simp [faceBelow, z, -stdSimplex.map_coe]
      exact (succ 1 2).trans (succ 3 2).symm
    · simp [faceBelow, -stdSimplex.map_coe]
      exact (zero 3).symm
  have mid : ∀ (j : Fin 4) (up : Bool), j ≠ 3 →
      pillowCell up (stdSimplex.map j.succAbove q : Fin 4 → ℝ) =
        pillowCell (!up) (stdSimplex.map j.succAbove q : Fin 4 → ℝ) := fun j up hj => by
    have hm := (stdSimplex.map j.succAbove q).2
    have : least (face (stdSimplex.map j.succAbove q : Fin 4 → ℝ)) = 0 := by
      refine le_antisymm ?_ (least_face_nonneg hm)
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hj
      exact (least_le _ i).trans (zero _).le
    exact (pillowCell_of_height_eq_zero up ((height_eq_zero_iff hm).2 this)).trans
      (pillowCell_of_height_eq_zero (!up) ((height_eq_zero_iff hm).2 this)).symm
  have hbase := (baseCell_top false (zero 1)).trans (congrArg (pillowCell false) hb)
  obtain ⟨t, j⟩ := a
  fin_cases t <;> simp only [splitMate, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.reduceEq, if_true, if_false] at h <;> split_ifs at h with hj <;> cases h
  · subst hj
    exact hbase
  · subst hj
    exact hbase.symm
  · exact mid j false hj
  · exact mid j true hj

theorem splitCell_injective (t t' : Fin 3) (y y' : stdSimplex ℝ (Fin 4)) (hy : IsFacePoint y)
    (e : splitCell t y = splitCell t' y') :
    t = t' ∧ y = y' ∨ ∃ j j', splitMate (t, j) = some (t', j') ∧ y j = 0 ∧ y' j' = 0 ∧
      ∀ i, y (j.succAbove i) = y' (j'.succAbove i) := by
  fin_cases t <;> fin_cases t' <;>
    simp only [splitCell, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, if_true,
      if_false, decide_false, decide_true] at e
  · exact Or.inl ⟨rfl, Subtype.ext (baseCell_injOn false y.2 y'.2 e)⟩
  · obtain ⟨h1, h3, hf⟩ := base_eq_lower y.2 y'.2 e
    refine Or.inr ⟨1, 3, rfl, h1, h3, fun i => ?_⟩
    refine Eq.trans ?_ (congrFun hf _)
    fin_cases i <;> simp [faceBelow, h1, Fin.succAbove, Fin.lt_def] <;> rfl
  · exact absurd e (base_ne_upper y.2 y'.2 (Or.inl hy))
  · obtain ⟨h1, h3, hf⟩ := base_eq_lower y'.2 y.2 e.symm
    refine Or.inr ⟨3, 1, rfl, h3, h1, fun i => ?_⟩
    refine Eq.trans (congrFun hf _).symm ?_
    fin_cases i <;> simp [faceBelow, h1, Fin.succAbove, Fin.lt_def] <;> rfl
  · exact Or.inl ⟨rfl, Subtype.ext (pillowCell_injOn false y.2 y'.2 e)⟩
  · obtain ⟨hb, j, hj, hj0⟩ := lower_eq_upper y.2 y'.2 e
    exact Or.inr ⟨j, j, by simp [splitMate, hj], hj0, (congrFun hb j).symm.trans hj0,
      fun i => congrFun hb _⟩
  · exact absurd e.symm (base_ne_upper y'.2 y.2 (Or.inr hy))
  · obtain ⟨hb, j, hj, hj0⟩ := lower_eq_upper y'.2 y.2 e.symm
    exact Or.inr ⟨j, j, by simp [splitMate, hj], (congrFun hb j).symm.trans hj0, hj0,
      fun i => (congrFun hb _).symm⟩
  · exact Or.inl ⟨rfl, Subtype.ext (pillowCell_injOn true y.2 y'.2 e)⟩

theorem exists_splitCell_eq {x : ℝ × ℝ × ℝ} (hx : x ∈ space) :
    ∃ t, ∃ b ∈ stdSimplex ℝ (Fin 4), splitCell t b = x := by
  obtain ⟨hp, hw⟩ := mem_space_iff.1 hx
  obtain ⟨⟨ht, ht3⟩, hg⟩ := topPoint_spec hp
  rcases le_or_gt x.2.2 (-roof (x.1, x.2.1)) with h | h
  · obtain ⟨b, hb, e⟩ := exists_baseCell_eq false hp (show x.2.2 ∈ Icc _ _ from
      ⟨hw.1, by simpa [outward] using h⟩)
    exact ⟨0, b, hb, by simpa [splitCell] using e⟩
  · have hh : |x.2.2| / thin ∈ Icc 0 (height (topPoint (x.1, x.2.1))) := by
      refine ⟨div_nonneg (abs_nonneg _) (by norm_num [thin]),
        (div_le_iff₀ (by norm_num [thin])).2 ?_⟩
      rw [mul_comm]
      exact abs_le.2 ⟨h.le, hw.2⟩
    obtain ⟨b, hb, hbg, hbh⟩ := exists_height_eq ht ht3 hg hh
    have hk : thin * height b = |x.2.2| := by
      rw [hbh]
      field_simp [thin]
    rcases le_or_gt 0 x.2.2 with h' | h'
    · refine ⟨2, b, hb, ?_⟩
      rw [abs_of_nonneg h'] at hk
      simp [splitCell, pillowCell, hbg, outward, hk]
    · refine ⟨1, b, hb, ?_⟩
      rw [abs_of_neg h'] at hk
      simp [splitCell, pillowCell, hbg, outward, hk]

/-- The second system: the base and the pillow. -/
def split : TetraSystem space (Subtype.val ⁻¹' frontier space) where
  card := 3
  cell := fun t => toSpace (splitCell t) (continuousOn_splitCell t) fun _ => splitCell_mem t
  positive := fun t => decide (t ≠ 1)
  mate := splitMate
  mate_symm := by decide
  mate_ne := by decide
  cell_face := fun a c h q => Subtype.ext (splitCell_face a c h q)
  direction := by decide
  cell_injective := fun t t' y y' hy e =>
    splitCell_injective t t' y y' hy (congrArg Subtype.val e)
  cell_surjective := fun x => by
    obtain ⟨t, b, hb, e⟩ := exists_splitCell_eq x.2
    exact ⟨t, ⟨b, hb⟩, Subtype.ext e⟩
  mem_boundary := fun t y hy => by
    show splitCell t y ∈ frontier space ↔ _
    fin_cases t
    · refine (baseCell_mem_frontier_iff false y.2 hy).trans ⟨?_, ?_⟩
      · rintro ((e | e | e) | ⟨h, -⟩)
        exacts [⟨0, e, rfl⟩, ⟨2, e, rfl⟩, ⟨3, e, rfl⟩, (nomatch h)]
      · rintro ⟨j, e, hj⟩
        fin_cases j
        exacts [Or.inl (Or.inl e), (nomatch hj), Or.inl (Or.inr (Or.inl e)),
          Or.inl (Or.inr (Or.inr e))]
    · refine (pillowCell_mem_frontier_iff false y.2 (IsFacePoint.sum_planeExcess_lt hy y.2)).trans ⟨fun h => (nomatch h.1), ?_⟩
      rintro ⟨j, -, hj⟩
      fin_cases j <;> exact nomatch hj
    · refine (pillowCell_mem_frontier_iff true y.2 (IsFacePoint.sum_planeExcess_lt hy y.2)).trans ⟨fun h => ⟨3, h.2, rfl⟩, ?_⟩
      rintro ⟨j, e, hj⟩
      fin_cases j
      exacts [(nomatch hj), (nomatch hj), (nomatch hj), ⟨rfl, e⟩]

end DefectTQFT.Pillow

end
