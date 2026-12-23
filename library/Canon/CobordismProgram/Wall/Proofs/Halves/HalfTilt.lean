import Canon.CobordismGeneral.Values.Proofs.Overlap.HalfSpace
import Canon.CobordismProgram.Wall.Proofs.Halves.PlaceMaps
import Canon.CobordismProgram.Wall.Proofs.Halves.SliceChange
import Canon.CobordismProgram.Wall.Proofs.Slices.Condition

/-!
# The halves of sliced walls are walls of one dimension less

Let sliced bordisms with walls have the transverse vector last and the height before it.  A half
is given by the last times that are, on the wall, off one ray of the height axis inside the
hyperplane of the wall, and off the wall off that ray.  Raising the height along a shear that
does not touch the transverse vector on the wall deforms a half into the heights of one sign, and
such values are graphs of frames whose last vector is the transverse one.  So the tilt of the
framed bordisms with walls is a weak equivalence onto each half at every index, with no hypothesis
on targets.

## Main definitions

* `CobordismProgram.Walls.halfPlace ε`, `wallFrames n`: the half and the framed walls.
* `CobordismProgram.Walls.wallTilt ε h`: the tilt.

## Main results

* `CobordismProgram.Walls.isWeakEquivalence_height_le_half`: a half deforms into the heights.
* `CobordismProgram.Walls.isWeakEquivalence_wallTilt_app`: the tilt onto a half.
* `CobordismProgram.Walls.slicePlaceSub_eq`: the halves among the sliced walls.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism
open CobordismLow (Local.Sub Local.Index)
open CobordismLow.Opens (fieldBord)
open CobordismGeneral.Slices (LastTimes slicedType)
open CobordismGeneral.Values (graphVector)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Walls

variable {n k : ℕ}

/-- Crossing the wall transversally is a condition on families kept by reindexing. -/
theorem isShapeProperty_isTransverse :
    IsShapeProperty (n := n) fun _ _ _ ρ ↦ IsTransverse ρ :=
  ⟨fun h φ g f ↦ h.reindex φ g f⟩

/-- Sliced values positive at the last vector on the wall, with a condition on the first
coordinate and the direction. -/
def slicePlace (K : ℝ → (Fin (n + 1) → ℝ) → Prop) (z : Ambient n × (slicedType n).Value) : Prop :=
  (wallCoord z.1 = 0 → 0 < wallDiff z.2.1 (Fin.last n)) ∧ K (wallCoord z.1) z.2.2.1

/-- The sliced bordisms with walls as bordisms with a condition on places and values. -/
theorem slicePlaceSub_eq (K : ℝ → (Fin (n + 1) → ℝ) → Prop) :
    placeSub (slicedType n) isShapeProperty_isTransverse (slicePlace K) = slicedWallSubOn K :=
  Local.Sub.ext fun _ ↦ ⟨fun h ↦ ⟨h.1, fun q hq ↦ (h.2 q).1 hq, fun q ↦ (h.2 q).2⟩,
    fun h ↦ ⟨h.1, fun q ↦ ⟨h.2.1 q, h.2.2 q⟩⟩⟩

/-- Frames whose last vector points to the positive side on the wall. -/
def framePlace (z : Ambient (n + 1) × (frameType (n + 1) (n + 1)).Value) : Prop :=
  wallCoord z.1 = 0 → 0 < wallDiff z.2 (Fin.last n)

variable (n) in
/-- **The framed bordisms with walls**: transverse, with last vector positive on the wall. -/
abbrev wallFrames : Local.Sub (fieldBord (frameType (n + 1) (n + 1))) :=
  placeSub (frameType (n + 1) (n + 1)) isShapeProperty_isTransverse framePlace

section Indices

/-- The index of the height: the one before the last. -/
abbrev heightIndex (k : ℕ) : Fin (k + 1 + 1) := (Fin.last k).castSucc

/-- The indices before the height. -/
theorem heightIndex_succAbove_castSucc (a : Fin k) :
    (heightIndex k).succAbove a.castSucc = a.castSucc.castSucc :=
  Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.2 (Fin.castSucc_lt_last a))

/-- The transverse index is the last. -/
theorem heightIndex_succAbove_last : (heightIndex k).succAbove (Fin.last k) = Fin.last (k + 1) :=
  (Fin.succAbove_castSucc_of_le _ _ le_rfl).trans (Fin.succ_last k)

/-- A graph over the height has the given transverse vector. -/
theorem graphVector_heightIndex_last (b : Fin (k + 1 + 1) → ℝ)
    (v : Fin (k + 1) → Ambient (k + 1)) :
    graphVector (heightIndex k) b v (Fin.last (k + 1)) = v (Fin.last k) := by
  rw [← heightIndex_succAbove_last, CobordismGeneral.Values.graphVector_succAbove]

end Indices

variable (ε : ℝ)

/-- The squared length of the last times before the height, of a height of the sign of `ε`, and,
scaled by the first coordinate, of the last entry. -/
def halfWeight (x : ℝ) (b : Fin (k + 1 + 1) → ℝ) : ℝ :=
  ∑ a : Fin k, b a.castSucc.castSucc * b a.castSucc.castSucc +
    max (ε * b (heightIndex k)) 0 * max (ε * b (heightIndex k)) 0 +
    x * x * (b (Fin.last (k + 1)) * b (Fin.last (k + 1)))

/-- The condition of a half on the first coordinate and the last times. -/
def InWallHalf (x : ℝ) (b : Fin (k + 1 + 1) → ℝ) : Prop :=
  0 < halfWeight ε x b

/-- A half: on the wall the last times before the last are off the ray of the other sign, and off
the wall all of them. -/
theorem inWallHalf_iff (x : ℝ) (b : Fin (k + 1 + 1) → ℝ) :
    InWallHalf ε x b ↔ 0 < ε * b (heightIndex k) ∨ (∃ a : Fin k, b a.castSucc.castSucc ≠ 0) ∨
      (x ≠ 0 ∧ b (Fin.last (k + 1)) ≠ 0) := by
  have hc : 0 ≤ ∑ a : Fin k, b a.castSucc.castSucc * b a.castSucc.castSucc :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hm := mul_self_nonneg (max (ε * b (heightIndex k)) 0)
  have hx : 0 ≤ x * x * (b (Fin.last (k + 1)) * b (Fin.last (k + 1))) :=
    mul_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  rw [InWallHalf, halfWeight]
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hn
    push Not at hn
    obtain ⟨h₁, h₂, h₃⟩ := hn
    have e₃ : x * x * (b (Fin.last (k + 1)) * b (Fin.last (k + 1))) = 0 := by
      rcases eq_or_ne x 0 with rfl | hx'
      · simp
      · simp [h₃ hx']
    rw [max_eq_right h₁, e₃] at h
    simp [h₂] at h
  · rintro (h | ⟨a, ha⟩ | ⟨hx', ht⟩)
    · have : 0 < max (ε * b (heightIndex k)) 0 * max (ε * b (heightIndex k)) 0 :=
        mul_self_pos.2 (lt_max_of_lt_left h).ne'
      linarith
    · have : 0 < ∑ a : Fin k, b a.castSucc.castSucc * b a.castSucc.castSucc :=
        Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
          ⟨a, Finset.mem_univ _, mul_self_pos.2 ha⟩
      linarith
    · have : 0 < x * x * (b (Fin.last (k + 1)) * b (Fin.last (k + 1))) :=
        mul_pos (mul_self_pos.2 hx') (mul_self_pos.2 ht)
      linarith

/-- The condition that the height has the sign of `ε`. -/
def HasHeight (_ : ℝ) (b : Fin (k + 1 + 1) → ℝ) : Prop :=
  0 < ε * b (heightIndex k)

/-- The values of a half at their places. -/
abbrev halfPlace : Ambient (k + 1) × (slicedType (k + 1)).Value → Prop :=
  slicePlace (InWallHalf ε)

/-- The values with height of the sign of `ε` at their places. -/
abbrev heightPlace : Ambient (k + 1) × (slicedType (k + 1)).Value → Prop :=
  slicePlace (HasHeight ε)

/-- A height of the sign of `ε` puts values in the half. -/
theorem heightPlace_le_halfPlace (z : Ambient (k + 1) × (slicedType (k + 1)).Value)
    (h : heightPlace ε z) : halfPlace ε z :=
  ⟨h.1, (inWallHalf_iff ε _ _).2 (Or.inl h.2)⟩

section Push

/-- The vector along which a half is sheared: its last entry vanishes on the wall. -/
def pushDual (x : ℝ) (b : Fin (k + 1 + 1) → ℝ) : Fin (k + 1 + 1) → ℝ :=
  (halfWeight ε x b)⁻¹ • Fin.snoc (Fin.snoc (fun a : Fin k ↦ b a.castSucc.castSucc)
    (ε * max (ε * b (heightIndex k)) 0)) (x * x * b (Fin.last (k + 1)))

/-- It pairs to one with the last times. -/
theorem pushDual_dotProduct {x : ℝ} {b : Fin (k + 1 + 1) → ℝ} (h : halfWeight ε x b ≠ 0) :
    pushDual ε x b ⬝ᵥ b = 1 := by
  rw [pushDual, smul_dotProduct, dotProduct, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    smul_eq_mul]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  refine Eq.trans (congrArg ((halfWeight ε x b)⁻¹ * ·) ?_) (inv_mul_cancel₀ h)
  rw [halfWeight]
  refine congrArg₂ (· + ·) (congrArg (_ + ·) ?_) (by ring)
  rcases le_total (ε * b (heightIndex k)) 0 with h' | h'
  · simp [max_eq_right h']
  · rw [max_eq_left h']
    change ε * (ε * b (heightIndex k)) * b (heightIndex k) = _
    ring

/-- The amount by which the height is raised at a time. -/
def pushShift (t : ℝ) (b : Fin (k + 1 + 1) → ℝ) : ℝ :=
  t * (ε / |ε| * (|b (heightIndex k)| + 1))

/-- Raising keeps the sign of the height multiplier. -/
theorem pushShift_mul_pushDual_nonneg {t : ℝ} (ht : 0 ≤ t) (x : ℝ) (b : Fin (k + 1 + 1) → ℝ) :
    0 ≤ pushShift ε t b * pushDual ε x b (heightIndex k) := by
  have hw : 0 ≤ halfWeight ε x b :=
    add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) (mul_self_nonneg _))
      (mul_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  have e : pushShift ε t b * pushDual ε x b (heightIndex k) =
      t * (|b (heightIndex k)| + 1) * (ε * ε / |ε|) *
        ((halfWeight ε x b)⁻¹ * max (ε * b (heightIndex k)) 0) := by
    simp only [pushShift, pushDual, Pi.smul_apply, Fin.snoc_castSucc, Fin.snoc_last, smul_eq_mul]
    ring
  rw [e]
  exact mul_nonneg (mul_nonneg (mul_nonneg ht (by positivity))
    (div_nonneg (mul_self_nonneg _) (abs_nonneg _)))
    (mul_nonneg (inv_nonneg.2 hw) (le_max_right _ _))

/-- The divisor of the shear is positive. -/
theorem pushDivisor_pos {t : ℝ} (ht : 0 ≤ t) (x : ℝ) (b : Fin (k + 1 + 1) → ℝ) :
    0 < 1 + pushShift ε t b * pushDual ε x b (heightIndex k) :=
  add_pos_of_pos_of_nonneg one_pos (pushShift_mul_pushDual_nonneg ε ht x b)

/-- Raising moves the height by the sign of `ε`. -/
theorem mul_pushShift (h : ε ≠ 0) (t : ℝ) (b : Fin (k + 1 + 1) → ℝ) :
    ε * pushShift ε t b = t * (|ε| * (|b (heightIndex k)| + 1)) := by
  have e : ε * (ε / |ε|) = |ε| := by
    rw [← mul_div_assoc, ← abs_mul_abs_self ε, mul_div_assoc, div_self (abs_ne_zero.2 h), mul_one]
  calc ε * pushShift ε t b = t * (ε * (ε / |ε|) * (|b (heightIndex k)| + 1)) := by
        rw [pushShift]; ring
    _ = _ := by rw [e]

/-- The raised last times. -/
def pushedTimes (t : ℝ) (b : Fin (k + 1 + 1) → ℝ) : Fin (k + 1 + 1) → ℝ :=
  b + Pi.single (heightIndex k) (pushShift ε t b)

/-- Raising keeps a half. -/
theorem inWallHalf_pushedTimes (h : ε ≠ 0) {t : ℝ} (ht : 0 ≤ t) {x : ℝ}
    {b : Fin (k + 1 + 1) → ℝ} (hb : InWallHalf ε x b) :
    InWallHalf ε x (pushedTimes ε t b) := by
  have hne : ∀ a : Fin k, a.castSucc.castSucc ≠ heightIndex k := fun a e ↦
    Fin.castSucc_ne_last a (Fin.castSucc_injective _ e)
  rw [inWallHalf_iff] at hb ⊢
  rcases hb with hb | ⟨a, ha⟩ | ⟨hx, hl⟩
  · refine Or.inl ?_
    rw [pushedTimes, Pi.add_apply, Pi.single_eq_same, mul_add, mul_pushShift ε h]
    exact add_pos_of_pos_of_nonneg hb (mul_nonneg ht (by positivity))
  · exact Or.inr (Or.inl ⟨a, by simpa [pushedTimes, hne a] using ha⟩)
  · refine Or.inr (Or.inr ⟨hx, ?_⟩)
    simpa [pushedTimes, (Fin.castSucc_ne_last (Fin.last k)).symm] using hl

/-- Raised last times in a half are not zero. -/
theorem InWallHalf.ne_zero {x : ℝ} {b : Fin (k + 1 + 1) → ℝ} (h : InWallHalf ε x b) : b ≠ 0 := by
  rintro rfl
  simp [InWallHalf, halfWeight] at h

variable (h : ε ≠ 0)

/-- **The deformation of a half into the heights of the sign of `ε`.** -/
def halfPush : C(I × {z : Ambient (k + 1) × (slicedType (k + 1)).Value // halfPlace ε z},
    (slicedType (k + 1)).Value) where
  toFun z := (fun j ↦ z.2.1.2.1 j - (pushShift ε z.1 z.2.1.2.2.1 /
      (1 + pushShift ε z.1 z.2.1.2.2.1 *
        pushDual ε (wallCoord z.2.1.1) z.2.1.2.2.1 (heightIndex k)) *
      pushDual ε (wallCoord z.2.1.1) z.2.1.2.2.1 j) • z.2.1.2.1 (heightIndex k),
    ⟨pushedTimes ε z.1 z.2.1.2.2.1,
      (inWallHalf_pushedTimes ε h z.1.2.1 z.2.2.2).ne_zero⟩)
  continuous_toFun := by
    let Z := I × {z : Ambient (k + 1) × (slicedType (k + 1)).Value // halfPlace ε z}
    have hz : Continuous fun z : Z ↦ z.2.1 := continuous_subtype_val.comp continuous_snd
    have he : Continuous fun z : Z ↦ z.2.1.2.1 :=
      continuous_fst.comp (continuous_snd.comp hz)
    have hb : Continuous fun z : Z ↦ z.2.1.2.2.1 :=
      continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp hz))
    have hj : ∀ j, Continuous fun z : Z ↦ z.2.1.2.2.1 j := fun j ↦ (continuous_apply j).comp hb
    have hx : Continuous fun z : Z ↦ wallCoord z.2.1.1 :=
      (continuous_apply 0).comp (continuous_fst.comp (continuous_fst.comp hz))
    have hmax := ((hj (heightIndex k)).const_mul ε).max (continuous_const (y := (0 : ℝ)))
    have hw : Continuous fun z : Z ↦ halfWeight ε (wallCoord z.2.1.1) z.2.1.2.2.1 :=
      ((continuous_finsetSum _ fun a _ ↦ (hj a.castSucc.castSucc).mul
        (hj a.castSucc.castSucc)).add (hmax.mul hmax)).add
        ((hx.mul hx).mul ((hj (Fin.last (k + 1))).mul (hj (Fin.last (k + 1)))))
    have hq : Continuous fun z : Z ↦ pushDual ε (wallCoord z.2.1.1) z.2.1.2.2.1 :=
      (hw.inv₀ fun z ↦ (ne_of_gt z.2.2.2)).smul
        (Continuous.finSnoc (Continuous.finSnoc (continuous_pi fun a ↦ hj a.castSucc.castSucc)
          (hmax.const_mul ε)) ((hx.mul hx).mul (hj (Fin.last (k + 1)))))
    have hs : Continuous fun z : Z ↦ pushShift ε z.1 z.2.1.2.2.1 :=
      (continuous_subtype_val.comp continuous_fst).mul
        (((hj (heightIndex k)).abs.add continuous_const).const_mul (ε / |ε|))
    have hr : Continuous fun z : Z ↦ pushShift ε z.1 z.2.1.2.2.1 /
        (1 + pushShift ε z.1 z.2.1.2.2.1 *
          pushDual ε (wallCoord z.2.1.1) z.2.1.2.2.1 (heightIndex k)) :=
      hs.div (continuous_const.add (hs.mul ((continuous_apply _).comp hq)))
        fun z ↦ (pushDivisor_pos ε z.1.2.1 _ _).ne'
    refine Continuous.prodMk (continuous_pi fun j ↦ ?_) (Continuous.subtype_mk ?_ _)
    · exact ((continuous_apply j).comp he).sub
        ((hr.mul ((continuous_apply j).comp hq)).smul ((continuous_apply _).comp he))
    · exact hb.add ((continuous_single (A := fun _ : Fin (k + 1 + 1) ↦ ℝ) (heightIndex k)).comp hs)

/-- The deformation goes through admissible values. -/
theorem isPlaceMap_halfPush (t : I) : IsPlaceMap (placeAt (halfPush (k := k) ε h) t) := by
  intro W z _ _ hz
  let x := wallCoord z.1.1
  let b := z.1.2.2.1
  have hd := (pushDivisor_pos ε t.2.1 x b).ne'
  have hq : pushDual ε x b ⬝ᵥ b = 1 := pushDual_dotProduct ε (ne_of_gt z.2.2)
  have hadm := isAdmissible_changeParts hz
    (shearAt (heightIndex k) (pushDual ε x b) (pushShift ε t b) hd)
    ⟨pushedTimes ε t b, (inWallHalf_pushedTimes ε h t.2.1 z.2.2).ne_zero⟩
    (shearAt_apply_add_single _ _ _ hd b hq)
  have e : changeParts (shearAt (heightIndex k) (pushDual ε x b) (pushShift ε t b) hd).toLinearMap
      z.1.2.1 = (placeAt (halfPush ε h) t z).1 :=
    funext fun j ↦ changeParts_shearMap _ _ _ _ j
  rw [e] at hadm
  exact hadm

/-- The deformation keeps a half. -/
theorem halfPlace_halfPush (t : I)
    (z : {z : Ambient (k + 1) × (slicedType (k + 1)).Value // halfPlace ε z}) :
    halfPlace ε (withPlace (placeAt (halfPush ε h) t) z) := by
  refine ⟨fun hw ↦ ?_, inWallHalf_pushedTimes ε h t.2.1 z.2.2⟩
  have h0 : wallCoord z.1.1 = 0 := hw
  refine (z.2.1 h0).trans_eq ?_
  change (z.1.2.1 (Fin.last (k + 1))).1 0 = (z.1.2.1 (Fin.last (k + 1)) -
    (_ * pushDual ε (wallCoord z.1.1) z.1.2.2.1 (Fin.last (k + 1))) •
      z.1.2.1 (heightIndex k)).1 0
  simp [pushDual, h0]

include h in
/-- **A half deforms into the heights of one sign.** -/
theorem isWeakEquivalence_height_le_half (d : Local.Index (k + 1)) :
    HigherCat.IsWeakEquivalence ((Local.Sub.homOfLE
      (placeSub_mono (D := slicedType (k + 1)) isShapeProperty_isTransverse
        (heightPlace_le_halfPlace (k := k) ε))).app d) := by
  refine isWeakEquivalence_homOfLE_placeSub _ (heightPlace_le_halfPlace ε) (halfPush ε h)
    (isPlaceMap_halfPush ε h) (halfPlace_halfPush ε h) (fun t z hz ↦ ?_) (fun W z _ ↦ ?_)
    (fun z ↦ ?_) d
  · refine ⟨(halfPlace_halfPush ε h t z).1, ?_⟩
    change 0 < ε * pushedTimes ε t z.1.2.2.1 (heightIndex k)
    rw [pushedTimes, Pi.add_apply, Pi.single_eq_same, mul_add, mul_pushShift ε h]
    exact add_pos_of_pos_of_nonneg hz.2 (mul_nonneg t.2.1 (by positivity))
  · refine Prod.ext (funext fun j ↦ ?_) (Subtype.ext ?_)
    · change z.1.2.1 j - (pushShift ε ((0 : I) : ℝ) z.1.2.2.1 / _ * _) • _ = z.1.2.1 j
      simp [pushShift]
    · change pushedTimes ε ((0 : I) : ℝ) z.1.2.2.1 = z.1.2.2.1
      simp [pushedTimes, pushShift]
  · refine ⟨(halfPlace_halfPush ε h 1 z).1, ?_⟩
    change 0 < ε * pushedTimes ε ((1 : I) : ℝ) z.1.2.2.1 (heightIndex k)
    rw [pushedTimes, Pi.add_apply, Pi.single_eq_same, mul_add, mul_pushShift ε h, Icc.coe_one,
      one_mul, mul_add, mul_one, ← abs_mul]
    linarith [neg_abs_le (ε * z.1.2.2.1 (heightIndex k)), abs_pos.2 h]

end Push

section Tilt

variable (h : ε ≠ 0)

/-- The last times of a frame, completed by the height. -/
def tiltedTimes (v : Fin (k + 1) → Ambient (k + 1)) : Fin (k + 1 + 1) → ℝ :=
  (heightIndex k).insertNth ε fun i ↦ (v i).2 (Fin.last k)

/-- The height is the given one. -/
theorem tiltedTimes_height (v : Fin (k + 1) → Ambient (k + 1)) :
    tiltedTimes ε v (heightIndex k) = ε :=
  Fin.insertNth_apply_same (α := fun _ ↦ ℝ) _ _ _

/-- They depend continuously on the frame. -/
theorem continuous_tiltedTimes : Continuous (tiltedTimes (k := k) ε) := by
  refine continuous_pi fun j ↦ ?_
  induction j using Fin.succAboveCases (heightIndex k) with
  | x => simpa [tiltedTimes] using continuous_const
  | p i =>
    simp only [tiltedTimes, Fin.insertNth_apply_succAbove]
    exact (continuous_apply (Fin.last k)).comp (continuous_snd.comp (continuous_apply i))

/-- The last times completed by the height, as nonzero vectors. -/
def tiltedLastTimes (v : Fin (k + 1) → Ambient (k + 1)) : LastTimes (k + 1) :=
  ⟨tiltedTimes ε v, fun e ↦ h ((tiltedTimes_height ε v).symm.trans (congrFun e _))⟩

/-- The sliced value of a frame: the graph over the height. -/
def heightTilt : C((frameType (k + 1) (k + 1)).Value, (slicedType (k + 1)).Value) where
  toFun v := (graphVector (heightIndex k) (tiltedTimes ε v) v, tiltedLastTimes ε h v)
  continuous_toFun := by
    have hb := continuous_tiltedTimes (k := k) ε
    exact (CobordismGeneral.Values.continuous_graphVector _ hb continuous_id
      fun v ↦ (tiltedTimes_height ε v).trans_ne h).prodMk (hb.subtype_mk _)

/-- The sliced value of a frame at a place, on the wall inward. -/
def tiltGraph : C({z : Ambient (k + 1) × (frameType (k + 1) (k + 1)).Value // framePlace z},
    (slicedType (k + 1)).Value) :=
  (heightTilt ε h).comp ⟨fun z ↦ z.1.2, continuous_snd.comp continuous_subtype_val⟩

/-- The tilt gives admissible values. -/
theorem isPlaceMap_tiltGraph : IsPlaceMap (tiltGraph (k := k) ε h) :=
  fun _ z _ hd hz ↦ CobordismGeneral.Values.isAdmissible_graphVector _ hz.1
    (CobordismGeneral.Values.span_eq_of_frame hd hz) (tiltedLastTimes ε h z.1.2)
    ((tiltedTimes_height ε z.1.2).trans_ne h)

/-- The tilt has height of the sign of `ε` and keeps the transverse vector. -/
theorem heightPlace_tiltGraph
    (z : {z : Ambient (k + 1) × (frameType (k + 1) (k + 1)).Value // framePlace z}) :
    heightPlace ε (withPlace (tiltGraph ε h) z) := by
  refine ⟨fun hw ↦ (z.2 hw).trans_eq ?_, ?_⟩
  · exact (congrArg (fun w : Ambient (k + 1) ↦ w.1 0)
      (graphVector_heightIndex_last (tiltedTimes ε z.1.2) z.1.2)).symm
  · exact (mul_self_pos.2 h).trans_eq (congrArg (ε * ·) (tiltedTimes_height ε z.1.2).symm)

/-- The frame over the height of a value. -/
def overHeight : C({z : Ambient (k + 1) × (slicedType (k + 1)).Value // heightPlace ε z},
    (frameType (k + 1) (k + 1)).Value) :=
  ⟨fun z ↦ z.1.2.1 ∘ (heightIndex k).succAbove, continuous_pi fun i ↦
    (continuous_apply ((heightIndex k).succAbove i)).comp
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))⟩

/-- A height of one sign is not zero. -/
theorem height_ne_zero
    (z : {z : Ambient (k + 1) × (slicedType (k + 1)).Value // heightPlace ε z}) :
    z.1.2.2.1 (heightIndex k) ≠ 0 := fun e ↦ by
  have := z.2.2
  rw [HasHeight, e, mul_zero] at this
  exact lt_irrefl 0 this

/-- The parts over the height are frames. -/
theorem isPlaceMap_overHeight : IsPlaceMap (overHeight (k := k) ε) :=
  fun _ z _ _ hz ↦ CobordismGeneral.Values.isAdmissible_comp_succAbove _ hz (height_ne_zero ε z)

/-- The frame over the height has the transverse vector last. -/
theorem framePlace_overHeight
    (z : {z : Ambient (k + 1) × (slicedType (k + 1)).Value // heightPlace ε z}) :
    framePlace (withPlace (overHeight ε) z) := fun hw ↦ by
  refine (z.2.1 hw).trans_eq ?_
  change (z.1.2.1 (Fin.last (k + 1))).1 0 =
    (z.1.2.1 ((heightIndex k).succAbove (Fin.last k))).1 0
  rw [heightIndex_succAbove_last]

/-- The last times on the way to those of the tilt. -/
def heightLine (t : I) (z : {z : Ambient (k + 1) × (slicedType (k + 1)).Value // heightPlace ε z}) :
    Fin (k + 1 + 1) → ℝ :=
  (1 - (t : ℝ)) • z.1.2.2.1 + (t : ℝ) • tiltedTimes ε (overHeight ε z)

include h in
/-- On the way the height keeps its sign. -/
theorem hasHeight_heightLine (t : I)
    (z : {z : Ambient (k + 1) × (slicedType (k + 1)).Value // heightPlace ε z}) :
    0 < ε * heightLine ε t z (heightIndex k) := by
  have hz : 0 < ε * z.1.2.2.1 (heightIndex k) := z.2.2
  have e : tiltedTimes ε (overHeight ε z) (heightIndex k) = ε := tiltedTimes_height ε _
  simp only [heightLine, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [e]
  rcases eq_or_lt_of_le t.2.1 with ht | ht
  · rw [← ht]
    linarith
  · nlinarith [mul_pos ht (mul_self_pos.2 h), mul_nonneg (sub_nonneg.2 t.2.2) hz.le]

/-- The values with height on the way to tilts. -/
def heightRetraction :
    C(I × {z : Ambient (k + 1) × (slicedType (k + 1)).Value // heightPlace ε z},
      (slicedType (k + 1)).Value) where
  toFun w := (graphVector (heightIndex k) (heightLine ε w.1 w.2) (overHeight ε w.2),
    ⟨heightLine ε w.1 w.2, fun e ↦ by
      have := hasHeight_heightLine ε h w.1 w.2
      rw [e] at this
      simp at this⟩)
  continuous_toFun := by
    have hv : Continuous fun w : I ×
        {z : Ambient (k + 1) × (slicedType (k + 1)).Value // heightPlace ε z} ↦
          overHeight ε w.2 :=
      (overHeight ε).continuous.comp continuous_snd
    have ht : Continuous fun w : I ×
        {z : Ambient (k + 1) × (slicedType (k + 1)).Value // heightPlace ε z} ↦ (w.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hz : Continuous fun w : I ×
        {z : Ambient (k + 1) × (slicedType (k + 1)).Value // heightPlace ε z} ↦ w.2.1 :=
      continuous_subtype_val.comp continuous_snd
    have hb₀ : Continuous fun w : I ×
        {z : Ambient (k + 1) × (slicedType (k + 1)).Value // heightPlace ε z} ↦ w.2.1.2.2.1 :=
      continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp hz))
    have hb : Continuous fun w : I ×
        {z : Ambient (k + 1) × (slicedType (k + 1)).Value // heightPlace ε z} ↦
          heightLine ε w.1 w.2 :=
      ((continuous_const.sub ht).smul hb₀).add (ht.smul ((continuous_tiltedTimes ε).comp hv))
    refine (CobordismGeneral.Values.continuous_graphVector _ hb hv fun w e ↦ ?_).prodMk
      (hb.subtype_mk _)
    have := hasHeight_heightLine ε h w.1 w.2
    rw [e, mul_zero] at this
    exact lt_irrefl 0 this

/-- The values on the way are admissible. -/
theorem isPlaceMap_heightRetraction (t : I) :
    IsPlaceMap (placeAt (heightRetraction (k := k) ε h) t) := by
  intro W z hfd hd hz
  have hdrop := isPlaceMap_overHeight ε W z hfd hd hz
  have hne : heightLine ε t z (heightIndex k) ≠ 0 := fun e ↦ by
    have := hasHeight_heightLine ε h t z
    rw [e, mul_zero] at this
    exact lt_irrefl 0 this
  let b : LastTimes (k + 1) := (placeAt (heightRetraction ε h) t z).2
  have hb : b.1 = heightLine ε t z := rfl
  change (slicedType (k + 1)).IsAdmissible W
    (graphVector (heightIndex k) b.1 (overHeight ε z), b)
  exact CobordismGeneral.Values.isAdmissible_graphVector _ hdrop.1
    (CobordismGeneral.Values.span_eq_of_frame hd hdrop) b (hb ▸ hne)

/-- The values on the way keep their height and their transverse vector. -/
theorem heightPlace_heightRetraction (t : I)
    (z : {z : Ambient (k + 1) × (slicedType (k + 1)).Value // heightPlace ε z}) :
    heightPlace ε (withPlace (placeAt (heightRetraction ε h) t) z) := by
  refine ⟨fun hw ↦ (z.2.1 hw).trans_eq ?_, hasHeight_heightLine ε h t z⟩
  refine Eq.trans ?_ (congrArg (fun w : Ambient (k + 1) ↦ w.1 0)
    (graphVector_heightIndex_last (heightLine ε t z) (overHeight ε z))).symm
  exact congrArg (fun j ↦ (z.1.2.1 j).1 0) heightIndex_succAbove_last.symm

/-- At the first time the values on the way are the given admissible ones. -/
theorem heightRetraction_zero {W : Submodule ℝ (Ambient (k + 1))}
    (z : {z : Ambient (k + 1) × (slicedType (k + 1)).Value // heightPlace ε z})
    (hz : (slicedType (k + 1)).IsAdmissible W z.1.2) :
    heightRetraction ε h (0, z) = z.1.2 := by
  have hb : heightLine ε 0 z = z.1.2.2.1 := by simp [heightLine]
  refine Prod.ext ?_ (Subtype.ext hb)
  change graphVector (heightIndex k) (heightLine ε 0 z) (overHeight ε z) = z.1.2.1
  rw [hb]
  exact CobordismGeneral.Values.graphVector_comp_succAbove _ hz (height_ne_zero ε z)

/-- At the last time the values on the way are tilts. -/
theorem heightRetraction_one
    (z : {z : Ambient (k + 1) × (slicedType (k + 1)).Value // heightPlace ε z}) :
    heightRetraction ε h (1, z) =
      tiltGraph ε h ⟨withPlace (overHeight ε) z, framePlace_overHeight ε z⟩ := by
  have hb : heightLine ε 1 z = tiltedTimes ε (overHeight ε z) := by simp [heightLine]
  exact Prod.ext (congrArg (fun b ↦ graphVector (heightIndex k) b (overHeight ε z)) hb)
    (Subtype.ext hb)

/-- The frame over the height of a tilt is the frame. -/
theorem overHeight_tiltGraph
    (z : {z : Ambient (k + 1) × (frameType (k + 1) (k + 1)).Value // framePlace z}) :
    overHeight ε ⟨withPlace (tiltGraph ε h) z, heightPlace_tiltGraph ε h z⟩ = z.1.2 :=
  funext fun i ↦ CobordismGeneral.Values.graphVector_succAbove _ (tiltedTimes ε z.1.2) z.1.2 i

/-- The tilt is a weak equivalence onto the heights of one sign. -/
theorem isWeakEquivalence_tiltGraph_app (d : Local.Index (k + 1)) :
    HigherCat.IsWeakEquivalence ((placeMap (P := framePlace) (Q := heightPlace ε)
      (isShapeProperty_isTransverse (n := k + 1)) (tiltGraph ε h) (isPlaceMap_tiltGraph ε h)
      (heightPlace_tiltGraph ε h)).app d) :=
  isWeakEquivalence_placeMap_app _ (tiltGraph ε h) (isPlaceMap_tiltGraph ε h)
    (heightPlace_tiltGraph ε h) (overHeight ε) (isPlaceMap_overHeight ε) (framePlace_overHeight ε)
    ⟨fun w ↦ w.2.1.2, continuous_snd.comp (continuous_subtype_val.comp continuous_snd)⟩
    (fun _ _ _ _ _ hz ↦ hz) (fun _ z ↦ z.2) (fun _ _ _ ↦ rfl)
    (fun _ z _ ↦ (overHeight_tiltGraph ε h z).symm)
    (heightRetraction ε h) (isPlaceMap_heightRetraction ε h) (heightPlace_heightRetraction ε h)
    (fun _ z hz ↦ heightRetraction_zero ε h z hz) (fun _ z _ ↦ heightRetraction_one ε h z) d

variable (k) in
/-- **The tilt of framed bordisms with walls into a half of the sliced ones.** -/
def wallTilt : (wallFrames k).toDiagram ⟶
    (placeSub (slicedType (k + 1)) isShapeProperty_isTransverse (halfPlace ε)).toDiagram :=
  placeMap (isShapeProperty_isTransverse (n := k + 1)) (tiltGraph ε h) (isPlaceMap_tiltGraph ε h)
    fun z ↦ heightPlace_le_halfPlace ε _ (heightPlace_tiltGraph ε h z)

/-- **The tilt is a weak equivalence onto the half at every index.** -/
theorem isWeakEquivalence_wallTilt_app (d : Local.Index (k + 1)) :
    HigherCat.IsWeakEquivalence ((wallTilt k ε h).app d) := by
  have e : wallTilt k ε h =
      placeMap (isShapeProperty_isTransverse (n := k + 1)) (tiltGraph ε h)
        (isPlaceMap_tiltGraph ε h) (heightPlace_tiltGraph ε h) ≫
      Local.Sub.homOfLE (placeSub_mono (D := slicedType (k + 1)) isShapeProperty_isTransverse
        (heightPlace_le_halfPlace (k := k) ε)) := rfl
  rw [e, NatTrans.comp_app]
  exact (isWeakEquivalence_tiltGraph_app ε h d).comp (isWeakEquivalence_height_le_half ε h d)

/-- **Read in one more direction the tilt into a half is local.** -/
theorem isLocal_forgetLast_wallTilt :
    CobordismLow.Local.IsLocal (Functor.whiskerLeft (CobordismGeneral.Slices.forgetLast (k + 1))
      (wallTilt k ε h)) :=
  CobordismLow.Local.isLocal_of_levelwise fun _ ↦ isWeakEquivalence_wallTilt_app ε h _

end Tilt

end CobordismProgram.Walls
