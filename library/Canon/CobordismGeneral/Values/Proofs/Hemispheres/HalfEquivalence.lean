import Canon.CobordismGeneral.Values.Proofs.Hemispheres.HeightShear
import Canon.CobordismGeneral.Values.Proofs.Hemispheres.Halves
import Canon.CobordismGeneral.Values.Proofs.Hemispheres.PartValues

/-!
# The tilt is a weak equivalence onto a half

A value with last times in a half deforms, by shearing its tangential parts, into one with height
of the sign of the half, and such a value is a frame with a height.  So the tilt is a weak
equivalence from the framed bordisms onto the bordisms with sliced values in the half at every
index, and theories on a half are theories of framed bordisms, with no hypothesis on the target.

## Main results

* `CobordismGeneral.Values.isWeakEquivalence_homOfLE_height`: the half deforms into the height.
* `CobordismGeneral.Values.isWeakEquivalence_halfTilt_app`, `isLocal_forgetLast_halfTilt`.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism
open CobordismLow (Local.Sub Local.Index Local.Diagram Local.IsLocal)
open CobordismLow.Opens (fieldBord fieldBordMap value valueSub valueSub_mono atTime)
open CobordismLow.Slices (IsRegular regularSub)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Values

open Slices (LastTimes slicedType forgetLast)

variable {n : ℕ} (ε : ℝ)

/-- The values with height of the sign of `ε`. -/
def Height (x : (slicedType (n + 1)).Value) : Prop :=
  0 < ε * x.2.1 (Fin.last (n + 1))

/-- The values whose last times are in the half. -/
abbrev InHalf (x : (slicedType (n + 1)).Value) : Prop :=
  x.2 ∈ halfTimes n ε

/-- A height of the sign of `ε` is not zero. -/
theorem Height.last_ne_zero {x : (slicedType (n + 1)).Value} (hx : Height ε x) :
    x.2.1 (Fin.last (n + 1)) ≠ 0 := fun h0 ↦ by
  rw [Height, h0, mul_zero] at hx
  exact lt_irrefl 0 hx

/-- Linear maps keep the parts: they do not move last times. -/
theorem height_map (L : Ambient (n + 1) →ₗ[ℝ] Ambient (n + 1)) (x : (slicedType (n + 1)).Value)
    (hx : Height ε x) :
    Height ε ((slicedType (n + 1)).map L x) :=
  hx

/-- Linear maps keep the half. -/
theorem inHalf_map (L : Ambient (n + 1) →ₗ[ℝ] Ambient (n + 1)) (x : (slicedType (n + 1)).Value)
    (hx : InHalf ε x) : InHalf ε ((slicedType (n + 1)).map L x) :=
  hx

variable (n) in
/-- The values with last times in the half, as values of a field. -/
abbrev HalfValue : Type :=
  (partType (slicedType (n + 1)) (InHalf (n := n) ε) (inHalf_map ε)).Value

/-- The squared length of the last times across the axis and of a height of the sign of `ε`. -/
def poleWeight (b : Fin (n + 1 + 1) → ℝ) : ℝ :=
  ∑ a : Fin (n + 1), b a.castSucc * b a.castSucc +
    max (ε * b (Fin.last (n + 1))) 0 * max (ε * b (Fin.last (n + 1))) 0

/-- Off the pole this weight is positive. -/
theorem poleWeight_pos {x : (slicedType (n + 1)).Value} (hx : InHalf ε x) :
    0 < poleWeight ε x.2.1 := by
  rcases hx with hx | ⟨a, ha⟩
  swap
  · exact add_pos_of_pos_of_nonneg (Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
      ⟨a, Finset.mem_univ _, mul_self_pos.2 ha⟩) (mul_self_nonneg _)
  · exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      (mul_self_pos.2 (ne_of_gt (lt_max_of_lt_left hx)))

/-- The vector along which the values off the pole are sheared. -/
def poleDual (b : Fin (n + 1 + 1) → ℝ) : Fin (n + 1 + 1) → ℝ :=
  (poleWeight ε b)⁻¹ • Fin.snoc (fun a : Fin (n + 1) ↦ b a.castSucc)
    (ε * max (ε * b (Fin.last (n + 1))) 0)

/-- It pairs to one with the last times. -/
theorem poleDual_dotProduct {b : Fin (n + 1 + 1) → ℝ} (hb : poleWeight ε b ≠ 0) :
    dotProduct (poleDual ε b) b = 1 := by
  rw [poleDual, smul_dotProduct, dotProduct, Fin.sum_univ_castSucc, smul_eq_mul]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  refine Eq.trans (congrArg ((poleWeight ε b)⁻¹ * ·) (congrArg (_ + ·) ?_)) (inv_mul_cancel₀ hb)
  rcases le_total (ε * b (Fin.last (n + 1))) 0 with h | h
  · simp [max_eq_right h]
  · rw [max_eq_left h]
    ring

/-- The shift of the height by which values off the pole get a height of the sign of `ε`. -/
def heightShift (b : Fin (n + 1 + 1) → ℝ) : ℝ :=
  ε * ((|ε * b (Fin.last (n + 1))| + 1) / (ε * ε))

/-- The multiplier of the shear keeps its sign. -/
theorem heightShift_mul_poleDual_nonneg (b : Fin (n + 1 + 1) → ℝ) :
    0 ≤ heightShift ε b * poleDual ε b (Fin.last (n + 1)) := by
  have hw : 0 ≤ poleWeight ε b :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) (mul_self_nonneg _)
  have e : heightShift ε b * poleDual ε b (Fin.last (n + 1)) = (ε * ε) *
      ((|ε * b (Fin.last (n + 1))| + 1) / (ε * ε)) *
        ((poleWeight ε b)⁻¹ * max (ε * b (Fin.last (n + 1))) 0) := by
    simp only [heightShift, poleDual, Pi.smul_apply, Fin.snoc_last, smul_eq_mul]
    ring
  rw [e]
  exact mul_nonneg (mul_nonneg (mul_self_nonneg ε) (div_nonneg (by positivity) (mul_self_nonneg ε)))
    (mul_nonneg (inv_nonneg.2 hw) (le_max_right _ _))

/-- Last times with the height shifted by part of the shift, for values off the pole. -/
def shiftedTimes (h : ε ≠ 0) (t : I) (x : {x : (slicedType (n + 1)).Value // InHalf ε x}) :
    LastTimes (n + 1) :=
  ⟨x.1.2.1 + Pi.single (Fin.last (n + 1)) ((t : ℝ) * heightShift ε x.1.2.1), fun e ↦ by
    have he : ε * heightShift ε x.1.2.1 = |ε * x.1.2.1 (Fin.last (n + 1))| + 1 := by
      rw [heightShift]
      field_simp
    rcases x.2 with hx | ⟨a, ha⟩
    swap
    · exact ha (by simpa [Fin.castSucc_ne_last] using congrFun e a.castSucc)
    · have h0 := congrArg (ε * ·) (congrFun e (Fin.last (n + 1)))
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply, mul_zero, mul_add] at h0
      rw [mul_left_comm ε (t : ℝ), he] at h0
      have hx' : 0 < ε * x.1.2.1 (Fin.last (n + 1)) := hx
      nlinarith [t.2.1, abs_nonneg (ε * x.1.2.1 (Fin.last (n + 1)))]⟩

/-- The deformation of the values off the pole into those with height of the sign of `ε`. -/
def heightPush (h : ε ≠ 0) :
    C(I × HalfValue n ε, HalfValue n ε) where
  toFun z := ⟨(shearVectors z.2.1.1 ((z.1 : ℝ) * heightShift ε z.2.1.2.1)
      (poleDual ε z.2.1.2.1), shiftedTimes ε h z.1 z.2), by
    rcases z.2.2 with hx | ⟨a, ha⟩
    swap
    · exact Or.inr ⟨a, by simpa [shiftedTimes, Fin.castSucc_ne_last] using ha⟩
    · refine Or.inl ?_
      change 0 < ε * (z.2.1.2.1 + Pi.single (Fin.last (n + 1)) _ : Fin (n + 1 + 1) → ℝ)
        (Fin.last (n + 1))
      rw [Pi.add_apply, Pi.single_eq_same, mul_add]
      refine add_pos_of_pos_of_nonneg hx ?_
      rw [mul_left_comm, heightShift]
      refine mul_nonneg z.1.2.1 ?_
      rw [← mul_assoc]
      exact mul_nonneg (mul_self_nonneg ε) (div_nonneg (by positivity) (mul_self_nonneg ε))⟩
  continuous_toFun := by
    have hb : Continuous fun z : I × HalfValue n ε ↦
        z.2.1.2.1 :=
      continuous_subtype_val.comp (continuous_snd.comp
        ((partValue _ _ (inHalf_map ε)).continuous.comp continuous_snd))
    have he : Continuous fun z : I × HalfValue n ε ↦
        z.2.1.1 :=
      continuous_fst.comp ((partValue _ _ (inHalf_map ε)).continuous.comp continuous_snd)
    have hj : ∀ j, Continuous fun z : I × HalfValue n ε ↦ z.2.1.2.1 j :=
      fun j ↦ (continuous_apply j).comp hb
    have hmax := ((hj (Fin.last (n + 1))).const_mul ε).max
      (continuous_const (y := (0 : ℝ)))
    have hw : Continuous fun z : I × HalfValue n ε ↦
        poleWeight ε z.2.1.2.1 :=
      (continuous_finsetSum _ fun a _ ↦ (hj a.castSucc).mul (hj a.castSucc)).add (hmax.mul hmax)
    have hq : Continuous fun z : I × HalfValue n ε ↦
        poleDual ε z.2.1.2.1 :=
      (hw.inv₀ fun z ↦ (poleWeight_pos ε z.2.2).ne').smul
        (Continuous.finSnoc (continuous_pi fun a ↦ hj a.castSucc) (hmax.const_mul ε))
    have hs : Continuous fun z : I × HalfValue n ε ↦
        (z.1 : ℝ) * heightShift ε z.2.1.2.1 :=
      (continuous_subtype_val.comp continuous_fst).mul
        (((((hj (Fin.last (n + 1))).const_mul ε).abs.add continuous_const).div_const _).const_mul ε)
    have hr : Continuous fun z : I × HalfValue n ε ↦
        (z.1 : ℝ) * heightShift ε z.2.1.2.1 /
          (1 + (z.1 : ℝ) * heightShift ε z.2.1.2.1 * poleDual ε z.2.1.2.1 (Fin.last (n + 1))) :=
      hs.div (continuous_const.add (hs.mul ((continuous_apply _).comp hq))) fun z ↦ by
        have := mul_nonneg z.1.2.1 (heightShift_mul_poleDual_nonneg ε z.2.1.2.1)
        rw [mul_assoc]
        exact (show (0 : ℝ) < 1 + _ by linarith).ne'
    refine Continuous.subtype_mk (Continuous.prodMk (continuous_pi fun j ↦ ?_) ?_) _
    · exact ((continuous_apply j).comp he).sub
        ((hr.mul ((continuous_apply j).comp hq)).smul ((continuous_apply _).comp he))
    · exact (hb.add ((continuous_single (A := fun _ : Fin (n + 1 + 1) ↦ ℝ) (Fin.last (n + 1))).comp
        hs)).subtype_mk _

/-- **The half deforms into the height.** The bordisms with height of the sign of `ε` include by a
weak equivalence into those off the opposite pole, at every index. -/
theorem isWeakEquivalence_homOfLE_height (h : ε ≠ 0) (d : Local.Index (n + 1)) :
    HigherCat.IsWeakEquivalence
      ((Local.Sub.homOfLE (valueSub_mono (D := slicedType (n + 1)) (P := Height ε) (Q := InHalf ε)
        fun _ hx ↦ Or.inl hx)).app d) := by
  refine isWeakEquivalence_homOfLE_valueSub_of_part (slicedType (n + 1)) (InHalf ε) (inHalf_map ε)
    (Height ε) (fun _ hx ↦ Or.inl hx) (heightPush ε h) (fun t W x hx ↦ ?_) (fun x ↦ ?_)
    (fun x ↦ ?_) (fun t x hx ↦ ?_) d
  · have hnn := mul_nonneg t.2.1 (heightShift_mul_poleDual_nonneg ε x.1.2.1)
    exact isAdmissible_shear hx _ _ (poleDual_dotProduct ε (poleWeight_pos ε x.2).ne')
      (ne_of_gt (show (0 : ℝ) <
        1 + (t : ℝ) * heightShift ε x.1.2.1 * poleDual ε x.1.2.1 (Fin.last (n + 1)) by
          rw [mul_assoc]; linarith)) _ rfl
  · refine Subtype.ext (Prod.ext (funext fun j ↦ ?_) (Subtype.ext ?_))
    · change shearVectors x.1.1 (((0 : I) : ℝ) * heightShift ε x.1.2.1) _ j = x.1.1 j
      simp [shearVectors]
    · change x.1.2.1 + Pi.single _ (((0 : I) : ℝ) * heightShift ε x.1.2.1) = x.1.2.1
      simp
  · change 0 < ε * (x.1.2.1 + Pi.single (Fin.last (n + 1)) (((1 : I) : ℝ) * heightShift ε x.1.2.1) :
      Fin (n + 1 + 1) → ℝ) (Fin.last (n + 1))
    rw [Pi.add_apply, Pi.single_eq_same, mul_add, heightShift, Icc.coe_one, one_mul]
    field_simp
    linarith [neg_abs_le (ε * x.1.2.1 (Fin.last (n + 1)))]
  · change 0 < ε * (x.1.2.1 + Pi.single (Fin.last (n + 1)) ((t : ℝ) * _) :
      Fin (n + 1 + 1) → ℝ) (Fin.last (n + 1))
    rw [Pi.add_apply, Pi.single_eq_same, mul_add, heightShift]
    refine add_pos_of_pos_of_nonneg hx ?_
    rw [mul_left_comm]
    refine mul_nonneg t.2.1 ?_
    rw [← mul_assoc]
    exact mul_nonneg (mul_self_nonneg ε) (div_nonneg (by positivity) (mul_self_nonneg ε))

variable (h : ε ≠ 0)

/-- The tilt has height of the sign of `ε`. -/
theorem height_tiltValue (w : Fin (n + 1) → Ambient (n + 1)) : Height ε (tiltValue ε h w) := by
  change 0 < ε * _
  rw [tiltValue_last]
  exact mul_self_pos.2 h

variable (n) in
/-- The tilt into the bordisms with height of the sign of `ε`. -/
def tiltHeight : fieldBord (frameType (n + 1) (n + 1)) ⟶
    fieldBord (partType (slicedType (n + 1)) (Height ε) (height_map ε)) where
  app _ :=
    { app := fun _ ↦ ↾fun τ ↦
        CobordismLow.Opens.mapValue (E := partType (slicedType (n + 1)) (Height ε) (height_map ε))
          ⟨fun w ↦ ⟨tiltValue ε h w, height_tiltValue ε h w⟩,
            (tiltValue ε h).continuous.subtype_mk _⟩
          (τ : StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) _ _ _)
          fun p ↦ isAdmissible_tiltValue_value ε h
            (τ : StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) _ _ _) p
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := rfl

variable (n) in
/-- The first tangential parts, as a frame. -/
def initFrame : fieldBord (partType (slicedType (n + 1)) (Height ε) (height_map ε)) ⟶
    fieldBord (frameType (n + 1) (n + 1)) :=
  fieldBordMap (D := partType (slicedType (n + 1)) (Height ε) (height_map ε))
    (E := frameType (n + 1) (n + 1))
    ⟨fun x a ↦ x.1.1 a.castSucc, continuous_pi fun a ↦ (continuous_apply a.castSucc).comp
      (continuous_fst.comp (partValue _ _ (height_map ε)).continuous)⟩
    fun _ x hx ↦ ⟨linearIndependent_init hx (Height.last_ne_zero ε x.2),
      fun a ↦ hx.1 ▸ Submodule.subset_span (mem_range_self a.castSucc)⟩

/-- Values with height of the sign of `ε` on the way to tilts of their first parts. -/
def heightHomotopy :
    C(I × (partType (slicedType (n + 1)) (Height ε) (height_map ε)).Value,
      (partType (slicedType (n + 1)) (Height ε) (height_map ε)).Value) where
  toFun z :=
    let b : Fin (n + 1 + 1) → ℝ := (1 - (z.1 : ℝ)) • z.2.1.2.1 +
      (z.1 : ℝ) • tiltVector ε fun a ↦ z.2.1.1 a.castSucc
    have hb : 0 < ε * b (Fin.last (n + 1)) := by
      have hx : 0 < ε * z.2.1.2.1 (Fin.last (n + 1)) := z.2.2
      simp only [b, Pi.add_apply, Pi.smul_apply, smul_eq_mul, tiltVector_last]
      rcases eq_or_lt_of_le z.1.2.1 with ht | ht
      · rw [← ht]
        linarith
      · nlinarith [mul_pos ht (mul_self_pos.2 h), mul_nonneg (sub_nonneg.2 z.1.2.2) hx.le]
    ⟨(graphVector (Fin.last (n + 1)) b fun a ↦ z.2.1.1 a.castSucc,
      ⟨b, fun e ↦ by rw [e] at hb; simp at hb⟩), hb⟩
  continuous_toFun := by
    have hw : Continuous fun z :
        I × (partType (slicedType (n + 1)) (Height ε) (height_map ε)).Value ↦
          fun a : Fin (n + 1) ↦ z.2.1.1 a.castSucc :=
      continuous_pi fun a ↦ (continuous_apply a.castSucc).comp
        (continuous_fst.comp ((partValue _ _ (height_map ε)).continuous.comp continuous_snd))
    have ht : Continuous fun z :
        I × (partType (slicedType (n + 1)) (Height ε) (height_map ε)).Value ↦ (z.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hb : Continuous fun z :
        I × (partType (slicedType (n + 1)) (Height ε) (height_map ε)).Value ↦
          (1 - (z.1 : ℝ)) • z.2.1.2.1 + (z.1 : ℝ) • tiltVector ε fun a ↦ z.2.1.1 a.castSucc :=
      ((continuous_const.sub ht).smul (continuous_subtype_val.comp (continuous_snd.comp
        ((partValue _ _ (height_map ε)).continuous.comp continuous_snd)))).add
        (ht.smul ((continuous_tiltVector ε).comp hw))
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (hb.subtype_mk _)) _
    refine continuous_graphVector (Fin.last (n + 1)) hb hw fun z e ↦ ?_
    have hx : 0 < ε * z.2.1.2.1 (Fin.last (n + 1)) := z.2.2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, tiltVector_last] at e
    have := congrArg (ε * ·) e
    simp only [mul_add, mul_zero] at this
    rcases eq_or_lt_of_le z.1.2.1 with ht | ht
    · rw [← ht] at this
      linarith
    · nlinarith [mul_pos ht (mul_self_pos.2 h), mul_nonneg (sub_nonneg.2 z.1.2.2) hx.le]

/-- The tangential vectors on the way are the first parts, completed for the last times there. -/
theorem atTime_heightHomotopy (t : I)
    (x : (partType (slicedType (n + 1)) (Height ε) (height_map ε)).Value) :
    (atTime (heightHomotopy ε h) t x).1.1 =
      graphVector (Fin.last (n + 1)) (atTime (heightHomotopy ε h) t x).1.2.1
        fun a ↦ x.1.1 a.castSucc :=
  rfl

/-- At the first time the homotopy changes no admissible value. -/
theorem heightHomotopy_zero {W : Submodule ℝ (Ambient (n + 1))}
    {x : (partType (slicedType (n + 1)) (Height ε) (height_map ε)).Value}
    (hx : (slicedType (n + 1)).IsAdmissible W x.1) :
    atTime (heightHomotopy ε h) 0 x = x := by
  have hb : (atTime (heightHomotopy ε h) 0 x).1.2.1 = x.1.2.1 := by
    change (1 - ((0 : I) : ℝ)) • x.1.2.1 + ((0 : I) : ℝ) • _ = _
    simp
  refine Subtype.ext (Prod.ext ?_ (Subtype.ext hb))
  rw [atTime_heightHomotopy, hb]
  exact graphVector_init_eq hx (Height.last_ne_zero ε x.2)

/-- At the last time the homotopy gives the tilt of the first parts. -/
theorem heightHomotopy_one (x : (partType (slicedType (n + 1)) (Height ε) (height_map ε)).Value) :
    (atTime (heightHomotopy ε h) 1 x).1 = tiltValue ε h fun a ↦ x.1.1 a.castSucc := by
  have hb : (atTime (heightHomotopy ε h) 1 x).1.2.1 =
      tiltVector ε fun a ↦ x.1.1 a.castSucc := by
    change (1 - ((1 : I) : ℝ)) • x.1.2.1 + ((1 : I) : ℝ) • _ = _
    simp
  refine Prod.ext ?_ (Subtype.ext hb)
  rw [atTime_heightHomotopy, hb, graphVector_last]
  refine congrArg (Fin.snoc _) ?_
  simp

/-- The homotopy goes through admissible values. -/
theorem isAdmissible_heightHomotopy (t : I) {W : Submodule ℝ (Ambient (n + 1))}
    {x : (partType (slicedType (n + 1)) (Height ε) (height_map ε)).Value}
    (hx : (slicedType (n + 1)).IsAdmissible W x.1) :
    (slicedType (n + 1)).IsAdmissible W (atTime (heightHomotopy ε h) t x).1 := by
  have hlast : x.1.2.1 (Fin.last (n + 1)) ≠ 0 := Height.last_ne_zero ε x.2
  have e : (atTime (heightHomotopy ε h) t x).1 =
      (graphVector (Fin.last (n + 1)) (atTime (heightHomotopy ε h) t x).1.2.1
        (fun a ↦ x.1.1 a.castSucc),
        (atTime (heightHomotopy ε h) t x).1.2) :=
    Prod.ext (atTime_heightHomotopy ε h t x) rfl
  rw [e]
  exact isAdmissible_graphVector _ (linearIndependent_init hx hlast) (span_range_init hx hlast) _
    (Height.last_ne_zero ε (atTime (heightHomotopy ε h) t x).2)

/-- The tilt is a weak equivalence onto the values with height of the sign of `ε`. -/
theorem isWeakEquivalence_tiltHeight_app (d : Local.Index (n + 1)) :
    HigherCat.IsWeakEquivalence ((tiltHeight n ε h).app d) := by
  let D := partType (slicedType (n + 1)) (Height ε) (height_map ε)
  have hv : ∀ t W (x : D.Value), D.IsAdmissible W x →
      D.IsAdmissible W (atTime (heightHomotopy ε h) t x) :=
    fun t _ _ hx ↦ isAdmissible_heightHomotopy ε h t hx
  have e₀ : (fieldBordMap (D := D) (E := D) (atTime (heightHomotopy ε h) 0) (hv 0)).app d =
      𝟙 _ := by
    refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun τ ↦ ?_
    refine StructuredFamily.eq_of_value_eq ?_ fun p hp _ ↦ ?_
    · rfl
    · exact heightHomotopy_zero ε h ((τ.2 : TangentField D _).isAdmissible ⟨p, hp⟩)
  have e₁ : (fieldBordMap (D := D) (E := D) (atTime (heightHomotopy ε h) 1) (hv 1)).app d =
      (initFrame n ε).app d ≫ (tiltHeight n ε h).app d := by
    refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun τ ↦ ?_
    refine StructuredFamily.eq_of_value_eq ?_ fun p hp _ ↦ ?_
    · rfl
    · exact Subtype.ext (heightHomotopy_one ε h (value (D := D) τ ⟨p, hp⟩))
  refine isWeakEquivalence_of_homotopyInverse _ ((initFrame n ε).app d) ?_ ?_
  · refine congrArg HomotopyClass.mk
      (SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun τ ↦ ?_)
    refine StructuredFamily.eq_of_value_eq ?_ fun p hp _ ↦ funext fun a ↦ ?_
    · rfl
    exact Fin.snoc_castSucc (α := fun _ ↦ Ambient (n + 1)) _ _ a
  · rw [← e₁, ← e₀]
    exact (CobordismLow.Opens.homotopyClass_fieldBordMap_eq (D := D) (E := D)
      (heightHomotopy ε h) hv d).symm

/-- **The tilt is a weak equivalence onto the half at every index.** -/
theorem isWeakEquivalence_halfTilt_app (d : Local.Index (n + 1)) :
    HigherCat.IsWeakEquivalence ((halfTilt (n := n) h).app d) := by
  let D := partType (slicedType (n + 1)) (Height ε) (height_map ε)
  let j : fieldBord D ⟶ (valueSub D fun x ↦ Height ε x.1).toDiagram :=
    Local.Sub.lift (𝟙 _) _ fun {_ _} z p ↦ (value (D := D) z p).2
  have : IsIso j := Local.Sub.isIso_lift (𝟙 (fieldBord D)) (valueSub D fun x ↦ Height ε x.1)
    (fun {_ _} z p ↦ (value (D := D) z p).2) (fun {_ _} _ _ e ↦ e) fun {_ _} z _ ↦ ⟨z, rfl⟩
  have := isIso_ofPart (slicedType (n + 1)) (Height ε) (height_map ε) (Height ε) fun _ hx ↦ hx
  have e : halfTilt (n := n) h = tiltHeight n ε h ≫ j ≫
      ofPart (slicedType (n + 1)) (Height ε) (height_map ε) (Height ε) ≫
        Local.Sub.homOfLE (valueSub_mono fun _ hx ↦ Or.inl hx) := rfl
  rw [e]
  simp only [NatTrans.comp_app]
  exact (isWeakEquivalence_tiltHeight_app ε h d).comp ((isWeakEquivalence_of_isIso _).comp
    ((isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_homOfLE_height ε h d)))

/-- **Read in one more direction the tilt into a half is local.** -/
theorem isLocal_forgetLast_halfTilt :
    Local.IsLocal (Functor.whiskerLeft (forgetLast (n + 1)) (halfTilt (n := n) h)) :=
  CobordismLow.Local.isLocal_of_levelwise fun _ ↦ isWeakEquivalence_halfTilt_app ε h _

end CobordismGeneral.Values
