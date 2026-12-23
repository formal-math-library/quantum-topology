/-
Sectors between defects read from a representation on the circle.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleCoordinate
import Canon.Lemmas.ConformalNet.Dual.Stretched

/-!
# Sectors read from a circle

A reading of a defect from a net to itself turns its values around one defect point into values of
the net on arcs, allowing a segment of some width to be put in at the defect point. An upper and a
lower reading together with a coordinate make every representation of the net on the circle a
sector.

## Main definitions

* `ConformalNet.UpperReading`, `ConformalNet.LowerReading`: readings.
* `ConformalNet.UpperReading.identity`, `stretchedIdentity` and the lower ones: readings of the
  identity defect and of its stretching.
* `ConformalNet.Net.CircleRep.readSector`: the sector.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace BiInterval

/-- The arc of an interval around the upper defect point, the segment put in. -/
def upperArc (I : BiInterval) {w : ℝ} (hw : 0 ≤ w) : Interval :=
  ⟨I.lo, I.hi + w, by linarith [I.lt]⟩

/-- The arc of an interval around the lower defect point, the segment put in, in the oriented
coordinate. -/
def lowerArc (I : BiInterval) {w : ℝ} (hw : 0 ≤ w) : Interval :=
  ⟨-I.hi, w - I.lo, by linarith [I.lt]⟩

variable {I : BiInterval} {w w' p : ℝ}

/-- The arc of an interval around the upper defect point is shorter than the circle. -/
theorem length_upperArc_lt (hI : I.IsUpper) (hw : 0 ≤ w) (hw' : 0 ≤ w') (hp : p = 4 + w + w') :
    (I.upperArc hw).hi - (I.upperArc hw).lo < p := by
  show I.hi + w - I.lo < p
  linarith [hI.2.1, hI.2.2]

/-- The arc of an interval around the lower defect point is shorter than the circle. -/
theorem length_lowerArc_lt (hI : I.IsLower) (hw : 0 ≤ w) (hw' : 0 ≤ w') (hp : p = 4 + w' + w) :
    (I.lowerArc hw).hi - (I.lowerArc hw).lo < p := by
  show w - I.lo - -I.hi < p
  linarith [hI.2.1, hI.2.2]

/-- A white interval is shorter than the circle. -/
theorem length_white_lt {J : Interval} (hJ : J.IsWhite) (hw : 0 ≤ w) (hw' : 0 ≤ w')
    (hp : p = 4 + w + w') : J.hi - J.lo < p := by
  linarith [hJ.1, hJ.2]

/-- A black interval is shorter than the circle. -/
theorem length_black_lt {J : Interval} (hJ : J.IsBlack) (hw : 0 ≤ w) (hw' : 0 ≤ w')
    (hp : p = 4 + w + w') : J.hi - J.lo < p := by
  linarith [hJ.1, hJ.2]

/-- An embedding that is the identity of the coordinate stretches to such an embedding. -/
theorem Emb.stretch_toFun_of_forall_eq {J : BiInterval} {f : Emb I J}
    (h : ∀ u, (f.toFun u : ℝ) = u) (x : I.stretch.toInterval.carrier) :
    (f.stretch.toFun x : ℝ) = x := by
  show ite _ _ _ = (x : ℝ)
  rw [h]
  show (if (x : ℝ) ≤ 0 then unstretch x else if (x : ℝ) ≤ 2 then (x : ℝ) else unstretch x + 2) = x
  unfold unstretch
  split_ifs <;> ring

end BiInterval

section Reading

variable {A : Net} (D : BicolouredNet A A) {r : ℝ} (hr : 0 ≤ r)

/-- Maps from the values of a defect around the upper defect point to those of the net on arcs, with
a segment of width `r` put in at the point. -/
@[reducible] def UpperMaps :=
  ∀ I : BiInterval, I.positive = true → NormalStarAlgHom (D.alg I).alg (A.alg (I.upperArc hr)).alg

/-- Maps from the values of a defect around the lower defect point to those of the net on arcs, with
a segment of width `r` put in at the point. -/
@[reducible] def LowerMaps :=
  ∀ I : BiInterval, I.positive = false → NormalStarAlgHom (D.alg I).alg (A.alg (I.lowerArc hr)).alg

variable {D hr}

namespace UpperMaps

variable (f : UpperMaps D hr)

/-- Maps that respect inclusions of intervals. -/
@[reducible] def IsIsotone : Prop :=
  ∀ {I K : BiInterval} (hI : I.positive = true) (hK : K.positive = true) (h₁ : K.lo ≤ I.lo)
    (h₂ : I.hi ≤ K.hi) (g : Interval.Emb (I.upperArc hr) (K.upperArc hr)), (∀ t, (g t : ℝ) = t) →
      ∀ x, f K hK (D.map (BiInterval.Emb.incl h₁ h₂) x) = A.map g (f I hI x)

/-- Maps that read white intervals in their place. -/
@[reducible] def IsWhite : Prop :=
  ∀ {J : Interval} {I : BiInterval} (hI : I.positive = true) (h₁ : I.lo ≤ J.lo) (h₂ : J.hi < 0)
    (g : Interval.Emb J (I.upperArc hr)), (∀ t, (g t : ℝ) = t) →
      ∀ x, f I hI (D.white (BiInterval.WhiteEmb.incl h₁ h₂) x) = A.map g x

/-- Maps that read black intervals after the segment. -/
@[reducible] def IsBlack : Prop :=
  ∀ {J : Interval} {I : BiInterval} (hI : I.positive = true) (h₁ : 0 < J.lo) (h₂ : J.hi ≤ I.hi)
    (g : Interval.Emb J (I.upperArc hr)), (∀ t, (g t : ℝ) = t + r) →
      ∀ x, f I hI (D.black (BiInterval.BlackEmb.incl h₁ h₂) x) = A.map g x

end UpperMaps

namespace LowerMaps

variable (f : LowerMaps D hr)

/-- Maps that respect inclusions of intervals. -/
@[reducible] def IsIsotone : Prop :=
  ∀ {I K : BiInterval} (hI : I.positive = false) (hK : K.positive = false) (h₁ : K.lo ≤ I.lo)
    (h₂ : I.hi ≤ K.hi) (g : Interval.Emb (I.lowerArc hr) (K.lowerArc hr)), (∀ t, (g t : ℝ) = t) →
      ∀ x, f K hK (D.map (BiInterval.Emb.incl h₁ h₂) x) = A.map g (f I hI x)

/-- Maps that read white intervals after the segment. -/
@[reducible] def IsWhite : Prop :=
  ∀ {J : Interval} {I : BiInterval} (hI : I.positive = false) (h₁ : -2 < J.lo)
    (h₂ : I.lo ≤ -2 - J.hi) (g : Interval.Emb J (I.lowerArc hr)),
    (∀ t, (g t : ℝ) = t + (2 + r)) →
      ∀ x, f I hI (D.white (BiInterval.WhiteEmb.below h₁ h₂) x) = A.map g x

/-- Maps that read black intervals before the segment. -/
@[reducible] def IsBlack : Prop :=
  ∀ {J : Interval} {I : BiInterval} (hI : I.positive = false) (h₁ : J.hi < 2)
    (h₂ : 2 - J.lo ≤ I.hi) (g : Interval.Emb J (I.lowerArc hr)), (∀ t, (g t : ℝ) = t - 2) →
      ∀ x, f I hI (D.black (BiInterval.BlackEmb.below h₁ h₂) x) = A.map g x

end LowerMaps

end Reading

/-- A reading of a defect around the upper defect point. -/
structure UpperReading {A : Net} (D : BicolouredNet A A) where
  /-- The width of the segment put in. -/
  width : ℝ
  /-- It is not negative. -/
  width_nonneg : 0 ≤ width
  /-- The reading. -/
  hom : UpperMaps D width_nonneg
  /-- Isotony. -/
  incl : hom.IsIsotone
  /-- White intervals are read in their place. -/
  white : hom.IsWhite
  /-- Black intervals are read after the segment. -/
  black : hom.IsBlack

/-- A reading of a defect around the lower defect point. -/
structure LowerReading {A : Net} (D : BicolouredNet A A) where
  /-- The width of the segment put in. -/
  width : ℝ
  /-- It is not negative. -/
  width_nonneg : 0 ≤ width
  /-- The reading. -/
  hom : LowerMaps D width_nonneg
  /-- Isotony. -/
  incl : hom.IsIsotone
  /-- White intervals are read after the segment. -/
  white : hom.IsWhite
  /-- Black intervals are read before it. -/
  black : hom.IsBlack

namespace Net.CircleRep

variable {A : Net} (C : CircleRep A) {D E : BicolouredNet A A}

/-- The sector on a circle representation given by an upper and a lower reading. -/
def readSector (φ : CircleCoordinate) (u : UpperReading D) (l : LowerReading E)
    (hp : φ.period = 4 + u.width + l.width) : Sector D E where
  space := C.space
  white J h := C.readAct φ J (BiInterval.length_white_lt h u.width_nonneg l.width_nonneg hp)
  black J h := C.readAct (φ.translate u.width) J
    (BiInterval.length_black_lt h u.width_nonneg l.width_nonneg hp)
  upper I h := (C.readAct φ (I.upperArc u.width_nonneg)
    (BiInterval.length_upperArc_lt h u.width_nonneg l.width_nonneg hp)).comp
      (u.hom I h.1).toStarAlgHom
  lower I h := (C.readAct (φ.translate (2 + u.width)) (I.lowerArc l.width_nonneg)
    (BiInterval.length_lowerArc_lt h l.width_nonneg u.width_nonneg hp)).comp
      (l.hom I h.1).toStarAlgHom
  white_normal _ _ := C.readAct_normal _ _ _
  black_normal _ _ := C.readAct_normal _ _ _
  upper_normal I h := (C.readAct_normal φ (I.upperArc u.width_nonneg)
    (BiInterval.length_upperArc_lt h u.width_nonneg l.width_nonneg hp)).comp (u.hom I h.1)
  lower_normal I h :=
    (C.readAct_normal (φ.translate (2 + u.width)) (I.lowerArc l.width_nonneg)
      (BiInterval.length_lowerArc_lt h l.width_nonneg u.width_nonneg hp)).comp (l.hom I h.1)
  white_incl _ _ _ _ x := C.readAct_map_eq _ _ _ (fun _ => rfl) x
  black_incl _ _ _ _ x := C.readAct_map_eq _ _ _ (fun _ => rfl) x
  upper_incl {I K} hI hK h₁ h₂ x := by
    let g : Interval.Emb (I.upperArc u.width_nonneg) (K.upperArc u.width_nonneg) :=
      Interval.Emb.incl h₁ (show I.hi + u.width ≤ K.hi + u.width by linarith)
    refine (congrArg (C.readAct φ _
      (BiInterval.length_upperArc_lt hK u.width_nonneg l.width_nonneg hp))
      (u.incl hI.1 hK.1 h₁ h₂ g (fun _ => rfl) x)).trans ?_
    exact C.readAct_map_eq
      (BiInterval.length_upperArc_lt hI u.width_nonneg l.width_nonneg hp) _ g (fun _ => rfl) _
  lower_incl {I K} hI hK h₁ h₂ x := by
    let g : Interval.Emb (I.lowerArc l.width_nonneg) (K.lowerArc l.width_nonneg) :=
      Interval.Emb.incl (neg_le_neg h₂)
        (show l.width - I.lo ≤ l.width - K.lo by linarith)
    refine (congrArg (C.readAct (φ.translate _) _
      (BiInterval.length_lowerArc_lt hK l.width_nonneg u.width_nonneg hp))
      (l.incl hI.1 hK.1 h₁ h₂ g (fun _ => rfl) x)).trans ?_
    exact C.readAct_map_eq (φ := φ.translate (2 + u.width)) (ψ := φ.translate (2 + u.width))
      (BiInterval.length_lowerArc_lt hI l.width_nonneg u.width_nonneg hp) _ g (fun _ => rfl) _
  upper_white {J I} hJ hI h x := by
    let g : Interval.Emb J (I.upperArc u.width_nonneg) :=
      Interval.Emb.incl h (show J.hi ≤ I.hi + u.width by linarith [hJ.2, I.hi_pos, u.width_nonneg])
    refine (congrArg (C.readAct φ _
      (BiInterval.length_upperArc_lt hI u.width_nonneg l.width_nonneg hp))
      (u.white hI.1 h hJ.2 g (fun _ => rfl) x)).trans ?_
    exact C.readAct_map_eq
      (BiInterval.length_white_lt hJ u.width_nonneg l.width_nonneg hp) _ g (fun _ => rfl) x
  upper_black {J I} hJ hI h x := by
    let g : Interval.Emb J (I.upperArc u.width_nonneg) := Interval.Emb.shift u.width
      (show I.lo ≤ J.lo + u.width by linarith [hJ.1, I.lo_neg, u.width_nonneg])
      (show J.hi + u.width ≤ I.hi + u.width by linarith)
    refine (congrArg (C.readAct φ _
      (BiInterval.length_upperArc_lt hI u.width_nonneg l.width_nonneg hp))
      (u.black hI.1 hJ.1 h g (fun _ => rfl) x)).trans ?_
    exact C.readAct_map_eq (φ := φ.translate u.width) (ψ := φ)
      (BiInterval.length_black_lt hJ u.width_nonneg l.width_nonneg hp) _ g (fun _ => rfl) x
  lower_white {J I} hJ hI h x := by
    let g : Interval.Emb J (I.lowerArc l.width_nonneg) := Interval.Emb.shift (2 + l.width)
      (show -I.hi ≤ J.lo + (2 + l.width) by linarith [hJ.1, I.hi_pos, l.width_nonneg])
      (show J.hi + (2 + l.width) ≤ l.width - I.lo by linarith)
    refine (congrArg (C.readAct (φ.translate _) _
      (BiInterval.length_lowerArc_lt hI l.width_nonneg u.width_nonneg hp))
      (l.white hI.1 hJ.1 h g (fun _ => rfl) x)).trans ?_
    refine C.readAct_map (φ := φ) (ψ := φ.translate (2 + u.width))
      (BiInterval.length_white_lt hJ u.width_nonneg l.width_nonneg hp) _ g 1 (fun t => ?_) x
    show φ.toFun ((t : ℝ) + (2 + l.width) + (2 + u.width)) = _
    rw [show (t : ℝ) + (2 + l.width) + (2 + u.width) = t + φ.period by rw [hp]; ring, φ.periodic]
    norm_num
  lower_black {J I} hJ hI h x := by
    let g : Interval.Emb J (I.lowerArc l.width_nonneg) := Interval.Emb.shift (-2)
      (show -I.hi ≤ J.lo + -2 by linarith)
      (show J.hi + -2 ≤ l.width - I.lo by linarith [hJ.2, I.lo_neg, l.width_nonneg])
    refine (congrArg (C.readAct (φ.translate _) _
      (BiInterval.length_lowerArc_lt hI l.width_nonneg u.width_nonneg hp))
      (l.black hI.1 hJ.2 h g (fun t => (sub_eq_add_neg _ _).symm) x)).trans ?_
    refine C.readAct_map_eq (φ := φ.translate u.width) (ψ := φ.translate (2 + u.width))
      (BiInterval.length_black_lt hJ u.width_nonneg l.width_nonneg hp) _ g (fun t => ?_) x
    show φ.toFun ((t : ℝ) + -2 + (2 + u.width)) = φ.toFun (t + u.width)
    congr 1
    ring
  white_white_comm {J K} hJ hK h x y := by
    refine (C.readAct_comm _ _ ?_ ?_ x y).eq
    · exact φ.strictMono.monotone h
    · exact φ.le_add_four (by linarith [hJ.1, hK.2, u.width_nonneg, l.width_nonneg])
  black_black_comm {J K} hJ hK h x y := by
    refine (C.readAct_comm _ _ ?_ ?_ x y).eq
    · exact (φ.translate u.width).strictMono.monotone h
    · exact (φ.translate u.width).le_add_four
        (show K.hi ≤ J.lo + φ.period by linarith [hJ.1, hK.2, u.width_nonneg, l.width_nonneg])
  white_black_comm {J K} hJ hK x y := by
    refine (C.readAct_comm _ _ ?_ ?_ x y).eq
    · exact φ.strictMono.monotone (show J.hi ≤ K.lo + u.width by
        linarith [hJ.2, hK.1, u.width_nonneg])
    · exact φ.le_add_four (show K.hi + u.width ≤ J.lo + φ.period by
        linarith [hJ.1, hK.2, l.width_nonneg])
  white_upper_comm {J I} hJ hI h x y := by
    refine (C.readAct_comm
      (BiInterval.length_white_lt hJ u.width_nonneg l.width_nonneg hp)
      (BiInterval.length_upperArc_lt hI u.width_nonneg l.width_nonneg hp) ?_ ?_ x _).eq
    · exact φ.strictMono.monotone h
    · exact φ.le_add_four (show I.hi + u.width ≤ J.lo + φ.period by
        linarith [hJ.1, hI.2.2, l.width_nonneg])
  black_upper_comm {J I} hJ hI h x y := by
    refine (C.readAct_comm (φ := φ) (ψ := φ.translate u.width)
      (BiInterval.length_upperArc_lt hI u.width_nonneg l.width_nonneg hp)
      (BiInterval.length_black_lt hJ u.width_nonneg l.width_nonneg hp) ?_ ?_ _ x).eq.symm
    · exact φ.strictMono.monotone (show I.hi + u.width ≤ J.lo + u.width by linarith)
    · exact φ.le_add_four (show J.hi + u.width ≤ I.lo + φ.period by
        linarith [hJ.2, hI.2.1, l.width_nonneg])
  white_lower_comm {J I} hJ hI h x y := by
    refine (C.readAct_comm (φ := φ) (ψ := φ.translate (2 + u.width))
      (BiInterval.length_white_lt hJ u.width_nonneg l.width_nonneg hp)
      (BiInterval.length_lowerArc_lt hI l.width_nonneg u.width_nonneg hp) ?_ ?_ x _).eq
    · exact φ.strictMono.monotone (show J.hi ≤ -I.hi + (2 + u.width) by
        linarith [hJ.2, hI.2.2, u.width_nonneg])
    · exact φ.le_add_four (show l.width - I.lo + (2 + u.width) ≤ J.lo + φ.period by
        linarith [u.width_nonneg])
  black_lower_comm {J I} hJ hI h x y := by
    refine (C.readAct_comm (φ := φ.translate u.width) (ψ := φ.translate (2 + u.width))
      (BiInterval.length_black_lt hJ u.width_nonneg l.width_nonneg hp)
      (BiInterval.length_lowerArc_lt hI l.width_nonneg u.width_nonneg hp) ?_ ?_ x _).eq
    · exact φ.strictMono.monotone (show J.hi + u.width ≤ -I.hi + (2 + u.width) by linarith)
    · exact φ.le_add_four (show l.width - I.lo + (2 + u.width) ≤ J.lo + u.width + φ.period by
        linarith [hJ.1, hI.2.1, u.width_nonneg, l.width_nonneg])
  upper_lower_comm {I K} hI hK h₁ h₂ x y := by
    refine (C.readAct_comm (φ := φ) (ψ := φ.translate (2 + u.width))
      (BiInterval.length_upperArc_lt hI u.width_nonneg l.width_nonneg hp)
      (BiInterval.length_lowerArc_lt hK l.width_nonneg u.width_nonneg hp) ?_ ?_ _ _).eq
    · exact φ.strictMono.monotone (show I.hi + u.width ≤ -K.hi + (2 + u.width) by linarith)
    · exact φ.le_add_four (show l.width - K.lo + (2 + u.width) ≤ I.lo + φ.period by linarith)

/-- The upper half of a sector read from the circle, when its arc ends at the cuts of the vacuum
halves. -/
theorem readSector_upper_standard (φ : CircleCoordinate) (u : UpperReading D) (l : LowerReading E)
    (hp : φ.period = 4 + u.width + l.width)
    (g : Interval.Emb (BiInterval.standard.upperArc u.width_nonneg) upperHalf)
    (hg : ∀ t, (g t : ℝ) = φ.toFun t) (x : (D.alg BiInterval.standard).Elements) :
    (C.readSector φ u l hp).toBimodule.left x =
      C.act upperHalf upperHalf_length (A.map g (u.hom BiInterval.standard rfl x)) :=
  (C.act_map_eq_readAct
    (BiInterval.length_upperArc_lt BiInterval.isUpper_standard u.width_nonneg l.width_nonneg hp)
    upperHalf_length g hg _).symm

/-- The lower half of a sector read from the circle, when its arc ends at the cuts of the vacuum
halves. -/
theorem readSector_lower_standard (φ : CircleCoordinate) (u : UpperReading D) (l : LowerReading E)
    (hp : φ.period = 4 + u.width + l.width)
    (g : Interval.Emb (BiInterval.standard.reverse.lowerArc l.width_nonneg) lowerHalf)
    (hg : ∀ t, (g t : ℝ) = φ.toFun (t + (2 + u.width)))
    (y : (E.alg BiInterval.standard).Elements) :
    ((C.readSector φ u l hp).toBimodule.right y).unop =
      C.act lowerHalf lowerHalf_length (A.map g (l.hom BiInterval.standard.reverse rfl
        (E.map BiInterval.standard.flip y))) :=
  (C.act_map_eq_readAct (φ := φ.translate (2 + u.width))
    (BiInterval.length_lowerArc_lt BiInterval.isLower_standard_reverse l.width_nonneg
      u.width_nonneg hp)
    lowerHalf_length g hg _).symm

end Net.CircleRep

namespace UpperReading

variable (A : Net)

/-- The reading of the identity defect around the upper defect point. -/
def identity : UpperReading (BicolouredNet.identity A) where
  width := 0
  width_nonneg := le_rfl
  hom I hI := A.normalMapHom
    (Interval.Emb.incl (I := I.oriented)
      (by simp [BiInterval.upperArc, BiInterval.oriented, hI])
      (by simp [BiInterval.upperArc, BiInterval.oriented, hI]))
    (Interval.Emb.isPreserving_incl _ _)
  incl {I K} hI hK h₁ h₂ g hg x := by
    refine ((A.map_comp _ _ x).symm.trans (Eq.trans ?_ (A.map_comp g _ x)))
    refine A.map_congr ?_ x
    intro t
    refine Eq.trans ?_ (hg _).symm
    show K.sign * (I.sign * (t : ℝ)) = t
    simp [BiInterval.sign, hI, hK]
  white {J I} hI h₁ h₂ g hg x := by
    refine ((A.map_comp _ _ x).symm.trans (A.map_congr (fun t => ?_) x))
    rw [hg]
    show I.sign * (t : ℝ) = t
    simp [BiInterval.sign, hI]
  black {J I} hI h₁ h₂ g hg x := by
    refine ((A.map_comp _ _ x).symm.trans (A.map_congr (fun t => ?_) x))
    rw [hg]
    show I.sign * (t : ℝ) = t + 0
    simp [BiInterval.sign, hI]

/-- The reading of the stretched identity defect around the upper defect point. -/
def stretchedIdentity : UpperReading (BicolouredNet.identity A).stretched where
  width := 2
  width_nonneg := two_pos.le
  hom I hI := A.normalMapHom
    (Interval.Emb.incl (I := I.stretch.oriented)
      (by simp [BiInterval.upperArc, BiInterval.oriented, BiInterval.stretch, hI])
      (by simp [BiInterval.upperArc, BiInterval.oriented, BiInterval.stretch, hI]))
    (Interval.Emb.isPreserving_incl _ _)
  incl {I K} hI hK h₁ h₂ g hg x := by
    refine ((A.map_comp _ _ x).symm.trans (Eq.trans ?_ (A.map_comp g _ x)))
    refine A.map_congr ?_ x
    intro t
    refine Eq.trans ?_ (hg _).symm
    show K.stretch.sign *
      ((BiInterval.Emb.incl h₁ h₂).stretch.toFun (I.stretch.ofOriented t) : ℝ) = t
    rw [BiInterval.Emb.stretch_toFun_of_forall_eq (f := BiInterval.Emb.incl h₁ h₂) fun _ => rfl]
    show K.stretch.sign * (I.stretch.sign * (t : ℝ)) = t
    simp [BiInterval.sign, BiInterval.stretch, hI, hK]
  white {J I} hI h₁ h₂ g hg x := by
    refine ((A.map_comp _ _ x).symm.trans (A.map_congr (fun t => ?_) x))
    rw [hg]
    show I.stretch.sign * (t : ℝ) = t
    simp [BiInterval.sign, BiInterval.stretch, hI]
  black {J I} hI h₁ h₂ g hg x := by
    refine ((A.map_comp _ _ x).symm.trans (A.map_congr (fun t => ?_) x))
    rw [hg]
    show I.stretch.sign * ((t : ℝ) + 2) = t + 2
    simp [BiInterval.sign, BiInterval.stretch, hI]

end UpperReading

namespace LowerReading

variable (A : Net)

/-- The reading of the identity defect around the lower defect point. -/
def identity : LowerReading (BicolouredNet.identity A) where
  width := 0
  width_nonneg := le_rfl
  hom I hI := A.normalMapHom
    (Interval.Emb.incl (I := I.oriented)
      (by simp [BiInterval.lowerArc, BiInterval.oriented, hI])
      (by simp [BiInterval.lowerArc, BiInterval.oriented, hI]))
    (Interval.Emb.isPreserving_incl _ _)
  incl {I K} hI hK h₁ h₂ g hg x := by
    refine ((A.map_comp _ _ x).symm.trans (Eq.trans ?_ (A.map_comp g _ x)))
    refine A.map_congr ?_ x
    intro t
    refine Eq.trans ?_ (hg _).symm
    show K.sign * (I.sign * (t : ℝ)) = t
    simp [BiInterval.sign, hI, hK]
  white {J I} hI h₁ h₂ g hg x := by
    refine ((A.map_comp _ _ x).symm.trans (A.map_congr (fun t => ?_) x))
    rw [hg]
    show I.sign * (-2 - (t : ℝ)) = t + (2 + 0)
    rw [show I.sign = -1 by simp [BiInterval.sign, hI]]
    ring
  black {J I} hI h₁ h₂ g hg x := by
    refine ((A.map_comp _ _ x).symm.trans (A.map_congr (fun t => ?_) x))
    rw [hg]
    show I.sign * (2 - (t : ℝ)) = t - 2
    rw [show I.sign = -1 by simp [BiInterval.sign, hI]]
    ring

/-- The reading of the stretched identity defect around the lower defect point. -/
def stretchedIdentity : LowerReading (BicolouredNet.identity A).stretched where
  width := 2
  width_nonneg := two_pos.le
  hom I hI := A.normalMapHom
    (Interval.Emb.shift (I := I.stretch.oriented) 2
      (by simp [BiInterval.lowerArc, BiInterval.oriented, BiInterval.stretch, hI])
      (le_of_eq (by
        simp [BiInterval.lowerArc, BiInterval.oriented, BiInterval.stretch, hI]
        ring)))
    (Interval.Emb.isPreserving_shift _ _ _)
  incl {I K} hI hK h₁ h₂ g hg x := by
    refine ((A.map_comp _ _ x).symm.trans (Eq.trans ?_ (A.map_comp g _ x)))
    refine A.map_congr ?_ x
    intro t
    refine Eq.trans ?_ (hg _).symm
    show K.stretch.sign *
      ((BiInterval.Emb.incl h₁ h₂).stretch.toFun (I.stretch.ofOriented t) : ℝ) + 2 = t + 2
    rw [BiInterval.Emb.stretch_toFun_of_forall_eq (f := BiInterval.Emb.incl h₁ h₂) fun _ => rfl]
    show K.stretch.sign * (I.stretch.sign * (t : ℝ)) + 2 = t + 2
    simp [BiInterval.sign, BiInterval.stretch, hI, hK]
  white {J I} hI h₁ h₂ g hg x := by
    refine ((A.map_comp _ _ x).symm.trans (A.map_congr (fun t => ?_) x))
    rw [hg]
    show I.stretch.sign * (-2 - (t : ℝ)) + 2 = t + (2 + 2)
    rw [show I.stretch.sign = -1 by simp [BiInterval.sign, BiInterval.stretch, hI]]
    ring
  black {J I} hI h₁ h₂ g hg x := by
    refine ((A.map_comp _ _ x).symm.trans (A.map_congr (fun t => ?_) x))
    rw [hg]
    show I.stretch.sign * ((2 - (t : ℝ)) + 2) + 2 = t - 2
    rw [show I.stretch.sign = -1 by simp [BiInterval.sign, BiInterval.stretch, hI]]
    ring

end LowerReading

end ConformalNet
