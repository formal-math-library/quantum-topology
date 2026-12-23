/-
Splicing of a disc at each of the three vertices of a triangle.
-/
import Canon.Lemmas.FloerAnalysis.TRI.DiscShift
import Canon.Lemmas.FloerAnalysis.TRI.PolygonClass

/-!
# Splicing a disc at a vertex of a triangle

A disc that ends at the first vertex of a triangle, or at its second, or begins at its third,
splices with it to a triangle.  The class of the result depends only on the two classes: neither
on the representatives nor on the shape of the neck, that is on the two lengths of the
translations that pinch the disc.  With necks of long translations the spliced maps are the
configurations near which the ends of the spaces of holomorphic triangles lie
(Ozsváth and Szabó, proof of Theorem 8.12).

## Main results

* `FloerAnalysis.spliceFirst`, `FloerAnalysis.spliceSecond`, `FloerAnalysis.spliceThird`: the
  three operations on classes.
* `FloerAnalysis.spliceFirst_eq`, `FloerAnalysis.spliceSecond_eq`,
  `FloerAnalysis.spliceThird_eq`: they are read with any neck.
-/

noncomputable section

open Complex Metric Set HeegaardFloer
open scoped Topology unitInterval

namespace FloerAnalysis

variable {X : Type*} [TopologicalSpace X]

namespace Pinch

/-- The pinch `P` takes maps with the boundary conditions `B₁` and `B₂`, both fixed to `m` at
the node, to maps with the boundary condition `B`. -/
structure Fits (P : Pinch) (B₁ B₂ B : closedBall (0 : ℂ) 1 → Set X) (m : X) : Prop where
  node₁ : B₁ P.node₁ ⊆ {m}
  node₂ : B₂ P.node₂ ⊆ {m}
  lower : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → z ∈ P.lower → B₁ (P.fst z) ⊆ B z
  upper : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → z ∈ P.upper → B₂ (P.snd z) ⊆ B z

variable {P : Pinch} {B₁ B₂ B : closedBall (0 : ℂ) 1 → Set X} {m : X}
  {Q₁ Q₂ Q : C(closedBall (0 : ℂ) 1, X) → Prop} {u₁ u₂ : C(closedBall (0 : ℂ) 1, X)}

/-- The two maps agree at the node. -/
theorem Fits.eq_node (hP : P.Fits B₁ B₂ B m) (h₁ : BoundaryIn B₁ u₁) (h₂ : BoundaryIn B₂ u₂) :
    u₁ P.node₁ = u₂ P.node₂ := by
  rw [mem_singleton_iff.1 (hP.node₁ (h₁ _ P.norm_node₁)),
    mem_singleton_iff.1 (hP.node₂ (h₂ _ P.norm_node₂))]

/-- A homotopy keeps an equivalent condition. -/
theorem homotopicWith_congr {u v : C(closedBall (0 : ℂ) 1, X)} (h : ∀ w, Q₁ w → Q w)
    (H : ContinuousMap.HomotopicWith u v Q₁) : ContinuousMap.HomotopicWith u v Q := by
  obtain ⟨H⟩ := H
  exact ⟨{ toHomotopy := H.toHomotopy, prop' := fun t => h _ (H.prop' t) }⟩

/-- Splicing of homotopy classes of maps with such boundary conditions. -/
def Fits.spliceClass (hP : P.Fits B₁ B₂ B m) (h₁ : ∀ u, Q₁ u ↔ BoundaryIn B₁ u)
    (h₂ : ∀ u, Q₂ u ↔ BoundaryIn B₂ u) (h : ∀ u, Q u ↔ BoundaryIn B u) :
    (Quot fun a b : {u // Q₁ u} => ContinuousMap.HomotopicWith a.1 b.1 Q₁) →
      (Quot fun a b : {u // Q₂ u} => ContinuousMap.HomotopicWith a.1 b.1 Q₂) →
        Quot fun a b : {u // Q u} => ContinuousMap.HomotopicWith a.1 b.1 Q :=
  Quot.lift₂
    (fun a b => Quot.mk _ ⟨P.splice a.1 b.1 (hP.eq_node ((h₁ _).1 a.2) ((h₂ _).1 b.2)),
      (h _).2 (boundaryIn_splice ((h₁ _).1 a.2) ((h₂ _).1 b.2) hP.lower hP.upper)⟩)
    (fun a b b' hb => Quot.sound (homotopicWith_congr (fun w => (h w).2)
      (homotopicWith_splice (ContinuousMap.HomotopicWith.refl _ ((h₁ _).1 a.2))
        (homotopicWith_congr (fun w => (h₂ w).1) hb) hP.node₁ hP.node₂
        (hP.eq_node ((h₁ _).1 a.2) ((h₂ _).1 b.2)) (hP.eq_node ((h₁ _).1 a.2) ((h₂ _).1 b'.2))
        hP.lower hP.upper)))
    fun a a' b ha => Quot.sound (homotopicWith_congr (fun w => (h w).2)
      (homotopicWith_splice (homotopicWith_congr (fun w => (h₁ w).1) ha)
        (ContinuousMap.HomotopicWith.refl _ ((h₂ _).1 b.2)) hP.node₁ hP.node₂
        (hP.eq_node ((h₁ _).1 a.2) ((h₂ _).1 b.2)) (hP.eq_node ((h₁ _).1 a'.2) ((h₂ _).1 b.2))
        hP.lower hP.upper))

end Pinch

/-! ### Necks -/

namespace ShiftProfile

/-- The length that is `0` up to `a` and `-1` from `b` on, linear between. -/
def rampDown (a b : ℝ) (hab : a < b) (ha : -1 ≤ a) : ShiftProfile where
  toFun := ⟨fun t => -(projIcc (0 : ℝ) 1 zero_le_one ((t - a) / (b - a)) : ℝ), by fun_prop⟩
  mem t := by
    have h := (projIcc (0 : ℝ) 1 zero_le_one ((t - a) / (b - a))).2
    exact ⟨neg_le_neg h.2, (neg_nonpos.2 h.1).trans zero_le_one⟩
  lt_one := (neg_nonpos.2 (projIcc (0 : ℝ) 1 zero_le_one ((1 - a) / (b - a))).2.1).trans_lt
    zero_lt_one
  neg_one_lt := by
    change (-1 : ℝ) < -(projIcc (0 : ℝ) 1 zero_le_one ((-1 - a) / (b - a)) : ℝ)
    rw [projIcc_of_le_left zero_le_one
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
    norm_num

/-- The length that is `1` up to `a` and `0` from `b` on, linear between. -/
def rampUp (a b : ℝ) (hab : a < b) (hb : b ≤ 1) : ShiftProfile where
  toFun := ⟨fun t => (projIcc (0 : ℝ) 1 zero_le_one ((b - t) / (b - a)) : ℝ), by fun_prop⟩
  mem t := by
    have h := (projIcc (0 : ℝ) 1 zero_le_one ((b - t) / (b - a))).2
    exact ⟨(show (-1 : ℝ) ≤ 0 by norm_num).trans h.1, h.2⟩
  lt_one := by
    change (projIcc (0 : ℝ) 1 zero_le_one ((b - 1) / (b - a)) : ℝ) < 1
    rw [projIcc_of_le_left zero_le_one
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
    norm_num
  neg_one_lt := (show (-1 : ℝ) < 0 by norm_num).trans_le
    (projIcc (0 : ℝ) 1 zero_le_one ((b - -1) / (b - a))).2.1

/-- The values of `rampDown` are never positive, `0` up to `a` and `-1` from `b` on. -/
theorem rampDown_apply (a b : ℝ) (hab : a < b) (ha : -1 ≤ a) (t : ℝ) :
    (rampDown a b hab ha).toFun t ≤ 0 ∧ (t ≤ a → (rampDown a b hab ha).toFun t = 0) ∧
      (b ≤ t → (rampDown a b hab ha).toFun t = -1) := by
  have hb : 0 < b - a := sub_pos.2 hab
  refine ⟨neg_nonpos.2 (projIcc (0 : ℝ) 1 zero_le_one _).2.1, fun ht => ?_, fun ht => ?_⟩
  · simp [rampDown, projIcc_of_le_left zero_le_one
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) hb.le)]
  · simp [rampDown, projIcc_of_right_le zero_le_one
      ((one_le_div hb).2 (by linarith : b - a ≤ t - a))]

/-- The values of `rampUp` are never negative, `1` up to `a` and `0` from `b` on. -/
theorem rampUp_apply (a b : ℝ) (hab : a < b) (hb' : b ≤ 1) (t : ℝ) :
    0 ≤ (rampUp a b hab hb').toFun t ∧ (t ≤ a → (rampUp a b hab hb').toFun t = 1) ∧
      (b ≤ t → (rampUp a b hab hb').toFun t = 0) := by
  have hb : 0 < b - a := sub_pos.2 hab
  refine ⟨(projIcc (0 : ℝ) 1 zero_le_one _).2.1, fun ht => ?_, fun ht => ?_⟩
  · exact congrArg Subtype.val (projIcc_of_right_le zero_le_one
      ((one_le_div hb).2 (by linarith : b - a ≤ b - t)))
  · exact congrArg Subtype.val (projIcc_of_le_left zero_le_one
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) hb.le))

end ShiftProfile

/-- A neck at an incoming vertex: the length `f` of the disc part is `-1` from the height `α` on,
and the length `g` of the polygon part is `1` up to `α`, never negative, and `0` above height
zero. -/
structure IsIncomingNeck (α : ℝ) (f g : ShiftProfile) : Prop where
  fst_eq : ∀ t ∈ Icc α 1, f.toFun t = -1
  snd_eq : ∀ t ∈ Icc (-1) α, g.toFun t = 1
  nonneg : ∀ t, 0 ≤ g.toFun t
  eq_zero : ∀ t ∈ Icc (0 : ℝ) 1, g.toFun t = 0

/-- A neck at an outgoing vertex: the length `f` of the polygon part is `-1` from the height `α`
on, never positive, and `0` below height zero, and the length `g` of the disc part is `1` up to
`α`. -/
structure IsOutgoingNeck (α : ℝ) (f g : ShiftProfile) : Prop where
  fst_eq : ∀ t ∈ Icc α 1, f.toFun t = -1
  snd_eq : ∀ t ∈ Icc (-1) α, g.toFun t = 1
  nonpos : ∀ t, f.toFun t ≤ 0
  eq_zero : ∀ t ∈ Icc (-1 : ℝ) 0, f.toFun t = 0

variable {α α' : ℝ} {f g f' g' : ShiftProfile}

/-- An incoming neck lies strictly between the heights `-1` and `0`. -/
theorem IsIncomingNeck.mem_Ioo (h : IsIncomingNeck α f g) : α ∈ Ioo (-1 : ℝ) 0 := by
  constructor
  · by_contra hc
    have := h.fst_eq (-1) ⟨not_lt.1 hc, by norm_num⟩
    linarith [f.neg_one_lt]
  · by_contra hc
    have := h.snd_eq 0 ⟨by norm_num, not_lt.1 hc⟩
    linarith [h.eq_zero 0 ⟨le_rfl, zero_le_one⟩]

/-- An outgoing neck lies strictly between the heights `0` and `1`. -/
theorem IsOutgoingNeck.mem_Ioo (h : IsOutgoingNeck α f g) : α ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · by_contra hc
    have := h.fst_eq 0 ⟨not_lt.1 hc, zero_le_one⟩
    linarith [h.eq_zero 0 ⟨by norm_num, le_rfl⟩]
  · by_contra hc
    have := h.snd_eq 1 ⟨by norm_num, not_lt.1 hc⟩
    linarith [g.lt_one]

/-- Incoming necks that are valid at both heights interpolate to incoming necks. -/
theorem IsIncomingNeck.mix (h : IsIncomingNeck (min α α') f g) (h' : IsIncomingNeck (min α α') f' g')
    (hg : ∀ t ∈ Icc (-1) (max α α'), g.toFun t = 1)
    (hg' : ∀ t ∈ Icc (-1) (max α α'), g'.toFun t = 1) (s : I) :
    IsIncomingNeck ((1 - (s : ℝ)) * α + s * α') (f.mix f' s) (g.mix g' s) := by
  have hs := s.2
  have hlo : min α α' ≤ (1 - (s : ℝ)) * α + s * α' := by
    nlinarith [min_le_left α α', min_le_right α α', hs.1, hs.2]
  have hhi : (1 - (s : ℝ)) * α + s * α' ≤ max α α' := by
    nlinarith [le_max_left α α', le_max_right α α', hs.1, hs.2]
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t => ?_, fun t ht => ?_⟩ <;>
    simp only [ShiftProfile.mix, ContinuousMap.coe_mk]
  · rw [h.fst_eq t ⟨hlo.trans ht.1, ht.2⟩, h'.fst_eq t ⟨hlo.trans ht.1, ht.2⟩]
    ring
  · rw [hg t ⟨ht.1, ht.2.trans hhi⟩, hg' t ⟨ht.1, ht.2.trans hhi⟩]
    ring
  · nlinarith [h.nonneg t, h'.nonneg t, hs.1, hs.2]
  · rw [h.eq_zero t ht, h'.eq_zero t ht]
    ring

/-- Outgoing necks that are valid at both heights interpolate to outgoing necks. -/
theorem IsOutgoingNeck.mix (h : IsOutgoingNeck (max α α') f g) (h' : IsOutgoingNeck (max α α') f' g')
    (hf : ∀ t ∈ Icc (min α α') 1, f.toFun t = -1)
    (hf' : ∀ t ∈ Icc (min α α') 1, f'.toFun t = -1) (s : I) :
    IsOutgoingNeck ((1 - (s : ℝ)) * α + s * α') (f.mix f' s) (g.mix g' s) := by
  have hs := s.2
  have hlo : min α α' ≤ (1 - (s : ℝ)) * α + s * α' := by
    nlinarith [min_le_left α α', min_le_right α α', hs.1, hs.2]
  have hhi : (1 - (s : ℝ)) * α + s * α' ≤ max α α' := by
    nlinarith [le_max_left α α', le_max_right α α', hs.1, hs.2]
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t => ?_, fun t ht => ?_⟩ <;>
    simp only [ShiftProfile.mix, ContinuousMap.coe_mk]
  · rw [hf t ⟨hlo.trans ht.1, ht.2⟩, hf' t ⟨hlo.trans ht.1, ht.2⟩]
    ring
  · rw [h.snd_eq t ⟨ht.1, ht.2.trans hhi⟩, h'.snd_eq t ⟨ht.1, ht.2.trans hhi⟩]
    ring
  · nlinarith [h.nonpos t, h'.nonpos t, hs.1, hs.2]
  · rw [h.eq_zero t ht, h'.eq_zero t ht]
    ring

/-- The standard incoming neck. -/
theorem isIncomingNeck_ramp {a α b : ℝ} (ha : -1 ≤ a) (haα : a < α) (hαb : α < b) (hb : b ≤ 0) :
    IsIncomingNeck α (.rampDown a α haα ha) (.rampUp α b hαb (hb.trans zero_le_one)) :=
  ⟨fun t ht => (ShiftProfile.rampDown_apply a α haα ha t).2.2 ht.1,
    fun t ht => (ShiftProfile.rampUp_apply α b hαb _ t).2.1 ht.2,
    fun t => (ShiftProfile.rampUp_apply α b hαb _ t).1,
    fun t ht => (ShiftProfile.rampUp_apply α b hαb _ t).2.2 (hb.trans ht.1)⟩

/-- The standard outgoing neck. -/
theorem isOutgoingNeck_ramp {a α b : ℝ} (ha : 0 ≤ a) (haα : a < α) (hαb : α < b) (hb : b ≤ 1) :
    IsOutgoingNeck α (.rampDown a α haα (by linarith)) (.rampUp α b hαb hb) :=
  ⟨fun t ht => (ShiftProfile.rampDown_apply a α haα _ t).2.2 ht.1,
    fun t ht => (ShiftProfile.rampUp_apply α b hαb hb t).2.1 ht.2,
    fun t => (ShiftProfile.rampDown_apply a α haα _ t).1,
    fun t ht => (ShiftProfile.rampDown_apply a α haα _ t).2.1 (ht.2.trans ha)⟩

/-- The pinch of an incoming neck in the coordinate turned by `r`, the polygon part turned back
by `r'`. -/
def IsIncomingNeck.pinch (h : IsIncomingNeck α f g) (r r' : Circle) : Pinch :=
  shiftPinch r 1 r' α f g h.fst_eq h.snd_eq

/-- The pinch of an outgoing neck. -/
def IsOutgoingNeck.pinch (h : IsOutgoingNeck α f g) : Pinch :=
  shiftPinch 1 1 1 α f g h.fst_eq h.snd_eq

/-! ### The boundary conditions of the three splices -/

variable {Ta Tb Tc : Set X} {x x' y y' v v' : X}

section Fits

omit [TopologicalSpace X]

/-- The point `i` of the circle group. -/
def circleI : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.2 norm_I⟩

/-- The point `-i` of the circle group. -/
def circleNegI : Circle := ⟨-Complex.I, mem_sphere_zero_iff_norm.2 (by rw [norm_neg, norm_I])⟩

/-- On the circle a translation of varying length keeps the two edges. -/
theorem re_discShiftFun_sign (f : ShiftProfile) (w : ℂ) :
    (0 ≤ w.re → 0 ≤ (discShiftFun f 1 w).re) ∧ (w.re ≤ 0 → (discShiftFun f 1 w).re ≤ 0) := by
  obtain ⟨k, hk, e⟩ := re_discShiftFun f w
  rw [e]
  exact ⟨mul_nonneg hk, mul_nonpos_of_nonneg_of_nonpos hk⟩

/-- The neck at the first vertex fits the bigon and the two triangles. -/
theorem IsIncomingNeck.fits_first (h : IsIncomingNeck α f g) :
    (h.pinch 1 1).Fits (discBoundary Ta Tb x x') (triangleBoundary Ta Tb Tc x' y v)
      (triangleBoundary Ta Tb Tc x y v) x' := by
  obtain ⟨hα1, hα0⟩ := h.mem_Ioo
  refine ⟨fun p hp => hp.2.1 (by simp [IsIncomingNeck.pinch, shiftPinch, turnedI]),
    fun p hp => hp.1 (by simp [IsIncomingNeck.pinch, shiftPinch, turnedNegI]),
    fun z hz hmem p hp => ?_, fun z hz hmem p hp => ?_⟩
  · change discHeight ((1 : Circle) * (z : ℂ)) ≤ α at hmem
    rw [Circle.coe_one, one_mul, discHeight_of_norm_eq_one hz] at hmem
    obtain ⟨hre, hre'⟩ := re_discShiftFun_sign f z
    have e : ((h.pinch 1 1).fst z : ℂ) = discShiftFun f 1 z := by
      simp [IsIncomingNeck.pinch, shiftPinch, coe_discShift]
    obtain ⟨h1, -, h3, h4⟩ := hp
    rw [e] at h1 h3 h4
    refine ⟨fun hzv => h1 (by rw [hzv, discShiftFun_neg_I]), fun hzv => ?_, fun hzv => ?_,
      fun hr => h3 (hre hr), fun hr _ => h4 (hre' hr), fun _ hi => ?_⟩
    · rw [hzv] at hmem
      simp at hmem
      linarith
    · rw [hzv, I_im] at hmem
      linarith
    · linarith
  · change α ≤ discHeight ((1 : Circle) * (z : ℂ)) at hmem
    rw [Circle.coe_one, one_mul, discHeight_of_norm_eq_one hz] at hmem
    obtain ⟨hre, hre'⟩ := re_discShiftFun_sign g z
    have hid : 0 ≤ (z : ℂ).im → discShiftFun g 1 z = z := fun hi =>
      discShiftFun_eq_self g (by
        rw [discHeight_of_norm_eq_one hz]
        exact h.eq_zero _ ⟨hi, (le_abs_self _).trans ((abs_im_le_norm _).trans hz.le)⟩)
    have e : ((h.pinch 1 1).snd z : ℂ) = discShiftFun g 1 z := by
      simp [IsIncomingNeck.pinch, shiftPinch, coe_discShift]
    obtain ⟨-, h2, h3, h4, h5, h6⟩ := hp
    rw [e] at h2 h3 h4 h5 h6
    refine ⟨fun hzv => ?_, fun hzv => h2 (by rw [hid (by simp [hzv]), hzv]),
      fun hzv => h3 (by rw [hid (by simp [hzv]), hzv]), fun hr => h4 (hre hr),
      fun hr hi => h5 (hre' hr) (im_discShiftFun_nonpos g hz hi (h.nonneg _)),
      fun hr hi => h6 (hre' hr) (by rwa [hid hi])⟩
    rw [hzv, neg_im, I_im] at hmem
    linarith

/-- The neck at the second vertex fits the bigon and the two triangles. -/
theorem IsIncomingNeck.fits_second (h : IsIncomingNeck α f g) :
    (h.pinch circleI circleNegI).Fits (discBoundary Tb Tc y y')
      (triangleBoundary Ta Tb Tc x y' v) (triangleBoundary Ta Tb Tc x y v) y' := by
  obtain ⟨hα1, hα0⟩ := h.mem_Ioo
  refine ⟨fun p hp => hp.2.1 (by simp [IsIncomingNeck.pinch, shiftPinch, turnedI]),
    fun p hp => hp.2.1 (by
      simp [IsIncomingNeck.pinch, shiftPinch, turnedNegI, circleNegI]),
    fun z hz hmem p hp => ?_, fun z hz hmem p hp => ?_⟩
  all_goals
    have hw : ‖(Complex.I : ℂ) * z‖ = 1 := by rw [norm_mul, norm_I, one_mul, hz]
    have hwim : ((Complex.I : ℂ) * z).im = (z : ℂ).re := by simp
    have hwre : ((Complex.I : ℂ) * z).re = -(z : ℂ).im := by simp
  · change discHeight ((circleI : ℂ) * z) ≤ α at hmem
    rw [show (circleI : ℂ) = Complex.I from rfl, discHeight_of_norm_eq_one hw, hwim] at hmem
    obtain ⟨hre, hre'⟩ := re_discShiftFun_sign f ((Complex.I : ℂ) * z)
    rw [hwre] at hre hre'
    have e : ((h.pinch circleI circleNegI).fst z : ℂ) = discShiftFun f 1 (Complex.I * z) := by
      refine (coe_discShift f circleI 1 z).trans ?_
      rw [Circle.coe_one, one_mul]
      rfl
    obtain ⟨h1, -, h3, h4⟩ := hp
    rw [e] at h1 h3 h4
    refine ⟨fun hzv => ?_, fun hzv => h1 (by rw [hzv, mul_neg, mul_one, discShiftFun_neg_I]),
      fun hzv => ?_, fun hr => ?_, fun _ hi => h3 (hre (by linarith)),
      fun _ hi => h4 (hre' (by linarith))⟩
    · simp [hzv] at hmem
      linarith
    · simp [hzv] at hmem
      linarith
    · linarith
  · change α ≤ discHeight ((circleI : ℂ) * z) at hmem
    rw [show (circleI : ℂ) = Complex.I from rfl, discHeight_of_norm_eq_one hw, hwim] at hmem
    obtain ⟨hre, hre'⟩ := re_discShiftFun_sign g ((Complex.I : ℂ) * z)
    rw [hwre] at hre hre'
    have hid : 0 ≤ (z : ℂ).re → discShiftFun g 1 (Complex.I * z) = Complex.I * z := fun hr =>
      discShiftFun_eq_self g (by
        rw [discHeight_of_norm_eq_one hw, hwim]
        exact h.eq_zero _ ⟨hr, (re_le_norm _).trans hz.le⟩)
    have himle : (z : ℂ).re ≤ 0 → (discShiftFun g 1 (Complex.I * z)).im ≤ 0 := fun hr =>
      im_discShiftFun_nonpos g hw (hwim.le.trans hr) (h.nonneg _)
    have e : ((h.pinch circleI circleNegI).snd z : ℂ) =
        -Complex.I * discShiftFun g 1 (Complex.I * z) := by
      exact coe_discShift g circleI circleNegI z
    have er : ∀ w : ℂ, (-Complex.I * w).re = w.im ∧ (-Complex.I * w).im = -w.re := fun w => by
      simp
    obtain ⟨h1, -, h3, h4, h5, h6⟩ := hp
    rw [e] at h1 h3 h4 h5 h6
    rw [(er _).1] at h4 h5 h6
    rw [(er _).2] at h5 h6
    refine ⟨fun hzv => h1 ?_, fun hzv => ?_, fun hzv => h3 ?_,
      fun hr => h4 (by rw [hid hr, hwim]; exact hr),
      fun hr hi => h5 (himle hr) (by linarith [hre (by linarith)]),
      fun hr hi => h6 (himle hr) (by linarith [hre' (by linarith)])⟩
    · rw [hid (by simp [hzv]), hzv]
      linear_combination Complex.I * I_mul_I
    · simp [hzv] at hmem
      linarith
    · rw [hid (by simp [hzv]), hzv]
      linear_combination (-Complex.I) * I_mul_I

/-- The neck at the third vertex fits the two triangles and the bigon. -/
theorem IsOutgoingNeck.fits_third (h : IsOutgoingNeck α f g) :
    h.pinch.Fits (triangleBoundary Ta Tb Tc x y v') (discBoundary Ta Tc v' v)
      (triangleBoundary Ta Tb Tc x y v) v' := by
  obtain ⟨hα0, hα1⟩ := h.mem_Ioo
  refine ⟨fun p hp => hp.2.2.1 (by simp [IsOutgoingNeck.pinch, shiftPinch, turnedI]),
    fun p hp => hp.1 (by simp [IsOutgoingNeck.pinch, shiftPinch, turnedNegI]),
    fun z hz hmem p hp => ?_, fun z hz hmem p hp => ?_⟩
  · change discHeight ((1 : Circle) * (z : ℂ)) ≤ α at hmem
    rw [Circle.coe_one, one_mul, discHeight_of_norm_eq_one hz] at hmem
    obtain ⟨hre, hre'⟩ := re_discShiftFun_sign f z
    have hid : (z : ℂ).im ≤ 0 → discShiftFun f 1 z = z := fun hi =>
      discShiftFun_eq_self f (by
        rw [discHeight_of_norm_eq_one hz]
        exact h.eq_zero _ ⟨by linarith [neg_abs_le (z : ℂ).im, abs_im_le_norm (z : ℂ)], hi⟩)
    have e : (h.pinch.fst z : ℂ) = discShiftFun f 1 z := by
      simp [IsOutgoingNeck.pinch, shiftPinch, coe_discShift]
    obtain ⟨h1, h2, -, h4, h5, h6⟩ := hp
    rw [e] at h1 h2 h4 h5 h6
    refine ⟨fun hzv => h1 (by rw [hzv, discShiftFun_neg_I]),
      fun hzv => h2 (by rw [hid (by simp [hzv]), hzv]), fun hzv => ?_, fun hr => h4 (hre hr),
      fun hr hi => h5 (hre' hr) (by rwa [hid hi]),
      fun hr hi => h6 (hre' hr) (im_discShiftFun_nonneg f hz hi (h.nonpos _))⟩
    rw [hzv, I_im] at hmem
    linarith
  · change α ≤ discHeight ((1 : Circle) * (z : ℂ)) at hmem
    rw [Circle.coe_one, one_mul, discHeight_of_norm_eq_one hz] at hmem
    obtain ⟨hre, hre'⟩ := re_discShiftFun_sign g z
    have e : (h.pinch.snd z : ℂ) = discShiftFun g 1 z := by
      simp [IsOutgoingNeck.pinch, shiftPinch, coe_discShift]
    obtain ⟨-, h2, h3, h4⟩ := hp
    rw [e] at h2 h3 h4
    refine ⟨fun hzv => ?_, fun hzv => ?_, fun hzv => h2 (by rw [hzv, discShiftFun_I]),
      fun hr => h3 (hre hr), fun _ hi => ?_, fun hr _ => h4 (hre' hr)⟩
    · simp [hzv] at hmem
      linarith
    · simp [hzv] at hmem
      linarith
    · linarith

end Fits

/-! ### The class does not depend on the neck -/

section Necks

variable {B₁ B₂ B : closedBall (0 : ℂ) 1 → Set X} {m : X} {u₁ u₂ : C(closedBall (0 : ℂ) 1, X)}
  {r r' : Circle}

/-- Two incoming necks that are both valid at the lower height, with `g` and `g'` valid at the
higher, splice alike. -/
theorem IsIncomingNeck.homotopicWith_step
    (hfit : ∀ {α : ℝ} {f g : ShiftProfile} (h : IsIncomingNeck α f g),
      (h.pinch r r').Fits B₁ B₂ B m)
    (h : IsIncomingNeck α f g) (h' : IsIncomingNeck α' f' g')
    (hl : IsIncomingNeck (min α α') f g) (hl' : IsIncomingNeck (min α α') f' g')
    (hg : ∀ t ∈ Icc (-1) (max α α'), g.toFun t = 1)
    (hg' : ∀ t ∈ Icc (-1) (max α α'), g'.toFun t = 1)
    (h₁ : BoundaryIn B₁ u₁) (h₂ : BoundaryIn B₂ u₂) :
    ContinuousMap.HomotopicWith ((h.pinch r r').splice u₁ u₂ ((hfit h).eq_node h₁ h₂))
      ((h'.pinch r r').splice u₁ u₂ ((hfit h').eq_node h₁ h₂)) (BoundaryIn B) :=
  homotopicWith_shiftPinch r 1 r' α α' f g f' g' hl.fst_eq hg hl'.fst_eq hg' h₁ h₂
    (fun s z hz hmem => (hfit (hl.mix hl' hg hg' s)).lower z hz hmem)
    (fun s z hz hmem => (hfit (hl.mix hl' hg hg' s)).upper z hz hmem) ((hfit h).eq_node h₁ h₂)

/-- Any two incoming necks splice to homotopic maps. -/
theorem IsIncomingNeck.homotopicWith
    (hfit : ∀ {α : ℝ} {f g : ShiftProfile} (h : IsIncomingNeck α f g),
      (h.pinch r r').Fits B₁ B₂ B m)
    (h : IsIncomingNeck α f g) (h' : IsIncomingNeck α' f' g')
    (h₁ : BoundaryIn B₁ u₁) (h₂ : BoundaryIn B₂ u₂) :
    ContinuousMap.HomotopicWith ((h.pinch r r').splice u₁ u₂ ((hfit h).eq_node h₁ h₂))
      ((h'.pinch r r').splice u₁ u₂ ((hfit h').eq_node h₁ h₂)) (BoundaryIn B) := by
  have hm : -1 < min α α' := lt_min h.mem_Ioo.1 h'.mem_Ioo.1
  have hM : max α α' < 0 := max_lt h.mem_Ioo.2 h'.mem_Ioo.2
  set f₂ := ShiftProfile.rampDown (-1) (min α α') hm le_rfl
  set g₂ := ShiftProfile.rampUp (max α α') 0 hM zero_le_one
  have hn : ∀ β ∈ Icc (min α α') (max α α'), IsIncomingNeck β f₂ g₂ := fun β hβ =>
    ⟨fun t ht => (ShiftProfile.rampDown_apply _ _ _ _ t).2.2 (hβ.1.trans ht.1),
      fun t ht => (ShiftProfile.rampUp_apply _ _ _ _ t).2.1 (ht.2.trans hβ.2),
      fun t => (ShiftProfile.rampUp_apply _ _ _ _ t).1,
      fun t ht => (ShiftProfile.rampUp_apply _ _ _ _ t).2.2 ht.1⟩
  have hg₂ : ∀ t ∈ Icc (-1) (max α α'), g₂.toFun t = 1 :=
    fun t ht => (ShiftProfile.rampUp_apply _ _ _ _ t).2.1 ht.2
  have hα := hn α ⟨min_le_left _ _, le_max_left _ _⟩
  have hα' := hn α' ⟨min_le_right _ _, le_max_right _ _⟩
  refine ((homotopicWith_step hfit h hα (by rwa [min_self]) (by rwa [min_self]) ?_ ?_ h₁ h₂).trans
    (homotopicWith_step hfit hα hα' (hn _ ⟨le_rfl, min_le_max⟩) (hn _ ⟨le_rfl, min_le_max⟩)
      hg₂ hg₂ h₁ h₂)).trans
    (homotopicWith_step hfit hα' h' (by rwa [min_self]) (by rwa [min_self]) ?_ ?_ h₁ h₂)
  · rw [max_self]; exact h.snd_eq
  · rw [max_self]; exact hα.snd_eq
  · rw [max_self]; exact hα'.snd_eq
  · rw [max_self]; exact h'.snd_eq

/-- Two outgoing necks that are both valid at the higher height, with `f` and `f'` valid at the
lower, splice alike. -/
theorem IsOutgoingNeck.homotopicWith_step
    (hfit : ∀ {α : ℝ} {f g : ShiftProfile} (h : IsOutgoingNeck α f g), h.pinch.Fits B₁ B₂ B m)
    (h : IsOutgoingNeck α f g) (h' : IsOutgoingNeck α' f' g')
    (hl : IsOutgoingNeck (max α α') f g) (hl' : IsOutgoingNeck (max α α') f' g')
    (hf : ∀ t ∈ Icc (min α α') 1, f.toFun t = -1)
    (hf' : ∀ t ∈ Icc (min α α') 1, f'.toFun t = -1)
    (h₁ : BoundaryIn B₁ u₁) (h₂ : BoundaryIn B₂ u₂) :
    ContinuousMap.HomotopicWith (h.pinch.splice u₁ u₂ ((hfit h).eq_node h₁ h₂))
      (h'.pinch.splice u₁ u₂ ((hfit h').eq_node h₁ h₂)) (BoundaryIn B) :=
  homotopicWith_shiftPinch 1 1 1 α α' f g f' g' hf hl.snd_eq hf' hl'.snd_eq h₁ h₂
    (fun s z hz hmem => (hfit (hl.mix hl' hf hf' s)).lower z hz hmem)
    (fun s z hz hmem => (hfit (hl.mix hl' hf hf' s)).upper z hz hmem) ((hfit h).eq_node h₁ h₂)

/-- Any two outgoing necks splice to homotopic maps. -/
theorem IsOutgoingNeck.homotopicWith
    (hfit : ∀ {α : ℝ} {f g : ShiftProfile} (h : IsOutgoingNeck α f g), h.pinch.Fits B₁ B₂ B m)
    (h : IsOutgoingNeck α f g) (h' : IsOutgoingNeck α' f' g')
    (h₁ : BoundaryIn B₁ u₁) (h₂ : BoundaryIn B₂ u₂) :
    ContinuousMap.HomotopicWith (h.pinch.splice u₁ u₂ ((hfit h).eq_node h₁ h₂))
      (h'.pinch.splice u₁ u₂ ((hfit h').eq_node h₁ h₂)) (BoundaryIn B) := by
  have hm : 0 < min α α' := lt_min h.mem_Ioo.1 h'.mem_Ioo.1
  have hM : max α α' < 1 := max_lt h.mem_Ioo.2 h'.mem_Ioo.2
  set f₂ := ShiftProfile.rampDown 0 (min α α') hm (by norm_num)
  set g₂ := ShiftProfile.rampUp (max α α') 1 hM le_rfl
  have hn : ∀ β ∈ Icc (min α α') (max α α'), IsOutgoingNeck β f₂ g₂ := fun β hβ =>
    ⟨fun t ht => (ShiftProfile.rampDown_apply _ _ _ _ t).2.2 (hβ.1.trans ht.1),
      fun t ht => (ShiftProfile.rampUp_apply _ _ _ _ t).2.1 (ht.2.trans hβ.2),
      fun t => (ShiftProfile.rampDown_apply _ _ _ _ t).1,
      fun t ht => (ShiftProfile.rampDown_apply _ _ _ _ t).2.1 ht.2⟩
  have hf₂ : ∀ t ∈ Icc (min α α') 1, f₂.toFun t = -1 :=
    fun t ht => (ShiftProfile.rampDown_apply _ _ _ _ t).2.2 ht.1
  have hα := hn α ⟨min_le_left _ _, le_max_left _ _⟩
  have hα' := hn α' ⟨min_le_right _ _, le_max_right _ _⟩
  refine ((homotopicWith_step hfit h hα (by rwa [max_self]) (by rwa [max_self]) ?_ ?_ h₁ h₂).trans
    (homotopicWith_step hfit hα hα' (hn _ ⟨min_le_max, le_rfl⟩) (hn _ ⟨min_le_max, le_rfl⟩)
      hf₂ hf₂ h₁ h₂)).trans
    (homotopicWith_step hfit hα' h' (by rwa [max_self]) (by rwa [max_self]) ?_ ?_ h₁ h₂)
  · rw [min_self]; exact h.fst_eq
  · rw [min_self]; exact hα.fst_eq
  · rw [min_self]; exact hα'.fst_eq
  · rw [min_self]; exact h'.fst_eq

end Necks

/-! ### The three operations on classes -/

/-- The standard incoming neck, at height `-1/2`. -/
theorem isIncomingNeck_standard :
    IsIncomingNeck (-1 / 2) (.rampDown (-1) (-1 / 2) (by norm_num) le_rfl)
      (.rampUp (-1 / 2) 0 (by norm_num) (by norm_num)) :=
  isIncomingNeck_ramp le_rfl (by norm_num) (by norm_num) le_rfl

/-- The standard outgoing neck, at height `1/2`. -/
theorem isOutgoingNeck_standard :
    IsOutgoingNeck (1 / 2) (.rampDown 0 (1 / 2) (by norm_num) (by norm_num))
      (.rampUp (1 / 2) 1 (by norm_num) le_rfl) :=
  isOutgoingNeck_ramp le_rfl (by norm_num) (by norm_num) le_rfl

/-- A class of discs from `x` to `x'` spliced with a class of triangles at their first vertex
`x'`. -/
def spliceFirst (φ : WhitneyClass Ta Tb x x') (ψ : TriangleClass Ta Tb Tc x' y v) :
    TriangleClass Ta Tb Tc x y v :=
  isIncomingNeck_standard.fits_first.spliceClass (fun _ => boundaryIn_discBoundary.symm)
    (fun _ => boundaryIn_triangleBoundary.symm) (fun _ => boundaryIn_triangleBoundary.symm) φ ψ

/-- A class of discs from `y` to `y'` spliced with a class of triangles at their second vertex
`y'`. -/
def spliceSecond (φ : WhitneyClass Tb Tc y y') (ψ : TriangleClass Ta Tb Tc x y' v) :
    TriangleClass Ta Tb Tc x y v :=
  isIncomingNeck_standard.fits_second.spliceClass (fun _ => boundaryIn_discBoundary.symm)
    (fun _ => boundaryIn_triangleBoundary.symm) (fun _ => boundaryIn_triangleBoundary.symm) φ ψ

/-- A class of triangles spliced at their third vertex `v'` with a class of discs from `v'` to
`v`. -/
def spliceThird (ψ : TriangleClass Ta Tb Tc x y v') (φ : WhitneyClass Ta Tc v' v) :
    TriangleClass Ta Tb Tc x y v :=
  isOutgoingNeck_standard.fits_third.spliceClass (fun _ => boundaryIn_triangleBoundary.symm)
    (fun _ => boundaryIn_discBoundary.symm) (fun _ => boundaryIn_triangleBoundary.symm) ψ φ

variable {u₁ u₂ : C(closedBall (0 : ℂ) 1, X)}

/-- The splice at the first vertex is a triangle. -/
theorem IsIncomingNeck.isWhitneyTriangle_first (h : IsIncomingNeck α f g)
    (h₁ : IsWhitneyDisk Ta Tb x x' u₁) (h₂ : IsWhitneyTriangle Ta Tb Tc x' y v u₂)
    (hn : u₁ (h.pinch 1 1).node₁ = u₂ (h.pinch 1 1).node₂) :
    IsWhitneyTriangle Ta Tb Tc x y v ((h.pinch 1 1).splice u₁ u₂ hn) :=
  boundaryIn_triangleBoundary.1 (Pinch.boundaryIn_splice (boundaryIn_discBoundary.2 h₁)
    (boundaryIn_triangleBoundary.2 h₂) h.fits_first.lower h.fits_first.upper)

/-- The splice at the second vertex is a triangle. -/
theorem IsIncomingNeck.isWhitneyTriangle_second (h : IsIncomingNeck α f g)
    (h₁ : IsWhitneyDisk Tb Tc y y' u₁) (h₂ : IsWhitneyTriangle Ta Tb Tc x y' v u₂)
    (hn : u₁ (h.pinch circleI circleNegI).node₁ = u₂ (h.pinch circleI circleNegI).node₂) :
    IsWhitneyTriangle Ta Tb Tc x y v ((h.pinch circleI circleNegI).splice u₁ u₂ hn) :=
  boundaryIn_triangleBoundary.1 (Pinch.boundaryIn_splice (boundaryIn_discBoundary.2 h₁)
    (boundaryIn_triangleBoundary.2 h₂) h.fits_second.lower h.fits_second.upper)

/-- The splice at the third vertex is a triangle. -/
theorem IsOutgoingNeck.isWhitneyTriangle_third (h : IsOutgoingNeck α f g)
    (h₁ : IsWhitneyTriangle Ta Tb Tc x y v' u₁) (h₂ : IsWhitneyDisk Ta Tc v' v u₂)
    (hn : u₁ h.pinch.node₁ = u₂ h.pinch.node₂) :
    IsWhitneyTriangle Ta Tb Tc x y v (h.pinch.splice u₁ u₂ hn) :=
  boundaryIn_triangleBoundary.1 (Pinch.boundaryIn_splice (boundaryIn_triangleBoundary.2 h₁)
    (boundaryIn_discBoundary.2 h₂) h.fits_third.lower h.fits_third.upper)

/-- The splice of classes at the first vertex is read with any neck. -/
theorem spliceFirst_eq (h : IsIncomingNeck α f g)
    (h₁ : IsWhitneyDisk Ta Tb x x' u₁) (h₂ : IsWhitneyTriangle Ta Tb Tc x' y v u₂)
    (hn : u₁ (h.pinch 1 1).node₁ = u₂ (h.pinch 1 1).node₂) :
    spliceFirst (Quot.mk _ ⟨u₁, h₁⟩) (Quot.mk _ ⟨u₂, h₂⟩) =
      Quot.mk _ ⟨(h.pinch 1 1).splice u₁ u₂ hn, h.isWhitneyTriangle_first h₁ h₂ hn⟩ :=
  Quot.sound (Pinch.homotopicWith_congr (fun _ => boundaryIn_triangleBoundary.1)
    (IsIncomingNeck.homotopicWith (fun h => h.fits_first) isIncomingNeck_standard h
      (boundaryIn_discBoundary.2 h₁) (boundaryIn_triangleBoundary.2 h₂)))

/-- The splice of classes at the second vertex is read with any neck. -/
theorem spliceSecond_eq (h : IsIncomingNeck α f g)
    (h₁ : IsWhitneyDisk Tb Tc y y' u₁) (h₂ : IsWhitneyTriangle Ta Tb Tc x y' v u₂)
    (hn : u₁ (h.pinch circleI circleNegI).node₁ = u₂ (h.pinch circleI circleNegI).node₂) :
    spliceSecond (Quot.mk _ ⟨u₁, h₁⟩) (Quot.mk _ ⟨u₂, h₂⟩) =
      Quot.mk _ ⟨(h.pinch circleI circleNegI).splice u₁ u₂ hn,
        h.isWhitneyTriangle_second h₁ h₂ hn⟩ :=
  Quot.sound (Pinch.homotopicWith_congr (fun _ => boundaryIn_triangleBoundary.1)
    (IsIncomingNeck.homotopicWith (fun h => h.fits_second) isIncomingNeck_standard h
      (boundaryIn_discBoundary.2 h₁) (boundaryIn_triangleBoundary.2 h₂)))

/-- The splice of classes at the third vertex is read with any neck. -/
theorem spliceThird_eq (h : IsOutgoingNeck α f g)
    (h₁ : IsWhitneyTriangle Ta Tb Tc x y v' u₁) (h₂ : IsWhitneyDisk Ta Tc v' v u₂)
    (hn : u₁ h.pinch.node₁ = u₂ h.pinch.node₂) :
    spliceThird (Quot.mk _ ⟨u₁, h₁⟩) (Quot.mk _ ⟨u₂, h₂⟩) =
      Quot.mk _ ⟨h.pinch.splice u₁ u₂ hn, h.isWhitneyTriangle_third h₁ h₂ hn⟩ :=
  Quot.sound (Pinch.homotopicWith_congr (fun _ => boundaryIn_triangleBoundary.1)
    (IsOutgoingNeck.homotopicWith (fun h => h.fits_third) isOutgoingNeck_standard h
      (boundaryIn_triangleBoundary.2 h₁) (boundaryIn_discBoundary.2 h₂)))

end FloerAnalysis
