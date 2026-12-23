/-
The cylinder over the circle and the standard pants as halved pieces.
-/
import Canon.Lemmas.BordismPresentation.Model.Rigidity.Attach
import Canon.Lemmas.BordismPresentation.Model.Rigidity.HalfInter

/-!
# Real arcs of the pieces

The real points of the circle are `-1` and `1`, those of the cylinder over it are the two
segments over them and those of a standard pair of pants are three segments of the real line.  So
both are halved pieces, and they may be attached to others along their circles.

## Main definitions

* `BordismPresentation.Rigidity.realPoint`: the two real points of the circle.
* `BordismPresentation.Rigidity.cylinderArc`, `pantsArc`: the real arcs of the pieces.

## Main results

* `isHalvedIn_cylinder`, `isHalvedIn_pants`: the pieces are halved.
* `IsHalvedIn.attachCircle`: attaching along an embedded circle.
-/

open scoped Manifold ContDiff unitInterval
open Set Function Metric BordismB Manifold BallCut
open BordismPresentation.Model (segmentSet)

noncomputable section

namespace BordismPresentation.Rigidity

/-- The two real points of the circle, `-1` and `1`. -/
def realPoint (i : Fin 2) : circle.carrier :=
  (⟨(![-1, 1] : Fin 2 → ℂ) i, by
    rw [Submonoid.unitSphere, ← Submonoid.mem_carrier]
    refine mem_sphere_zero_iff_norm.2 ?_
    fin_cases i <;> simp⟩ : Circle)

theorem circleVal_realPoint (i : Fin 2) : circleVal (realPoint i) = (![-1, 1] : Fin 2 → ℂ) i := rfl

theorem realPoint_injective : Injective realPoint := fun i j h => by
  have e := congrArg circleVal h
  rw [circleVal_realPoint, circleVal_realPoint] at e
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num at e)

/-- A real point of the circle is in both halves. -/
theorem realPoint_mem (i : Fin 2) (b : Bool) : realPoint i ∈ halfCircle b := by
  show circleVal (realPoint i) ∈ halfPlane b
  rw [circleVal_realPoint]
  fin_cases i <;> cases b <;> simp [halfPlane]

/-- The real points are the common points of the two halves. -/
theorem exists_eq_realPoint {v : circle.carrier} (h₁ : v ∈ halfCircle true)
    (h₂ : v ∈ halfCircle false) : ∃ i, v = realPoint i := by
  have him : (circleVal v).im = 0 := (halfCircle_inter.subset ⟨h₁, h₂⟩ :)
  have hsq : Complex.normSq (circleVal v) = 1 := Circle.normSq_coe _
  rw [Complex.normSq_apply, him, mul_zero, add_zero] at hsq
  have hext : ∀ i : Fin 2, (circleVal v).re = (circleVal (realPoint i)).re → v = realPoint i :=
    fun i h => eq_of_re_eq (b := true) h₁ (realPoint_mem i true) h
  rcases mul_self_eq_one_iff.1 hsq with e | e
  · exact ⟨1, hext 1 (e.trans (by simp [circleVal_realPoint]))⟩
  · exact ⟨0, hext 0 (e.trans (by simp [circleVal_realPoint]))⟩

/-- The segments over the real points. -/
def cylinderArc (i : Fin 2) : Set (cylinder circle).carrier := segmentSet {realPoint i}

/-- A segment over a point of the circle meets the ends over it. -/
theorem cylinder_end_mem_cylinderArc (i : Fin 2) :
    (cylinder circle).inCollar (halfLineMk 0, realPoint i) ∈ cylinderArc i ∧
      (cylinder circle).outCollar (halfLineMk 0, realPoint i) ∈ cylinderArc i :=
  ⟨((Model.isRealSet_segmentSet ({realPoint i} : Set circle.carrier)).inCollar_mem _ _).2 rfl,
    ((Model.isRealSet_segmentSet ({realPoint i} : Set circle.carrier)).outCollar_mem _ _).2 rfl⟩

/-- **The cylinder over the circle is halved** along the two segments. -/
theorem isHalvedIn_cylinder :
    IsHalvedIn (endsSet (cylinder circle)) (fun b => segmentSet (halfCircle b)) cylinderArc where
  meet := by
    ext c
    constructor
    · rintro ⟨h₁, h₂⟩
      obtain ⟨i, hi⟩ := exists_eq_realPoint h₁ h₂
      exact mem_iUnion.2 ⟨i, hi⟩
    · intro hc
      obtain ⟨i, hi⟩ := mem_iUnion.1 hc
      change (cylinderDiffeomorph circle c).2 = realPoint i at hi
      have hb : ∀ b, (cylinderDiffeomorph circle c).2 ∈ halfCircle b := fun b =>
        hi ▸ realPoint_mem i b
      exact ⟨hb true, hb false⟩
  disjoint i j hij := disjoint_left.2 fun c hi hj =>
    hij (realPoint_injective ((Eq.symm hi).trans hj))
  disc := isBallPair_cylinderHalf
  arc i := by
    let f : (cylinder circle).carrier → ℝ := fun c => 2 * ((cylinderDiffeomorph circle c).1 : ℝ) - 1
    have hcyl : Continuous (cylinderDiffeomorph circle) := (cylinderDiffeomorph circle).continuous
    have hseg : IsBallPair ℝ (closedBall (0 : ℝ) 1) {x : ℝ | ‖x‖ = 1} :=
      ⟨Homeomorph.refl _, fun _ => Iff.rfl⟩
    refine isBallPair_of_injOn ((isClosed_singleton.preimage (continuous_snd.comp hcyl)).isCompact)
      (f := f) (by fun_prop) ?_ ?_ ?_ hseg
    · intro c hc d hd h
      exact (cylinderDiffeomorph circle).injective (Prod.ext (Subtype.ext
        (mul_left_cancel₀ two_ne_zero (sub_left_inj.1 h))) (hc.trans hd.symm))
    · refine Subset.antisymm ?_ fun x hx => ?_
      · rintro _ ⟨c, -, rfl⟩
        have := (cylinderDiffeomorph circle c).1.2
        refine mem_closedBall_zero_iff.2 (abs_le.2 ⟨?_, ?_⟩) <;> simp only [f] <;>
          linarith [this.1, this.2]
      · have hx' := abs_le.1 (mem_closedBall_zero_iff.1 hx)
        refine ⟨(cylinderDiffeomorph circle).symm
          (⟨(x + 1) / 2, by constructor <;> linarith⟩, realPoint i), ?_, ?_⟩
        · show (cylinderDiffeomorph circle _).2 = realPoint i
          rw [Diffeomorph.apply_symm_apply]
        · simp only [f, Diffeomorph.apply_symm_apply]
          ring
    · intro c _
      rw [endsSet_cylinder]
      show _ ∨ _ ↔ ‖f c‖ = 1
      rw [Real.norm_eq_abs, abs_eq zero_le_one, ← Subtype.coe_inj, ← Subtype.coe_inj,
        Icc.coe_zero, Icc.coe_one]
      simp only [f]
      constructor <;> rintro (h | h) <;>
        first
          | (left; linarith)
          | (right; linarith)

section Pants

variable {W : BordismB (circle.sum circle) circle} {ι : W.carrier → ℂ}

/-- The left end of a real arc of the pants. -/
def pantsLo : Fin 3 → ℝ := ![-1, -1 / 6, 1 / 3]

/-- The right end of a real arc of the pants. -/
def pantsHi : Fin 3 → ℝ := ![-1 / 3, 1 / 6, 1]

/-- The real arcs of the pants: the three segments of the real line in its model. -/
def pantsArc (ι : W.carrier → ℂ) (i : Fin 3) : Set W.carrier :=
  {x | (ι x).im = 0 ∧ (ι x).re ∈ Icc (pantsLo i) (pantsHi i)}

/-- The norms which cut out the pants, at a real point. -/
theorem norm_real_point {z : ℂ} (hz : z.im = 0) :
    ‖z‖ = |z.re| ∧ ‖z + 1 / 4‖ = |z.re + 1 / 4| ∧ ‖z - 1 / 4‖ = |z.re - 1 / 4| := by
  have e : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simp [hz])
  refine ⟨?_, ?_, ?_⟩ <;> conv_lhs => rw [e]
  · rw [Complex.norm_real, Real.norm_eq_abs]
  · rw [show ((z.re : ℝ) : ℂ) + 1 / 4 = ((z.re + 1 / 4 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
  · rw [show ((z.re : ℝ) : ℂ) - 1 / 4 = ((z.re - 1 / 4 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]

/-- The values of the model at the real points of the three circles. -/
theorem pants_end_values (hs : IsStandardPants W ι) (i : Fin 2) :
    ι (W.inCollar (halfLineMk 0, Sum.inl (realPoint i))) =
        ((![-1 / 3, -1 / 6] : Fin 2 → ℝ) i : ℂ) ∧
      ι (W.inCollar (halfLineMk 0, Sum.inr (realPoint i))) =
        ((![1 / 6, 1 / 3] : Fin 2 → ℝ) i : ℂ) ∧
      ι (W.outCollar (halfLineMk 0, realPoint i)) = ((![-1, 1] : Fin 2 → ℝ) i : ℂ) := by
  have h0 : (halfLineMk 0).1 0 = 0 := by simp [halfLineMk]
  refine ⟨?_, ?_, ?_⟩
  · refine (hs.2.2.1 (halfLineMk 0, realPoint i)).trans ?_
    simp only [h0, Real.arctan_zero, zero_div, add_zero]
    fin_cases i <;> simp [realPoint] <;> norm_num
  · refine (hs.2.2.2.1 (halfLineMk 0, realPoint i)).trans ?_
    simp only [h0, Real.arctan_zero, zero_div, add_zero]
    fin_cases i <;> simp [realPoint] <;> norm_num
  · refine (hs.2.2.2.2 (halfLineMk 0, realPoint i)).trans ?_
    simp only [h0, Real.arctan_zero, zero_div, sub_zero]
    fin_cases i <;> simp [realPoint]

/-- A point with a given real value in the range of an arc is on it. -/
theorem mem_pantsArc {x : W.carrier} {r : ℝ} (h : ι x = (r : ℂ)) {i : Fin 3}
    (hr : r ∈ Icc (pantsLo i) (pantsHi i)) : x ∈ pantsArc ι i := by
  refine ⟨?_, ?_⟩ <;> rw [h]
  exacts [Complex.ofReal_im r, hr]

/-- The real points of the first hole are on the first two arcs. -/
theorem pants_inl_mem_pantsArc (hs : IsStandardPants W ι) (i : Fin 2) :
    W.inCollar (halfLineMk 0, Sum.inl (realPoint i)) ∈
      pantsArc ι ((![0, 1] : Fin 2 → Fin 3) i) := by
  refine mem_pantsArc (pants_end_values hs i).1 ?_
  fin_cases i <;> simp [pantsLo, pantsHi] <;> norm_num

/-- The real points of the second hole are on the last two arcs. -/
theorem pants_inr_mem_pantsArc (hs : IsStandardPants W ι) (i : Fin 2) :
    W.inCollar (halfLineMk 0, Sum.inr (realPoint i)) ∈
      pantsArc ι ((![1, 2] : Fin 2 → Fin 3) i) := by
  refine mem_pantsArc (pants_end_values hs i).2.1 ?_
  fin_cases i <;> simp [pantsLo, pantsHi] <;> norm_num

/-- The real points of the outer circle are on the first and the last arc. -/
theorem pants_out_mem_pantsArc (hs : IsStandardPants W ι) (i : Fin 2) :
    W.outCollar (halfLineMk 0, realPoint i) ∈ pantsArc ι ((![0, 2] : Fin 2 → Fin 3) i) := by
  refine mem_pantsArc (pants_end_values hs i).2.2 ?_
  fin_cases i <;> simp [pantsLo, pantsHi] <;> norm_num

/-- **A standard pair of pants is halved** along the three arcs. -/
theorem isHalvedIn_pants (hs : IsStandardPants W ι) :
    IsHalvedIn (endsSet W) (pantsHalf ι) (pantsArc ι) where
  meet := by
    rw [pantsHalf_inter]
    ext x
    constructor
    · intro hx
      obtain ⟨e₀, e₁, e₂⟩ := norm_real_point hx
      obtain ⟨h₀, h₁, h₂⟩ := hs.2.1.subset (mem_range_self x)
      rw [e₀, abs_le] at h₀
      rw [e₁, le_abs] at h₁
      rw [e₂, le_abs] at h₂
      have hmk : ∀ i, (ι x).re ∈ Icc (pantsLo i) (pantsHi i) → x ∈ ⋃ k, pantsArc ι k :=
        fun i hi => mem_iUnion.2 ⟨i, hx, hi⟩
      rcases h₁ with h₁ | h₁
      · rcases h₂ with h₂ | h₂
        · refine hmk 2 ⟨?_, ?_⟩ <;> simp [pantsLo, pantsHi] <;> linarith
        · refine hmk 1 ⟨?_, ?_⟩ <;> simp [pantsLo, pantsHi] <;> linarith
      · refine hmk 0 ⟨?_, ?_⟩ <;> simp [pantsLo, pantsHi] <;> linarith
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact hi.1
  disjoint i j hij := disjoint_left.2 fun x hi hj => by
    have h₁ := hi.2
    have h₂ := hj.2
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | (simp [pantsLo, pantsHi] at h₁ h₂; linarith [h₁.1, h₁.2, h₂.1, h₂.2])
  disc := isBallPair_pantsHalf hs
  arc i := by
    have hι : Continuous ι := hs.1.2.1.continuous
    have hclosed : IsClosed (pantsArc ι i) :=
      ((isClosed_eq Complex.continuous_im continuous_const).inter
        (isClosed_Icc.preimage Complex.continuous_re)).preimage hι
    have hlt : pantsLo i < pantsHi i := by fin_cases i <;> simp [pantsLo, pantsHi] <;> norm_num
    have harc : IsBallPair ℝ (Icc (pantsLo i) (pantsHi i)) {pantsLo i, pantsHi i} :=
      isBallPair_of_isArc
        (by simpa using Jordan.IsArc.of_Icc hlt continuousOn_id (injOn_id (Icc _ _)))
        (inter_eq_self_of_subset_right (pair_subset ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩))
    refine isBallPair_of_injOn hclosed.isCompact (Complex.continuous_re.comp hι).continuousOn
      (f := fun x => (ι x).re) (fun x hx y hy h => hs.1.1 (Complex.ext h (hx.1.trans hy.1.symm)))
      ?_ (fun x hx => ?_) harc
    · refine Subset.antisymm ?_ fun r hr => ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact hx.2
      · obtain ⟨h₁, h₂⟩ := hr
        have : (r : ℂ) ∈ range ι := by
          rw [hs.2.1, mem_ofPred_eq]
          obtain ⟨e₀, e₁, e₂⟩ := norm_real_point (Complex.ofReal_im r)
          rw [e₀, e₁, e₂, Complex.ofReal_re, abs_le, le_abs, le_abs]
          fin_cases i <;> simp [pantsLo, pantsHi] at h₁ h₂ <;>
            refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩ <;>
            first
              | (left; linarith)
              | (right; linarith)
        obtain ⟨x, hx⟩ := this
        exact ⟨x, mem_pantsArc hx ⟨h₁, h₂⟩, (congrArg Complex.re hx).trans (Complex.ofReal_re r)⟩
    · obtain ⟨e₀, e₁, e₂⟩ := norm_real_point hx.1
      rw [mem_endsSet_pants_iff hs, e₀, e₁, e₂, abs_eq zero_le_one, abs_eq (by norm_num),
        abs_eq (by norm_num)]
      obtain ⟨h₁, h₂⟩ := hx.2
      show _ ↔ (ι x).re = _ ∨ (ι x).re = _
      fin_cases i <;> simp [pantsLo, pantsHi] at h₁ h₂ ⊢ <;>
        refine ⟨fun h => ?_, fun h => ?_⟩
      all_goals
        first
          | (rcases h with (h | h) | (h | h) | (h | h))
          | (rcases h with h | h)
      all_goals
        first
          | (left; linarith)
          | (right; linarith)
          | (left; left; linarith)
          | (left; right; linarith)
          | (right; left; left; linarith)
          | (right; left; right; linarith)
          | (right; right; left; linarith)
          | (right; right; right; linarith)

end Pants

/-- **Attaching along an embedded circle** `c`, on which both pieces cut the two half circles, at
its real points. -/
theorem IsHalvedIn.attachCircle {X : Type*} [TopologicalSpace X] [T2Space X] {E : Set X}
    {H H' : Bool → Set X} {κ κ₀ : Type*} {e : κ → Set X} {e' : Fin 2 ⊕ κ₀ → Set X}
    (hU : IsHalvedIn E H e) (hV : IsHalvedIn E H' e') {c : circle.carrier → X} (hc : Continuous c)
    (hi : Injective c) (hcE : ∀ v, c v ∈ E) (hcH : ∀ b v, c v ∈ H b ↔ v ∈ halfCircle b)
    (hcH' : ∀ b v, c v ∈ H' b ↔ v ∈ halfCircle b) (hC : ∀ b b', H b ∩ H' b' ⊆ range c)
    {a : Fin 2 → κ} (ha : Injective a)
    (hpt : ∀ i, c (realPoint i) ∈ e (a i) ∧ c (realPoint i) ∈ e' (.inl i)) :
    IsHalvedIn (E \ range c) (fun b => H b ∪ H' b)
      (Sum.elim (fun k => e k ∪ ⋃ (i) (_ : a i = k), e' (.inl i)) fun l => e' (.inr l)) := by
  have hD : ∀ b, range c ∩ H b = c '' halfCircle b := fun b => by
    ext x
    constructor
    · rintro ⟨⟨v, rfl⟩, hv⟩
      exact mem_image_of_mem c ((hcH b v).1 hv)
    · rintro ⟨v, hv, rfl⟩
      exact ⟨mem_range_self v, (hcH b v).2 hv⟩
  refine hU.attach hV (range_subset_iff.2 hcE) hC ?_ (fun b => ?_) ha
    (pt := fun i => c (realPoint i)) (fun i => ⟨(hpt i).1, (hpt i).2, mem_range_self _⟩) ?_
  · rintro b _ ⟨v, rfl⟩
    exact (hcH b v).trans (hcH' b v).symm
  · refine (hD b).symm ▸ isBallPair_congr (Model.Fill.isBallPair_image_of_injOn
      (isBallPair_halfCircle b) hc.continuousOn hi.injOn) ?_
    rintro _ ⟨v, hv, rfl⟩
    rw [hi.mem_set_image, hcH, mem_inter_iff, and_iff_right hv]
  · rintro _ ⟨v, rfl⟩ h₁ h₂
    obtain ⟨i, rfl⟩ := exists_eq_realPoint ((hcH true v).1 h₁) ((hcH false v).1 h₂)
    exact ⟨i, rfl⟩

end BordismPresentation.Rigidity
