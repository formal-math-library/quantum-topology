/-
A map of the space of fibres to the plane that separates two cone points.
-/
import Canon.Lemmas.NormalSurfaces.SeifertBase.HalfDisc
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The cone map

On the box `[-1/2, 3/2] × [0, 1/4]` of a half plane chart the map `z ↦ A + i (1 + t (e - 1))`,
where `e` goes once round the circle along the base of the box and `t` falls from one to zero
along its height, is injective inside, takes `i/8` and `1 + i/8` to `0` and `1`, and everything
else, the rest of the space included, to the circle of radius one about `A = (1 - i) / 2`.

## Main results

* `SmithConjecture.norm_coneMap_sub`: outside the box the values lie on the circle.
* `SmithConjecture.injOn_coneMap`, `SmithConjecture.exists_coneMap`: the map on the whole space.
-/

open Set Topology Complex
open NormalSurfaces.SeifertBase (HalfPlane)
open scoped Real

noncomputable section

namespace SmithConjecture

/-- The open box of the cone map. -/
def coneBox : Set HalfPlane :=
  {z | (z : ℂ).re ∈ Ioo (-1 / 2 : ℝ) (3 / 2) ∧ (z : ℂ).im ∈ Ioo (0 : ℝ) (1 / 4)}

/-- The height coordinate, one on the edge and zero from a quarter up. -/
def coneHeight (z : ℂ) : ℝ := max 0 (1 - 4 * z.im)

/-- The angle coordinate, from zero to a full turn along the box. -/
def coneAngle (z : ℂ) : ℝ := π * max 0 (min 2 (z.re + 1 / 2))

/-- The cone map on the half plane. -/
def coneMap (z : HalfPlane) : ℂ :=
  (1 - I) / 2 + I * (1 + (coneHeight z : ℂ) * ((Circle.exp (coneAngle z) : ℂ) - 1))

/-- The cone map is continuous. -/
theorem continuous_coneMap : Continuous coneMap := by
  unfold coneMap coneHeight coneAngle
  fun_prop

/-- In the box the coordinates are the affine ones. -/
theorem coneCoord_of_mem {z : HalfPlane} (hz : z ∈ coneBox) :
    coneHeight z = 1 - 4 * (z : ℂ).im ∧ coneAngle z = π * ((z : ℂ).re + 1 / 2) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  constructor
  · exact max_eq_right (by linarith)
  · rw [coneAngle, min_eq_right (by linarith), max_eq_right (by linarith)]

/-- **Outside the box the values lie on the circle.** -/
theorem norm_coneMap_sub {z : HalfPlane} (hz : z ∉ coneBox) :
    ‖coneMap z - (1 - I) / 2‖ = 1 := by
  rw [coneMap, add_sub_cancel_left, norm_mul, norm_I, one_mul]
  by_cases him : (z : ℂ).im < 1 / 4
  · by_cases h0 : (z : ℂ).im = 0
    · rw [show coneHeight z = 1 by simp [coneHeight, h0]]
      simp
    · have him0 : 0 < (z : ℂ).im := z.2.lt_of_ne (Ne.symm h0)
      have h2 : Circle.exp (coneAngle z) = 1 := by
        rcases le_or_gt (z : ℂ).re (-1 / 2) with h | h
        · rw [coneAngle, max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero,
            Circle.exp_zero]
        · have h' : 3 / 2 ≤ (z : ℂ).re := by
            by_contra hc
            exact hz ⟨⟨h, not_le.1 hc⟩, him0, him⟩
          rw [coneAngle, min_eq_left (by linarith), max_eq_right (by norm_num), mul_comm,
            Circle.exp_two_pi]
      simp [h2]
  · rw [show coneHeight z = 0 from max_eq_left (by linarith)]
    simp

/-- The cone map is injective on the box. -/
theorem injOn_coneMap : InjOn coneMap coneBox := by
  intro z hz w hw h
  obtain ⟨hzt, hza⟩ := coneCoord_of_mem hz
  obtain ⟨hwt, hwa⟩ := coneCoord_of_mem hw
  simp only [coneMap, add_right_inj, mul_eq_mul_left_iff, I_ne_zero, or_false] at h
  set e := (Circle.exp (coneAngle z) : ℂ)
  set e' := (Circle.exp (coneAngle w) : ℂ)
  have he : ∀ x : HalfPlane, x ∈ coneBox →
      ((Circle.exp (coneAngle x) : ℂ)).re < 1 := by
    intro x hx
    have h1 := hx.1.1
    have h2 := hx.1.2
    rw [Circle.coe_exp, exp_ofReal_mul_I_re]
    refine (Real.cos_le_one _).lt_of_ne fun hc => ?_
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 hc
    rw [(coneCoord_of_mem hx).2] at hk
    have hk' : (k : ℝ) * 2 = (x : ℂ).re + 1 / 2 :=
      mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    have hk0 : (0 : ℝ) < k := by linarith
    have hk1 : (k : ℝ) < 1 := by linarith
    have : (0 : ℤ) < k := by exact_mod_cast hk0
    have : k < (1 : ℤ) := by exact_mod_cast hk1
    omega
  have hsq : ∀ x : Circle, (x : ℂ).re ^ 2 + (x : ℂ).im ^ 2 = 1 := fun x => by
    have := Circle.normSq_coe x
    rw [normSq_apply] at this
    linarith
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, sub_re, sub_im, one_re, one_im, zero_mul,
    sub_zero, add_zero] at hre him
  set s := coneHeight z
  set s' := coneHeight w
  have hs : 0 < s := by rw [hzt]; linarith [hz.2.2]
  have hs' : 0 < s' := by rw [hwt]; linarith [hw.2.2]
  have e1 := hsq (Circle.exp (coneAngle z))
  have e2 := hsq (Circle.exp (coneAngle w))
  change e.re ^ 2 + e.im ^ 2 = 1 at e1
  change e'.re ^ 2 + e'.im ^ 2 = 1 at e2
  have heq : s * (e.re - 1) * (s - s') = 0 := by
    linear_combination (norm := ring_nf)
      (1 / 2 : ℝ) * (s * e1 * s) - (1 / 2 : ℝ) * (s' * e2 * s')
      - (1 / 2 : ℝ) * (s * (e.re - 1) + s' * (e'.re - 1) + 2 * s') * hre
      - (1 / 2 : ℝ) * (s * e.im + s' * e'.im) * him
  have hs_eq : s = s' := by
    rcases mul_eq_zero.1 heq with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd h2 hs.ne'
      · exact absurd h2 (sub_ne_zero.2 (he z hz).ne)
    · exact sub_eq_zero.1 h1
  have hee : e = e' := by
    rw [hs_eq] at h
    exact sub_left_inj.1 (mul_left_cancel₀ (ofReal_ne_zero.2 hs'.ne') h)
  have hang : coneAngle z = coneAngle w := by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.coe_injective hee)
    rw [hza, hwa] at hk ⊢
    have hk' : (z : ℂ).re - (w : ℂ).re = 2 * k :=
      mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    have hk0 : (-1 : ℝ) < k := by linarith [hz.1.1, hw.1.2]
    have hk1 : (k : ℝ) < 1 := by linarith [hz.1.2, hw.1.1]
    have : (-1 : ℤ) < k := by exact_mod_cast hk0
    have : k < (1 : ℤ) := by exact_mod_cast hk1
    obtain rfl : k = 0 := by omega
    rw [hk]
    simp
  rw [hza, hwa] at hang
  have hx := mul_left_cancel₀ Real.pi_ne_zero hang
  rw [hzt, hwt] at hs_eq
  exact Subtype.ext (Complex.ext (by linarith) (by linarith))

/-- The point under the cone of a chart number `k`, at height an eighth. -/
def conePoint (x : ℝ) : HalfPlane := ⟨⟨x, 1 / 8⟩, by norm_num⟩

/-- The cone map sends the first point to zero and the second to one. -/
theorem coneMap_conePoint :
    conePoint 0 ∈ coneBox ∧ coneMap (conePoint 0) = 0 ∧
      conePoint 1 ∈ coneBox ∧ coneMap (conePoint 1) = 1 := by
  have h0 : conePoint 0 ∈ coneBox := by norm_num [coneBox, conePoint]
  have h1 : conePoint 1 ∈ coneBox := by norm_num [coneBox, conePoint]
  refine ⟨h0, ?_, h1, ?_⟩
  · obtain ⟨a, b⟩ := coneCoord_of_mem h0
    rw [coneMap, a, b, Circle.coe_exp]
    have : exp (((π * (0 + 1 / 2) : ℝ) : ℂ) * I) = I := by
      rw [show ((π * (0 + 1 / 2) : ℝ) : ℂ) * I = π / 2 * I by push_cast; ring,
        exp_pi_div_two_mul_I]
    simp only [conePoint] at this ⊢
    rw [this]
    push_cast
    linear_combination (1 / 2 : ℂ) * I_sq
  · obtain ⟨a, b⟩ := coneCoord_of_mem h1
    rw [coneMap, a, b, Circle.coe_exp]
    have : exp (((π * (1 + 1 / 2) : ℝ) : ℂ) * I) = -I := by
      rw [show ((π * (1 + 1 / 2) : ℝ) : ℂ) * I = π * I + π / 2 * I by push_cast; ring,
        exp_add, exp_pi_div_two_mul_I, exp_pi_mul_I]
      ring
    simp only [conePoint] at this ⊢
    rw [this]
    push_cast
    linear_combination (-1 / 2 : ℂ) * I_sq

/-- The closed box is compact. -/
theorem isCompact_closedBox :
    IsCompact {z : HalfPlane | (z : ℂ).re ∈ Icc (-1 / 2 : ℝ) (3 / 2) ∧ (z : ℂ).im ≤ 1 / 4} := by
  have hH : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
  refine hH.isClosedEmbedding_subtypeVal.isEmbedding.isInducing.isCompact_iff.2 ?_
  convert (isCompact_Icc (a := (-1 / 2 : ℝ)) (b := 3 / 2)).reProdIm
    (isCompact_Icc (a := (0 : ℝ)) (b := 1 / 4)) using 1
  ext z
  constructor
  · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, w.2, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨z, h2⟩, ⟨h1, h3⟩, rfl⟩

variable {B : Type*} [TopologicalSpace B] [T2Space B] {j : HalfPlane → B}

/-- **The cone map of a space with a half plane chart**: inside the box of the chart it is the
cone map, and everything else has its values on the circle. -/
theorem exists_coneMap (hj : IsOpenEmbedding j) :
    ∃ f : C(B, ℂ), (∀ z, f (j z) = coneMap z) ∧
      (∀ c, c ∉ j '' coneBox → ‖f c - (1 - I) / 2‖ = 1) ∧
      ∀ {W : Set HalfPlane}, IsOpen W → W ⊆ coneBox →
        InjOn f (j '' W) ∧ ∀ O ⊆ j '' W, IsOpen O → IsOpen (f '' O) := by
  classical
  have : Nonempty HalfPlane := ⟨conePoint 0⟩
  let back := (hj.toOpenPartialHomeomorph j).symm
  have hback : ∀ z, back (j z) = z := fun z => hj.toOpenPartialHomeomorph_left_inv
  let f : B → ℂ := fun c => if c ∈ range j then coneMap (back c) else (1 - I) / 2 + I
  have hfj : ∀ z, f (j z) = coneMap z := fun z => by
    simp only [f, if_pos (mem_range_self z), hback]
  set K := j '' {z : HalfPlane | (z : ℂ).re ∈ Icc (-1 / 2 : ℝ) (3 / 2) ∧ (z : ℂ).im ≤ 1 / 4}
  have hK : IsClosed K := (isCompact_closedBox.image hj.continuous).isClosed
  have hout : ∀ c ∉ K, f c = (1 - I) / 2 + I := by
    intro c hc
    by_cases h : c ∈ range j
    · obtain ⟨z, rfl⟩ := h
      rw [hfj, coneMap]
      have hz : ¬ ((z : ℂ).re ∈ Icc (-1 / 2 : ℝ) (3 / 2) ∧ (z : ℂ).im ≤ 1 / 4) :=
        fun h => hc ⟨z, h, rfl⟩
      by_cases him : (z : ℂ).im ≤ 1 / 4
      · have hre : (z : ℂ).re < -1 / 2 ∨ 3 / 2 < (z : ℂ).re := by
          by_contra hre
          push Not at hre
          exact hz ⟨hre, him⟩
        have he : Circle.exp (coneAngle z) = 1 := by
          rcases hre with h | h
          · rw [coneAngle, max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero,
              Circle.exp_zero]
          · rw [coneAngle, min_eq_left (by linarith), max_eq_right (by norm_num), mul_comm,
              Circle.exp_two_pi]
        simp [he]
      · rw [show coneHeight z = 0 from max_eq_left (by linarith [not_le.1 him])]
        simp
    · exact if_neg h
  have hf : Continuous f := by
    refine continuous_iff_continuousAt.2 fun c => ?_
    by_cases hc : c ∈ K
    · refine ContinuousOn.continuousAt ?_ (hj.isOpen_range.mem_nhds (image_subset_range _ _ hc))
      refine ContinuousOn.congr (continuous_coneMap.comp_continuousOn
        (back.continuousOn.mono fun p hp => by simpa [back] using hp)) fun p hp => if_pos hp
    · exact continuousAt_const.congr (Filter.eventually_of_mem (hK.isOpen_compl.mem_nhds hc)
        fun p hp => (hout p hp).symm)
  refine ⟨⟨f, hf⟩, hfj, fun c hc => ?_, fun {W} hW hWs => ⟨?_, fun O hO hOo => ?_⟩⟩
  · show ‖f c - _‖ = 1
    by_cases h : c ∈ range j
    · obtain ⟨z, rfl⟩ := h
      rw [hfj]
      exact norm_coneMap_sub fun hz => hc ⟨z, hz, rfl⟩
    · rw [show f c = (1 - I) / 2 + I from if_neg h]
      simp
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    refine congrArg j (injOn_coneMap (hWs hz) (hWs hw) ?_)
    rw [← hfj, ← hfj]
    exact h
  · set O' := j ⁻¹' O
    have hO' : O' ⊆ coneBox := fun z hz => by
      obtain ⟨w, hw, he⟩ := hO hz
      exact hWs (hj.injective he ▸ hw)
    have hO2 : IsOpen (Subtype.val '' O' : Set ℂ) := by
      obtain ⟨T, hT, hTO⟩ := isOpen_induced_iff.1 (hOo.preimage hj.continuous)
      have : (Subtype.val '' O' : Set ℂ) = T ∩ {z | 0 < z.im} := by
        ext z
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact ⟨show w ∈ Subtype.val ⁻¹' T from hTO ▸ hw, (hO' hw).2.1⟩
        · rintro ⟨hzT, hz⟩
          exact ⟨⟨z, hz.le⟩, (Set.ext_iff.1 hTO ⟨z, hz.le⟩).1 hzT, rfl⟩
      rw [this]
      exact hT.inter (isOpen_lt continuous_const Complex.continuous_im)
    let g : ℂ → ℂ := fun z => coneMap ⟨⟨z.re, max 0 z.im⟩, le_max_left _ _⟩
    have hc : Continuous fun z : ℂ => (⟨z.re, max 0 z.im⟩ : ℂ) :=
      (Complex.equivRealProdCLM.symm.continuous.comp (Complex.continuous_re.prodMk
        ((continuous_const (y := (0 : ℝ))).max Complex.continuous_im))).congr
          fun z => Complex.ext (by simp) (by simp)
    have hg : Continuous g := continuous_coneMap.comp (hc.subtype_mk _)
    have hgO : ∀ w ∈ O', g (w : ℂ) = coneMap w := fun w _ =>
      congrArg coneMap (Subtype.ext (Complex.ext rfl (max_eq_right w.2)))
    have himg : f '' O = g '' (Subtype.val '' O') := by
      ext y
      constructor
      · rintro ⟨c, hc, rfl⟩
        obtain ⟨w, -, rfl⟩ := hO hc
        exact ⟨w, ⟨w, hc, rfl⟩, (hgO w hc).trans (hfj w).symm⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨j w, hw, (hfj w).trans (hgO w hw).symm⟩
    show IsOpen (f '' O)
    rw [himg]
    refine Complex.isOpen_image_of_continuousOn_of_injOn hO2 hg.continuousOn ?_
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    rw [hgO z hz, hgO w hw] at h
    rw [injOn_coneMap (hO' hz) (hO' hw) h]

end SmithConjecture
