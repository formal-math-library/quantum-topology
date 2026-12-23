/-
A pair of pants with a disc in one of its legs is an annulus.
-/
import Canon.Bordism.TwoDim
import Canon.Lemmas.Manifold.HalfLine
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A capped leg

A standard pair of pants with a standard disc put into one of its two legs is an annulus
`[0, 1] × Circle`, the waist being `{0} × Circle` and the other leg `{1} × Circle`, both by the
identity of the circle.

## Main definitions

* `BordismPresentation.Model.hole i`: the centre of the leg `i`, `false` for the first one.
* `BordismPresentation.Model.legEnd i`: the inclusion of the circle of the leg `i`.

## Main results

* `BordismPresentation.Model.exists_capped_leg`: the annulus.
-/

open Set Function
open Manifold (halfLineCoord halfLineMk)
open BordismB

noncomputable section

namespace BordismPresentation.Model

/-- The centre of the leg `i` of a standard pair of pants. -/
def hole : Bool → ℝ
  | false => -(1 / 4)
  | true => 1 / 4

/-- The inclusion of the circle of the leg `i` into the incoming end of a pair of pants. -/
def legEnd : Bool → Circle → Circle ⊕ Circle
  | false => Sum.inl
  | true => Sum.inr

/-- The centre at the height `t` of the annulus from the unit circle to the leg `i`. -/
private def midCentre (i : Bool) (t : ℝ) : ℝ := t * hole i

/-- The radius at the height `t` of the annulus from the unit circle to a leg. -/
private def midRadius (t : ℝ) : ℝ := 1 - 11 / 12 * t

private theorem abs_hole (i : Bool) : |hole i| = 1 / 4 := by
  cases i <;> norm_num [hole, abs_of_nonneg]

/-- The annulus from the unit circle to the leg `i`. -/
private def legAnnulus (i : Bool) (a : Icc (0 : ℝ) 1 × Circle) : ℂ :=
  (midCentre i a.1 : ℂ) + (midRadius a.1 : ℂ) * (a.2 : ℂ)

private theorem midRadius_pos {t : ℝ} (ht : t ≤ 1) : 0 < midRadius t := by
  rw [midRadius]; linarith

private theorem norm_legAnnulus_sub (i : Bool) (a : Icc (0 : ℝ) 1 × Circle) :
    ‖legAnnulus i a - midCentre i a.1‖ = midRadius a.1 := by
  rw [legAnnulus, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (midRadius_pos a.1.2.2).le]

private theorem injective_legAnnulus (i : Bool) : Injective (legAnnulus i) := by
  intro a b h
  have key : ∀ {a b : Icc (0 : ℝ) 1 × Circle}, legAnnulus i a = legAnnulus i b →
      (a.1 : ℝ) ≤ b.1 → (b.1 : ℝ) = a.1 := by
    intro a b h hab
    have e := norm_legAnnulus_sub i a
    rw [h] at e
    have h2 : ‖legAnnulus i b - midCentre i a.1‖ ≤
        ‖legAnnulus i b - midCentre i b.1‖ + ‖(midCentre i b.1 : ℂ) - midCentre i a.1‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [e, norm_legAnnulus_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      midCentre, midCentre, ← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hab), abs_hole,
      midRadius, midRadius] at h2
    linarith
  have e : a.1 = b.1 := by
    rcases le_total (a.1 : ℝ) b.1 with hab | hab
    exacts [Subtype.ext (key h hab).symm, Subtype.ext (key h.symm hab)]
  refine Prod.ext e (Circle.coe_injective ?_)
  simp only [legAnnulus, e] at h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (midRadius_pos b.1.2.2).ne')
    (add_left_cancel h)

/-- The annulus is the unit disc without the open disc of the leg. -/
private theorem range_legAnnulus (i : Bool) :
    range (legAnnulus i) = {z | ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z - (hole i : ℂ)‖} := by
  ext z
  constructor
  · rintro ⟨⟨⟨t, ht⟩, w⟩, rfl⟩
    have e := norm_legAnnulus_sub i (⟨t, ht⟩, w)
    simp only [midRadius] at e
    have h1 : ‖(midCentre i t : ℂ)‖ = t / 4 := by
      rw [Complex.norm_real, Real.norm_eq_abs, midCentre, abs_mul, abs_hole,
        abs_of_nonneg ht.1]
      ring
    have h2 : ‖(midCentre i t : ℂ) - (hole i : ℂ)‖ = (1 - t) / 4 := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, midCentre,
        show t * hole i - hole i = (t - 1) * hole i by ring, abs_mul, abs_hole,
        abs_of_nonpos (by linarith [ht.2])]
      ring
    refine ⟨(norm_le_insert' _ (midCentre i t : ℂ)).trans ?_, ?_⟩
    · linarith [ht.1]
    · have := norm_sub_le_norm_sub_add_norm_sub (legAnnulus i (⟨t, ht⟩, w)) (hole i : ℂ)
        (midCentre i t : ℂ)
      rw [e, norm_sub_rev (hole i : ℂ), h2] at this
      linarith [ht.1, ht.2]
  · rintro ⟨hz, hz'⟩
    have hcont : Continuous fun t : ℝ => ‖z - (midCentre i t : ℂ)‖ - midRadius t := by
      unfold midCentre midRadius; fun_prop
    obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn
      (show (0 : ℝ) ∈ Icc (‖z - (midCentre i 0 : ℂ)‖ - midRadius 0)
          (‖z - (midCentre i 1 : ℂ)‖ - midRadius 1) by
        constructor
        · simpa [midCentre, midRadius] using hz
        · simp only [midCentre, midRadius, one_mul, mul_one]
          norm_num at hz' ⊢
          linarith)
    have hr := midRadius_pos ht.2
    have hw : (z - (midCentre i t : ℂ)) / (midRadius t : ℂ) ∈ Submonoid.unitSphere ℂ := by
      simp only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk,
        mem_sphere_iff_norm, sub_zero, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
      rw [div_eq_one_iff_eq hr.ne']
      linarith
    refine ⟨(⟨t, ht⟩, ⟨_, hw⟩), ?_⟩
    show (midCentre i t : ℂ) + (midRadius t : ℂ) * ((z - midCentre i t) / midRadius t) = z
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne'), add_sub_cancel]

/-- The radial collar of the standard models at the end. -/
theorem collarRadius_zero :
    (1 + Real.arctan ((halfLineMk 0).1 0) / Real.pi) = 1 ∧
      (1 - Real.arctan ((halfLineMk 0).1 0) / Real.pi) = 1 := by
  have h : (halfLineMk 0).1 0 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  simp [h]

/-- **A pair of pants with a disc in the leg `i` is an annulus** from the waist to the other
leg. -/
theorem exists_capped_leg {W : BordismB (circle.sum circle) circle} {ι : W.carrier → ℂ}
    (hW : IsStandardPants W ι) {V : BordismB (ClosedOrientedManifold.empty 1) circle}
    {κ : V.carrier → ℂ} (hV : IsStandardDisc V κ) (i : Bool) :
    ∃ (J : W.carrier → Icc (0 : ℝ) 1 × Circle) (K : V.carrier → Icc (0 : ℝ) 1 × Circle),
      Continuous J ∧ Continuous K ∧ Injective J ∧ Injective K ∧
      range J ∪ range K = univ ∧
      (∀ p d, J p = K d ↔ ∃ w, p = W.inCollar (halfLineMk 0, legEnd i w) ∧
        d = V.outCollar (halfLineMk 0, w)) ∧
      (∀ w, J (W.outCollar (halfLineMk 0, w)) = (⟨0, left_mem_Icc.2 zero_le_one⟩, w)) ∧
      ∀ w, J (W.inCollar (halfLineMk 0, legEnd (!i) w)) =
        (⟨1, right_mem_Icc.2 zero_le_one⟩, w) := by
  obtain ⟨⟨hι, hιs, -⟩, hrW, hl, hr, ho⟩ := hW
  obtain ⟨⟨hκ, hκs, -⟩, hrV, hoV⟩ := hV
  obtain ⟨r₁, r₂⟩ := collarRadius_zero
  have hleg : ∀ k w, ι (W.inCollar (halfLineMk 0, legEnd k w)) =
      (hole k : ℂ) + ((1 / 12 : ℝ) : ℂ) * (w : ℂ) := by
    rintro (_ | _) w
    · refine (hl (halfLineMk 0, w)).trans ?_
      simp only [r₁]
      simp [hole]
      ring
    · refine (hr (halfLineMk 0, w)).trans ?_
      simp only [r₁]
      simp [hole]
  have hrim : ∀ w : Circle, κ (V.outCollar (halfLineMk 0, w)) = (w : ℂ) := fun w => by
    refine (hoV (halfLineMk 0, w)).trans ?_
    simp only [r₂]
    simp
  have hmemA : ∀ p, ι p ∈ range (legAnnulus (!i)) := fun p => by
    have h : ι p ∈ range ι := mem_range_self p
    rw [hrW] at h
    rw [range_legAnnulus]
    cases i
    · exact ⟨h.1, by simpa [hole] using h.2.2⟩
    · exact ⟨h.1, by simpa [hole, sub_neg_eq_add] using h.2.1⟩
  let κ' : V.carrier → ℂ := fun d => (hole i : ℂ) + ((1 / 12 : ℝ) : ℂ) * κ d
  have hnormV : ∀ d, ‖κ' d - (hole i : ℂ)‖ ≤ 1 / 12 := fun d => by
    have h : κ d ∈ range κ := mem_range_self d
    rw [hrV, mem_closedBall_zero_iff] at h
    simp only [κ', add_sub_cancel_left, norm_mul, Complex.norm_real]
    norm_num
    linarith
  have hgap : ∀ z : ℂ, ‖z - (hole i : ℂ)‖ ≤ 1 / 12 →
      ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z - (hole (!i) : ℂ)‖ := by
    intro z hz
    refine ⟨(norm_le_insert' z (hole i : ℂ)).trans ?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_hole]; linarith
    · have h := norm_sub_le_norm_sub_add_norm_sub (hole (!i) : ℂ) z (hole i : ℂ)
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        norm_sub_rev (hole (!i) : ℂ) z] at h
      have : |hole (!i) - hole i| = 1 / 2 := by cases i <;> norm_num [hole, abs_of_nonneg]
      linarith
  have hmemV : ∀ d, κ' d ∈ range (legAnnulus (!i)) := fun d => by
    rw [range_legAnnulus]; exact hgap _ (hnormV d)
  have hA : Continuous (legAnnulus (!i)) := by
    unfold legAnnulus midCentre midRadius
    fun_prop
  let e : Icc (0 : ℝ) 1 × Circle ≃ₜ range (legAnnulus (!i)) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective _ (injective_legAnnulus _))
      (hA.subtype_mk _)
  have he : ∀ a, (e a : ℂ) = legAnnulus (!i) a := fun _ => rfl
  let J : W.carrier → Icc (0 : ℝ) 1 × Circle := fun p => e.symm ⟨ι p, hmemA p⟩
  let K : V.carrier → Icc (0 : ℝ) 1 × Circle := fun d => e.symm ⟨κ' d, hmemV d⟩
  have hJ : ∀ p, legAnnulus (!i) (J p) = ι p := fun p => by
    rw [← he, e.apply_symm_apply]
  have hK : ∀ d, legAnnulus (!i) (K d) = κ' d := fun d => by
    rw [← he, e.apply_symm_apply]
  have hinjA := injective_legAnnulus (!i)
  have hcκ : Continuous κ' := continuous_const.add (continuous_const.mul hκs.continuous)
  refine ⟨J, K, e.symm.continuous.comp (hιs.continuous.subtype_mk _),
    e.symm.continuous.comp (hcκ.subtype_mk _), ?_, ?_, ?_, fun p d => ?_, fun w => hinjA ?_,
    fun w => hinjA ?_⟩
  · intro p q h
    exact hι (by rw [← hJ, ← hJ, h])
  · intro d d' h
    have := congrArg (legAnnulus (!i)) h
    rw [hK, hK] at this
    exact hκ (mul_left_cancel₀ (by norm_num) (add_left_cancel this))
  · refine eq_univ_of_forall fun a => ?_
    have ha : legAnnulus (!i) a ∈ range (legAnnulus (!i)) := mem_range_self a
    rw [range_legAnnulus] at ha
    rcases le_total ‖legAnnulus (!i) a - (hole i : ℂ)‖ (1 / 12) with h | h
    · obtain ⟨d, hd⟩ : (12 : ℂ) * (legAnnulus (!i) a - hole i) ∈ range κ := by
        rw [hrV, mem_closedBall_zero_iff, norm_mul]
        norm_num
        linarith
      refine Or.inr ⟨d, hinjA ?_⟩
      rw [hK]
      simp only [κ', hd]
      push_cast
      ring
    · obtain ⟨p, hp⟩ : legAnnulus (!i) a ∈ range ι := by
        rw [hrW]
        cases i
        · exact ⟨ha.1, by simpa [hole, sub_neg_eq_add] using h, by simpa [hole] using ha.2⟩
        · exact ⟨ha.1, by simpa [hole, sub_neg_eq_add] using ha.2, by simpa [hole] using h⟩
      exact Or.inl ⟨p, hinjA ((hJ p).trans hp)⟩
  · constructor
    · intro h
      have h' : ι p = κ' d := by rw [← hJ, ← hK, h]
      have hp : ι p ∈ range ι := mem_range_self p
      rw [hrW] at hp
      have hge : 1 / 12 ≤ ‖κ' d - (hole i : ℂ)‖ := by
        rw [← h']
        cases i
        · simpa [hole, sub_neg_eq_add] using hp.2.1
        · simpa [hole] using hp.2.2
      have hone : ‖κ d‖ = 1 := by
        have := le_antisymm (hnormV d) hge
        simp only [κ', add_sub_cancel_left, norm_mul, Complex.norm_real] at this
        norm_num at this
        linarith
      let w : Circle := ⟨κ d, mem_sphere_zero_iff_norm.2 hone⟩
      refine ⟨w, hι ?_, hκ (hrim w).symm⟩
      rw [h', hleg]
    · rintro ⟨w, rfl, rfl⟩
      refine hinjA ?_
      rw [hJ, hK, hleg]
      simp only [κ', hrim]
  · rw [hJ]
    refine (ho (halfLineMk 0, w)).trans ?_
    simp only [r₂]
    simp [legAnnulus, midCentre, midRadius]
  · rw [hJ, hleg]
    simp only [legAnnulus, midCentre, midRadius, one_mul, mul_one]
    norm_num

end BordismPresentation.Model
