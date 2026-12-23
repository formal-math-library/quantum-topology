/-
The circle around the middle of a hook is the loop along the hook of the other face.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.Clasp.Charts

/-!
# The meridian of a hook

In the exterior of a row of clasps the circle around the middle of a hook, carried along a path
beside its leg to the foot of the other hook of its slab, is homotopic to the loop along that hook,
closed on its face: the circle grows to a rectangle around the bar in the plane `y = 0`, moves to
the plane `y = 20 ε`, grows to the boundary of the window there and is read on its sides.

## Main results

* `FiniteTypeFoundations.Clasp.mk_conj_middleCircle`.
-/

open Set Topology Real
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

namespace Clasp

/-- A path is the image of one between given parameters. -/
def LiftsTo {V X : Type*} [TopologicalSpace V] [TopologicalSpace X] (Φ : V → X) {x y : X}
    (γ : Path x y) (a b : V) : Prop :=
  ∃ c : Path a b, ∀ t, γ t = Φ (c t)

section Lifts

variable {V X : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousAdd V]
  [ContinuousSMul ℝ V] [TopologicalSpace X] {Φ : C(V, X)} {x y z : X} {a b d : V}

omit [AddCommGroup V] [Module ℝ V] [ContinuousAdd V] [ContinuousSMul ℝ V] in
theorem LiftsTo.trans {γ : Path x y} {γ' : Path y z} (h : LiftsTo Φ γ a b)
    (h' : LiftsTo Φ γ' b d) : LiftsTo Φ (γ.trans γ') a d :=
  ⟨h.choose.trans h'.choose, lifts_trans Φ h.choose_spec h'.choose_spec⟩

omit [AddCommGroup V] [Module ℝ V] [ContinuousAdd V] [ContinuousSMul ℝ V] in
theorem LiftsTo.symm {γ : Path x y} (h : LiftsTo Φ γ a b) : LiftsTo Φ γ.symm b a :=
  ⟨h.choose.symm, lifts_symm Φ h.choose_spec⟩

/-- Paths with lifts between the same parameters are equal up to homotopy. -/
theorem mk_eq_of_liftsTo {γ γ' : Path x y} (h : LiftsTo Φ γ a b) (h' : LiftsTo Φ γ' a b) :
    Path.Homotopic.Quotient.mk γ = Path.Homotopic.Quotient.mk γ' :=
  Path.Homotopic.Quotient.eq.2
    (homotopic_of_lifts Φ h.choose h'.choose h.choose_spec h'.choose_spec)

omit [AddCommGroup V] [Module ℝ V] [ContinuousAdd V] [ContinuousSMul ℝ V] in
/-- A lift given pointwise. -/
theorem liftsTo_of_apply {γ : Path x y} (f : I → V) (hf : Continuous f) (h0 : f 0 = a)
    (h1 : f 1 = b) (h : ∀ t, γ t = Φ (f t)) : LiftsTo Φ γ a b :=
  ⟨⟨⟨f, hf⟩, h0, h1⟩, h⟩

end Lifts

variable {g : ℕ}

/-- The point of the exterior with given turned coordinates in the view of a face. -/
def viewExt (i : Fin g) (top : Bool) (p : ℝ × ℝ × ℝ) : (claspBottomTop g).exterior :=
  extPoint g (viewPoint i top p)

/-- The chart of the region beside a leg. -/
def legChart (i : Fin g) (top : Bool) {ε : ℝ} (hε : |ε| = 1) :
    C(ℝ × ℝ × ℝ, (claspBottomTop g).exterior) :=
  slabChart i top (legPoint top ε) (continuous_legPoint top ε) (legPoint_spec hε)

/-- The chart of the region around the other hook. -/
def bandChart (i : Fin g) (top : Bool) {ε : ℝ} (hε : |ε| = 1) :
    C(ℝ × ℝ × ℝ, (claspBottomTop g).exterior) :=
  slabChart i top (bandPoint top ε) (continuous_bandPoint top ε) (bandPoint_spec hε)

/-- The chart of the region under the bar. -/
def lowChart (i : Fin g) (top : Bool) {ε : ℝ} (hε : |ε| = 1) :
    C(ℝ × ℝ × ℝ, (claspBottomTop g).exterior) :=
  slabChart i top (lowPoint top ε) (continuous_lowPoint top ε) (lowPoint_spec hε)

/-- The chart of the growing circle. -/
def ringChart (i : Fin g) (top : Bool) {ε : ℝ} (hε : |ε| = 1) :
    C(ℝ × ℝ, (claspBottomTop g).exterior) :=
  slabChart i top (ringPoint ε) (continuous_ringPoint ε) (ringPoint_spec hε)

variable {top : Bool} {ε : ℝ} {p : ℝ × ℝ × ℝ}

theorem legPoint_eq_self (hε : |ε| = 1) (hb : InBox (faceTurn top p))
    (hx : 20 * radiusScale p.2.2 ≤ -ε * p.1)
    (hy : 20 ≤ ε * p.2.1 ∨ (p.2.2 ≤ 0 ∧ -ε * p.1 ≤ 40)) : legPoint top ε p = p := by
  have hss : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
  have hm : min (max (20 - ε * p.2.1) 0) (max (max p.2.2 0) (max (-ε * p.1 - 40) 0)) = 0 := by
    rcases hy with h | ⟨h, h'⟩
    · rw [max_eq_right (by linarith : 20 - ε * p.2.1 ≤ 0), min_eq_left (le_max_of_le_right
        (le_max_right _ _))]
    · rw [max_eq_right h, max_eq_right (by linarith : -ε * p.1 - 40 ≤ 0), max_self,
        min_eq_right (le_max_right _ _)]
  simp only [legPoint, clampBox_of_inBox hb, hm, min_eq_left (le_max_right _ _), sub_zero,
    add_zero, max_eq_left hx]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show -ε * (-ε * p.1) = p.1
    rw [← mul_assoc, neg_mul_neg, hss, one_mul]
  · show ε * (ε * p.2.1) = p.2.1
    rw [← mul_assoc, hss, one_mul]

theorem bandPoint_eq_self (hε : |ε| = 1) (hb : InBox (faceTurn top p))
    (hy : 20 * radiusScale (-p.2.2) ≤ ε * p.2.1) (hy' : ε * p.2.1 ≤ 20)
    (hz : -16 ≤ p.2.2 ∨ 6 ≤ |p.1|) : bandPoint top ε p = p := by
  have hss : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
  have h240 : -240 ≤ p.2.2 := by
    have h := hb.2.2
    cases top <;> simp [faceTurn, turnHalf_apply] at h <;> linarith [(abs_le.1 h).1]
  have hz' : max p.2.2 (-16 - 240 * max 0 (|p.1| - 5)) = p.2.2 := by
    refine max_eq_left ?_
    rcases hz with h | h
    · linarith [le_max_left (0 : ℝ) (|p.1| - 5)]
    · rw [max_eq_right (by linarith : (0 : ℝ) ≤ |p.1| - 5)]; linarith
  simp only [bandPoint, clampBox_of_inBox hb, hz', max_eq_right hy, min_eq_right hy', ← mul_assoc,
    hss, one_mul]

theorem lowPoint_eq_self (hb : InBox (faceTurn top p)) (hy : p.2.1 = ε * 20)
    (hz : p.2.2 ≤ -56) : lowPoint top ε p = p := by
  simp only [lowPoint, clampBox_of_inBox hb, ← hy, min_eq_left hz]

theorem ringPoint_at (ε θ : ℝ) :
    ringPoint ε (θ, 0) = (-ε * (5 * cos θ), 0, -36 - 3 * sin θ) ∧
    ringPoint ε (θ, 3) = (-ε * (60 * max (-1) (min 1 (2 * cos θ))), ε * 20,
      -36 - (204 * max 0 (max (-1) (min 1 (2 * sin θ))) +
        36 * min 0 (max (-1) (min 1 (2 * sin θ))))) := by
  constructor <;> norm_num [ringPoint]

theorem ringPoint_periodic (ε u : ℝ) : ringPoint ε (2 * π, u) = ringPoint ε (0, u) := by
  simp [ringPoint]

/-- The ray of the growing circle at the angle `0` is beside the leg. -/
theorem legPoint_ringPoint (hε : |ε| = 1) (u : ℝ) :
    legPoint top ε (ringPoint ε (0, u)) = ringPoint ε (0, u) := by
  have hss : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
  set l₁ := max 0 (min 1 u) with hl₁
  set l₂ := max 0 (min 1 (u - 1)) with hl₂
  set l₃ := max 0 (min 1 (u - 2)) with hl₃
  have e : ringPoint ε (0, u) =
      (-ε * ((1 - l₁) * 5 + l₁ * (15 + 45 * l₃)), ε * 20 * l₂, -36) := by
    norm_num [ringPoint, hl₁, hl₂, hl₃]
  have hl : ∀ w : ℝ, max 0 (min 1 w) ∈ Icc (0 : ℝ) 1 := fun w =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  obtain ⟨a0, a1⟩ : l₁ ∈ Icc (0 : ℝ) 1 := hl u
  obtain ⟨d0, d1⟩ : l₃ ∈ Icc (0 : ℝ) 1 := hl (u - 2)
  have hx : ∀ X : ℝ, -ε * (-ε * X) = X := fun X => by rw [← mul_assoc, neg_mul_neg, hss, one_mul]
  refine legPoint_eq_self hε (ringPoint_spec hε _).1 ?_ ?_
  · rw [e]
    show 20 * radiusScale (-36) ≤ -ε * (-ε * _)
    rw [hx, radiusScale_of_le (by norm_num)]
    nlinarith
  · rw [e]
    by_cases h : u ≤ 2
    · refine Or.inr ⟨by norm_num, ?_⟩
      have e3 : l₃ = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
      show -ε * (-ε * _) ≤ 40
      rw [hx, e3]
      nlinarith
    · refine Or.inl ?_
      have e2 : l₂ = 1 := by rw [hl₂, min_eq_left (by linarith), max_eq_right zero_le_one]
      show 20 ≤ ε * (ε * 20 * l₂)
      rw [e2, mul_one, ← mul_assoc, hss, one_mul]

theorem ringPoint_corner (ε : ℝ) :
    ringPoint ε (π / 6, 3) = (-ε * 60, ε * 20, -240) ∧
      ringPoint ε (5 * π / 6, 3) = (ε * 60, ε * 20, -240) := by
  have h3 : 1 ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
  have hs : sin (5 * π / 6) = 1 / 2 ∧ cos (5 * π / 6) = -(√3 / 2) := by
    rw [show 5 * π / 6 = π - π / 6 by ring, sin_pi_sub, cos_pi_sub, sin_pi_div_six,
      cos_pi_div_six]
    exact ⟨rfl, rfl⟩
  constructor
  · rw [(ringPoint_at ε _).2, sin_pi_div_six, cos_pi_div_six,
      show (2 : ℝ) * (√3 / 2) = √3 by ring, min_eq_left h3]
    norm_num
  · rw [(ringPoint_at ε _).2, hs.1, hs.2, show (2 : ℝ) * -(√3 / 2) = -√3 by ring,
      min_eq_right (by linarith : -√3 ≤ 1), max_eq_left (by linarith : -√3 ≤ -1)]
    norm_num

/-- The part of the rectangle seen by each chart. -/
theorem ringPoint_sides (hε : |ε| = 1) :
    (∀ θ ∈ Icc 0 (π / 6), legPoint top ε (ringPoint ε (θ, 3)) = ringPoint ε (θ, 3) ∧
      bandPoint top ε (ringPoint ε (θ, 3)) = ringPoint ε (θ, 3)) ∧
    (∀ θ ∈ Icc (π / 6) (5 * π / 6), lowPoint top ε (ringPoint ε (θ, 3)) = ringPoint ε (θ, 3)) ∧
    ∀ θ ∈ Icc (5 * π / 6) (2 * π),
      bandPoint top ε (ringPoint ε (θ, 3)) = ringPoint ε (θ, 3) := by
  have hπ := pi_pos
  have hss : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
  have hy : ∀ θ, ε * (ringPoint ε (θ, 3)).2.1 = 20 := fun θ => by
    rw [(ringPoint_at ε θ).2, ← mul_assoc, hss, one_mul]
  have hρ : ∀ z, 20 * radiusScale z ≤ 20 := fun z => by linarith [(radiusScale_mem z).2]
  have hband : ∀ θ, (-16 ≤ (ringPoint ε (θ, 3)).2.2 ∨ 6 ≤ |(ringPoint ε (θ, 3)).1|) →
      bandPoint top ε (ringPoint ε (θ, 3)) = ringPoint ε (θ, 3) := fun θ h =>
    bandPoint_eq_self hε (ringPoint_spec hε _).1 ((hρ _).trans (hy θ).ge) (hy θ).le h
  have habs : ∀ θ, 1 ≤ |2 * cos θ| → |(ringPoint ε (θ, 3)).1| = 60 := fun θ h => by
    rw [(ringPoint_at ε θ).2, abs_mul, abs_mul, abs_neg, hε]
    rcases abs_clampTwice h with e | e <;> rw [e] <;> norm_num
  refine ⟨fun θ hθ => ?_, fun θ hθ => ?_, fun θ hθ => ?_⟩
  · have hc : 1 / 2 ≤ cos θ := by
      rw [← cos_pi_div_three]
      exact cos_le_cos_of_nonneg_of_le_pi hθ.1 (by linarith) (by linarith [hθ.2])
    refine ⟨legPoint_eq_self hε (ringPoint_spec hε _).1 ((hρ _).trans ?_) (Or.inl (hy θ).ge),
      hband θ (Or.inr (by rw [habs θ (le_trans (by linarith) (le_abs_self _))]; norm_num))⟩
    rw [(ringPoint_at ε θ).2, ← mul_assoc, neg_mul_neg, hss, one_mul,
      min_eq_left (by linarith : (1 : ℝ) ≤ 2 * cos θ)]
    norm_num
  · have hs : 1 / 2 ≤ sin θ := by
      rw [← sin_pi_div_six]
      rcases le_total θ (π / 2) with h | h
      · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) h hθ.1
      · rw [← sin_pi_sub θ]
        exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith [hθ.2])
    refine lowPoint_eq_self (ringPoint_spec hε _).1 ?_ ?_ <;> rw [(ringPoint_at ε θ).2]
    rw [min_eq_left (by linarith : (1 : ℝ) ≤ 2 * sin θ)]
    norm_num
  · refine hband θ ?_
    rcases abs_cos_le_or_sin θ with h | h
    · exact Or.inr (by rw [habs θ h]; norm_num)
    have hs : sin θ ≤ 1 / 2 := by
      rcases le_total θ π with h' | h'
      · rw [← sin_pi_sub θ, ← sin_pi_div_six]
        exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith [hθ.1])
      · have := sin_nonpos_of_mem (θ := θ) ⟨h', hθ.2⟩
        linarith
    rcases le_abs.1 h with h' | h'
    · refine Or.inr ?_
      have e : sin θ = 1 / 2 := by linarith
      have hc2 : cos θ ^ 2 = 3 / 4 := by
        linear_combination sin_sq_add_cos_sq θ - (sin θ + 1 / 2) * e
      rw [habs θ ?_]
      · norm_num
      · rw [← one_le_sq_iff_one_le_abs, mul_pow, hc2]; norm_num
    · refine Or.inl ?_
      rw [(ringPoint_at ε θ).2, min_eq_right (by linarith : 2 * sin θ ≤ 1),
        max_eq_left (by linarith : 2 * sin θ ≤ -1)]
      norm_num

/-- **The circle around the middle of a hook is the loop along the other hook.** -/
theorem mk_conj_middleCircle (i : Fin g) (top : Bool) (hε : |ε| = 1)
    (M : Path (viewExt i top (-ε * 60, ε * 20, -240)) (viewExt i top (-ε * 5, 0, -36)))
    (hM : LiftsTo (legChart i top hε) M (-ε * 60, ε * 20, -240) (-ε * 5, 0, -36))
    (C : Path (viewExt i top (-ε * 5, 0, -36)) (viewExt i top (-ε * 5, 0, -36)))
    (hC : ∀ t, C t = viewExt i top
      (-ε * (5 * cos (2 * π * t)), 0, -36 - 3 * sin (2 * π * t)))
    (S : Path (viewExt i top (-ε * 60, ε * 20, -240)) (viewExt i top (ε * 60, ε * 20, -240)))
    (hS : LiftsTo (lowChart i top hε) S (-ε * 60, ε * 20, -240) (ε * 60, ε * 20, -240))
    (P : Path (viewExt i top (ε * 60, ε * 20, -240)) (viewExt i top (-ε * 60, ε * 20, -240)))
    (hP : LiftsTo (bandChart i top hε) P (ε * 60, ε * 20, -240) (-ε * 60, ε * 20, -240)) :
    Path.Homotopic.Quotient.mk ((M.trans C).trans M.symm) =
      Path.Homotopic.Quotient.mk (S.trans P) := by
  obtain ⟨hA, hB⟩ := ringPoint_corner ε
  obtain ⟨hside₁, hside₂, hside₃⟩ := ringPoint_sides (top := top) hε
  have h0 : ringPoint ε (0, 0) = (-ε * 5, 0, -36) := by
    rw [(ringPoint_at ε 0).1]; norm_num
  have h3 : ringPoint ε (0, 3) = (-ε * 60, ε * 20, -36) := by
    rw [(ringPoint_at ε 0).2]; norm_num
  have h3' : ringPoint ε (2 * π, 3) = (-ε * 60, ε * 20, -36) := by rw [ringPoint_periodic, h3]
  have hseg : ∀ (a b : ℝ) (t : I), a ≤ b →
      ((1 - (t : ℝ)) * a + t * b) ∈ Icc a b := fun a b t h =>
    ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
  let Φ := ringChart i top hε
  have hring : ∀ v, Φ v = viewExt i top (ringPoint ε v) := fun _ => rfl
  let e : Path (viewExt i top (-ε * 5, 0, -36)) (viewExt i top (-ε * 60, ε * 20, -36)) :=
    liftedPath Φ (Path.segment ((0 : ℝ), (0 : ℝ)) (0, 3)) (by rw [hring, h0]) (by rw [hring, h3])
  let R₁ : Path (viewExt i top (-ε * 60, ε * 20, -36)) (viewExt i top (-ε * 60, ε * 20, -240)) :=
    liftedPath Φ (Path.segment ((0 : ℝ), (3 : ℝ)) (π / 6, 3)) (by rw [hring, h3]) (by rw [hring, hA])
  let R₂ : Path (viewExt i top (-ε * 60, ε * 20, -240)) (viewExt i top (ε * 60, ε * 20, -240)) :=
    liftedPath Φ (Path.segment (π / 6, (3 : ℝ)) (5 * π / 6, 3)) (by rw [hring, hA])
      (by rw [hring, hB])
  let R₃ : Path (viewExt i top (ε * 60, ε * 20, -240)) (viewExt i top (-ε * 60, ε * 20, -36)) :=
    liftedPath Φ (Path.segment (5 * π / 6, (3 : ℝ)) (2 * π, 3)) (by rw [hring, hB])
      (by rw [hring, h3'])
  have hπ := pi_pos
  -- the three sides in their charts
  have hcont : ∀ a b : ℝ × ℝ, Continuous fun t : I => ringPoint ε (Path.segment a b t) :=
    fun a b => (continuous_ringPoint ε).comp (Path.segment a b).continuous
  have hR₁ : LiftsTo (legChart i top hε) R₁ (-ε * 60, ε * 20, -36) (-ε * 60, ε * 20, -240) ∧
      LiftsTo (bandChart i top hε) R₁ (-ε * 60, ε * 20, -36) (-ε * 60, ε * 20, -240) := by
    have key : ∀ t : I, legPoint top ε (ringPoint ε (Path.segment ((0 : ℝ), (3 : ℝ)) (π / 6, 3) t)) =
        ringPoint ε (Path.segment ((0 : ℝ), (3 : ℝ)) (π / 6, 3) t) ∧
        bandPoint top ε (ringPoint ε (Path.segment ((0 : ℝ), (3 : ℝ)) (π / 6, 3) t)) =
        ringPoint ε (Path.segment ((0 : ℝ), (3 : ℝ)) (π / 6, 3) t) := fun t => by
      rw [lineMap_two]
      simp only [← add_mul, sub_add_cancel, one_mul]
      exact hside₁ _ (hseg 0 (π / 6) t (by positivity))
    refine ⟨liftsTo_of_apply _ (hcont _ _) (by rw [Path.source, h3]) (by rw [Path.target, hA]) fun t => ?_,
      liftsTo_of_apply _ (hcont _ _) (by rw [Path.source, h3]) (by rw [Path.target, hA]) fun t => ?_⟩
    · show _ = viewExt i top (legPoint top ε _); rw [(key t).1]; rfl
    · show _ = viewExt i top (bandPoint top ε _); rw [(key t).2]; rfl
  have hR₂ : LiftsTo (lowChart i top hε) R₂ (-ε * 60, ε * 20, -240) (ε * 60, ε * 20, -240) := by
    refine liftsTo_of_apply _ (hcont _ _) (by rw [Path.source, hA]) (by rw [Path.target, hB]) fun t => ?_
    show _ = viewExt i top (lowPoint top ε _)
    rw [lineMap_two]
    simp only [← add_mul, sub_add_cancel, one_mul]
    rw [hside₂ _ (hseg (π / 6) (5 * π / 6) t (by linarith))]
    show Φ _ = _
    rw [lineMap_two]
    simp only [← add_mul, sub_add_cancel, one_mul]
    rfl
  have hR₃ : LiftsTo (bandChart i top hε) R₃ (ε * 60, ε * 20, -240) (-ε * 60, ε * 20, -36) := by
    refine liftsTo_of_apply _ (hcont _ _) (by rw [Path.source, hB]) (by rw [Path.target, h3']) fun t => ?_
    show _ = viewExt i top (bandPoint top ε _)
    rw [lineMap_two]
    simp only [← add_mul, sub_add_cancel, one_mul]
    rw [hside₃ _ (hseg (5 * π / 6) (2 * π) t (by linarith))]
    show Φ _ = _
    rw [lineMap_two]
    simp only [← add_mul, sub_add_cancel, one_mul]
    rfl
  have he : LiftsTo (legChart i top hε) e (-ε * 5, 0, -36) (-ε * 60, ε * 20, -36) := by
    refine liftsTo_of_apply _ (hcont _ _) (by rw [Path.source, h0]) (by rw [Path.target, h3]) fun t => ?_
    show _ = viewExt i top (legPoint top ε _)
    rw [lineMap_two]
    simp only [mul_zero, add_zero, zero_add]
    rw [legPoint_ringPoint hε]
    show Φ _ = _
    rw [lineMap_two]
    simp only [mul_zero, add_zero, zero_add]
    rfl
  -- the circle grows to the rectangle
  have hc : LiftsTo Φ C ((0 : ℝ), (0 : ℝ)) (2 * π, 0) :=
    liftsTo_of_apply (fun t : I => ((2 * π * t : ℝ), (0 : ℝ))) (by fun_prop) (by simp) (by simp)
      fun t => by rw [hC, hring, (ringPoint_at ε _).1]
  have hgrow : LiftsTo Φ (e.trans ((R₁.trans (R₂.trans R₃)).trans e.symm))
      ((0 : ℝ), (0 : ℝ)) (2 * π, 0) := by
    refine (show LiftsTo Φ e _ _ from ⟨_, liftedPath_apply Φ _ _ _⟩).trans (LiftsTo.trans
      ((show LiftsTo Φ R₁ _ _ from ⟨_, liftedPath_apply Φ _ _ _⟩).trans
        ((show LiftsTo Φ R₂ _ _ from ⟨_, liftedPath_apply Φ _ _ _⟩).trans
          (show LiftsTo Φ R₃ _ _ from ⟨_, liftedPath_apply Φ _ _ _⟩))) (LiftsTo.symm
      (show LiftsTo Φ e (2 * π, 0) (2 * π, 3) from liftsTo_of_apply
        (fun t : I => ((2 * π : ℝ), (t : ℝ) * 3)) (by fun_prop) (by simp) (by simp) fun t => ?_)))
    show Φ _ = _
    rw [lineMap_two, hring, hring, ringPoint_periodic]
    simp
  have E1 := mk_eq_of_liftsTo hc hgrow
  have E2 := mk_eq_of_liftsTo hM (hR₁.1.symm.trans he.symm)
  have E3 := mk_eq_of_liftsTo hS hR₂
  have E4 := mk_eq_of_liftsTo hP (hR₃.trans hR₁.2)
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at E1 E2 E3 E4 ⊢
  rw [E1, E2, E3, E4]
  generalize Path.Homotopic.Quotient.mk R₁ = r₁
  generalize Path.Homotopic.Quotient.mk R₂ = r₂
  generalize Path.Homotopic.Quotient.mk R₃ = r₃
  generalize Path.Homotopic.Quotient.mk e = q
  have hs : (r₁.symm.trans q.symm).symm = q.trans r₁ := by
    induction q using Path.Homotopic.Quotient.ind with | mk q =>
    induction r₁ using Path.Homotopic.Quotient.ind with | mk r₁ =>
    simp [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm]
  simp only [hs, Path.Homotopic.Quotient.trans_assoc,
    symm_trans_trans_cancel]

end Clasp

end FiniteTypeFoundations

end
