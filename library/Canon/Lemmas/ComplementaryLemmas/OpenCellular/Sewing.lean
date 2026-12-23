/-
Two discs with parametrised boundary intervals sewn along an interval.
-/
import Canon.AlgebraicTopology.TQFT.TCFT.OpenCellular
import Canon.Lemmas.ComplementaryLemmas.OpenCellular.Disc
import Canon.Lemmas.ComplementaryLemmas.OpenCellular.HalfDisc
import Canon.Lemmas.ComplementaryLemmas.OpenCellular.Time

/-!
# Sewing two discs along an interval

A disc with two incoming intervals and one outgoing one is followed by a disc with one incoming
interval and one outgoing one.  If the intervals to be sewn are half circles, the result is known:
it is the disc, cut along its diameter into two half discs.  The conformal maps onto the half discs
do not keep angles, so an interval that is run through at constant speed in one of the two discs
is not so in the result.

## Main definitions

* `ComplementaryLemmas.DiscSurface.IsPath`: a smooth way of running through an interval of the circle.
* `ComplementaryLemmas.DiscSurface.twoInputDisc`, `ComplementaryLemmas.DiscSurface.oneInputDisc`: the discs.

## Main results

* `ComplementaryLemmas.DiscSurface.isSewing`: the result of the sewing.
* `ComplementaryLemmas.DiscSurface.exists_isSewing_time_ne_refl`: intervals of constant speed are not
  kept by sewing.
-/

open Set Topology
open scoped Manifold ContDiff
open Canon.Models.RiemannSphereOnePoint
open ComplementaryLemmas.HalfDisc (angle)

noncomputable section

namespace ComplementaryLemmas.DiscSurface

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-! ### Angles that run through an interval -/

/-- A smooth function on `[0, 1]` with positive derivative and values in `s`: the angles that a
parametrised interval of the unit circle runs through. -/
structure IsPath (p : ℝ → ℝ) (s : Set ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ p (Icc 0 1)
  deriv_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin p (Icc 0 1) t
  mapsTo : MapsTo p (Icc 0 1) s

namespace IsPath

variable {p : ℝ → ℝ} {s : Set ℝ} (hp : IsPath p s)
include hp

/-- The values may be taken in a larger set. -/
theorem mono {s' : Set ℝ} (h : s ⊆ s') : IsPath p s' :=
  ⟨hp.contDiffOn, hp.deriv_pos, hp.mapsTo.mono_right h⟩

/-- The angles increase with time. -/
theorem strictMonoOn : StrictMonoOn p (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 1) hp.contDiffOn.continuousOn fun t ht => by
    rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 ht)]
    exact hp.deriv_pos t (interior_subset ht)

/-- The first angle. -/
theorem mem_zero : p 0 ∈ s := hp.mapsTo (left_mem_Icc.2 zero_le_one)

/-- The last angle. -/
theorem mem_one : p 1 ∈ s := hp.mapsTo (right_mem_Icc.2 zero_le_one)

/-- The interval has positive length. -/
theorem length_pos : 0 < p 1 - p 0 :=
  sub_pos.2 (hp.strictMonoOn (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos)

/-- The share of the interval that is run through is a diffeomorphism of `[0, 1]`. -/
theorem exists_time : ∃ φ : unitInterval ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ unitInterval,
    φ 0 = 0 ∧ ∀ t, (p 1 - p 0) * φ t = p t - p 0 :=
  OpenCellular.exists_diffeomorph_mul_eq (hp.contDiffOn.sub contDiffOn_const)
    (fun t ht => by rw [derivWithin_sub_const]; exact hp.deriv_pos t ht) (sub_self _)

/-- The share of the interval that is run through at every time. -/
def time : unitInterval ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ unitInterval := hp.exists_time.choose

/-- The interval is run through from its beginning. -/
theorem time_zero : hp.time 0 = 0 := hp.exists_time.choose_spec.1

/-- The angle run through up to a time. -/
theorem length_mul_time (t : unitInterval) : (p 1 - p 0) * hp.time t = p t - p 0 :=
  hp.exists_time.choose_spec.2 t

end IsPath

/-- An interval run through at constant speed. -/
theorem isPath_affine {x l : ℝ} (hl : 0 < l) {s : Set ℝ} (h : ∀ r ∈ Icc (0 : ℝ) 1, x + l * r ∈ s) :
    IsPath (fun r => x + l * r) s :=
  ⟨by fun_prop, fun r hr => by
    have h1 := (((hasDerivAt_id r).const_mul l).const_add x).hasDerivWithinAt (s := Icc 0 1)
    rw [show (fun r => x + l * r) = fun r => x + l * id r from rfl,
      h1.derivWithin (uniqueDiffOn_Icc zero_lt_one r hr), mul_one]
    exact hl, h⟩

/-- At constant speed the share of the interval that is run through is the time. -/
theorem time_affine {x l : ℝ} (hl : 0 < l) {s : Set ℝ} (h : IsPath (fun r => x + l * r) s) :
    h.time = Diffeomorph.refl (𝓡∂ 1) unitInterval ∞ := by
  refine Diffeomorph.ext fun r => Subtype.ext ?_
  have h1 := h.length_mul_time r
  simp only [mul_one, mul_zero, add_zero, add_sub_cancel_left] at h1
  exact mul_left_cancel₀ hl.ne' h1

/-! ### Discs with parametrised intervals -/

open BorderedNodalSurface (intervalPoint)

/-- The point at share `r` of an incoming interval. -/
theorem intervalPoint_inl {a b : ℕ} (θ : Fin a → ℝ) (θ' : Fin b → ℝ) (l : Fin a ⊕ Fin b → ℝ)
    (i : Fin a) (r : unitInterval) :
    intervalPoint (fun i => ((0 : Fin 1), Circle.exp (θ i))) (fun i => (0, Circle.exp (θ' i))) l
      (.inl i, r) = (0, Circle.exp (θ i + l (.inl i) * r)) :=
  Prod.ext rfl (by simp [intervalPoint, circleArc, Circle.exp_add])

/-- The point at share `r` of an outgoing interval. -/
theorem intervalPoint_inr {a b : ℕ} (θ : Fin a → ℝ) (θ' : Fin b → ℝ) (l : Fin a ⊕ Fin b → ℝ)
    (i : Fin b) (r : unitInterval) :
    intervalPoint (fun i => ((0 : Fin 1), Circle.exp (θ i))) (fun i => (0, Circle.exp (θ' i))) l
      (.inr i, r) = (0, Circle.exp (θ' i - l (.inr i) * r)) :=
  Prod.ext rfl (by simp [intervalPoint, circleArc, sub_eq_add_neg, Circle.exp_add])

/-- Points of the circle at angles that differ by less than a full turn are equal only if the
angles are. -/
theorem eq_of_exp_eq {x y : ℝ} (h : |x - y| < 2 * Real.pi) (he : Circle.exp x = Circle.exp y) :
    x = y := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
  have h1 : x - y = m * (2 * Real.pi) := by linarith
  rw [h1, abs_mul, abs_of_pos Real.two_pi_pos] at h
  have h2 : |(m : ℝ)| < 1 := by
    by_contra! h3
    nlinarith [Real.pi_pos]
  have h3 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  rw [h3, Int.cast_zero, zero_mul] at h1
  linarith

/-- A map to the circle given by angles is injective if the angles are distinct and lie in an
interval shorter than a full turn. -/
theorem injective_of_angle {X : Type*} {F : X → Fin 1 × Circle} {θ : X → ℝ} {x y : ℝ}
    (hF : ∀ a, F a = (0, Circle.exp (θ a))) (hθ : Function.Injective θ)
    (hxy : y - x < 2 * Real.pi) (h : ∀ a, x ≤ θ a ∧ θ a ≤ y) : Function.Injective F := by
  intro a b hab
  rw [hF, hF] at hab
  have ha := h a
  have hb := h b
  refine hθ (eq_of_exp_eq (abs_lt.2 ⟨?_, ?_⟩) (congrArg Prod.snd hab)) <;> linarith

/-- Two incoming intervals and an outgoing one, in this order against the sense of the circle, and
not running once round, are embedded and disjoint. -/
theorem injective_twoInputs {t₁ t₂ t₃ l₁ l₂ l₃ : ℝ} (h₁ : 0 < l₁) (h₂ : 0 < l₂) (h₃ : 0 < l₃)
    (h₁₂ : t₁ < t₂) (h₂₃ : t₂ + l₂ < t₃) (h₃₁ : t₃ + l₃ - (t₁ - l₁) < 2 * Real.pi) :
    Function.Injective (intervalPoint (fun i => ((0 : Fin 1), Circle.exp (![t₂, t₃] i)))
      (fun _ : Fin 1 => (0, Circle.exp t₁)) (Sum.elim ![l₂, l₃] fun _ => l₁)) := by
  have hi : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have m : ∀ {l : ℝ} (r : unitInterval), 0 < l → 0 ≤ l * r ∧ l * r ≤ l := fun {l} r hl =>
    ⟨mul_nonneg hl.le r.2.1, mul_le_of_le_one_right hl.le r.2.2⟩
  have inj : ∀ {l : ℝ} {r s : unitInterval}, 0 < l → l * r = l * s → r = s := fun hl h =>
    Subtype.ext (mul_left_cancel₀ hl.ne' h)
  refine injective_of_angle (θ := fun p => Sum.elim (fun i => ![t₂, t₃] i + ![l₂, l₃] i * p.2)
    (fun _ => t₁ - l₁ * p.2) p.1) ?_ ?_ h₃₁ ?_
  · rintro ⟨i | i, r⟩
    · exact intervalPoint_inl ![t₂, t₃] (fun _ : Fin 1 => t₁) _ i r
    · exact intervalPoint_inr ![t₂, t₃] (fun _ : Fin 1 => t₁) _ i r
  · rintro ⟨i | i, r⟩ ⟨j | j, s⟩ h
    · obtain rfl | rfl := hi i <;> obtain rfl | rfl := hi j
      · exact congrArg (Prod.mk _) (inj h₂ (add_left_cancel (a := t₂) h))
      · have h : t₂ + l₂ * r = t₃ + l₃ * s := h
        linarith [m r h₂, m s h₃]
      · have h : t₃ + l₃ * r = t₂ + l₂ * s := h
        linarith [m s h₂, m r h₃]
      · exact congrArg (Prod.mk _) (inj h₃ (add_left_cancel (a := t₃) h))
    · obtain rfl | rfl := hi i
      · have h : t₂ + l₂ * r = t₁ - l₁ * s := h
        linarith [m r h₂, m s h₁]
      · have h : t₃ + l₃ * r = t₁ - l₁ * s := h
        linarith [m r h₃, m s h₁]
    · obtain rfl | rfl := hi j
      · have h : t₁ - l₁ * r = t₂ + l₂ * s := h
        linarith [m s h₂, m r h₁]
      · have h : t₁ - l₁ * r = t₃ + l₃ * s := h
        linarith [m s h₃, m r h₁]
    · rw [Subsingleton.elim i j]
      exact congrArg (Prod.mk _) (inj h₁ (sub_right_injective (b := t₁) h))
  · rintro ⟨i | i, r⟩
    · obtain rfl | rfl := hi i
      · change t₁ - l₁ ≤ t₂ + l₂ * r ∧ t₂ + l₂ * r ≤ t₃ + l₃
        constructor <;> linarith [m r h₂]
      · change t₁ - l₁ ≤ t₃ + l₃ * r ∧ t₃ + l₃ * r ≤ t₃ + l₃
        constructor <;> linarith [m r h₃]
    · change t₁ - l₁ ≤ t₁ - l₁ * r ∧ t₁ - l₁ * r ≤ t₃ + l₃
      constructor <;> linarith [m r h₁]

/-- An incoming interval and an outgoing one, in this order against the sense of the circle, and not
running once round, are embedded and disjoint. -/
theorem injective_oneInput {t₁ t₂ l₁ l₂ : ℝ} (h₁ : 0 < l₁) (h₂ : 0 < l₂) (h₁₂ : t₁ < t₂)
    (h₂₁ : t₂ + l₂ - (t₁ - l₁) < 2 * Real.pi) :
    Function.Injective (intervalPoint (fun _ : Fin 1 => ((0 : Fin 1), Circle.exp t₂))
      (fun _ : Fin 1 => (0, Circle.exp t₁)) (Sum.elim (fun _ => l₂) fun _ => l₁)) := by
  have m : ∀ {l : ℝ} (r : unitInterval), 0 < l → 0 ≤ l * r ∧ l * r ≤ l := fun {l} r hl =>
    ⟨mul_nonneg hl.le r.2.1, mul_le_of_le_one_right hl.le r.2.2⟩
  have inj : ∀ {l : ℝ} {r s : unitInterval}, 0 < l → l * r = l * s → r = s := fun hl h =>
    Subtype.ext (mul_left_cancel₀ hl.ne' h)
  refine injective_of_angle (θ := fun p => Sum.elim (fun _ => t₂ + l₂ * p.2)
    (fun _ => t₁ - l₁ * p.2) p.1) ?_ ?_ h₂₁ ?_
  · rintro ⟨i | i, r⟩
    · exact intervalPoint_inl (fun _ : Fin 1 => t₂) (fun _ : Fin 1 => t₁) _ i r
    · exact intervalPoint_inr (fun _ : Fin 1 => t₂) (fun _ : Fin 1 => t₁) _ i r
  · rintro ⟨i | i, r⟩ ⟨j | j, s⟩ h
    · rw [Subsingleton.elim i j]
      exact congrArg (Prod.mk _) (inj h₂ (add_left_cancel (a := t₂) h))
    · have h : t₂ + l₂ * r = t₁ - l₁ * s := h
      linarith [m r h₂, m s h₁]
    · have h : t₁ - l₁ * r = t₂ + l₂ * s := h
      linarith [m s h₂, m r h₁]
    · rw [Subsingleton.elim i j]
      exact congrArg (Prod.mk _) (inj h₁ (sub_right_injective (b := t₁) h))
  · rintro ⟨i | i, r⟩
    · change t₁ - l₁ ≤ t₂ + l₂ * r ∧ t₂ + l₂ * r ≤ t₂ + l₂
      constructor <;> linarith [m r h₂]
    · change t₁ - l₁ ≤ t₁ - l₁ * r ∧ t₁ - l₁ * r ≤ t₂ + l₂
      constructor <;> linarith [m r h₁]

variable {Λ : Type*} {p₁ p₂ p₃ : ℝ → ℝ}

/-- The disc with two incoming intervals, which run through the angles `p₂` and `p₃`, and an
outgoing one, which runs through the angles `-p₁`.  The branes are `a`, `b` and `c`. -/
def twoInputDisc (a b c : Λ) (h₁ : IsPath p₁ (Icc 0 Real.pi)) (h₂ : IsPath p₂ (Ioo 0 Real.pi))
    (h₃ : IsPath p₃ (Ioo 0 Real.pi)) (h₂₃ : p₂ 1 < p₃ 0) :
    IntervalNodalSurface (pair a b c) (single a c) where
  toBorderedNodalSurface := twoInputs a b c (t₁ := -p₁ 0) (t₂ := p₂ 0) (t₃ := p₃ 0)
    (neg_lt_neg ((sub_pos.1 h₁.length_pos).trans_le h₁.mem_one.2))
    ((neg_nonpos.2 h₁.mem_zero.1).trans_lt h₂.mem_zero.1) ((sub_pos.1 h₂.length_pos).trans h₂₃)
    h₃.mem_zero.2
  length := Sum.elim ![p₂ 1 - p₂ 0, p₃ 1 - p₃ 0] fun _ => p₁ 1 - p₁ 0
  length_pos := Sum.forall.2
    ⟨Fin.forall_fin_two.2 ⟨h₂.length_pos, h₃.length_pos⟩, fun _ => h₁.length_pos⟩
  injective_interval := injective_twoInputs (t₁ := -p₁ 0) h₁.length_pos h₂.length_pos h₃.length_pos
    ((neg_nonpos.2 h₁.mem_zero.1).trans_lt h₂.mem_zero.1) (by linarith)
    (by linarith [h₁.mem_one.2, h₃.mem_one.2])
  interval_not_node _ k := k.elim0
  time := Sum.elim ![h₂.time, h₃.time] fun _ => h₁.time
  time_zero := Sum.forall.2
    ⟨Fin.forall_fin_two.2 ⟨h₂.time_zero, h₃.time_zero⟩, fun _ => h₁.time_zero⟩
  weight _ := ⟨0, le_rfl, by norm_num⟩

/-- The disc with an incoming interval, which runs through the angles `p₂`, and an outgoing one,
which runs through the angles `-p₁`.  The branes are `a` and `c`. -/
def oneInputDisc (a c : Λ) (h₁ : IsPath p₁ (Ioo 0 Real.pi)) (h₂ : IsPath p₂ (Icc 0 Real.pi)) :
    IntervalNodalSurface (single a c) (single a c) where
  toBorderedNodalSurface := oneInput a c (t₁ := -p₁ 0) (t₂ := p₂ 0)
    (neg_lt_neg h₁.mem_zero.2) ((neg_lt_zero.2 h₁.mem_zero.1).trans_le h₂.mem_zero.1)
    ((sub_pos.1 h₂.length_pos).trans_le h₂.mem_one.2)
  length := Sum.elim (fun _ => p₂ 1 - p₂ 0) fun _ => p₁ 1 - p₁ 0
  length_pos := Sum.forall.2 ⟨fun _ => h₂.length_pos, fun _ => h₁.length_pos⟩
  injective_interval := injective_oneInput (t₁ := -p₁ 0) h₁.length_pos h₂.length_pos
    ((neg_lt_zero.2 h₁.mem_zero.1).trans_le h₂.mem_zero.1)
    (by linarith [h₁.mem_one.2, h₂.mem_one.2])
  interval_not_node _ k := k.elim0
  time := Sum.elim (fun _ => h₂.time) fun _ => h₁.time
  time_zero := Sum.forall.2 ⟨fun _ => h₂.time_zero, fun _ => h₁.time_zero⟩
  weight _ := ⟨0, le_rfl, by norm_num⟩

/-- The point of the incoming interval of `twoInputDisc` at a time. -/
theorem twoInputDisc_in (a b c : Λ) (h₁ : IsPath p₁ (Icc 0 Real.pi))
    (h₂ : IsPath p₂ (Ioo 0 Real.pi)) (h₃ : IsPath p₃ (Ioo 0 Real.pi)) (h₂₃ : p₂ 1 < p₃ 0)
    (i : Fin 2) (r : unitInterval) :
    intervalPoint (twoInputDisc a b c h₁ h₂ h₃ h₂₃).openIn (twoInputDisc a b c h₁ h₂ h₃ h₂₃).openOut
      (twoInputDisc a b c h₁ h₂ h₃ h₂₃).length
      (.inl i, (twoInputDisc a b c h₁ h₂ h₃ h₂₃).time (.inl i) r) =
        ((0 : Fin 1), Circle.exp (![p₂, p₃] i r)) := by
  refine (intervalPoint_inl ![p₂ 0, p₃ 0] (fun _ : Fin 1 => -p₁ 0) _ i _).trans
    (congrArg (fun t => ((0 : Fin 1), Circle.exp t)) ?_)
  have hi : i = 0 ∨ i = 1 := by revert i; decide
  obtain rfl | rfl := hi
  · change p₂ 0 + (p₂ 1 - p₂ 0) * h₂.time r = p₂ r
    rw [h₂.length_mul_time, add_sub_cancel]
  · change p₃ 0 + (p₃ 1 - p₃ 0) * h₃.time r = p₃ r
    rw [h₃.length_mul_time, add_sub_cancel]

/-- The point of the outgoing interval of `twoInputDisc` at a time. -/
theorem twoInputDisc_out (a b c : Λ) (h₁ : IsPath p₁ (Icc 0 Real.pi))
    (h₂ : IsPath p₂ (Ioo 0 Real.pi)) (h₃ : IsPath p₃ (Ioo 0 Real.pi)) (h₂₃ : p₂ 1 < p₃ 0)
    (i : Fin 1) (r : unitInterval) :
    intervalPoint (twoInputDisc a b c h₁ h₂ h₃ h₂₃).openIn (twoInputDisc a b c h₁ h₂ h₃ h₂₃).openOut
      (twoInputDisc a b c h₁ h₂ h₃ h₂₃).length
      (.inr i, (twoInputDisc a b c h₁ h₂ h₃ h₂₃).time (.inr i) r) =
        ((0 : Fin 1), Circle.exp (-p₁ r)) := by
  refine (intervalPoint_inr ![p₂ 0, p₃ 0] (fun _ : Fin 1 => -p₁ 0) _ i _).trans
    (congrArg (fun t => ((0 : Fin 1), Circle.exp t)) ?_)
  change -p₁ 0 - (p₁ 1 - p₁ 0) * h₁.time r = -p₁ r
  rw [h₁.length_mul_time]
  ring

/-- The point of the incoming interval of `oneInputDisc` at a time. -/
theorem oneInputDisc_in (a c : Λ) (h₁ : IsPath p₁ (Ioo 0 Real.pi)) (h₂ : IsPath p₂ (Icc 0 Real.pi))
    (i : Fin 1) (r : unitInterval) :
    intervalPoint (oneInputDisc a c h₁ h₂).openIn (oneInputDisc a c h₁ h₂).openOut
      (oneInputDisc a c h₁ h₂).length (.inl i, (oneInputDisc a c h₁ h₂).time (.inl i) r) =
        ((0 : Fin 1), Circle.exp (p₂ r)) := by
  refine (intervalPoint_inl (fun _ : Fin 1 => p₂ 0) (fun _ : Fin 1 => -p₁ 0) _ i _).trans
    (congrArg (fun t => ((0 : Fin 1), Circle.exp t)) ?_)
  change p₂ 0 + (p₂ 1 - p₂ 0) * h₂.time r = p₂ r
  rw [h₂.length_mul_time, add_sub_cancel]

/-- The point of the outgoing interval of `oneInputDisc` at a time. -/
theorem oneInputDisc_out (a c : Λ) (h₁ : IsPath p₁ (Ioo 0 Real.pi))
    (h₂ : IsPath p₂ (Icc 0 Real.pi)) (i : Fin 1) (r : unitInterval) :
    intervalPoint (oneInputDisc a c h₁ h₂).openIn (oneInputDisc a c h₁ h₂).openOut
      (oneInputDisc a c h₁ h₂).length (.inr i, (oneInputDisc a c h₁ h₂).time (.inr i) r) =
        ((0 : Fin 1), Circle.exp (-p₁ r)) := by
  refine (intervalPoint_inr (fun _ : Fin 1 => p₂ 0) (fun _ : Fin 1 => -p₁ 0) _ i _).trans
    (congrArg (fun t => ((0 : Fin 1), Circle.exp t)) ?_)
  change -p₁ 0 - (p₁ 1 - p₁ 0) * h₁.time r = -p₁ r
  rw [h₁.length_mul_time]
  ring

/-! ### The sewing -/

/-- The map of angles is strictly increasing. -/
theorem strictMonoOn_angle : StrictMonoOn angle (Ioo 0 Real.pi) :=
  strictMonoOn_of_deriv_pos (convex_Ioo 0 Real.pi)
    (HalfDisc.contDiffOn_angle (n := 0)).continuousOn fun t ht => by
      rw [interior_Ioo] at ht
      exact HalfDisc.deriv_angle_pos ht

/-- The image of an interval on the open upper half circle. -/
theorem IsPath.image {p : ℝ → ℝ} (hp : IsPath p (Ioo 0 Real.pi)) :
    IsPath (angle ∘ p) (Ioo 0 Real.pi) := by
  refine ⟨HalfDisc.contDiffOn_angle.comp hp.contDiffOn hp.mapsTo, fun r hr => ?_,
    fun r hr => HalfDisc.angle_mem (hp.mapsTo hr)⟩
  have h1 : DifferentiableAt ℝ angle (p r) :=
    ((HalfDisc.contDiffOn_angle (n := 1)).differentiableOn one_ne_zero _
      (hp.mapsTo hr)).differentiableAt (isOpen_Ioo.mem_nhds (hp.mapsTo hr))
  have h2 := ((hp.contDiffOn.differentiableOn (by simp)) r hr).hasDerivWithinAt
  rw [(h1.hasDerivAt.comp_hasDerivWithinAt r h2).derivWithin (uniqueDiffOn_Icc zero_lt_one r hr)]
  exact mul_pos (HalfDisc.deriv_angle_pos (hp.mapsTo hr)) (hp.deriv_pos r hr)

/-- An interval that begins in the middle of the upper half circle and is run through at constant
speed has an image that is not run through at constant speed. -/
theorem time_image_ne_refl {l : ℝ} (hl : 0 < l)
    (hp : IsPath (fun r => Real.pi / 2 + l * r) (Ioo 0 Real.pi)) :
    hp.image.time ≠ Diffeomorph.refl (𝓡∂ 1) unitInterval ∞ := by
  intro h
  have hd : ∀ r ∈ Icc (0 : ℝ) 1, deriv angle (Real.pi / 2 + l * r) * l =
      angle (Real.pi / 2 + l * 1) - angle (Real.pi / 2 + l * 0) := fun r hr => by
    have h1 : HasDerivWithinAt (angle ∘ fun r => Real.pi / 2 + l * r)
        (deriv angle (Real.pi / 2 + l * r) * l) (Icc 0 1) r := by
      have h2 := (HalfDisc.hasDerivAt_angle (hp.mapsTo hr)).differentiableAt.hasDerivAt
      have h3 : HasDerivAt (fun r => Real.pi / 2 + l * r) l r := by
        simpa using ((hasDerivAt_id r).const_mul l).const_add (Real.pi / 2)
      exact (h2.comp r h3).hasDerivWithinAt
    have h4 : HasDerivWithinAt (angle ∘ fun r => Real.pi / 2 + l * r)
        (angle (Real.pi / 2 + l * 1) - angle (Real.pi / 2 + l * 0)) (Icc 0 1) r := by
      have h5 : HasDerivWithinAt (fun r => angle (Real.pi / 2 + l * 0) +
          (angle (Real.pi / 2 + l * 1) - angle (Real.pi / 2 + l * 0)) * r)
          (angle (Real.pi / 2 + l * 1) - angle (Real.pi / 2 + l * 0)) (Icc 0 1) r := by
        simpa using (((hasDerivAt_id r).const_mul
          (angle (Real.pi / 2 + l * 1) - angle (Real.pi / 2 + l * 0))).const_add
            (angle (Real.pi / 2 + l * 0))).hasDerivWithinAt (s := Icc 0 1)
      have h6 : ∀ t ∈ Icc (0 : ℝ) 1, (angle ∘ fun r => Real.pi / 2 + l * r) t =
          angle (Real.pi / 2 + l * 0) +
            (angle (Real.pi / 2 + l * 1) - angle (Real.pi / 2 + l * 0)) * t := fun t ht => by
        have h7 := hp.image.length_mul_time ⟨t, ht⟩
        rw [h] at h7
        exact (sub_eq_iff_eq_add'.1 h7.symm)
      exact h5.congr h6 (h6 r hr)
    exact (uniqueDiffOn_Icc zero_lt_one r hr).eq_deriv _ h1 h4
  have h0 := hd 0 (left_mem_Icc.2 zero_le_one)
  have h1 := hd 1 (right_mem_Icc.2 zero_le_one)
  have h2 := HalfDisc.half_lt_deriv_angle (θ := Real.pi / 2 + l * 1)
    ⟨by linarith, (hp.mapsTo (right_mem_Icc.2 zero_le_one)).2⟩
  rw [← h1] at h0
  have h3 := mul_right_cancel₀ hl.ne' h0
  rw [mul_zero, add_zero, HalfDisc.deriv_angle_pi_div_two] at h3
  linarith

/-- The point of the boundary circle at an angle. -/
theorem boundaryParam_exp (i : Fin 1) (t : ℝ) :
    coords.boundaryParam i (Circle.exp t) = ((Complex.exp (t * Complex.I) : ℂ) : OnePoint ℂ) := by
  rw [boundaryParam_eq, Circle.coe_exp]

/-- The image of a point of the upper half circle of the first disc. -/
theorem map_ofDisc_exp {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    OnePoint.map HalfDisc.ofDisc (coords.boundaryParam 0 (Circle.exp t)) =
      coords.boundaryParam 0 (Circle.exp (angle t)) := by
  rw [boundaryParam_exp, boundaryParam_exp, OnePoint.map_some, HalfDisc.ofDisc_exp ht]

/-- The image of a point of the lower half circle of the second disc. -/
theorem map_ofDiscLower_exp {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    OnePoint.map HalfDisc.ofDiscLower (coords.boundaryParam 0 (Circle.exp (-t))) =
      coords.boundaryParam 0 (Circle.exp (-angle t)) := by
  rw [boundaryParam_exp, boundaryParam_exp, OnePoint.map_some, HalfDisc.ofDiscLower_exp ht]

/-- Points of the unit circle lie in the closed disc. -/
theorem exp_mem_closedBall (t : ℝ) :
    Complex.exp (t * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I]

/-- The point at the angle `-t` of the first disc and the point at the angle `t` of the second one
have the same image. -/
theorem map_ofDisc_exp_neg {t : ℝ} (ht : t ∈ Icc 0 Real.pi) :
    OnePoint.map HalfDisc.ofDisc (coords.boundaryParam 0 (Circle.exp (-t))) =
      OnePoint.map HalfDisc.ofDiscLower (coords.boundaryParam 0 (Circle.exp t)) := by
  rw [boundaryParam_exp, boundaryParam_exp, OnePoint.map_some, OnePoint.map_some,
    (HalfDisc.ofDisc_eq_ofDiscLower_iff (exp_mem_closedBall _) (exp_mem_closedBall _)).2]
  refine ⟨?_, ?_, ?_⟩
  · rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg,
      neg_mul_neg]
  · rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    exact neg_nonpos.2 (Real.sin_nonneg_of_mem_Icc ht)

/-- The two half discs meet in the image of the lower half circle. -/
theorem image_inter_image :
    OnePoint.map HalfDisc.ofDisc '' coords.surface ∩
      OnePoint.map HalfDisc.ofDiscLower '' coords.surface =
    {x | ∃ t ∈ Icc 0 Real.pi,
      x = OnePoint.map HalfDisc.ofDisc (coords.boundaryParam 0 (Circle.exp (-t)))} := by
  ext x
  constructor
  · rw [surface_eq, image_map, image_map, HalfDisc.bijOn_ofDisc.image_eq,
      HalfDisc.bijOn_ofDiscLower.image_eq, ← image_inter OnePoint.coe_injective]
    rintro ⟨w, ⟨h1, h2⟩, rfl⟩
    have h3 : w.im = 0 := le_antisymm h2.2 h1.2
    have h4 : w ∈ ((↑) : ℝ → ℂ) '' Icc (-1 : ℝ) 1 := by
      refine ⟨w.re, ?_, Complex.ext rfl h3.symm⟩
      have := h1.1
      rw [Complex.normSq_apply, h3, mul_zero, add_zero] at this
      exact abs_le.1 (abs_le_one_iff_mul_self_le_one.2 this)
    rw [← HalfDisc.image_lower_arc] at h4
    obtain ⟨t, ht, rfl⟩ := h4
    exact ⟨t, ht, by rw [boundaryParam_exp, OnePoint.map_some]⟩
  · rintro ⟨t, ht, rfl⟩
    have h : ∀ t, coords.boundaryParam 0 (Circle.exp t) ∈ coords.surface := fun t => by
      rw [surface_eq, boundaryParam_exp]
      exact mem_image_of_mem _ (exp_mem_closedBall t)
    exact ⟨mem_image_of_mem _ (h _), map_ofDisc_exp_neg ht ▸ mem_image_of_mem _ (h _)⟩

/-- The two half discs cover the disc. -/
theorem image_union_image :
    OnePoint.map HalfDisc.ofDisc '' coords.surface ∪
      OnePoint.map HalfDisc.ofDiscLower '' coords.surface = coords.surface := by
  rw [surface_eq, image_map, image_map, HalfDisc.bijOn_ofDisc.image_eq,
    HalfDisc.bijOn_ofDiscLower.image_eq, ← image_union, HalfDisc.upper_union_lower]

/-- The map of angles keeps and reflects the order. -/
theorem angle_le_angle {x y : ℝ} (hx : x ∈ Ioo 0 Real.pi) (hy : y ∈ Ioo 0 Real.pi) :
    angle x ≤ angle y ↔ x ≤ y :=
  strictMonoOn_angle.le_iff_le hx hy

/-- The brane at a free boundary point of the first disc is the brane at its image. -/
theorem brane_ofDisc (a b c : Λ) {t₁ t₂ t₃ : ℝ} (h₁ : t₁ ∈ Ioo 0 Real.pi)
    (h₂ : t₂ ∈ Ioo 0 Real.pi) (h₃ : t₃ ∈ Ioo 0 Real.pi) {ζ η : Circle}
    (hζ : ∀ r : unitInterval, ζ ≠ Circle.exp (-(Real.pi * r)))
    (h : coords.boundaryParam 0 η = OnePoint.map HalfDisc.ofDisc (coords.boundaryParam 0 ζ)) :
    brane a b c (-angle t₁) (angle t₂) (angle t₃) (Complex.arg η) =
      brane a b c 0 t₂ t₃ (Complex.arg ζ) := by
  have ht : Complex.arg ζ ∈ Ioo 0 Real.pi := by
    constructor
    · by_contra! h0
      refine hζ ⟨-Complex.arg ζ / Real.pi, div_nonneg (neg_nonneg.2 h0) Real.pi_pos.le,
        (div_le_one Real.pi_pos).2 (by linarith [Complex.neg_pi_lt_arg (ζ : ℂ)])⟩ ?_
      rw [mul_div_cancel₀ _ Real.pi_pos.ne', neg_neg, Circle.exp_arg]
    · refine (Complex.arg_le_pi _).lt_of_ne fun h0 => hζ 1 ?_
      rw [← Circle.exp_arg ζ, h0, Circle.exp_eq_exp]
      exact ⟨1, by simp; ring⟩
  have h4 := HalfDisc.angle_mem ht
  have h5 := HalfDisc.angle_mem h₁
  have hη : Complex.arg η = angle (Complex.arg ζ) := by
    rw [← Circle.exp_arg ζ, map_ofDisc_exp ht, boundaryParam_eq, boundaryParam_eq,
      OnePoint.coe_eq_coe, Circle.coe_inj] at h
    rw [h, Circle.arg_exp (by linarith [h4.1, Real.pi_pos]) h4.2.le]
  rw [hη, brane, brane, if_neg (by linarith [h4.1, h5.1]), if_neg ht.1.not_ge]
  simp only [angle_le_angle ht h₂, angle_le_angle ht h₃]

/-- The brane at a free boundary point of the second disc is the brane at its image. -/
theorem brane_ofDiscLower (a b c : Λ) {t₁ t₂ t₃ : ℝ} (h₁ : t₁ ∈ Ioo 0 Real.pi)
    (h₂ : t₂ ∈ Ioo 0 Real.pi) {ζ η : Circle}
    (hζ : ∀ r : unitInterval, ζ ≠ Circle.exp (Real.pi * r))
    (h : coords.boundaryParam 0 η =
      OnePoint.map HalfDisc.ofDiscLower (coords.boundaryParam 0 ζ)) :
    brane a b c (-angle t₁) (angle t₂) (angle t₃) (Complex.arg η) =
      brane a c c (-t₁) 0 0 (Complex.arg ζ) := by
  have ht : -Complex.arg ζ ∈ Ioo 0 Real.pi := by
    refine ⟨neg_pos.2 ?_, neg_lt.2 (Complex.neg_pi_lt_arg _)⟩
    by_contra! h0
    refine hζ ⟨Complex.arg ζ / Real.pi, div_nonneg h0 Real.pi_pos.le,
      (div_le_one Real.pi_pos).2 (Complex.arg_le_pi _)⟩ ?_
    rw [mul_div_cancel₀ _ Real.pi_pos.ne', Circle.exp_arg]
  have h4 := HalfDisc.angle_mem ht
  have h5 := HalfDisc.angle_mem h₂
  have hη : Complex.arg η = -angle (-Complex.arg ζ) := by
    have h6 := map_ofDiscLower_exp ht
    rw [neg_neg, Circle.exp_arg] at h6
    rw [h6, boundaryParam_eq, boundaryParam_eq, OnePoint.coe_eq_coe, Circle.coe_inj] at h
    rw [h, Circle.arg_exp (by linarith [h4.2]) (by linarith [h4.1, Real.pi_pos])]
  rw [hη, brane, brane, if_pos (by linarith [h4.1, h5.1] : -angle (-Complex.arg ζ) ≤ angle t₂),
    if_pos (by linarith [ht.1] : Complex.arg ζ ≤ 0)]
  simp only [neg_le_neg_iff, angle_le_angle h₁ ht, le_neg]

/-- **Sewing two discs.** The first disc has two incoming intervals on the upper half of its circle,
run through in any smooth way, and its outgoing interval is the lower half circle.  The second has
the upper half circle as incoming interval, run through in the same way, and its outgoing interval
lies on the lower half circle.  Sewn along the half circles they form the disc with two incoming
intervals and one outgoing one whose angles are the images of the given ones. -/
theorem isSewing (a b c : Λ) {q : ℝ → ℝ} (hq : IsPath q (Icc 0 Real.pi)) (hq₀ : q 0 = 0)
    (hq₁ : q 1 = Real.pi) (h₁ : IsPath p₁ (Ioo 0 Real.pi)) (h₂ : IsPath p₂ (Ioo 0 Real.pi))
    (h₃ : IsPath p₃ (Ioo 0 Real.pi)) (h₂₃ : p₂ 1 < p₃ 0) :
    (twoInputDisc a b c hq h₂ h₃ h₂₃).IsSewing (oneInputDisc a c h₁ hq)
      (twoInputDisc a b c (h₁.image.mono Ioo_subset_Icc_self) h₂.image h₃.image
        (strictMonoOn_angle h₂.mem_one h₃.mem_zero h₂₃)) := by
  have hE : IsEmpty {o : Fin 1 // (0 : ℝ) = 1 / 2} := ⟨fun o => by have := o.2; norm_num at this⟩
  have hi : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  let bP : Fin 1 × Circle → OnePoint ℂ := fun p => coords.boundaryParam p.1 p.2
  let jS : OnePoint ℂ → OnePoint ℂ := OnePoint.map HalfDisc.ofDisc
  let jT : OnePoint ℂ → OnePoint ℂ := OnePoint.map HalfDisc.ofDiscLower
  refine ⟨jS, jT,
    Equiv.equivOfIsEmpty (Fin 0) (Fin 0 ⊕ Fin 0 ⊕ {o : Fin 1 // (0 : ℝ) = 1 / 2}),
    ?_, ?_, ?_, ?_, ?_, ?_, image_union_image, ?_, ?_, fun k => k.elim0, ?_, ?_,
    fun c => c.elim0, rfl, ?_, ?_⟩
  · have h := continuousOn_map HalfDisc.continuousOn_ofDisc
    rw [← surface_eq] at h
    exact h
  · have h := continuousOn_map HalfDisc.continuousOn_ofDiscLower
    rw [← surface_eq] at h
    exact h
  · have h := mdifferentiableOn_map Metric.isOpen_ball HalfDisc.differentiableOn_ofDisc
    rw [← interior_surface] at h
    exact h
  · have h := mdifferentiableOn_map Metric.isOpen_ball HalfDisc.differentiableOn_ofDiscLower
    rw [← interior_surface] at h
    exact h
  · have h := injOn_map HalfDisc.bijOn_ofDisc.injOn
    rw [← surface_eq] at h
    exact h
  · have h := injOn_map HalfDisc.bijOn_ofDiscLower.injOn
    rw [← surface_eq] at h
    exact h
  · refine image_inter_image.trans (Set.ext fun x => ⟨?_, ?_⟩)
    · rintro ⟨t, ht, hx⟩
      rw [← hq₁] at ht
      obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc zero_le_one hq.contDiffOn.continuousOn
        (by rwa [hq₀])
      exact ⟨(0 : Fin 1), ⟨r, hr⟩, (by norm_num : (0 : ℝ) < 1 / 2), hr.1,
        hr.2.trans (sub_zero (1 : ℝ)).ge, hx.trans (congrArg (jS ∘ bP)
          (twoInputDisc_out a b c hq h₂ h₃ h₂₃ 0 ⟨r, hr⟩)).symm⟩
    · rintro ⟨o, r, -, -, -, hx⟩
      exact ⟨q r, hq.mapsTo r.2, hx.trans (congrArg (jS ∘ bP)
        (twoInputDisc_out a b c hq h₂ h₃ h₂₃ o r))⟩
  · intro o r _ _ _
    exact (congrArg (jS ∘ bP) (twoInputDisc_out a b c hq h₂ h₃ h₂₃ o r)).trans
      ((map_ofDisc_exp_neg (hq.mapsTo r.2)).trans
        (congrArg (jT ∘ bP) (oneInputDisc_in a c h₁ hq o r)).symm)
  · intro i r
    refine (congrArg bP (twoInputDisc_in a b c (h₁.image.mono Ioo_subset_Icc_self) h₂.image h₃.image
      (strictMonoOn_angle h₂.mem_one h₃.mem_zero h₂₃) i r)).trans (Eq.trans ?_
        (congrArg (jS ∘ bP) (twoInputDisc_in a b c hq h₂ h₃ h₂₃ i r)).symm)
    obtain rfl | rfl := hi i
    · exact (map_ofDisc_exp (h₂.mapsTo r.2)).symm
    · exact (map_ofDisc_exp (h₃.mapsTo r.2)).symm
  · intro o r
    exact (congrArg bP (twoInputDisc_out a b c (h₁.image.mono Ioo_subset_Icc_self) h₂.image h₃.image
      (strictMonoOn_angle h₂.mem_one h₃.mem_zero h₂₃) o r)).trans
        ((map_ofDiscLower_exp (h₁.mapsTo r.2)).symm.trans
          (congrArg (jT ∘ bP) (oneInputDisc_out a c h₁ hq o r)).symm)
  · rintro (p : Fin 1 × Circle) (p' : Fin 1 × Circle) - - hp h
    obtain ⟨i, ζ⟩ := p
    obtain ⟨j, η⟩ := p'
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    refine (brane_ofDisc a b c h₁.mem_zero h₂.mem_zero h₃.mem_zero (fun r hr => ?_) h).trans
      (congrArg (fun t => brane a b c t (p₂ 0) (p₃ 0) (Complex.arg ζ)) (by rw [hq₀, neg_zero]))
    refine hp (0 : Fin 1) r (Eq.trans ?_
      (intervalPoint_inr ![p₂ 0, p₃ 0] (fun _ : Fin 1 => -q 0) _ 0 r).symm)
    refine congrArg (Prod.mk 0) (hr.trans (congrArg Circle.exp ?_))
    change -(Real.pi * r) = -q 0 - (q 1 - q 0) * r
    rw [hq₀, hq₁, neg_zero, zero_sub, sub_zero]
  · rintro (p : Fin 1 × Circle) (p' : Fin 1 × Circle) - - hp h
    obtain ⟨i, ζ⟩ := p
    obtain ⟨j, η⟩ := p'
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    refine (brane_ofDiscLower a b c h₁.mem_zero h₂.mem_zero (fun r hr => ?_) h).trans
      (congrArg (fun t => brane a c c (-p₁ 0) t t (Complex.arg ζ)) hq₀.symm)
    refine hp (0 : Fin 1) r (Eq.trans ?_
      (intervalPoint_inl (fun _ : Fin 1 => q 0) (fun _ : Fin 1 => -p₁ 0) _ 0 r).symm)
    refine congrArg (Prod.mk 0) (hr.trans (congrArg Circle.exp ?_))
    change Real.pi * r = q 0 + (q 1 - q 0) * r
    rw [hq₀, hq₁, sub_zero, zero_add]

/-- **Constant speed is not kept.** There are two discs whose intervals are all run through at
constant speed, and a result of sewing them with an interval that is not. -/
theorem exists_isSewing_time_ne_refl (a b c : Λ) :
    ∃ (S U : IntervalNodalSurface (pair a b c) (single a c))
      (T : IntervalNodalSurface (single a c) (single a c)),
      (∀ o, S.time o = Diffeomorph.refl (𝓡∂ 1) unitInterval ∞) ∧
      (∀ o, T.time o = Diffeomorph.refl (𝓡∂ 1) unitInterval ∞) ∧ S.IsSewing T U ∧
      ∃ o, U.time o ≠ Diffeomorph.refl (𝓡∂ 1) unitInterval ∞ := by
  have hπ := Real.two_le_pi
  have hl : (0 : ℝ) < 1 / 2 := by norm_num
  have hq : IsPath (fun r => 0 + Real.pi * r) (Icc 0 Real.pi) := isPath_affine Real.pi_pos
    fun r hr => by constructor <;> nlinarith [hr.1, hr.2]
  have h₁ : IsPath (fun r => 1 / 4 + 1 / 2 * r) (Ioo 0 Real.pi) := isPath_affine hl
    fun r hr => by constructor <;> linarith [hr.1, hr.2]
  have h₃ : IsPath (fun r => Real.pi / 2 + 1 / 2 * r) (Ioo 0 Real.pi) := isPath_affine hl
    fun r hr => by constructor <;> linarith [hr.1, hr.2]
  refine ⟨twoInputDisc a b c hq h₁ h₃ (by linarith), _, oneInputDisc a c h₁ hq,
    Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨time_affine hl h₁, time_affine hl h₃⟩,
      fun _ => time_affine Real.pi_pos hq⟩,
    Sum.forall.2 ⟨fun _ => time_affine Real.pi_pos hq, fun _ => time_affine hl h₁⟩,
    isSewing a b c hq (by simp) (by simp) h₁ h₁ h₃ _, .inl (1 : Fin 2),
    time_image_ne_refl hl h₃⟩

end ComplementaryLemmas.DiscSurface
