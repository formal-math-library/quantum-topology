/-
A family of squares pinched over parts of one edge, read as squares again.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.Standard.Cone
import Canon.Lemmas.BordismPresentation.Generation.Handle.Standard.Pinch
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# The square at a point of the waist

Near the waist of a fold the space is a family, over the waist, of squares with coordinates
`(ρ, θ)`: the depth into the surface and the height in the fold.  On the edge `ρ = 0` the middle
half is the source and the two outer quarters run up the two sides; the edge `ρ = 1` is pinched
over the points of weight zero.  Such a square is again a square with coordinates `(r, s)` whose
bottom `s = 0` is the source, whose edges `r = 0`, `r = 1` are the sides and whose top is the
rest.

## Main definitions

* `BordismPresentation.Generation.squareR`, `squareS`: the new coordinates of a point of the
  boundary.

## Main results

* `BordismPresentation.Generation.exists_pinchedSquare`: the family of homeomorphisms.
-/

open Set Metric
open scoped unitInterval

noncomputable section

namespace BordismPresentation.Generation

/-- The middle half of a segment stretched over the whole: `θ ↦ 2θ - 1/2`, clamped to `[0, 1]`. -/
def middleHalf (θ : ℝ) : ℝ := max 0 (min 1 (2 * θ - 1 / 2))

/-- The coordinate along the bottom of a boundary point `(ρ, θ)` of the square of weight `w`. -/
def squareR (w ρ θ : ℝ) : ℝ :=
  (ρ * (1 - θ) + ((1 - ρ) * middleHalf θ + ρ * θ) * (2 + w - ρ)) / (2 + w)

/-- The height of a boundary point `(ρ, θ)` of the square. -/
def squareS (ρ θ : ℝ) : ℝ := max 0 (max (max (1 - 4 * θ) (4 * θ - 3)) ρ)

/-- A point of the boundary of the unit square. -/
private def OnEdge (ρ θ : ℝ) : Prop := ρ = 0 ∨ θ = 0 ∨ ρ = 1 ∨ θ = 1

private theorem middleHalf_mem (θ : ℝ) : middleHalf θ ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem squareR_mem {w ρ θ : ℝ} (hw : 0 ≤ w) (hρ : ρ ∈ Icc (0 : ℝ) 1)
    (hθ : θ ∈ Icc (0 : ℝ) 1) : squareR w ρ θ ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨ha0, ha1⟩ := middleHalf_mem θ
  set b := (1 - ρ) * middleHalf θ + ρ * θ with hb
  have hb0 : 0 ≤ b := add_nonneg (mul_nonneg (by linarith [hρ.2]) ha0) (mul_nonneg hρ.1 hθ.1)
  have hb1 : b ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left ha1 (by linarith [hρ.2] : (0 : ℝ) ≤ 1 - ρ),
      mul_le_mul_of_nonneg_left hθ.2 hρ.1]
  have h2 : 0 ≤ 2 + w - ρ := by linarith [hρ.2]
  refine ⟨div_nonneg (add_nonneg (mul_nonneg hρ.1 (by linarith [hθ.2])) (mul_nonneg hb0 h2))
    (by linarith), (div_le_one (by linarith)).2 ?_⟩
  show ρ * (1 - θ) + b * (2 + w - ρ) ≤ 2 + w
  nlinarith [mul_le_mul_of_nonneg_right hb1 h2, mul_nonneg hρ.1 hθ.1]

private theorem squareS_mem {ρ θ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    squareS ρ θ ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one
    (max_le (max_le (by linarith [hθ.1]) (by linarith [hθ.2])) hρ.2)⟩

private theorem middleHalf_zero : middleHalf 0 = 0 :=
  max_eq_left ((min_le_right _ _).trans (by norm_num))

private theorem middleHalf_one : middleHalf 1 = 1 := by
  norm_num [middleHalf]

private theorem squareR_bottom {w ρ : ℝ} : squareR w ρ 0 = ρ / (2 + w) := by
  rw [squareR, middleHalf_zero]; ring

private theorem squareR_right {w θ : ℝ} : squareR w 1 θ = (1 + w * θ) / (2 + w) := by
  rw [squareR]; ring

private theorem squareR_top {w ρ : ℝ} (hw : 0 ≤ w) : squareR w ρ 1 = 1 - ρ / (2 + w) := by
  have h : (2 : ℝ) + w ≠ 0 := by linarith
  rw [squareR, middleHalf_one]
  field_simp
  ring

private theorem squareR_left {w θ : ℝ} (hw : 0 ≤ w) : squareR w 0 θ = middleHalf θ := by
  have h : (2 : ℝ) + w ≠ 0 := by linarith
  rw [squareR]
  field_simp
  ring

private theorem squareS_eq_one_iff {ρ θ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    squareS ρ θ = 1 ↔ θ = 0 ∨ ρ = 1 ∨ θ = 1 := by
  refine ⟨fun h => ?_, fun h => le_antisymm (squareS_mem hρ hθ).2 ?_⟩
  · by_contra hc
    push Not at hc
    have h1 : 0 < θ := lt_of_le_of_ne hθ.1 hc.1.symm
    have h2 : θ < 1 := lt_of_le_of_ne hθ.2 hc.2.2
    have h3 : ρ < 1 := lt_of_le_of_ne hρ.2 hc.2.1
    have : squareS ρ θ < 1 :=
      max_lt one_pos (max_lt (max_lt (by linarith) (by linarith)) h3)
    exact absurd h this.ne
  · rcases h with rfl | rfl | rfl <;> norm_num [squareS]

/-- The two new coordinates determine a boundary point, except on the edge `ρ = 1` where the
weight is zero. -/
private theorem square_inj {w ρ θ ρ' θ' : ℝ} (hw : 0 ≤ w) (hρ : ρ ∈ Icc (0 : ℝ) 1)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hρ' : ρ' ∈ Icc (0 : ℝ) 1) (hθ' : θ' ∈ Icc (0 : ℝ) 1)
    (he : OnEdge ρ θ) (he' : OnEdge ρ' θ') (hr : squareR w ρ θ = squareR w ρ' θ')
    (hs : squareS ρ θ = squareS ρ' θ') :
    (ρ = ρ' ∧ θ = θ') ∨ (w = 0 ∧ ρ = 1 ∧ ρ' = 1) := by
  by_cases h1 : squareS ρ θ = 1
  · have h2 : (2 : ℝ) + w ≠ 0 := by linarith
    have h1' := hs ▸ h1
    rw [squareS_eq_one_iff hρ hθ] at h1
    rw [squareS_eq_one_iff hρ' hθ'] at h1'
    rcases h1 with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl <;>
      simp only [squareR_bottom, squareR_right, squareR_top hw] at hr <;>
      field_simp at hr
    · exact .inl ⟨hr, rfl⟩
    · have : w * θ' = 0 := by nlinarith [hρ.2, mul_nonneg hw hθ'.1]
      rcases mul_eq_zero.1 this with h | h
      · exact .inr ⟨h, by nlinarith, rfl⟩
      · exact .inl ⟨by nlinarith, h.symm⟩
    · exact .inr ⟨by nlinarith [hρ.2, hρ'.2], by nlinarith [hρ.2, hρ'.2], by
        nlinarith [hρ.2, hρ'.2]⟩
    · have : w * θ = 0 := by nlinarith [hρ'.2, mul_nonneg hw hθ.1]
      rcases mul_eq_zero.1 this with h | h
      · exact .inr ⟨h, rfl, by nlinarith⟩
      · exact .inl ⟨by nlinarith, h⟩
    · rcases mul_eq_mul_left_iff.1 (show w * θ = w * θ' by linarith) with h | h
      · exact .inl ⟨rfl, h⟩
      · exact .inr ⟨h, rfl, rfl⟩
    · have : w * (1 - θ) = 0 := by nlinarith [hρ'.2, mul_nonneg hw (sub_nonneg.2 hθ.2)]
      rcases mul_eq_zero.1 this with h | h
      · exact .inr ⟨h, rfl, by nlinarith⟩
      · exact .inl ⟨by nlinarith, by linarith⟩
    · exact .inr ⟨by nlinarith [hρ.2, hρ'.2], by nlinarith [hρ.2, hρ'.2], by
        nlinarith [hρ.2, hρ'.2]⟩
    · have : w * (1 - θ') = 0 := by nlinarith [hρ.2, mul_nonneg hw (sub_nonneg.2 hθ'.2)]
      rcases mul_eq_zero.1 this with h | h
      · exact .inr ⟨h, by nlinarith, rfl⟩
      · exact .inl ⟨by nlinarith, by linarith⟩
    · exact .inl ⟨by linarith, rfl⟩
  · have h1' : ¬squareS ρ' θ' = 1 := hs ▸ h1
    rw [squareS_eq_one_iff hρ hθ] at h1
    rw [squareS_eq_one_iff hρ' hθ'] at h1'
    push Not at h1 h1'
    obtain rfl : ρ = 0 :=
      he.resolve_right fun h => h.elim h1.1 fun h => h.elim h1.2.1 h1.2.2
    obtain rfl : ρ' = 0 :=
      he'.resolve_right fun h => h.elim h1'.1 fun h => h.elim h1'.2.1 h1'.2.2
    refine .inl ⟨rfl, ?_⟩
    rw [squareR_left hw, squareR_left hw] at hr
    have hc : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 →
        (t ≤ 1 / 4 ∧ middleHalf t = 0 ∧ squareS 0 t = 1 - 4 * t) ∨
        (middleHalf t = 2 * t - 1 / 2 ∧ squareS 0 t = 0) ∨
        (3 / 4 ≤ t ∧ middleHalf t = 1 ∧ squareS 0 t = 4 * t - 3) := fun t ht => by
      obtain ⟨ht0, ht1⟩ := ht
      rcases le_total t (1 / 4) with h | h
      · refine .inl ⟨h, max_eq_left ((min_le_right _ _).trans (by linarith)), ?_⟩
        rw [squareS, max_eq_left (by linarith : 4 * t - 3 ≤ 1 - 4 * t),
          max_eq_left (by linarith : (0 : ℝ) ≤ 1 - 4 * t),
          max_eq_right (by linarith : (0 : ℝ) ≤ 1 - 4 * t)]
      rcases le_total t (3 / 4) with h' | h'
      · refine .inr (.inl ⟨?_, max_eq_left (max_le (max_le (by linarith) (by linarith)) le_rfl)⟩)
        rw [middleHalf, min_eq_right (by linarith), max_eq_right (by linarith)]
      · refine .inr (.inr ⟨h', ?_, ?_⟩)
        · rw [middleHalf, min_eq_left (by linarith), max_eq_right zero_le_one]
        · rw [squareS, max_eq_right (by linarith : 1 - 4 * t ≤ 4 * t - 3),
            max_eq_left (by linarith : (0 : ℝ) ≤ 4 * t - 3),
            max_eq_right (by linarith : (0 : ℝ) ≤ 4 * t - 3)]
    rcases hc θ hθ with ⟨_, hm, hv⟩ | ⟨hm, hv⟩ | ⟨_, hm, hv⟩ <;>
      rcases hc θ' hθ' with ⟨_, hm', hv'⟩ | ⟨hm', hv'⟩ | ⟨_, hm', hv'⟩ <;>
      linarith

/-- Every boundary point is the value of a boundary point. -/
private theorem square_surj {w r s : ℝ} (hw : 0 ≤ w) (hr : r ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) (he : OnEdge r s) :
    ∃ ρ ∈ Icc (0 : ℝ) 1, ∃ θ ∈ Icc (0 : ℝ) 1,
      OnEdge ρ θ ∧ squareR w ρ θ = r ∧ squareS ρ θ = s := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rcases he with rfl | rfl | rfl | rfl
  · refine ⟨0, h0, (1 - s) / 4, ⟨by linarith [hs.2], by linarith [hs.1]⟩, .inl rfl, ?_, ?_⟩
    · rw [squareR_left hw, middleHalf]
      exact max_eq_left ((min_le_right _ _).trans (by linarith [hs.1]))
    · simp only [squareS, max_def]; split_ifs <;> linarith [hs.1, hs.2]
  · refine ⟨0, h0, 1 / 4 + r / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩, .inl rfl, ?_, ?_⟩
    · rw [squareR_left hw, middleHalf, min_eq_right (by linarith [hr.2]),
        max_eq_right (by linarith [hr.1])]
      ring
    · simp only [squareS, max_def]; split_ifs <;> linarith [hr.1, hr.2]
  · refine ⟨0, h0, (3 + s) / 4, ⟨by linarith [hs.1], by linarith [hs.2]⟩, .inl rfl, ?_, ?_⟩
    · rw [squareR_left hw, middleHalf, min_eq_left (by linarith [hs.1]),
        max_eq_right zero_le_one]
    · simp only [squareS, max_def]; split_ifs <;> linarith [hs.1, hs.2]
  · have h2 : (0 : ℝ) < 2 + w := by linarith
    by_cases ha : r * (2 + w) ≤ 1
    · refine ⟨r * (2 + w), ⟨mul_nonneg hr.1 h2.le, ha⟩, 0, h0, .inr (.inl rfl), ?_,
        (squareS_eq_one_iff ⟨mul_nonneg hr.1 h2.le, ha⟩ h0).2 (.inl rfl)⟩
      rw [squareR_bottom, mul_div_cancel_right₀ _ h2.ne']
    by_cases hb : (1 - r) * (2 + w) ≤ 1
    · have hm : (1 - r) * (2 + w) ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg (by linarith [hr.2]) h2.le, hb⟩
      refine ⟨_, hm, 1, h1, .inr (.inr (.inr rfl)), ?_,
        (squareS_eq_one_iff hm h1).2 (.inr (.inr rfl))⟩
      rw [squareR_top hw, mul_div_cancel_right₀ _ h2.ne']; ring
    push Not at ha hb
    have hw0 : 0 < w := by nlinarith
    have hm : (r * (2 + w) - 1) / w ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hw, (div_le_one hw0).2 (by linarith)⟩
    refine ⟨1, h1, _, hm, .inr (.inr (.inl rfl)), ?_,
      (squareS_eq_one_iff h1 hm).2 (.inr (.inl rfl))⟩
    rw [squareR_right, mul_div_cancel₀ _ hw0.ne']
    field_simp
    ring

/-- The unit square as the unit ball of the supremum norm. -/
private def squareBall : I × I ≃ₜ closedBall (0 : ℝ × ℝ) 1 where
  toFun p := ⟨(2 * (p.1 : ℝ) - 1, 2 * (p.2 : ℝ) - 1), mem_closedBall_zero_iff.2 (norm_prod_le_iff.2
    ⟨abs_le.2 ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩,
      abs_le.2 ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩⟩)⟩
  invFun v := (⟨((v : ℝ × ℝ).1 + 1) / 2,
      by linarith [(abs_le.1 (norm_prod_le_iff.1 (mem_closedBall_zero_iff.1 v.2)).1).1],
      by linarith [(abs_le.1 (norm_prod_le_iff.1 (mem_closedBall_zero_iff.1 v.2)).1).2]⟩,
    ⟨((v : ℝ × ℝ).2 + 1) / 2,
      by linarith [(abs_le.1 (norm_prod_le_iff.1 (mem_closedBall_zero_iff.1 v.2)).2).1],
      by linarith [(abs_le.1 (norm_prod_le_iff.1 (mem_closedBall_zero_iff.1 v.2)).2).2]⟩)
  left_inv p := Prod.ext (Subtype.ext (by ring)) (Subtype.ext (by ring))
  right_inv v := Subtype.ext (Prod.ext (by simp; ring) (by simp; ring))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The boundary of the square goes onto the sphere. -/
private theorem norm_squareBall_eq_one_iff (p : I × I) :
    ‖(squareBall p : ℝ × ℝ)‖ = 1 ↔ OnEdge p.1 p.2 := by
  show max ‖2 * (p.1 : ℝ) - 1‖ ‖2 * (p.2 : ℝ) - 1‖ = 1 ↔ _
  have h1 : ∀ t : I, ‖2 * (t : ℝ) - 1‖ ≤ 1 := fun t =>
    abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  have h2 : ∀ t : I, ‖2 * (t : ℝ) - 1‖ = 1 ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1 := fun t => by
    rw [Real.norm_eq_abs, abs_eq zero_le_one]
    constructor <;> rintro (h | h) <;> first | (left; linarith) | (right; linarith)
  constructor
  · intro h
    rcases max_choice ‖2 * (p.1 : ℝ) - 1‖ ‖2 * (p.2 : ℝ) - 1‖ with hm | hm <;> rw [hm] at h
    · exact ((h2 _).1 h).elim .inl fun h => .inr (.inr (.inl h))
    · exact ((h2 _).1 h).elim (fun h => .inr (.inl h)) fun h => .inr (.inr (.inr h))
  · rintro (h | h | h | h) <;> refine le_antisymm (max_le (h1 _) (h1 _)) ?_
    · exact le_max_of_le_left ((h2 _).2 (.inl h)).ge
    · exact le_max_of_le_right ((h2 _).2 (.inl h)).ge
    · exact le_max_of_le_left ((h2 _).2 (.inr h)).ge
    · exact le_max_of_le_right ((h2 _).2 (.inr h)).ge

/-- **A family of pinched squares is a family of squares.**  Over each point `x` of `F` the square
is pinched along `ρ = 1` where the weight `f x` is zero; it is a square again, by a map which on
the boundary is `(squareR, squareS)`. -/
theorem exists_pinchedSquare {F : Type*} [TopologicalSpace F] (f : C(F, I)) :
    ∃ Ψ : C(F × (I × I), F × (I × I)), Function.Surjective Ψ ∧ (∀ p, (Ψ p).1 = p.1) ∧
      (∀ x (ρ θ : I), (ρ = 0 ∨ θ = 0 ∨ ρ = 1 ∨ θ = 1) →
        (((Ψ (x, (ρ, θ))).2.1 : I) : ℝ) = squareR (f x) ρ θ ∧
          (((Ψ (x, (ρ, θ))).2.2 : I) : ℝ) = squareS ρ θ) ∧
      ∀ p p', Ψ p = Ψ p' ↔
        p = p' ∨ p.1 = p'.1 ∧ (f p.1 : ℝ) = 0 ∧ p.2.1 = 1 ∧ p'.2.1 = 1 := by
  let wt : F × I → ℝ := fun a => (1 - (a.2 : ℝ)) + (a.2 : ℝ) * (f a.1 : ℝ)
  have hwt : ∀ a, 0 ≤ wt a := fun a =>
    add_nonneg (by linarith [a.2.2.2]) (mul_nonneg a.2.2.1 (f a.1).2.1)
  have hwtc : Continuous wt := by fun_prop
  let sq : sphere (0 : ℝ × ℝ) 1 → I × I := fun v =>
    squareBall.symm ⟨v, sphere_subset_closedBall v.2⟩
  have hsqc : Continuous sq := squareBall.continuous_invFun.comp (by fun_prop)
  have hsqe : ∀ v, OnEdge (sq v).1 (sq v).2 := fun v => by
    rw [← norm_squareBall_eq_one_iff]
    simp only [sq, Homeomorph.apply_symm_apply]
    exact mem_sphere_zero_iff_norm.1 v.2
  have hsq : ∀ v v', sq v = sq v' → v = v' := fun v v' h =>
    Subtype.ext (congrArg Subtype.val (squareBall.symm.injective h) :)
  let val : (F × I) × sphere (0 : ℝ × ℝ) 1 → I × I := fun a =>
    (⟨squareR (wt a.1) (sq a.2).1 (sq a.2).2, squareR_mem (hwt _) (sq a.2).1.2 (sq a.2).2.2⟩,
      ⟨squareS (sq a.2).1 (sq a.2).2, squareS_mem (sq a.2).1.2 (sq a.2).2.2⟩)
  have hvalc : Continuous val := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · unfold squareR middleHalf
      refine Continuous.div (by fun_prop) (by fun_prop) fun a => ?_
      linarith [hwt a.1]
    · unfold squareS; fun_prop
  have hvale : ∀ a, ‖(squareBall (val a) : ℝ × ℝ)‖ = 1 := fun a => by
    rw [norm_squareBall_eq_one_iff]
    obtain ⟨h1, h2⟩ := (sq a.2).1.2, (sq a.2).2.2
    rcases hsqe a.2 with h | h | h | h
    · show OnEdge (squareR _ _ _) (squareS _ _)
      rw [h, squareR_left (hwt _), middleHalf, squareS]
      by_cases hlo : 2 * ((sq a.2).2 : ℝ) - 1 / 2 ≤ 0
      · exact .inl (max_eq_left ((min_le_right _ _).trans hlo))
      by_cases hhi : 1 ≤ 2 * ((sq a.2).2 : ℝ) - 1 / 2
      · exact .inr (.inr (.inl (by rw [min_eq_left hhi, max_eq_right zero_le_one])))
      push Not at hlo hhi
      exact .inr (.inl (max_eq_left (max_le (max_le (by linarith) (by linarith)) le_rfl)))
    all_goals
      refine .inr (.inr (.inr ((squareS_eq_one_iff (sq a.2).1.2 (sq a.2).2.2).2 ?_)))
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  let B : C((F × I) × sphere (0 : ℝ × ℝ) 1, sphere (0 : ℝ × ℝ) 1) :=
    ⟨fun a => ⟨squareBall (val a), mem_sphere_zero_iff_norm.2 (hvale a)⟩,
      (continuous_subtype_val.comp (squareBall.continuous.comp hvalc)).subtype_mk _⟩
  have hBeq : ∀ a a', B a = B a' → val a = val a' := fun a a' h =>
    squareBall.injective (Subtype.ext (congrArg Subtype.val h :))
  have hsurj : ∀ x t w, ∃ v, B ((x, t), v) = w := fun x t w => by
    obtain ⟨ρ, hρ, θ, hθ, he, hr, hs⟩ :=
      square_surj (hwt (x, t)) (sq w).1.2 (sq w).2.2 (hsqe w)
    let v : sphere (0 : ℝ × ℝ) 1 := ⟨squareBall (⟨ρ, hρ⟩, ⟨θ, hθ⟩),
      mem_sphere_zero_iff_norm.2 ((norm_squareBall_eq_one_iff _).2 he)⟩
    have hv : sq v = (⟨ρ, hρ⟩, ⟨θ, hθ⟩) := squareBall.symm_apply_apply _
    refine ⟨v, Subtype.ext ?_⟩
    have : val ((x, t), v) = sq w := by
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · show squareR _ (sq v).1 (sq v).2 = _
        rw [hv]; exact hr
      · show squareS (sq v).1 (sq v).2 = _
        rw [hv]; exact hs
    show (squareBall (val ((x, t), v)) : ℝ × ℝ) = w
    rw [this]
    exact congrArg Subtype.val (squareBall.apply_symm_apply _)
  have hkerB : ∀ a v', B a = B (a.1, v') →
      a.2 = v' ∨ wt a.1 = 0 ∧ ((sq a.2).1 : ℝ) = 1 ∧ ((sq v').1 : ℝ) = 1 := fun a v' h => by
    obtain ⟨hr, hs⟩ := Prod.ext_iff.1 (hBeq _ _ h)
    rcases square_inj (hwt a.1) (sq a.2).1.2 (sq a.2).2.2 (sq v').1.2 (sq v').2.2 (hsqe _)
      (hsqe _) (congrArg Subtype.val hr :) (congrArg Subtype.val hs :) with ⟨h1, h2⟩ | h1
    · exact .inl (hsq _ _ (Prod.ext (Subtype.ext h1) (Subtype.ext h2)))
    · exact .inr h1
  obtain ⟨Ψ, hΨs, hΨ1, hΨb, hΨk⟩ := exists_radialExtension B hsurj fun x t ht v v' h =>
    (hkerB ((x, t), v) v' h).resolve_right fun hz => by
      have h1 : (1 : ℝ) - t = 0 := by
        have hz' : (1 - (t : ℝ)) + (t : ℝ) * (f x : ℝ) = 0 := hz.1
        nlinarith [t.2.2, mul_nonneg t.2.1 (f x).2.1]
      exact ht (Subtype.ext (by show (t : ℝ) = 1; linarith))
  let Ψ' : C(F × (I × I), F × (I × I)) :=
    ⟨fun p => ((Ψ (p.1, squareBall p.2)).1, squareBall.symm (Ψ (p.1, squareBall p.2)).2),
      by fun_prop⟩
  refine ⟨Ψ', fun q => ?_, fun p => hΨ1 _, fun x ρ θ he => ?_, fun p p' => ?_⟩
  · obtain ⟨⟨x, v⟩, hv⟩ := hΨs (q.1, squareBall q.2)
    refine ⟨(x, squareBall.symm v), ?_⟩
    simp only [Ψ', ContinuousMap.coe_mk, Homeomorph.apply_symm_apply, hv,
      Homeomorph.symm_apply_apply]
  · have he' : OnEdge ρ θ := he.imp (congrArg Subtype.val)
      (Or.imp (congrArg Subtype.val) (Or.imp (congrArg Subtype.val) (congrArg Subtype.val)))
    let v : sphere (0 : ℝ × ℝ) 1 := ⟨squareBall (ρ, θ),
      mem_sphere_zero_iff_norm.2 ((norm_squareBall_eq_one_iff _).2 he')⟩
    have hv : sq v = (ρ, θ) := squareBall.symm_apply_apply _
    have hw1 : wt (x, 1) = (f x : ℝ) := by simp [wt]
    have e := hΨb x v
    have e2 : squareBall.symm (Ψ (x, squareBall (ρ, θ))).2 = val ((x, 1), v) := by
      have : (Ψ (x, squareBall (ρ, θ))).2 = squareBall (val ((x, 1), v)) := by
        refine (congrArg Prod.snd e).trans (Subtype.ext rfl)
      rw [this, Homeomorph.symm_apply_apply]
    constructor <;> simp only [Ψ', ContinuousMap.coe_mk, e2, val, hv, hw1]
  · constructor
    · intro h
      have h' : Ψ (p.1, squareBall p.2) = Ψ (p'.1, squareBall p'.2) :=
        Prod.ext (congrArg Prod.fst h :) (squareBall.symm.injective (congrArg Prod.snd h :))
      rcases (hΨk _ _).1 h' with h1 | ⟨x, v, v', h1, h2, h3⟩
      · exact .inl (Prod.ext (congrArg Prod.fst h1 :)
          (squareBall.injective (congrArg Prod.snd h1 :)))
      · obtain ⟨hx, hv⟩ := Prod.ext_iff.1 h1
        obtain ⟨hx', hv'⟩ := Prod.ext_iff.1 h2
        have e : sq v = p.2 :=
          (congrArg squareBall.symm hv).symm.trans (squareBall.symm_apply_apply _)
        have e' : sq v' = p'.2 :=
          (congrArg squareBall.symm hv').symm.trans (squareBall.symm_apply_apply _)
        rcases hkerB ((x, 1), v) v' h3 with h4 | ⟨h4, h5, h6⟩
        · exact .inl (Prod.ext (hx.trans hx'.symm) (e.symm.trans ((congrArg sq h4).trans e')))
        · rw [e] at h5; rw [e'] at h6
          refine .inr ⟨hx.trans hx'.symm, ?_, Subtype.ext h5, Subtype.ext h6⟩
          show (f p.1 : ℝ) = 0
          rw [show p.1 = x from hx]
          simpa [wt] using h4
    · rintro (rfl | ⟨hx, hw, h1, h1'⟩)
      · rfl
      · have hb : ∀ q : F × (I × I), q.1 = p.1 → q.2.1 = 1 →
            ∃ v : sphere (0 : ℝ × ℝ) 1, Ψ (q.1, squareBall q.2) =
              (p.1, ⟨B ((p.1, 1), v), sphere_subset_closedBall (B ((p.1, 1), v)).2⟩) ∧
              sq v = q.2 := fun q hq h1 => by
          let v : sphere (0 : ℝ × ℝ) 1 := ⟨squareBall q.2, mem_sphere_zero_iff_norm.2
            ((norm_squareBall_eq_one_iff _).2 (.inr (.inr (.inl (congrArg Subtype.val h1)))))⟩
          refine ⟨v, ?_, squareBall.symm_apply_apply _⟩
          rw [hq]; exact hΨb p.1 v
        obtain ⟨v, e, hv⟩ := hb p rfl h1
        obtain ⟨v', e', hv'⟩ := hb p' hx.symm h1'
        have hBv : B ((p.1, 1), v) = B ((p.1, 1), v') := by
          have hval : val ((p.1, 1), v) = val ((p.1, 1), v') := by
            have hw1 : wt (p.1, 1) = 0 := by simp [wt, hw]
            refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
            · show squareR _ _ _ = squareR _ _ _
              rw [hv, hv', hw1, h1, h1', Icc.coe_one, squareR_right, squareR_right]
              ring
            · show squareS _ _ = squareS _ _
              rw [hv, hv', h1, h1', Icc.coe_one,
                (squareS_eq_one_iff (right_mem_Icc.2 zero_le_one) p.2.2.2).2 (.inr (.inl rfl)),
                (squareS_eq_one_iff (right_mem_Icc.2 zero_le_one) p'.2.2.2).2 (.inr (.inl rfl))]
          exact Subtype.ext (congrArg (fun q => (squareBall q : ℝ × ℝ)) hval)
        simp only [Ψ', ContinuousMap.coe_mk, e, e', hBv]

end BordismPresentation.Generation
