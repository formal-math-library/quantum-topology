/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Homfly.GraphBasis.Proofs.Existence.SolidSweep

/-!
# A solid less a thickened planar core is a closed collar

A planar region is the union of a closed set `P` over which the profile of a solid is constant
and of disjoint fibres from the boundary of the region to `P`.  Then the solid less the interior
of the part over `P` up to half the height is the product of its surface and a closed interval:
in a cross section along a fibre the levels are half ellipses from the surface down to the side
of the thickened core, continued over `P` by horizontal levels.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.FatSweep`: the fibres onto a thickened core.
* `FieldTheoryResults.SurgeryHQFT.FatSweep.levelFlow`: the levels.

## Main results

* `FieldTheoryResults.SurgeryHQFT.FatSweep.exists_homeomorph`: the product structure.
-/

open Set Function Topology SkeinStructure.GraphBasis
open scoped unitInterval

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

/-- Disjoint fibres, indexed by `B`, from the zeros of `f` onto a closed set `P` on which `f` has
the value `H ^ 2`, covering with it the region where `f` is not negative. -/
structure FatSweep (B : Type*) [TopologicalSpace B] (f : ℝ × ℝ → ℝ) (P : Set (ℝ × ℝ))
    (H : ℝ) where
  /-- The point of the fibre `b` at the time `s`. -/
  flow : B → I → ℝ × ℝ
  continuous_flow : Continuous (uncurry flow)
  continuous_profile : Continuous f
  isCompact_base : IsCompact P
  height_pos : 0 < H
  profile_eq : ∀ q ∈ P, f q = H ^ 2
  profile_zero : ∀ b, f (flow b 0) = 0
  profile_pos : ∀ b, ∀ s : I, 0 < (s : ℝ) → 0 < f (flow b s)
  mem_iff : ∀ b s, flow b s ∈ P ↔ (s : ℝ) = 1
  inj : ∀ b b' s s', flow b s = flow b' s' → b = b' ∧ s = s'
  cover : ∀ q, 0 ≤ f q → q ∈ P ∨ ∃ b s, flow b s = q

namespace FatSweep

variable {B : Type*} [TopologicalSpace B] {f : ℝ × ℝ → ℝ} {P : Set (ℝ × ℝ)} {H : ℝ}
  (S : FatSweep B f P H)

/-- The thickened core. -/
def thickening (_S : FatSweep B f P H) : Set ((ℝ × ℝ) × ℝ) := P ×ˢ Icc (-(H / 2)) (H / 2)

/-- The distance of a level to the end of a fibre. -/
def leg (w : Icc (-1 : ℝ) 1) (τ : I) : ℝ := (1 - (τ : ℝ)) * √(1 - (w : ℝ) ^ 2)

/-- The place of a level on a fibre. -/
def place (w : Icc (-1 : ℝ) 1) (τ : I) : I :=
  ⟨1 - leg w τ, sub_nonneg.2 (mul_le_one₀ (by linarith [τ.2.1]) (Real.sqrt_nonneg _)
      (Real.sqrt_le_one.2 (by nlinarith [sq_nonneg (w : ℝ)]))),
    sub_le_self _ (mul_nonneg (by linarith [τ.2.2]) (Real.sqrt_nonneg _))⟩

/-- The height of a level before the scaling by the profile. -/
def rise (w : Icc (-1 : ℝ) 1) (τ : I) : ℝ := (1 - (τ : ℝ) / 2) * w

/-- The parameters of the surface: a fibre and a height, or a point over the core and a side. -/
abbrev Param (B : Type*) (P : Set (ℝ × ℝ)) := (B × Icc (-1 : ℝ) 1) ⊕ (P × Bool)

/-- The point with the parameters `x` at the level `τ`. -/
def levelFlow : Param B P → I → (ℝ × ℝ) × ℝ
  | .inl (b, w), τ => (S.flow b (place w τ),
      rise w τ * (√(f (S.flow b (place w τ))) / √(1 - leg w τ ^ 2)))
  | .inr (q, up), τ => (q, (if up then 1 else -1) * (1 - (τ : ℝ) / 2) * H)

/-- The two coordinates of a level lie in the half disc. -/
theorem sq_rise_le (w : Icc (-1 : ℝ) 1) (τ : I) : rise w τ ^ 2 ≤ 1 - leg w τ ^ 2 := by
  have hw : (0 : ℝ) ≤ 1 - (w : ℝ) ^ 2 := by nlinarith [w.2.1, w.2.2]
  have h2 : (1 - (τ : ℝ) / 2) ^ 2 ≤ 1 := by nlinarith [τ.2.1, τ.2.2]
  have h1 : (1 - (τ : ℝ)) ^ 2 ≤ 1 := by nlinarith [τ.2.1, τ.2.2]
  rw [rise, leg, mul_pow, mul_pow, Real.sq_sqrt hw]
  nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (w : ℝ)),
    mul_le_mul_of_nonneg_right h1 hw]

/-- The coordinates of a level are on its ellipse. -/
theorem leg_sq (w : Icc (-1 : ℝ) 1) (τ : I) :
    leg w τ ^ 2 = (1 - (τ : ℝ)) ^ 2 * (1 - (w : ℝ) ^ 2) := by
  rw [leg, mul_pow, Real.sq_sqrt (by nlinarith [w.2.1, w.2.2])]

/-- A level ends on the core exactly at the last level and at the extreme heights. -/
theorem leg_eq_zero_iff (w : Icc (-1 : ℝ) 1) (τ : I) :
    leg w τ = 0 ↔ (τ : ℝ) = 1 ∨ (w : ℝ) ^ 2 = 1 := by
  rw [← sq_eq_zero_iff (a := leg w τ), leg_sq, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero,
    sub_eq_zero]
  exact or_congr eq_comm eq_comm

/-- A level meets the boundary of the region only at the start of the surface. -/
theorem leg_sq_eq_one {w : Icc (-1 : ℝ) 1} {τ : I} (h : leg w τ ^ 2 = 1) :
    (τ : ℝ) = 0 ∧ (w : ℝ) = 0 := by
  rw [leg_sq] at h
  have h1 : (1 - (τ : ℝ)) ^ 2 ≤ 1 := by nlinarith [τ.2.1, τ.2.2]
  have hwle : 0 ≤ 1 - (w : ℝ) ^ 2 := by nlinarith [w.2.1, w.2.2]
  have hw : (w : ℝ) ^ 2 = 0 := by
    nlinarith [sq_nonneg (w : ℝ), mul_le_mul_of_nonneg_right h1 hwle]
  refine ⟨?_, pow_eq_zero_iff two_ne_zero |>.1 hw⟩
  rw [hw, sub_zero, mul_one] at h
  nlinarith [τ.2.1, τ.2.2]

/-- **The coordinates determine the level and the height.** -/
theorem eq_of_leg_rise {w w' : Icc (-1 : ℝ) 1} {τ τ' : I} (ha : leg w τ = leg w' τ')
    (hv : rise w τ = rise w' τ') : τ = τ' ∧ w = w' := by
  have key : ∀ {w w' : Icc (-1 : ℝ) 1} {τ τ' : I}, leg w τ = leg w' τ' →
      rise w τ = rise w' τ' → ¬(τ : ℝ) < τ' := by
    intro w w' τ τ' ha hv hlt
    have e : leg w τ ^ 2 = leg w' τ' ^ 2 := by rw [ha]
    rw [leg_sq, leg_sq] at e
    simp only [rise] at hv
    have hw := w.2
    have hw' := w'.2
    have hτ := τ.2
    have hτ' := τ'.2
    have hwle : (w : ℝ) ^ 2 ≤ 1 := by nlinarith [hw.1, hw.2]
    have hwle' : (w' : ℝ) ^ 2 ≤ 1 := by nlinarith [hw'.1, hw'.2]
    have hB : 0 < 1 - (τ' : ℝ) / 2 := by linarith [hτ'.2]
    have hB' : 1 - (τ' : ℝ) / 2 < 1 - (τ : ℝ) / 2 := by linarith
    have hsq : ((1 - (τ : ℝ) / 2) * w) ^ 2 = ((1 - (τ' : ℝ) / 2) * w') ^ 2 := by rw [hv]
    rw [mul_pow, mul_pow] at hsq
    have hBsq : (1 - (τ' : ℝ) / 2) ^ 2 < (1 - (τ : ℝ) / 2) ^ 2 := by nlinarith
    have hAsq : (1 - (τ' : ℝ)) ^ 2 < (1 - (τ : ℝ)) ^ 2 := by
      nlinarith [hτ'.2]
    rcases (sq_nonneg (w : ℝ)).eq_or_lt with h0 | h0
    · have h0' : (w' : ℝ) ^ 2 = 0 := by nlinarith
      rw [← h0, h0'] at e
      linarith
    · have hle : (w : ℝ) ^ 2 < (w' : ℝ) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hAsq.le (sub_nonneg.2 hwle'),
        sq_nonneg (1 - (τ : ℝ))]
  have hτ : τ = τ' := Subtype.ext
    (le_antisymm (not_lt.1 (key ha.symm hv.symm)) (not_lt.1 (key ha hv)))
  subst hτ
  refine ⟨rfl, Subtype.ext (mul_left_cancel₀ ?_ hv)⟩
  linarith [τ.2.2]

/-- Every point of the half disc off the last level is on a level. -/
theorem exists_leg_rise {X v : ℝ} (hX : 0 < X) (h : X ^ 2 + v ^ 2 ≤ 1) :
    ∃ w τ, leg w τ = X ∧ rise w τ = v := by
  let F : ℝ → ℝ := fun t =>
    X ^ 2 * (1 - t / 2) ^ 2 + v ^ 2 * (1 - t) ^ 2 - (1 - t) ^ 2 * (1 - t / 2) ^ 2
  obtain ⟨t, ⟨ht₀, ht₁⟩, ht⟩ := intermediate_value_Icc (f := F) zero_le_one
    (by fun_prop : Continuous F).continuousOn
    (show (0 : ℝ) ∈ Icc (F 0) (F 1) by
      constructor <;> simp only [F] <;> nlinarith [sq_nonneg X])
  have htlt : t < 1 := ht₁.lt_of_ne fun e => by
    subst e
    simp only [F] at ht
    nlinarith
  have hA : 0 < 1 - t := by linarith
  have hB : 0 < 1 - t / 2 := by linarith
  simp only [F] at ht
  have hsq : X ^ 2 / (1 - t) ^ 2 = 1 - (v / (1 - t / 2)) ^ 2 := by
    rw [div_pow, eq_sub_iff_add_eq, div_add_div _ _ (pow_ne_zero 2 hA.ne') (pow_ne_zero 2 hB.ne'),
      div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero 2 hA.ne') (pow_ne_zero 2 hB.ne'))]
    linarith
  have hv2 : (v / (1 - t / 2)) ^ 2 ≤ 1 := by
    have := div_nonneg (sq_nonneg X) (sq_nonneg (1 - t))
    linarith
  have hv : v / (1 - t / 2) ∈ Icc (-1 : ℝ) 1 := abs_le.1 (sq_le_one_iff_abs_le_one _ |>.1 hv2)
  refine ⟨⟨_, hv⟩, ⟨t, ht₀, ht₁⟩, ?_, ?_⟩
  · rw [leg, ← hsq, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hX.le, Real.sqrt_sq hA.le]
    field_simp
  · exact mul_div_cancel₀ v hB.ne'

/-- The height on a level is at most the root of the profile. -/
theorem abs_levelFlow_le (b : B) (w : Icc (-1 : ℝ) 1) (τ : I) :
    |(S.levelFlow (.inl (b, w)) τ).2| ≤ √(f (S.flow b (place w τ))) := by
  rcases (Real.sqrt_nonneg (1 - leg w τ ^ 2)).eq_or_lt with hd | hd
  · simp [levelFlow, ← hd, Real.sqrt_nonneg]
  · rw [levelFlow, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hd,
      mul_div_assoc', div_le_iff₀ hd, mul_comm _ (√(1 - leg w τ ^ 2))]
    exact mul_le_mul_of_nonneg_right (Real.abs_le_sqrt (sq_rise_le w τ)) (Real.sqrt_nonneg _)

/-- The levels are continuous. -/
theorem continuous_levelFlow :
    Continuous fun x : Param B P × I => S.levelFlow x.1 x.2 := by
  have hl : Continuous fun x : (B × Icc (-1 : ℝ) 1) × I => leg x.1.2 x.2 := by
    unfold leg; fun_prop
  have hq : Continuous fun x : (B × Icc (-1 : ℝ) 1) × I => S.flow x.1.1 (place x.1.2 x.2) :=
    S.continuous_flow.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_const.sub hl).subtype_mk _))
  have hroot : Continuous fun x : (B × Icc (-1 : ℝ) 1) × I =>
      √(f (S.flow x.1.1 (place x.1.2 x.2))) := (S.continuous_profile.comp hq).sqrt
  have h₁ : Continuous fun x : (B × Icc (-1 : ℝ) 1) × I => S.levelFlow (.inl x.1) x.2 := by
    refine hq.prodMk (continuous_iff_continuousAt.2 fun x => ?_)
    rcases (Real.sqrt_nonneg (1 - leg x.1.2 x.2 ^ 2)).eq_or_lt with hd | hd
    · have h1 : leg x.1.2 x.2 ^ 2 = 1 := by
        have h := Real.sqrt_eq_zero'.1 hd.symm
        nlinarith [sq_rise_le x.1.2 x.2, sq_nonneg (rise x.1.2 x.2)]
      obtain ⟨e₁, e₂⟩ := leg_sq_eq_one h1
      have h0 : place x.1.2 x.2 = 0 := Subtype.ext (by simp [place, leg, e₁, e₂])
      have hx : √(f (S.flow x.1.1 (place x.1.2 x.2))) = 0 := by
        rw [h0, S.profile_zero, Real.sqrt_zero]
      have hlim := hroot.tendsto x
      rw [hx] at hlim
      rw [ContinuousAt, ← hd, div_zero, mul_zero]
      exact squeeze_zero_norm (fun y => S.abs_levelFlow_le y.1.1 y.1.2 y.2) hlim
    · exact (by unfold rise; fun_prop : Continuous fun x : (B × Icc (-1 : ℝ) 1) × I =>
        rise x.1.2 x.2).continuousAt.mul
          (hroot.continuousAt.div (continuous_const.sub (hl.pow 2)).sqrt.continuousAt hd.ne')
  have h₂ : Continuous fun x : (P × Bool) × I => S.levelFlow (.inr x.1) x.2 := by
    simp only [levelFlow]
    have : Continuous fun b : Bool => (if b then 1 else -1 : ℝ) := continuous_of_discreteTopology
    exact (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
      (((this.comp (continuous_snd.comp continuous_fst)).mul (by fun_prop)).mul continuous_const)
  have : (fun x : Param B P × I => S.levelFlow x.1 x.2) =
      Sum.elim (fun x : (B × Icc (-1 : ℝ) 1) × I => S.levelFlow (.inl x.1) x.2)
        (fun x : (P × Bool) × I => S.levelFlow (.inr x.1) x.2) ∘ Homeomorph.sumProdDistrib := by
    funext x
    rcases x with ⟨x | x, τ⟩ <;> rfl
  rw [this]
  exact (h₁.sumElim h₂).comp (Homeomorph.continuous _)

/-- The profile at a level before the core. -/
theorem profile_place_nonneg (b : B) (w : Icc (-1 : ℝ) 1) (τ : I) :
    0 ≤ f (S.flow b (place w τ)) := by
  rcases (place w τ).2.1.eq_or_lt with h | h
  · rw [show place w τ = 0 from Subtype.ext h.symm, S.profile_zero]
  · exact (S.profile_pos b _ h).le

/-- At the end of a fibre a level has the scaled height. -/
theorem levelFlow_of_leg_eq_zero {b : B} {w : Icc (-1 : ℝ) 1} {τ : I} (h : leg w τ = 0) :
    S.flow b (place w τ) ∈ P ∧ (S.levelFlow (.inl (b, w)) τ).2 = rise w τ * H := by
  have hP : S.flow b (place w τ) ∈ P := (S.mem_iff _ _).2 (by simp [place, h])
  refine ⟨hP, ?_⟩
  simp [levelFlow, h, S.profile_eq _ hP, Real.sqrt_sq S.height_pos.le]

/-- The ends of the fibres are on the frontier of the core. -/
theorem flow_one_notMem_interior (b : B) : S.flow b 1 ∉ interior P := fun h => by
  have ht : Filter.Tendsto (S.flow b) (𝓝 1) (𝓝 (S.flow b 1)) :=
    (S.continuous_flow.comp (continuous_const.prodMk continuous_id)).tendsto 1
  obtain ⟨U, hU, hUo, h1⟩ := mem_nhds_iff.1 (ht (isOpen_interior.mem_nhds h))
  obtain ⟨s, hs, hlt⟩ : ∃ s ∈ U, (s : ℝ) < 1 := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUo 1 h1
    have hm : max 0 (1 - ε / 2) ∈ I := ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩
    refine ⟨⟨_, hm⟩, hball ?_, max_lt one_pos (by linarith)⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    simp only [Icc.coe_one]
    constructor <;> linarith [le_max_right (0 : ℝ) (1 - ε / 2),
      max_le (show (0 : ℝ) ≤ 1 by norm_num) (show 1 - ε / 2 ≤ 1 by linarith)]
  exact hlt.ne ((S.mem_iff b s).1 (interior_subset (hU hs)))

variable [CompactSpace B]

/-- The points of the core off the ends of the fibres are inside it. -/
theorem mem_interior_of_forall_ne {q : ℝ × ℝ} (hq : q ∈ P)
    (h : ∀ b, S.flow b 1 ≠ q) : q ∈ interior P := by
  have hne : q ∉ range (uncurry S.flow) := by
    rintro ⟨⟨b, s⟩, rfl⟩
    obtain rfl : s = 1 := Subtype.ext ((S.mem_iff b s).1 hq)
    exact h b rfl
  refine mem_interior.2 ⟨(range (uncurry S.flow))ᶜ ∩ {p | 0 < f p}, fun p hp => ?_,
    (isCompact_range S.continuous_flow).isClosed.isOpen_compl.inter
      (isOpen_lt continuous_const S.continuous_profile), hne, ?_⟩
  · exact (S.cover p hp.2.le).resolve_right fun ⟨b, s, e⟩ => hp.1 ⟨(b, s), e⟩
  · show 0 < f q
    rw [S.profile_eq q hq]
    exact pow_pos S.height_pos 2

omit [CompactSpace B] in
/-- The levels meet the thickened core exactly at the last one. -/
theorem levelFlow_mem_thickening_iff (x : Param B P) (τ : I) :
    S.levelFlow x τ ∈ S.thickening ↔ (τ : ℝ) = 1 := by
  have hH := S.height_pos
  have hτ := τ.2
  rcases x with ⟨b, w⟩ | ⟨q, up⟩
  · constructor
    · rintro ⟨hP, hz⟩
      have hl : leg w τ = 0 := by
        have := (S.mem_iff b _).1 hP
        simpa [place] using this
      rcases (leg_eq_zero_iff w τ).1 hl with h | h
      · exact h
      rw [(S.levelFlow_of_leg_eq_zero hl).2, rise] at hz
      obtain ⟨h₁, h₂⟩ := hz
      rcases sq_eq_one_iff.1 h with e | e <;> rw [e] at h₁ h₂ <;> nlinarith [hτ.2]
    · intro h
      have hl : leg w τ = 0 := (leg_eq_zero_iff w τ).2 (Or.inl h)
      refine ⟨(S.levelFlow_of_leg_eq_zero hl).1, ?_⟩
      rw [(S.levelFlow_of_leg_eq_zero hl).2, rise, h]
      constructor <;> nlinarith [w.2.1, w.2.2]
  · constructor
    · rintro ⟨-, h₁, h₂⟩
      cases up <;> simp [levelFlow] at h₁ h₂ <;> nlinarith [hτ.2]
    · intro h
      refine ⟨q.2, ?_⟩
      cases up <;> simp [levelFlow, h] <;> constructor <;> linarith

/-- The target of the levels. -/
def exterior : Set ((ℝ × ℝ) × ℝ) :=
  PlanarSweep.solid f {q | 0 ≤ f q} \ interior S.thickening

omit [CompactSpace B] in
/-- The interior of the thickened core. -/
theorem interior_thickening :
    interior S.thickening = interior P ×ˢ Ioo (-(H / 2)) (H / 2) := by
  rw [thickening, interior_prod_eq, interior_Icc]

omit [CompactSpace B] in
/-- The levels stay in the solid and off the interior of the thickened core. -/
theorem levelFlow_mem (x : Param B P) (τ : I) : S.levelFlow x τ ∈ S.exterior := by
  have hH := S.height_pos
  rcases x with ⟨b, w⟩ | ⟨q, up⟩
  · have hn := S.profile_place_nonneg b w τ
    refine ⟨⟨hn, ?_⟩, fun h => ?_⟩
    · show (S.levelFlow (.inl (b, w)) τ).2 ^ 2 ≤ f (S.flow b (place w τ))
      rw [← sq_abs, ← Real.sq_sqrt hn]
      exact pow_le_pow_left₀ (abs_nonneg _) (S.abs_levelFlow_le b w τ) 2
    · rw [interior_thickening] at h
      have h1 : S.flow b (place w τ) ∈ interior P := h.1
      rw [show place w τ = 1 from Subtype.ext ((S.mem_iff _ _).1 (interior_subset h1))] at h1
      exact S.flow_one_notMem_interior b h1
  · have hτ := τ.2
    refine ⟨⟨(sq_nonneg H).trans_eq (S.profile_eq q q.2).symm, ?_⟩, fun h => ?_⟩
    · show ((if up then 1 else -1) * (1 - (τ : ℝ) / 2) * H) ^ 2 ≤ f q
      rw [S.profile_eq q q.2]
      cases up <;> simp <;>
        nlinarith [mul_le_mul_of_nonneg_right
          (show (1 - (τ : ℝ) / 2) ^ 2 ≤ 1 by nlinarith [hτ.1, hτ.2]) (sq_nonneg H)]
    · rw [interior_thickening] at h
      obtain ⟨-, h1, h2⟩ := h
      cases up <;> simp [levelFlow] at h1 h2 <;> nlinarith [hτ.2]

/-- Every point off the interior of the thickened core is on a level. -/
theorem exists_levelFlow_eq {p : (ℝ × ℝ) × ℝ} (hp : p ∈ S.exterior) :
    ∃ x τ, S.levelFlow x τ = p := by
  obtain ⟨q, z⟩ := p
  obtain ⟨⟨hq, hz⟩, hnot⟩ := hp
  change 0 ≤ f q at hq
  change z ^ 2 ≤ f q at hz
  have hH := S.height_pos
  by_cases hP : q ∈ P
  · rw [S.profile_eq q hP] at hz
    have hzH : |z| ≤ H := abs_le_of_sq_le_sq hz hH.le
    rcases le_or_gt (H / 2) |z| with hge | hlt
    · refine ⟨.inr (⟨q, hP⟩, decide (0 ≤ z)), ⟨2 * (1 - |z| / H), ?_, ?_⟩,
        Prod.ext rfl ?_⟩
      · nlinarith [(div_le_one hH).2 hzH]
      · have : 1 / 2 ≤ |z| / H := by rw [le_div_iff₀ hH]; linarith
        linarith
      · show (if decide (0 ≤ z) then 1 else -1) * (1 - 2 * (1 - |z| / H) / 2) * H = z
        rcases le_or_gt 0 z with h0 | h0
        · rw [abs_of_nonneg h0]
          simp [h0]
          field_simp
        · rw [abs_of_neg h0]
          simp [not_le.2 h0]
          field_simp
    · obtain ⟨hlo, hhi⟩ := abs_lt.1 hlt
      obtain ⟨b, hb⟩ : ∃ b, S.flow b 1 = q := by
        by_contra hne
        simp only [not_exists] at hne
        exact hnot (S.interior_thickening ▸ ⟨S.mem_interior_of_forall_ne hP hne, hlo, hhi⟩)
      have hw : 2 * z / H ∈ Icc (-1 : ℝ) 1 := by
        constructor
        · rw [le_div_iff₀ hH]; linarith
        · rw [div_le_one hH]; linarith
      have hl : leg ⟨_, hw⟩ 1 = 0 := (leg_eq_zero_iff _ _).2 (Or.inl rfl)
      refine ⟨.inl (b, ⟨_, hw⟩), 1, Prod.ext ?_ ?_⟩
      · show S.flow b (place ⟨_, hw⟩ 1) = q
        rwa [show place ⟨2 * z / H, hw⟩ 1 = 1 from Subtype.ext (by simp [place, hl])]
      · rw [(S.levelFlow_of_leg_eq_zero hl).2]
        simp only [rise, Icc.coe_one]
        field_simp
        ring
  · obtain ⟨b, s, rfl⟩ := (S.cover q hq).resolve_left hP
    have hs1 : (s : ℝ) < 1 := s.2.2.lt_of_ne fun e => hP ((S.mem_iff b s).2 e)
    rcases s.2.1.eq_or_lt with h0 | h0
    · obtain rfl : s = 0 := Subtype.ext h0.symm
      rw [S.profile_zero] at hz
      obtain rfl : z = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hz (sq_nonneg z))
      refine ⟨.inl (b, ⟨0, by norm_num⟩), 0, Prod.ext ?_ ?_⟩
      · exact congrArg (S.flow b) (Subtype.ext (by simp [place, leg]))
      · simp [levelFlow, rise]
    · have hpos := S.profile_pos b s h0
      have hden : 0 < 1 - (1 - (s : ℝ)) ^ 2 := by nlinarith [s.2.2]
      set v := z * √(1 - (1 - (s : ℝ)) ^ 2) / √(f (S.flow b s)) with hv
      have hv2 : v ^ 2 ≤ 1 - (1 - (s : ℝ)) ^ 2 := by
        rw [hv, div_pow, mul_pow, Real.sq_sqrt hden.le, Real.sq_sqrt hpos.le, div_le_iff₀ hpos]
        nlinarith
      obtain ⟨w, τ, hl, hr⟩ := exists_leg_rise (sub_pos.2 hs1) (v := v) (by linarith)
      have hs : place w τ = s := Subtype.ext (by simp [place, hl])
      refine ⟨.inl (b, w), τ, Prod.ext ?_ ?_⟩
      · exact congrArg (S.flow b) hs
      · show rise w τ * _ = z
        rw [hs, hl, hr, hv]
        have := (Real.sqrt_pos.2 hpos).ne'
        have := (Real.sqrt_pos.2 hden).ne'
        field_simp

omit [CompactSpace B] in
/-- A point of a level is on another only with the same level and over the same point of the
surface. -/
theorem levelFlow_inj {x x' : Param B P} {τ τ' : I}
    (h : S.levelFlow x τ = S.levelFlow x' τ') :
    τ = τ' ∧ S.levelFlow x 0 = S.levelFlow x' 0 := by
  have hH := S.height_pos
  have hside : ∀ {b : B} {w : Icc (-1 : ℝ) 1} {q : P} {up : Bool} {τ τ' : I},
      S.levelFlow (.inl (b, w)) τ = S.levelFlow (.inr (q, up)) τ' →
      τ = τ' ∧ S.levelFlow (.inl (b, w)) 0 = S.levelFlow (.inr (q, up)) 0 := by
    intro b w q up τ τ' h
    have hq : S.flow b (place w τ) = q := congrArg Prod.fst h
    have hl : leg w τ = 0 := by
      have := (S.mem_iff b (place w τ)).1 (hq ▸ q.2)
      simpa [place] using this
    have hz := congrArg Prod.snd h
    rw [(S.levelFlow_of_leg_eq_zero hl).2] at hz
    have hz' : rise w τ = (if up then 1 else -1) * (1 - (τ' : ℝ) / 2) :=
      mul_right_cancel₀ hH.ne' hz
    have hτ := τ.2
    have hτ' := τ'.2
    have hw := w.2
    simp only [rise] at hz'
    have hw1 : (w : ℝ) ^ 2 = 1 := by
      rcases (leg_eq_zero_iff _ _).1 hl with e | e
      · rw [e] at hz'
        cases up <;> simp at hz'
        · rw [show (w : ℝ) = -1 by linarith [hτ'.2, hw.1]]
          norm_num
        · rw [show (w : ℝ) = 1 by linarith [hτ'.2, hw.2]]
          norm_num
      · exact e
    have ht : τ = τ' := Subtype.ext (by
      rcases sq_eq_one_iff.1 hw1 with e | e <;> rw [e] at hz' <;>
        cases up <;> simp at hz' <;> linarith [hτ.1, hτ.2, hτ'.1, hτ'.2])
    subst ht
    refine ⟨rfl, Prod.ext ?_ ?_⟩
    · show S.flow b (place w 0) = q
      rw [← hq, show place w 0 = place w τ from Subtype.ext (by
        simp [place, hl, (leg_eq_zero_iff w 0).2 (Or.inr hw1)])]
    · rw [(S.levelFlow_of_leg_eq_zero ((leg_eq_zero_iff w 0).2 (Or.inr hw1))).2]
      simp only [levelFlow, rise, Icc.coe_zero, zero_div, sub_zero, one_mul, mul_one]
      rw [mul_right_cancel₀ (by linarith [hτ.2] : (1 - (τ : ℝ) / 2) ≠ 0)
        (show (w : ℝ) * (1 - (τ : ℝ) / 2) = (if up then 1 else -1) * (1 - (τ : ℝ) / 2) by
          rw [← hz']; ring)]
  rcases x with ⟨b, w⟩ | ⟨q, up⟩ <;> rcases x' with ⟨b', w'⟩ | ⟨q', up'⟩
  · obtain ⟨rfl, hs⟩ := S.inj _ _ _ _ (congrArg Prod.fst h)
    have hl : leg w τ = leg w' τ' := by simpa [place] using congrArg Subtype.val hs
    have hr : rise w τ = rise w' τ' := by
      have e := congrArg Prod.snd h
      simp only [levelFlow, hs, hl] at e
      by_cases h1 : leg w' τ' ^ 2 = 1
      · obtain ⟨e₁, e₂⟩ := leg_sq_eq_one h1
        obtain ⟨e₃, e₄⟩ := leg_sq_eq_one (hl ▸ h1)
        simp [rise, e₂, e₄]
      · have hlt : leg w' τ' ^ 2 < 1 := lt_of_le_of_ne
          (by nlinarith [sq_rise_le w' τ', sq_nonneg (rise w' τ')]) h1
        have hp : 0 < (place w' τ' : ℝ) := by
          show 0 < 1 - leg w' τ'
          linarith [(abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hlt)).2]
        exact mul_right_cancel₀ (div_ne_zero (Real.sqrt_pos.2 (S.profile_pos b _ hp)).ne'
          (Real.sqrt_pos.2 (sub_pos.2 hlt)).ne') e
    obtain ⟨rfl, rfl⟩ := eq_of_leg_rise hl hr
    exact ⟨rfl, rfl⟩
  · exact hside h
  · exact ⟨(hside h.symm).1.symm, (hside h.symm).2.symm⟩
  · have hq : (q : ℝ × ℝ) = q' := congrArg Prod.fst h
    have hz := mul_right_cancel₀ hH.ne' (congrArg Prod.snd h)
    have hτ := τ.2
    have hτ' := τ'.2
    have hu : up = up' := by
      cases up <;> cases up' <;> simp at hz <;> first | rfl | linarith [hτ.2, hτ'.2]
    subst hu
    have ht : τ = τ' := Subtype.ext (by cases up <;> simp at hz <;> linarith)
    exact ⟨ht, Prod.ext hq (by simp [levelFlow])⟩

omit [CompactSpace B] in
/-- The surface determines the levels. -/
theorem levelFlow_eq_of_zero {x x' : Param B P}
    (h : S.levelFlow x 0 = S.levelFlow x' 0) (τ : I) :
    S.levelFlow x τ = S.levelFlow x' τ := by
  have hH := S.height_pos
  have hside : ∀ {b : B} {w : Icc (-1 : ℝ) 1} {q : P} {up : Bool},
      S.levelFlow (.inl (b, w)) 0 = S.levelFlow (.inr (q, up)) 0 →
      S.levelFlow (.inl (b, w)) τ = S.levelFlow (.inr (q, up)) τ := by
    intro b w q up h
    have hq : S.flow b (place w 0) = q := congrArg Prod.fst h
    have hl : leg w 0 = 0 := by
      have := (S.mem_iff b (place w 0)).1 (hq ▸ q.2)
      simpa [place] using this
    have hw1 : (w : ℝ) ^ 2 = 1 := ((leg_eq_zero_iff _ _).1 hl).resolve_left (by norm_num)
    have hlτ : leg w τ = 0 := (leg_eq_zero_iff _ _).2 (Or.inr hw1)
    have hz := congrArg Prod.snd h
    rw [(S.levelFlow_of_leg_eq_zero hl).2] at hz
    have hz' := mul_right_cancel₀ hH.ne' hz
    simp only [rise, Icc.coe_zero, zero_div, sub_zero, one_mul, mul_one] at hz'
    refine Prod.ext ?_ ?_
    · show S.flow b (place w τ) = q
      rw [← hq, show place w 0 = place w τ from Subtype.ext (by simp [place, hl, hlτ])]
    · rw [(S.levelFlow_of_leg_eq_zero hlτ).2]
      simp only [levelFlow, rise, hz']
      ring
  rcases x with ⟨b, w⟩ | ⟨q, up⟩ <;> rcases x' with ⟨b', w'⟩ | ⟨q', up'⟩
  · obtain ⟨rfl, hs⟩ := S.inj _ _ _ _ (congrArg Prod.fst h)
    have hl : leg w 0 = leg w' 0 := by simpa [place] using congrArg Subtype.val hs
    have hw2 : (w : ℝ) ^ 2 = (w' : ℝ) ^ 2 := by
      have := leg_sq w 0
      rw [hl, leg_sq] at this
      simp only [Icc.coe_zero] at this
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hw2 with e | e
    · rw [Subtype.ext e]
    rcases eq_or_ne (w' : ℝ) 0 with h0 | h0
    · rw [Subtype.ext (show (w : ℝ) = w' by simp [e, h0])]
    exfalso
    have hlt : leg w' 0 ^ 2 < 1 := by
      rw [leg_sq]
      simp only [Icc.coe_zero]
      nlinarith [sq_pos_of_ne_zero h0]
    have hp : 0 < (place w' 0 : ℝ) := by
      show 0 < 1 - leg w' 0
      linarith [(abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hlt)).2]
    have e2 := congrArg Prod.snd h
    simp only [levelFlow, hs, hl] at e2
    have := mul_right_cancel₀ (div_ne_zero (Real.sqrt_pos.2 (S.profile_pos b _ hp)).ne'
      (Real.sqrt_pos.2 (sub_pos.2 hlt)).ne') e2
    simp only [rise, Icc.coe_zero, zero_div, sub_zero, one_mul] at this
    exact h0 (by linarith)
  · exact hside h
  · exact (hside h.symm).symm
  · have hz := mul_right_cancel₀ hH.ne' (congrArg Prod.snd h)
    refine Prod.ext (show (q : ℝ × ℝ) = q' from congrArg Prod.fst h) ?_
    simp only [levelFlow, Icc.coe_zero, zero_div, sub_zero, mul_one] at hz ⊢
    rw [hz]

/-- The start of the levels is the surface. -/
theorem range_levelFlow_zero :
    (range fun x : Param B P => S.levelFlow x 0) = PlanarSweep.solidSurface f {q | 0 ≤ f q} := by
  ext ⟨q, z⟩
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨?_, ?_⟩
    · have h := (S.levelFlow_mem x 0).1.1
      rwa [show S.levelFlow x 0 = (q, z) from hx] at h
    rw [Prod.ext_iff] at hx
    obtain ⟨rfl, rfl⟩ := hx
    rcases x with ⟨b, w⟩ | ⟨q, up⟩
    · have hn := S.profile_place_nonneg b w 0
      have hsq : 1 - leg w 0 ^ 2 = (w : ℝ) ^ 2 := by rw [leg_sq]; simp
      show (rise w 0 * (√(f (S.flow b (place w 0))) / √(1 - leg w 0 ^ 2))) ^ 2 =
        f (S.flow b (place w 0))
      rcases eq_or_ne (w : ℝ) 0 with h0 | h0
      · have hp : place w 0 = 0 := Subtype.ext (by simp [place, leg, h0])
        simp [rise, h0, hp, S.profile_zero]
      · rw [hsq, Real.sqrt_sq_eq_abs, mul_pow, div_pow, sq_abs, Real.sq_sqrt hn]
        simp only [rise, Icc.coe_zero, zero_div, sub_zero, one_mul]
        field_simp
    · show ((if up then 1 else -1) * (1 - ((0 : I) : ℝ) / 2) * H) ^ 2 = f q
      rw [S.profile_eq q q.2]
      cases up <;> simp
  · rintro ⟨hq, hz⟩
    have hmem : (q, z) ∈ S.exterior := ⟨⟨hq, hz.le⟩, fun h => by
      rw [interior_thickening] at h
      obtain ⟨hP, hlo, hhi⟩ := h
      change z ^ 2 = f q at hz
      rw [S.profile_eq q (interior_subset hP)] at hz
      nlinarith [S.height_pos]⟩
    obtain ⟨x, τ, hx⟩ := S.exists_levelFlow_eq hmem
    refine ⟨x, ?_⟩
    suffices τ = 0 by subst this; exact hx
    have hH := S.height_pos
    change z ^ 2 = f q at hz
    rw [Prod.ext_iff] at hx
    obtain ⟨rfl, rfl⟩ := hx
    rcases x with ⟨b, w⟩ | ⟨q, up⟩
    · have hn := S.profile_place_nonneg b w τ
      by_cases h1 : leg w τ ^ 2 = 1
      · exact Subtype.ext (leg_sq_eq_one h1).1
      have hlt : leg w τ ^ 2 < 1 := lt_of_le_of_ne
        (by nlinarith [sq_rise_le w τ, sq_nonneg (rise w τ)]) h1
      have hp : 0 < (place w τ : ℝ) := by
        show 0 < 1 - leg w τ
        linarith [(abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hlt)).2]
      have hpos := S.profile_pos b _ hp
      change (rise w τ * (√(f (S.flow b (place w τ))) / √(1 - leg w τ ^ 2))) ^ 2 =
        f (S.flow b (place w τ)) at hz
      rw [mul_pow, div_pow, Real.sq_sqrt hn, Real.sq_sqrt (sub_pos.2 hlt).le] at hz
      have : rise w τ ^ 2 = 1 - leg w τ ^ 2 := by
        field_simp [hpos.ne', (sub_pos.2 hlt).ne'] at hz
        exact hz
      rw [leg_sq, rise, mul_pow] at this
      have hτ := τ.2
      by_contra hne
      have hτp : 0 < (τ : ℝ) := hτ.1.lt_of_ne fun e => hne (Subtype.ext e.symm)
      have hlt' : (1 - (τ : ℝ) / 2) ^ 2 < 1 := by nlinarith [hτ.2]
      linarith [mul_le_mul_of_nonneg_right
        (show (1 - (τ : ℝ)) ^ 2 ≤ (1 - (τ : ℝ) / 2) ^ 2 by nlinarith [hτ.2])
        (show (0 : ℝ) ≤ 1 - (w : ℝ) ^ 2 by nlinarith [w.2.1, w.2.2])]
    · change ((if up then 1 else -1) * (1 - (τ : ℝ) / 2) * H) ^ 2 = f q at hz
      rw [S.profile_eq q q.2, mul_pow, mul_pow] at hz
      refine Subtype.ext ?_
      have : (1 - (τ : ℝ) / 2) ^ 2 = 1 := by
        have hs : (if up then (1 : ℝ) else -1) ^ 2 = 1 := by cases up <;> simp
        rw [hs, one_mul] at hz
        exact mul_right_cancel₀ (pow_ne_zero 2 S.height_pos.ne') (hz.trans (one_mul _).symm)
      simp only [Icc.coe_zero]
      nlinarith [τ.2.1, τ.2.2]

/-- **The solid less the interior of the thickened core is the surface times a closed
interval**, the surface at `0` and the side of the thickened core at `1`. -/
theorem exists_homeomorph :
    ∃ h : PlanarSweep.solidSurface f {q | 0 ≤ f q} × I ≃ₜ S.exterior,
      (∀ p, (h (p, 0)).1 = p.1) ∧
        ∀ p (τ : I), (h (p, τ)).1 ∈ S.thickening ↔ (τ : ℝ) = 1 := by
  have hcont := S.continuous_levelFlow
  have := isCompact_iff_compactSpace.1 S.isCompact_base
  let g : Param B P → PlanarSweep.solidSurface f {q | 0 ≤ f q} := fun x =>
    ⟨S.levelFlow x 0, S.range_levelFlow_zero ▸ mem_range_self x⟩
  have hg : Continuous g := (hcont.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  have hgsurj : Surjective g := fun p => by
    obtain ⟨x, hx⟩ := S.range_levelFlow_zero.symm.subset p.2
    exact ⟨x, Subtype.ext hx⟩
  have : CompactSpace (PlanarSweep.solidSurface f {q | 0 ≤ f q}) :=
    ⟨by rw [← hgsurj.range_eq]; exact isCompact_range hg⟩
  let F : PlanarSweep.solidSurface f {q | 0 ≤ f q} × I → S.exterior := fun y =>
    ⟨S.levelFlow (surjInv hgsurj y.1) y.2, S.levelFlow_mem _ _⟩
  have hF : ∀ x τ, (F (g x, τ)).1 = S.levelFlow x τ := fun x τ =>
    S.levelFlow_eq_of_zero (congrArg Subtype.val (surjInv_eq hgsurj (g x))) τ
  have hFcont : Continuous F := by
    have hq : IsQuotientMap (Prod.map g (id : I → I)) :=
      (hg.prodMap continuous_id).isClosedMap.isQuotientMap (hg.prodMap continuous_id)
        (hgsurj.prodMap surjective_id)
    rw [hq.continuous_iff, Topology.IsEmbedding.subtypeVal.continuous_iff]
    exact hcont.congr fun x => (hF x.1 x.2).symm
  have hbij : Bijective F := by
    refine ⟨fun y y' h => ?_, fun p => ?_⟩
    · obtain ⟨x, hx⟩ := hgsurj y.1
      obtain ⟨x', hx'⟩ := hgsurj y'.1
      have e := congrArg Subtype.val h
      rw [show y = (g x, y.2) from Prod.ext hx.symm rfl,
        show y' = (g x', y'.2) from Prod.ext hx'.symm rfl, hF, hF] at e
      obtain ⟨e₁, e₂⟩ := S.levelFlow_inj e
      exact Prod.ext (hx.symm.trans ((Subtype.ext e₂ : g x = g x').trans hx')) e₁
    · obtain ⟨x, τ, hx⟩ := S.exists_levelFlow_eq p.2
      exact ⟨(g x, τ), Subtype.ext ((hF x τ).trans hx)⟩
  refine ⟨(Equiv.ofBijective F hbij).toHomeomorphOfContinuousClosed hFcont hFcont.isClosedMap,
    fun p => ?_, fun p τ => ?_⟩
  · obtain ⟨x, rfl⟩ := hgsurj p
    exact hF x 0
  · exact S.levelFlow_mem_thickening_iff _ τ

end FatSweep

end FieldTheoryResults.SurgeryHQFT

end
