/-
The product structure of a solid over a planar region swept to a core.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UnitInterval

/-!
# Solids over swept planar regions

A planar region swept by fibres from its boundary onto a core gives, for every profile that
vanishes on the boundary and is positive elsewhere, the solid of the points with squared height
at most the profile.  Off the core and off vertical segments from some of its points to the upper
sheet the solid is the product of its surface, less the feet of these segments, and a half-open
interval.

## Main definitions

* `SkeinStructure.GraphBasis.PlanarSweep B D K`: the fibres of a sweep.

## Main results

* `SkeinStructure.GraphBasis.exists_homeomorph_compl_preimage`: continuous maps of compact spaces
  that are bijective off a set are homeomorphisms there.
* `SkeinStructure.GraphBasis.PlanarSweep.exists_homeomorph_solid_compl`: the product structure.
-/

open Set Function Topology
open scoped unitInterval

noncomputable section

namespace SkeinStructure.GraphBasis

/-- A continuous map of a compact space to a Hausdorff space that is bijective over the
complement of a set is a homeomorphism over this complement. -/
theorem exists_homeomorph_compl_preimage {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f) (A : Set Y)
    (hinj : InjOn f (f ⁻¹' A)ᶜ) (hsurj : ∀ y, y ∉ A → ∃ x, f x = y) :
    ∃ e : ((f ⁻¹' A)ᶜ : Set X) ≃ₜ (Aᶜ : Set Y), ∀ x, (e x : Y) = f x := by
  refine ⟨(Equiv.ofBijective (Set.restrictPreimage Aᶜ f) ⟨fun a b h => ?_, fun y => ?_⟩
    ).toHomeomorphOfContinuousClosed ?_ ?_, fun x => rfl⟩
  · exact Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val h))
  · obtain ⟨x, hx⟩ := hsurj _ y.2
    exact ⟨⟨x, show f x ∈ Aᶜ from hx.symm ▸ y.2⟩, Subtype.ext hx⟩
  · exact (hf.comp continuous_subtype_val).subtype_mk _
  · exact hf.isClosedMap.restrictPreimage _

/-- A sweep of the region `D` of the plane by fibres indexed by a compact space `B` onto the core
`K`: the fibres cover the region, are disjoint before their ends, and reach the core exactly at
their ends. -/
structure PlanarSweep (B : Type*) [TopologicalSpace B] (D K : Set (ℝ × ℝ)) where
  /-- The point of the fibre `b` at the time `s`. -/
  flow : B → I → ℝ × ℝ
  continuous_flow : Continuous (uncurry flow)
  range_flow : range (uncurry flow) = D
  mem_core_iff : ∀ b s, flow b s ∈ K ↔ (s : ℝ) = 1
  flow_inj : ∀ b b' : B, ∀ s s' : I, (s : ℝ) < 1 → flow b s = flow b' s' → b = b' ∧ s = s'

namespace PlanarSweep

variable {B : Type*} [TopologicalSpace B] {D K : Set (ℝ × ℝ)} (S : PlanarSweep B D K)
  (P : ℝ × ℝ → ℝ)

/-- The time at which the sweep of the solid reaches the parameters `(w, τ)`: the distance to the
end is the horizontal leg of a triangle with hypotenuse `1 - τ`. -/
def time (w : Icc (-1 : ℝ) 1) (τ : I) : I :=
  ⟨1 - (1 - (τ : ℝ)) * √(1 - (w : ℝ) ^ 2),
    sub_nonneg.2 (mul_le_one₀ (by linarith [τ.2.1]) (Real.sqrt_nonneg _)
      (Real.sqrt_le_one.2 (by nlinarith [sq_nonneg (w : ℝ)]))),
    sub_le_self _ (mul_nonneg (by linarith [τ.2.2]) (Real.sqrt_nonneg _))⟩

/-- The point of the solid with the parameters `(b, w)` on the surface at the time `τ`. -/
def solidFlow (b : B) (w : Icc (-1 : ℝ) 1) (τ : I) : (ℝ × ℝ) × ℝ :=
  (S.flow b (time w τ),
    (1 - (τ : ℝ)) * (w : ℝ) *
      (√(P (S.flow b (time w τ))) / √(1 - ((1 - (τ : ℝ)) * √(1 - (w : ℝ) ^ 2)) ^ 2)))

variable {P} (hP : Continuous P) (hP₀ : ∀ b, P (S.flow b 0) = 0)
  (hP₁ : ∀ b, ∀ s : I, 0 < (s : ℝ) → 0 < P (S.flow b s))

omit [TopologicalSpace B] in
/-- Between the height and the hypotenuse. -/
theorem sq_height_le (w : Icc (-1 : ℝ) 1) (τ : I) :
    ((1 - (τ : ℝ)) * w) ^ 2 ≤ 1 - ((1 - (τ : ℝ)) * √(1 - (w : ℝ) ^ 2)) ^ 2 := by
  have hw : (0 : ℝ) ≤ 1 - (w : ℝ) ^ 2 := by nlinarith [w.2.1, w.2.2]
  rw [mul_pow, mul_pow, Real.sq_sqrt hw]
  nlinarith [τ.2.1, τ.2.2]

/-- The height is at most the root of the profile. -/
theorem abs_solidFlow_le (b : B) (w : Icc (-1 : ℝ) 1) (τ : I) :
    |(S.solidFlow P b w τ).2| ≤ √(P (S.flow b (time w τ))) := by
  have h := sq_height_le w τ
  rcases (Real.sqrt_nonneg (1 - ((1 - (τ : ℝ)) * √(1 - (w : ℝ) ^ 2)) ^ 2)).eq_or_lt with hd | hd
  · simp [solidFlow, ← hd, Real.sqrt_nonneg]
  · have hle : |(1 - (τ : ℝ)) * w| ≤ √(1 - ((1 - (τ : ℝ)) * √(1 - (w : ℝ) ^ 2)) ^ 2) :=
      Real.abs_le_sqrt h
    rw [solidFlow, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos hd, mul_div_assoc', div_le_iff₀ hd]
    calc |(1 - (τ : ℝ)) * w| * √(P (S.flow b (time w τ)))
        ≤ √(1 - ((1 - (τ : ℝ)) * √(1 - (w : ℝ) ^ 2)) ^ 2) * √(P (S.flow b (time w τ))) :=
          mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)
      _ = _ := mul_comm _ _

include hP hP₀ in
/-- The sweep of the solid is continuous. -/
theorem continuous_solidFlow :
    Continuous fun x : (B × Icc (-1 : ℝ) 1) × I => S.solidFlow P x.1.1 x.1.2 x.2 := by
  have hw : Continuous fun x : (B × Icc (-1 : ℝ) 1) × I => (x.1.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have hτ : Continuous fun x : (B × Icc (-1 : ℝ) 1) × I => (x.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have ha : Continuous fun x : (B × Icc (-1 : ℝ) 1) × I =>
      (1 - (x.2 : ℝ)) * √(1 - (x.1.2 : ℝ) ^ 2) := by fun_prop
  have ht : Continuous fun x : (B × Icc (-1 : ℝ) 1) × I => time x.1.2 x.2 :=
    (continuous_const.sub ha).subtype_mk _
  have hq : Continuous fun x : (B × Icc (-1 : ℝ) 1) × I => S.flow x.1.1 (time x.1.2 x.2) :=
    S.continuous_flow.comp ((continuous_fst.comp continuous_fst).prodMk ht)
  have hroot : Continuous fun x : (B × Icc (-1 : ℝ) 1) × I =>
      √(P (S.flow x.1.1 (time x.1.2 x.2))) := (hP.comp hq).sqrt
  refine hq.prodMk (continuous_iff_continuousAt.2 fun x => ?_)
  rcases (Real.sqrt_nonneg (1 - ((1 - (x.2 : ℝ)) * √(1 - (x.1.2 : ℝ) ^ 2)) ^ 2)).eq_or_lt with
    hd | hd
  · have h0 : time x.1.2 x.2 = 0 := by
      have h1 := le_of_not_gt fun h => (Real.sqrt_pos.2 h).ne hd
      have hle : (1 - (x.2 : ℝ)) * √(1 - (x.1.2 : ℝ) ^ 2) ≤ 1 :=
        mul_le_one₀ (by linarith [x.2.2.1]) (Real.sqrt_nonneg _)
          (Real.sqrt_le_one.2 (by nlinarith [sq_nonneg (x.1.2 : ℝ)]))
      have : (1 - (x.2 : ℝ)) * √(1 - (x.1.2 : ℝ) ^ 2) = 1 := by
        nlinarith [mul_nonneg (sub_nonneg.2 x.2.2.2) (Real.sqrt_nonneg (1 - (x.1.2 : ℝ) ^ 2))]
      exact Subtype.ext (by simp [time, this])
    have hx : √(P (S.flow x.1.1 (time x.1.2 x.2))) = 0 := by rw [h0, hP₀, Real.sqrt_zero]
    have hlim := hroot.tendsto x
    rw [hx] at hlim
    rw [ContinuousAt, ← hd, div_zero, mul_zero]
    exact squeeze_zero_norm (fun y => S.abs_solidFlow_le y.1.1 y.1.2 y.2) hlim
  · exact (by fun_prop : Continuous fun x : (B × Icc (-1 : ℝ) 1) × I =>
      (1 - (x.2 : ℝ)) * (x.1.2 : ℝ)).continuousAt.mul
      (hroot.continuousAt.div (by fun_prop) hd.ne')

variable (P) in
/-- The solid over the region. -/
def solid (D : Set (ℝ × ℝ)) : Set ((ℝ × ℝ) × ℝ) := {p | p.1 ∈ D ∧ p.2 ^ 2 ≤ P p.1}

variable (P) in
/-- The surface of the solid over the region. -/
def solidSurface (D : Set (ℝ × ℝ)) : Set ((ℝ × ℝ) × ℝ) := {p | p.1 ∈ D ∧ p.2 ^ 2 = P p.1}

include hP₀ hP₁ in
/-- The profile is not negative on the region. -/
theorem nonneg (b : B) (s : I) : 0 ≤ P (S.flow b s) := by
  rcases s.2.1.eq_or_lt with h | h
  · rw [show s = 0 from Subtype.ext h.symm, hP₀]
  · exact (hP₁ b s h).le

include hP₀ hP₁ in
/-- The sweep stays in the solid. -/
theorem solidFlow_mem (b : B) (w : Icc (-1 : ℝ) 1) (τ : I) :
    S.solidFlow P b w τ ∈ solid P D := by
  refine ⟨S.range_flow.subset ⟨(b, time w τ), rfl⟩, ?_⟩
  show (S.solidFlow P b w τ).2 ^ 2 ≤ P (S.flow b (time w τ))
  rw [← sq_abs, ← Real.sq_sqrt (S.nonneg hP₀ hP₁ b (time w τ))]
  exact pow_le_pow_left₀ (abs_nonneg _) (S.abs_solidFlow_le b w τ) 2

omit [TopologicalSpace B] in
/-- The time of the surface. -/
theorem coe_time_zero (w : Icc (-1 : ℝ) 1) : (time w 0 : ℝ) = 1 - √(1 - (w : ℝ) ^ 2) := by
  simp [time]

/-- The height of the surface is the root of the profile with the sign of `w`. -/
theorem snd_solidFlow_zero (b : B) (w : Icc (-1 : ℝ) 1) :
    (S.solidFlow P b w 0).2 = if 0 < (w : ℝ) then √(P (S.flow b (time w 0)))
      else if (w : ℝ) < 0 then -√(P (S.flow b (time w 0))) else 0 := by
  have hw : (0 : ℝ) ≤ 1 - (w : ℝ) ^ 2 := by nlinarith [w.2.1, w.2.2]
  simp only [solidFlow, Icc.coe_zero, sub_zero, one_mul, Real.sq_sqrt hw, sub_sub_cancel,
    Real.sqrt_sq_eq_abs]
  rcases lt_trichotomy (w : ℝ) 0 with h | h | h
  · rw [if_neg (not_lt.2 h.le), if_pos h, abs_of_neg h, div_neg, mul_neg, neg_inj]
    field_simp [h.ne]
  · simp [h]
  · rw [if_pos h, abs_of_pos h]
    field_simp

include hP₀ hP₁ in
/-- The start of the sweep is the surface. -/
theorem range_solidFlow_zero :
    (range fun x : B × Icc (-1 : ℝ) 1 => S.solidFlow P x.1 x.2 0) = solidSurface P D := by
  ext ⟨q, z⟩
  constructor
  · rintro ⟨⟨b, w⟩, hx⟩
    rw [← hx]
    refine ⟨(S.solidFlow_mem hP₀ hP₁ b w 0).1, ?_⟩
    rw [S.snd_solidFlow_zero]
    show _ = P (S.flow b (time w 0))
    split_ifs with h h'
    · rw [Real.sq_sqrt (S.nonneg hP₀ hP₁ b _)]
    · rw [neg_sq, Real.sq_sqrt (S.nonneg hP₀ hP₁ b _)]
    · have hw0 : (w : ℝ) = 0 := le_antisymm (not_lt.1 h) (not_lt.1 h')
      have ht : time w 0 = 0 := Subtype.ext (by simp [coe_time_zero, hw0])
      rw [ht, hP₀, zero_pow two_ne_zero]
  · rintro ⟨hq, hz⟩
    change q ∈ D at hq
    change z ^ 2 = P q at hz
    rw [← S.range_flow] at hq
    obtain ⟨⟨b, s⟩, rfl⟩ := hq
    change z ^ 2 = P (S.flow b s) at hz
    have hs : (0 : ℝ) ≤ 1 - (1 - (s : ℝ)) ^ 2 := by nlinarith [s.2.1, s.2.2]
    have hr : √(1 - (1 - (s : ℝ)) ^ 2) ≤ 1 :=
      Real.sqrt_le_one.2 (by nlinarith [sq_nonneg (1 - (s : ℝ))])
    have hr0 := Real.sqrt_nonneg (1 - (1 - (s : ℝ)) ^ 2)
    have key : ∀ w : Icc (-1 : ℝ) 1, (w : ℝ) ^ 2 = 1 - (1 - (s : ℝ)) ^ 2 → time w 0 = s :=
      fun w hw => Subtype.ext (by
        rw [coe_time_zero, hw, sub_sub_cancel, Real.sqrt_sq (by linarith [s.2.2]), sub_sub_cancel])
    have hpos : (0 : ℝ) < s → 0 < √(1 - (1 - (s : ℝ)) ^ 2) := fun h =>
      Real.sqrt_pos.2 (by nlinarith [s.2.2])
    rcases s.2.1.eq_or_lt with h0 | h0
    · obtain rfl : s = 0 := Subtype.ext h0.symm
      rw [hP₀, sq_eq_zero_iff] at hz
      subst hz
      refine ⟨(b, ⟨0, by norm_num⟩), Prod.ext ?_ ?_⟩
      · show S.flow b (time _ 0) = S.flow b 0
        rw [key _ (by simp)]
      · simp [S.snd_solidFlow_zero]
    · rcases le_total 0 z with hz0 | hz0
      · refine ⟨(b, ⟨√(1 - (1 - (s : ℝ)) ^ 2), by constructor <;> linarith⟩), Prod.ext ?_ ?_⟩
        · exact congrArg (S.flow b) (key _ (Real.sq_sqrt hs))
        · rw [S.snd_solidFlow_zero, if_pos (hpos h0), key _ (Real.sq_sqrt hs), ← hz,
            Real.sqrt_sq hz0]
      · refine ⟨(b, ⟨-√(1 - (1 - (s : ℝ)) ^ 2), by constructor <;> linarith⟩), Prod.ext ?_ ?_⟩
        · exact congrArg (S.flow b) (key _ ((neg_sq _).trans (Real.sq_sqrt hs)))
        · rw [S.snd_solidFlow_zero, if_neg (by simp [hr0]),
            if_pos (by simp [hpos h0]), key _ ((neg_sq _).trans (Real.sq_sqrt hs)), ← hz,
            Real.sqrt_sq_eq_abs, abs_of_nonpos hz0, neg_neg]

include hP₁ in
/-- The surface determines the sweep. -/
theorem solidFlow_eq_of_zero {b b' : B} {w w' : Icc (-1 : ℝ) 1}
    (h : S.solidFlow P b w 0 = S.solidFlow P b' w' 0) (τ : I) :
    S.solidFlow P b w τ = S.solidFlow P b' w' τ := by
  have hq : S.flow b (time w 0) = S.flow b' (time w' 0) := congrArg Prod.fst h
  have hz := congrArg Prod.snd h
  rw [S.snd_solidFlow_zero, S.snd_solidFlow_zero, ← hq] at hz
  have hsq : ∀ v : Icc (-1 : ℝ) 1, (0 : ℝ) ≤ 1 - (v : ℝ) ^ 2 := fun v => by
    nlinarith [v.2.1, v.2.2]
  by_cases h1 : (time w 0 : ℝ) < 1
  · obtain ⟨rfl, ht⟩ := S.flow_inj _ _ _ _ h1 hq
    have e : (w : ℝ) ^ 2 = (w' : ℝ) ^ 2 := by
      have e1 := congrArg Subtype.val ht
      rw [coe_time_zero, coe_time_zero, sub_right_inj] at e1
      have e2 := congrArg (· ^ 2) e1
      simp only [Real.sq_sqrt (hsq w), Real.sq_sqrt (hsq w')] at e2
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with e | e
    · rw [Subtype.ext e]
    rcases eq_or_ne (w' : ℝ) 0 with h0 | h0
    · rw [Subtype.ext (show (w : ℝ) = (w' : ℝ) by simp [e, h0])]
    exfalso
    have hpos : 0 < √(P (S.flow b (time w 0))) := Real.sqrt_pos.2 (hP₁ _ _ (by
      rw [coe_time_zero, sub_pos, Real.sqrt_lt' one_pos, e]
      nlinarith [sq_pos_of_ne_zero h0]))
    rcases h0.lt_or_gt with h0 | h0
    · rw [if_pos (by linarith), if_neg (not_lt.2 h0.le), if_pos h0] at hz
      linarith
    · rw [if_neg (by linarith), if_pos (by linarith), if_pos h0] at hz
      linarith
  · have h1 := le_antisymm (time w 0).2.2 (not_lt.1 h1)
    have hK : S.flow b (time w 0) ∈ K := (S.mem_core_iff _ _).2 h1
    have h2 : (time w' 0 : ℝ) = 1 := (S.mem_core_iff _ _).1 (hq ▸ hK)
    rw [coe_time_zero, sub_eq_self, Real.sqrt_eq_zero (hsq _)] at h1 h2
    have hpos : 0 < √(P (S.flow b (time w 0))) := Real.sqrt_pos.2 (hP₁ _ _ (by
      rw [coe_time_zero, h1, Real.sqrt_zero]; norm_num))
    have e : (w : ℝ) = w' := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show (w : ℝ) ^ 2 = (w' : ℝ) ^ 2 by linarith) with e | e
      · exact e
      exfalso
      rcases lt_trichotomy (w' : ℝ) 0 with h0 | h0 | h0
      · rw [if_pos (by linarith), if_neg (not_lt.2 h0.le), if_pos h0] at hz
        linarith
      · rw [h0] at h2; norm_num at h2
      · rw [if_neg (by linarith), if_pos (by linarith), if_pos h0] at hz
        linarith
    obtain rfl : w = w' := Subtype.ext e
    have htw : ∀ τ, time w τ = time w 0 := fun τ => Subtype.ext (by simp [time, h1])
    simp only [solidFlow, htw τ, hq]

include hP₀ hP₁ in
/-- Every point of the solid is on the sweep. -/
theorem exists_solidFlow_eq {p : (ℝ × ℝ) × ℝ} (hp : p ∈ solid P D) :
    ∃ b w τ, S.solidFlow P b w τ = p := by
  obtain ⟨q, z⟩ := p
  obtain ⟨hq, hz⟩ := hp
  change q ∈ D at hq
  rw [← S.range_flow] at hq
  obtain ⟨⟨b, s⟩, rfl⟩ := hq
  change z ^ 2 ≤ P (S.flow b s) at hz
  have hs : (0 : ℝ) ≤ 1 - (1 - (s : ℝ)) ^ 2 := by nlinarith [s.2.1, s.2.2]
  rcases s.2.1.eq_or_lt with h0 | h0
  · obtain rfl : s = 0 := Subtype.ext h0.symm
    rw [hP₀] at hz
    obtain rfl : z = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hz (sq_nonneg z))
    refine ⟨b, ⟨0, by norm_num⟩, 0, Prod.ext ?_ ?_⟩
    · exact congrArg (S.flow b) (Subtype.ext (by simp [coe_time_zero]))
    · simp [S.snd_solidFlow_zero]
  have hPpos := hP₁ b s h0
  have hden : 0 < 1 - (1 - (s : ℝ)) ^ 2 := by nlinarith [s.2.2]
  set v := z * √(1 - (1 - (s : ℝ)) ^ 2) / √(P (S.flow b s)) with hv
  have hv2 : v ^ 2 ≤ 1 - (1 - (s : ℝ)) ^ 2 := by
    rw [hv, div_pow, mul_pow, Real.sq_sqrt hs, Real.sq_sqrt hPpos.le, div_le_iff₀ hPpos]
    nlinarith
  set ρ := √((1 - (s : ℝ)) ^ 2 + v ^ 2) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ1 : ρ ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hρ2 : ρ ^ 2 = (1 - (s : ℝ)) ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
  rcases hρ0.eq_or_lt with hρz | hρp
  · have hv0 : v = 0 := by nlinarith [sq_nonneg v, sq_nonneg (1 - (s : ℝ))]
    have hs1 : (s : ℝ) = 1 := by nlinarith [sq_nonneg v, sq_nonneg (1 - (s : ℝ))]
    have hz0 : z = 0 := by
      rw [hv, div_eq_zero_iff] at hv0
      rcases hv0 with h | h
      · exact (mul_eq_zero.1 h).resolve_right (Real.sqrt_pos.2 hden).ne'
      · exact absurd h (Real.sqrt_pos.2 hPpos).ne'
    refine ⟨b, ⟨0, by norm_num⟩, 1, Prod.ext ?_ (by simp [solidFlow, hz0])⟩
    exact congrArg (S.flow b) (Subtype.ext (by simp [time, hs1]))
  · have hw : v / ρ ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hρp, div_le_one hρp]
      exact Real.abs_le_sqrt (by nlinarith)
    have ha : ρ * √(1 - (v / ρ) ^ 2) = 1 - (s : ℝ) := by
      conv_lhs => rw [← Real.sqrt_sq hρp.le, ← Real.sqrt_mul (sq_nonneg ρ)]
      rw [show ρ ^ 2 * (1 - (v / √(ρ ^ 2)) ^ 2) = (1 - (s : ℝ)) ^ 2 by
        rw [Real.sqrt_sq hρp.le]; field_simp; linarith [hρ2],
        Real.sqrt_sq (by linarith [s.2.2])]
    have ht : time ⟨_, hw⟩ ⟨1 - ρ, by constructor <;> linarith⟩ = s := Subtype.ext (by
      show 1 - (1 - (1 - ρ)) * √(1 - (v / ρ) ^ 2) = s
      rw [sub_sub_cancel, ha, sub_sub_cancel])
    refine ⟨b, ⟨_, hw⟩, ⟨1 - ρ, by constructor <;> linarith⟩, Prod.ext ?_ ?_⟩
    · exact congrArg (S.flow b) ht
    · show (1 - (1 - ρ)) * (v / ρ) *
        (√(P (S.flow b (time ⟨_, hw⟩ _))) / √(1 - ((1 - (1 - ρ)) * √(1 - (v / ρ) ^ 2)) ^ 2)) = z
      rw [ht, sub_sub_cancel, ha, hv]
      have := (Real.sqrt_pos.2 hPpos).ne'
      have := (Real.sqrt_pos.2 hden).ne'
      field_simp

/-- The core in the middle plane and the vertical segments from the points of `Q` to the upper
sheet. -/
def coreSet (P : ℝ × ℝ → ℝ) (K Q : Set (ℝ × ℝ)) : Set ((ℝ × ℝ) × ℝ) :=
  {p | p.1 ∈ K ∧ p.2 = 0 ∨ p.1 ∈ Q ∧ 0 ≤ p.2 ∧ p.2 ^ 2 ≤ P p.1}

/-- The points of the upper sheet over `Q`. -/
def feetSet (P : ℝ × ℝ → ℝ) (Q : Set (ℝ × ℝ)) : Set ((ℝ × ℝ) × ℝ) :=
  {p | p.1 ∈ Q ∧ p.2 = √(P p.1)}

omit [TopologicalSpace B] in
/-- Before the end the sweep is over the core exactly at the two extreme parameters. -/
theorem coe_time_eq_one_iff {w : Icc (-1 : ℝ) 1} {τ : I} (hτ : (τ : ℝ) < 1) :
    (time w τ : ℝ) = 1 ↔ (w : ℝ) = 1 ∨ (w : ℝ) = -1 := by
  show 1 - (1 - (τ : ℝ)) * √(1 - (w : ℝ) ^ 2) = 1 ↔ _
  rw [sub_eq_self, mul_eq_zero, or_iff_right (sub_pos.2 hτ).ne',
    Real.sqrt_eq_zero (by nlinarith [w.2.1, w.2.2]), sub_eq_zero, eq_comm, sq_eq_one_iff]

include hP₁ in
/-- The sweep meets the core and the segments over `Q` only at its end and in the extreme fibres
over `Q`. -/
theorem solidFlow_mem_coreSet_iff {Q : Set (ℝ × ℝ)} (hQ : Q ⊆ K) (b : B) (w : Icc (-1 : ℝ) 1)
    (τ : I) :
    S.solidFlow P b w τ ∈ coreSet P K Q ↔
      (τ : ℝ) = 1 ∨ (w : ℝ) = 1 ∧ S.flow b 1 ∈ Q := by
  rcases τ.2.2.eq_or_lt with hτ | hτ
  · simp only [hτ, true_or, iff_true]
    exact Or.inl ⟨(S.mem_core_iff _ _).2 (by simp [time, hτ]), by simp [solidFlow, hτ]⟩
  simp only [hτ.ne, false_or]
  constructor
  · intro h
    have hK : S.flow b (time w τ) ∈ K := h.elim (·.1) fun h => hQ h.1
    have ht : time w τ = 1 := Subtype.ext ((S.mem_core_iff _ _).1 hK)
    have hpos : 0 < √(P (S.flow b 1)) := Real.sqrt_pos.2 (hP₁ b 1 (by norm_num))
    have hw := (coe_time_eq_one_iff hτ).1 (congrArg Subtype.val ht)
    have hz : (S.solidFlow P b w τ).2 = (1 - (τ : ℝ)) * w * √(P (S.flow b 1)) := by
      rcases hw with e | e <;> simp [solidFlow, ht, e]
    have hq : (S.solidFlow P b w τ).1 = S.flow b 1 := congrArg (S.flow b) ht
    rcases hw with e | e
    · refine ⟨e, ?_⟩
      rcases h with ⟨-, h⟩ | ⟨h, -⟩
      · rw [hz, e, mul_one] at h
        exact absurd h (mul_pos (sub_pos.2 hτ) hpos).ne'
      · rwa [← hq]
    · exfalso
      rw [e] at hz
      rcases h with ⟨-, h⟩ | ⟨-, h, -⟩ <;> nlinarith [mul_pos (sub_pos.2 hτ) hpos]
  · rintro ⟨e, hq⟩
    have ht : time w τ = 1 := Subtype.ext ((coe_time_eq_one_iff hτ).2 (Or.inl e))
    have hP1 := hP₁ b 1 (by norm_num)
    refine Or.inr ⟨by simpa [solidFlow, ht] using hq, ?_, ?_⟩
    · simp only [solidFlow, ht, e]
      have : (0 : ℝ) ≤ 1 - τ := (sub_pos.2 hτ).le
      positivity
    · simp only [solidFlow, ht, e]
      simp only [mul_one, one_pow, sub_self, Real.sqrt_zero, mul_zero, zero_pow two_ne_zero,
        sub_zero, Real.sqrt_one, div_one]
      rw [mul_pow, Real.sq_sqrt hP1.le]
      exact mul_le_of_le_one_left hP1.le (pow_le_one₀ (sub_pos.2 hτ).le (by linarith [τ.2.1]))

include hP₁ in
/-- The surface point of the sweep is over `Q` on the upper sheet exactly in the extreme fibres
over `Q`. -/
theorem solidFlow_zero_mem_feetSet_iff {Q : Set (ℝ × ℝ)} (hQ : Q ⊆ K) (b : B)
    (w : Icc (-1 : ℝ) 1) :
    S.solidFlow P b w 0 ∈ feetSet P Q ↔ (w : ℝ) = 1 ∧ S.flow b 1 ∈ Q := by
  have h0 : ((0 : I) : ℝ) < 1 := by norm_num
  constructor
  · rintro ⟨hq, hz⟩
    have ht : time w 0 = 1 := Subtype.ext ((S.mem_core_iff _ _).1 (hQ hq))
    have hq' : (S.solidFlow P b w 0).1 = S.flow b 1 := congrArg (S.flow b) ht
    refine ⟨?_, hq' ▸ hq⟩
    rcases (coe_time_eq_one_iff h0).1 (congrArg Subtype.val ht) with e | e
    · exact e
    · rw [hq', S.snd_solidFlow_zero, ht, if_neg (by linarith), if_pos (by linarith)] at hz
      linarith [Real.sqrt_pos.2 (hP₁ b 1 (by norm_num))]
  · rintro ⟨e, hq⟩
    have ht : time w 0 = 1 := Subtype.ext ((coe_time_eq_one_iff h0).2 (Or.inl e))
    have hq' : (S.solidFlow P b w 0).1 = S.flow b 1 := congrArg (S.flow b) ht
    refine ⟨hq'.symm ▸ hq, ?_⟩
    rw [hq', S.snd_solidFlow_zero, ht, if_pos (by linarith)]

include hP hP₀ hP₁ in
/-- **The solid off the core and off the segments over `Q` is the product of its surface, less
the feet of these segments, and a half-open interval.** -/
theorem exists_homeomorph_solid_compl [CompactSpace B]
    {Q : Set (ℝ × ℝ)} (hQ : Q ⊆ K) :
    ∃ h : {p : solid P D // p.1 ∉ coreSet P K Q} ≃ₜ
        {p : solidSurface P D // p.1 ∉ feetSet P Q} × Ico (0 : ℝ) 1,
      ∀ x p, x.1.1 = p.1.1 → h x = (p, ⟨0, le_rfl, zero_lt_one⟩) := by
  have hcont := S.continuous_solidFlow hP hP₀
  have hgcont : Continuous fun x : B × Icc (-1 : ℝ) 1 => S.solidFlow P x.1 x.2 0 :=
    hcont.comp (continuous_id.prodMk continuous_const)
  let g : B × Icc (-1 : ℝ) 1 → solidSurface P D := fun x =>
    ⟨S.solidFlow P x.1 x.2 0, S.range_solidFlow_zero hP₀ hP₁ ▸ mem_range_self x⟩
  have hgsurj : Surjective g := fun ς => by
    obtain ⟨x, hx⟩ := (S.range_solidFlow_zero hP₀ hP₁).symm.subset ς.2
    exact ⟨x, Subtype.ext hx⟩
  have hg : Continuous g := hgcont.subtype_mk _
  have : CompactSpace (solidSurface P D) := ⟨by rw [← hgsurj.range_eq]; exact isCompact_range hg⟩
  let F : solidSurface P D × I → solid P D := fun y =>
    ⟨S.solidFlow P (surjInv hgsurj y.1).1 (surjInv hgsurj y.1).2 y.2,
      S.solidFlow_mem hP₀ hP₁ _ _ _⟩
  have hF : ∀ b w τ, (F (g (b, w), τ)).1 = S.solidFlow P b w τ := fun b w τ =>
    S.solidFlow_eq_of_zero hP₁ (congrArg Subtype.val (surjInv_eq hgsurj (g (b, w)))) τ
  have hFcont : Continuous F := by
    have hq : IsQuotientMap (Prod.map g (id : I → I)) :=
      (hg.prodMap continuous_id).isClosedMap.isQuotientMap (hg.prodMap continuous_id)
        (hgsurj.prodMap surjective_id)
    rw [hq.continuous_iff, Topology.IsEmbedding.subtypeVal.continuous_iff]
    exact hcont.congr fun x => (hF x.1.1 x.1.2 x.2).symm
  let A : Set (solid P D) := {p | p.1 ∈ coreSet P K Q}
  have hA : ∀ y, y ∈ F ⁻¹' A ↔ (y.2 : ℝ) = 1 ∨ y.1.1 ∈ feetSet P Q := fun y => by
    obtain ⟨⟨b, w⟩, hbw⟩ := hgsurj y.1
    have e : y = (g (b, w), y.2) := Prod.ext hbw.symm rfl
    rw [e]
    show (F _).1 ∈ coreSet P K Q ↔ _
    rw [hF, S.solidFlow_mem_coreSet_iff hP₁ hQ]
    exact or_congr Iff.rfl (S.solidFlow_zero_mem_feetSet_iff hP₁ hQ b w).symm
  have hinj : InjOn F (F ⁻¹' A)ᶜ := by
    rintro ⟨ς, τ⟩ hy ⟨ς', τ'⟩ hy' he
    obtain ⟨⟨b, w⟩, rfl⟩ := hgsurj ς
    obtain ⟨⟨b', w'⟩, rfl⟩ := hgsurj ς'
    have he' := congrArg Subtype.val he
    rw [hF, hF] at he'
    have hτ : 0 < 1 - (τ : ℝ) :=
      sub_pos.2 (lt_of_le_of_ne τ.2.2 fun e => hy ((hA _).2 (Or.inl e)))
    have hτ' : 0 < 1 - (τ' : ℝ) :=
      sub_pos.2 (lt_of_le_of_ne τ'.2.2 fun e => hy' ((hA _).2 (Or.inl e)))
    have hw : (0 : ℝ) ≤ 1 - (w : ℝ) ^ 2 := by nlinarith [w.2.1, w.2.2]
    have hw' : (0 : ℝ) ≤ 1 - (w' : ℝ) ^ 2 := by nlinarith [w'.2.1, w'.2.2]
    have hq : S.flow b (time w τ) = S.flow b' (time w' τ') := congrArg Prod.fst he'
    have ea : (1 - (τ : ℝ)) * √(1 - (w : ℝ) ^ 2) = (1 - (τ' : ℝ)) * √(1 - (w' : ℝ) ^ 2) := by
      by_cases h1 : (time w τ : ℝ) < 1
      · have e := congrArg Subtype.val (S.flow_inj _ _ _ _ h1 hq).2
        simpa [time] using e
      · have h1 := le_antisymm (time w τ).2.2 (not_lt.1 h1)
        have h2 := (S.mem_core_iff b' (time w' τ')).1 (hq ▸ (S.mem_core_iff _ _).2 h1)
        simp only [time, sub_eq_self] at h1 h2
        rw [h1, h2]
    have ew : (1 - (τ : ℝ)) * w = (1 - (τ' : ℝ)) * w' := by
      have e := congrArg Prod.snd he'
      simp only [solidFlow, ← hq, ← ea] at e
      by_cases h0 : ((1 - (τ : ℝ)) * √(1 - (w : ℝ) ^ 2)) ^ 2 = 1
      · have h0' : ((1 - (τ' : ℝ)) * √(1 - (w' : ℝ) ^ 2)) ^ 2 = 1 := ea ▸ h0
        rw [mul_pow, Real.sq_sqrt hw] at h0
        rw [mul_pow, Real.sq_sqrt hw'] at h0'
        have z0 : ((1 - (τ : ℝ)) * w) ^ 2 = 0 := by
          nlinarith [τ.2.1, sq_nonneg ((1 - (τ : ℝ)) * w)]
        have z0' : ((1 - (τ' : ℝ)) * w') ^ 2 = 0 := by
          nlinarith [τ'.2.1, sq_nonneg ((1 - (τ' : ℝ)) * w')]
        rw [sq_eq_zero_iff] at z0 z0'
        rw [z0, z0']
      · have hlt : ((1 - (τ : ℝ)) * √(1 - (w : ℝ) ^ 2)) ^ 2 < 1 := by
          refine lt_of_le_of_ne ?_ h0
          nlinarith [sq_height_le w τ, sq_nonneg ((1 - (τ : ℝ)) * w)]
        have htp : 0 < (time w τ : ℝ) := by
          show 0 < 1 - (1 - (τ : ℝ)) * √(1 - (w : ℝ) ^ 2)
          have := (sq_lt_one_iff_abs_lt_one _).1 hlt
          linarith [le_abs_self ((1 - (τ : ℝ)) * √(1 - (w : ℝ) ^ 2))]
        exact mul_right_cancel₀ (div_ne_zero (Real.sqrt_pos.2 (hP₁ b _ htp)).ne'
          (Real.sqrt_pos.2 (sub_pos.2 hlt)).ne') e
    have e1 : ∀ (t v : ℝ), 0 ≤ 1 - v ^ 2 → (t * √(1 - v ^ 2)) ^ 2 + (t * v) ^ 2 = t ^ 2 :=
      fun t v hv => by rw [mul_pow, Real.sq_sqrt hv]; ring
    have eτ : (τ : ℝ) = τ' := by
      have : (1 - (τ : ℝ)) ^ 2 = (1 - (τ' : ℝ)) ^ 2 := by
        have e2 := e1 (1 - (τ : ℝ)) _ hw
        have e3 := e1 (1 - (τ' : ℝ)) _ hw'
        rw [ea, ew] at e2
        linarith
      nlinarith
    obtain rfl : τ = τ' := Subtype.ext eτ
    obtain rfl : w = w' := Subtype.ext (mul_left_cancel₀ hτ.ne' ew)
    refine Prod.ext ?_ rfl
    by_cases h1 : (time w τ : ℝ) < 1
    · obtain ⟨rfl, -⟩ := S.flow_inj _ _ _ _ h1 hq
      rfl
    · have h1 := le_antisymm (time w τ).2.2 (not_lt.1 h1)
      simp only [time, sub_eq_self, mul_eq_zero, hτ.ne', false_or] at h1
      have ht : time w τ = time w 0 := Subtype.ext (by simp [time, h1])
      refine Subtype.ext (Prod.ext ?_ ?_)
      · show S.flow b (time w 0) = S.flow b' (time w 0)
        rwa [← ht]
      · show (S.solidFlow P b w 0).2 = (S.solidFlow P b' w 0).2
        simp only [solidFlow, ← ht, hq]
  obtain ⟨e₁, he₁⟩ := exists_homeomorph_compl_preimage hFcont A hinj fun p _ => by
    obtain ⟨b, w, τ, h⟩ := S.exists_solidFlow_eq hP₀ hP₁ p.2
    exact ⟨(g (b, w), τ), Subtype.ext ((hF b w τ).trans h)⟩
  let e₂ : ↥((F ⁻¹' A)ᶜ) ≃ₜ {p : solidSurface P D // p.1 ∉ feetSet P Q} × Ico (0 : ℝ) 1 :=
    { toFun := fun y => (⟨y.1.1, fun h => y.2 ((hA _).2 (Or.inr h))⟩,
        ⟨(y.1.2 : ℝ), y.1.2.2.1, lt_of_le_of_ne y.1.2.2.2 fun e => y.2 ((hA _).2 (Or.inl e))⟩)
      invFun := fun p => ⟨(p.1.1, ⟨p.2.1, p.2.2.1, p.2.2.2.le⟩), fun h =>
        ((hA _).1 h).elim p.2.2.2.ne p.1.2⟩
      left_inv := fun y => rfl
      right_inv := fun p => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨e₁.symm.trans e₂, fun x p hxp => ?_⟩
  let y : ↥((F ⁻¹' A)ᶜ) := ⟨(p.1, 0), fun h => ((hA _).1 h).elim (by norm_num) p.2⟩
  have hy : (F y.1).1 = p.1.1 := by
    obtain ⟨⟨b, w⟩, hbw⟩ := hgsurj p.1
    show (F (p.1, 0)).1 = _
    rw [← hbw, hF]
  have he : e₁.symm x = y := e₁.symm_apply_eq.2
    (Subtype.ext (Subtype.ext ((congrArg Subtype.val (he₁ y)).trans hy |>.trans hxp.symm).symm))
  show e₂ (e₁.symm _) = _
  rw [he]
  rfl

end PlanarSweep

end SkeinStructure.GraphBasis

end
