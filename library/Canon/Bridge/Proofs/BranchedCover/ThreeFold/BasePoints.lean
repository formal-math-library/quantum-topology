/-
Links turned so that each component has a single rightmost point.
-/
import Canon.Bridge.Proofs.BranchedCover.ThreeFold.RingedDiagram
import Canon.Other.Proofs.Lemmas.Knot.Move
import Canon.Other.Proofs.Lemmas.Knot.ProjectionCode
import Canon.Other.Proofs.Lemmas.Manifold.FullTwist
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Base points at the rightmost points

Almost every rotation about the vertical axis leaves on each component of a link in general
position exactly one point with the greatest first coordinate, and this is no double point.  The
greatest first coordinate is Lipschitz in the angle, and where it is differentiable it determines
the shadow of the point where it is attained.

## Main results

* `BranchedCover.exists_turned_link_with_base`
-/

open Function Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace BranchedCover

open Canon
open Canon.Link (planeCross)

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The rotation about the vertical axis through the angle `θ`, as an ambient isotopy. -/
def turnIsotopy (θ : ℝ) : AmbientIsotopy :=
  AmbientIsotopy.ofFlow (fun s x => rotateVertical (s * θ) x)
    (contDiff_euclidean.2 fun j => by fin_cases j <;> simp [uncurry] <;> fun_prop)
    (fun x => by simp) fun s t x => by rw [rotateVertical_rotateVertical, add_mul]

/-- A turned plane vector. -/
def turnVec (θ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ * v.1 - Real.sin θ * v.2, Real.sin θ * v.1 + Real.cos θ * v.2)

/-- Turning keeps cross products. -/
theorem planeCross_turnVec (θ : ℝ) (v w : ℝ × ℝ) :
    planeCross (turnVec θ v) (turnVec θ w) = planeCross v w := by
  simp only [planeCross, turnVec]
  linear_combination (v.1 * w.2 - v.2 * w.1) * Real.sin_sq_add_cos_sq θ

/-- Turning is injective. -/
theorem turnVec_injective (θ : ℝ) : Injective (turnVec θ) := fun v w h => by
  simp only [turnVec, Prod.mk.injEq] at h
  refine Prod.ext ?_ ?_
  · linear_combination Real.cos θ * h.1 + Real.sin θ * h.2 -
      (v.1 - w.1) * Real.sin_sq_add_cos_sq θ
  · linear_combination -Real.sin θ * h.1 + Real.cos θ * h.2 -
      (v.2 - w.2) * Real.sin_sq_add_cos_sq θ

/-- A function of period one takes the same value at the fractional part. -/
theorem apply_fract_of_periodic {X : Type*} {γ : ℝ → X} (hp : Periodic γ 1) (u : ℝ) :
    γ (Int.fract u) = γ u := by
  rw [← Int.self_sub_floor]
  simpa only [mul_one] using hp.sub_int_mul_eq (x := u) ⌊u⌋

/-- A nonzero plane vector is turned upright at countably many angles only. -/
theorem countable_turnVec_fst_eq_zero {v : ℝ × ℝ} (hv : v ≠ 0) :
    {θ | (turnVec θ v).1 = 0}.Countable := by
  set z : ℂ := ⟨v.1, v.2⟩ with hz
  have hz0 : z ≠ 0 := fun h => hv (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))
  refine (countable_range fun k : ℤ => (2 * (k : ℝ) + 1) * Real.pi / 2 - Complex.arg z).mono
    fun θ (hθ : _ = 0) => ?_
  have hc : Real.cos (θ + Complex.arg z) = 0 := by
    have h1 := Complex.norm_mul_cos_arg z
    have h2 := Complex.norm_mul_sin_arg z
    refine (mul_eq_zero.1 (?_ : ‖z‖ * _ = 0)).resolve_left (norm_ne_zero_iff.2 hz0)
    rw [Real.cos_add]
    simp only [turnVec] at hθ
    have e1 : z.re = v.1 := rfl
    have e2 : z.im = v.2 := rfl
    rw [e1] at h1
    rw [e2] at h2
    linear_combination hθ + Real.cos θ * h1 - Real.sin θ * h2
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 hc
  exact ⟨k, by simp only; linarith⟩

/-- At almost every angle a closed plane curve has only one point furthest to the right. -/
theorem ae_unique_rightmost {γ : ℝ → ℝ × ℝ} (hγ : Continuous γ) (hp : Periodic γ 1) :
    ∀ᵐ θ : ℝ, ∀ s t, (∀ u, (turnVec θ (γ u)).1 ≤ (turnVec θ (γ s)).1) →
      (∀ u, (turnVec θ (γ u)).1 ≤ (turnVec θ (γ t)).1) → γ s = γ t := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hγ.continuousOn
  have hB' : ∀ u, ‖γ u‖ ≤ B := fun u => by
    have := hB _ (show Int.fract u ∈ Icc (0 : ℝ) 1 from
      ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩)
    rwa [apply_fract_of_periodic hp] at this
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB' 0)
  have hmax : ∀ θ : ℝ, ∃ s, ∀ u, (turnVec θ (γ u)).1 ≤ (turnVec θ (γ s)).1 := fun θ => by
    have hc : Continuous fun u => (turnVec θ (γ u)).1 := by
      simp only [turnVec]; fun_prop
    obtain ⟨s, -, hs⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
      (nonempty_Icc.2 zero_le_one) hc.continuousOn
    refine ⟨s, fun u => ?_⟩
    have := hs (show Int.fract u ∈ Icc (0 : ℝ) 1 from
      ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩)
    simp only [mem_ofPred_eq] at this
    rwa [apply_fract_of_periodic hp] at this
  choose τ hτ using hmax
  set h : ℝ → ℝ := fun θ => (turnVec θ (γ (τ θ))).1 with hh
  have hlip : LipschitzWith (2 * B).toNNReal h := by
    refine LipschitzWith.of_le_add_mul _ fun θ θ' => ?_
    rw [Real.coe_toNNReal _ (by linarith)]
    have h1 := hτ θ' (τ θ)
    have hc := Real.abs_cos_sub_cos_le θ θ'
    have hs := Real.abs_sin_sub_sin_le θ θ'
    have hn1 : |(γ (τ θ)).1| ≤ B := (norm_fst_le (γ (τ θ))).trans (hB' _)
    have hn2 : |(γ (τ θ)).2| ≤ B := (norm_snd_le (γ (τ θ))).trans (hB' _)
    simp only [hh, turnVec, Real.dist_eq] at h1 ⊢
    have k1 : (Real.cos θ - Real.cos θ') * (γ (τ θ)).1 ≤ |θ - θ'| * B :=
      (le_abs_self _).trans ((abs_mul _ _).le.trans
        (mul_le_mul hc hn1 (abs_nonneg _) (abs_nonneg _)))
    have k2 : -((Real.sin θ - Real.sin θ') * (γ (τ θ)).2) ≤ |θ - θ'| * B :=
      (neg_le_abs _).trans ((abs_mul _ _).le.trans
        (mul_le_mul hs hn2 (abs_nonneg _) (abs_nonneg _)))
    nlinarith
  filter_upwards [hlip.ae_differentiableAt_real] with θ hd s t hs ht
  have key : ∀ r, (∀ u, (turnVec θ (γ u)).1 ≤ (turnVec θ (γ r)).1) →
      (turnVec θ (γ r)).1 = h θ ∧ (turnVec θ (γ r)).2 = -deriv h θ := fun r hr => by
    refine ⟨le_antisymm (hτ θ r) (hr _), ?_⟩
    set φ : ℝ → ℝ := fun η => (turnVec η (γ r)).1 with hφ
    have hφd : HasDerivAt φ (-(turnVec θ (γ r)).2) θ := by
      refine (((Real.hasDerivAt_cos θ).mul_const (γ r).1).sub
        ((Real.hasDerivAt_sin θ).mul_const (γ r).2)).congr_deriv ?_
      simp only [turnVec]; ring
    have hmin : IsLocalMin (fun η => h η - φ η) θ := by
      refine Eventually.of_forall fun η => ?_
      show h θ - φ θ ≤ h η - φ η
      have h1 := hτ η r
      have h2 := hr (τ θ)
      simp only [hh, hφ]
      linarith
    have := hmin.hasDerivAt_eq_zero (hd.hasDerivAt.sub hφd)
    linarith
  exact turnVec_injective θ (Prod.ext ((key s hs).1.trans (key t ht).1.symm)
    ((key s hs).2.trans (key t ht).2.symm))

/-- A rotation about the vertical axis keeps general position and gives each component of a
link one rightmost point, which is no double point. -/
theorem exists_turned_link_with_base {L : Canon.Link} (hL : L.IsGeneric) :
    ∃ θ : ℝ, ∃ _ : (L.move (turnIsotopy θ)).IsGeneric,
      ∃ base : Fin (L.move (turnIsotopy θ)).numComponents → ℝ,
        (∀ k t, (∀ j : ℤ, t ≠ base k + j) →
          (L.move (turnIsotopy θ)).curve k t 0 < (L.move (turnIsotopy θ)).curve k (base k) 0) ∧
        ∀ k, ¬(L.move (turnIsotopy θ)).IsDoublePoint (k, base k) := by
  have hdd : ∀ k t, DifferentiableAt ℝ (L.shadow k) t := fun k t =>
    (L.contDiff_shadow k).differentiable (by simp) t
  have hA : ∀ᵐ θ : ℝ, ∀ k, ∀ s t,
      (∀ u, (turnVec θ (L.shadow k u)).1 ≤ (turnVec θ (L.shadow k s)).1) →
      (∀ u, (turnVec θ (L.shadow k u)).1 ≤ (turnVec θ (L.shadow k t)).1) →
        L.shadow k s = L.shadow k t :=
    ae_all_iff.2 fun k => ae_unique_rightmost (L.contDiff_shadow k).continuous
      (L.shadow_periodic k)
  have hB : ∀ᵐ θ : ℝ, θ ∉ ⋃ r ∈ {p : Fin L.numComponents × ℝ | p.2 ∈ Ico (0 : ℝ) 1 ∧
      L.IsDoublePoint p}, {θ | (turnVec θ (deriv (L.shadow r.1) r.2)).1 = 0} :=
    (hL.finite_doublePoints.countable.biUnion fun r _ =>
      countable_turnVec_fst_eq_zero (hL.immersed r.1 r.2)).ae_notMem _
  obtain ⟨θ, hθA, hθB⟩ := (hA.and hB).exists
  set L' := L.move (turnIsotopy θ) with hL'
  have hsh : ∀ (k : Fin L'.numComponents) t, L'.shadow k t = turnVec θ (L.shadow k t) :=
    fun k t => by
      show (rotateVertical (1 * θ) (L.curve k t) 0, rotateVertical (1 * θ) (L.curve k t) 1) = _
      simp [turnVec, Canon.Link.shadow]
  have hder : ∀ (k : Fin L'.numComponents) t,
      deriv (L'.shadow k) t = turnVec θ (deriv (L.shadow k) t) := fun k t => by
    have h := (hdd k t).hasDerivAt
    have h1 : HasDerivAt (fun u => (L.shadow k u).1) (deriv (L.shadow k) t).1 t := h.fst
    have h2 : HasDerivAt (fun u => (L.shadow k u).2) (deriv (L.shadow k) t).2 t := h.snd
    refine (((((h1.const_mul (Real.cos θ)).sub (h2.const_mul (Real.sin θ)))).prodMk
      ((h1.const_mul (Real.sin θ)).add (h2.const_mul (Real.cos θ)))).congr_of_eventuallyEq
        (Eventually.of_forall fun u => ?_)).deriv
    rw [hsh]
    rfl
  have hgen : L'.IsGeneric := by
    refine ⟨fun k t h => ?_, fun p q r hp hq hr h₁ h₂ => ?_, fun p q hp hq hpq h => ?_⟩
    · rw [hder] at h
      exact hL.immersed k t (turnVec_injective θ (h.trans (by ext <;> simp [turnVec])))
    · rw [hsh, hsh] at h₁ h₂
      exact hL.double p q r hp hq hr (turnVec_injective θ h₁) (turnVec_injective θ h₂)
    · rw [hsh, hsh] at h
      rw [hder, hder, planeCross_turnVec]
      exact hL.transverse p q hp hq hpq (turnVec_injective θ h)
  have hmax : ∀ k, ∃ s, ∀ u, (L'.shadow k u).1 ≤ (L'.shadow k s).1 := fun k => by
    obtain ⟨s, -, hs⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
      (nonempty_Icc.2 zero_le_one) (L'.contDiff_shadow k).continuous.fst.continuousOn
    refine ⟨s, fun u => ?_⟩
    have := hs (show Int.fract u ∈ Icc (0 : ℝ) 1 from
      ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩)
    simp only [mem_ofPred_eq] at this
    rwa [← L'.shadow_eq_of_sameParam (L'.sameParam_fract' (k, u))] at this
  choose base hbase using hmax
  have hnd : ∀ k, ¬L'.IsDoublePoint (k, base k) := by
    rintro k ⟨q, hq, hne, he⟩
    have hfr := L'.sameParam_fract' (k, base k)
    refine hθB (mem_biUnion (x := (k, Int.fract (base k)))
      ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, q, hq, ?_, ?_⟩ ?_)
    · rintro ⟨h1, j, hj⟩
      refine hne ⟨h1, j + ⌊base k⌋, ?_⟩
      simp only [← Int.self_sub_floor] at hj ⊢
      push_cast
      linarith
    · refine turnVec_injective θ ?_
      rw [← hsh, ← hsh, ← L'.shadow_eq_of_sameParam hfr]
      exact he
    · show (turnVec θ (deriv (L.shadow k) (Int.fract (base k)))).1 = 0
      rw [← hder, ← L'.deriv_shadow_eq_of_sameParam hfr]
      have hd := ((L'.contDiff_shadow k).differentiable (by simp) (base k)).hasDerivAt.fst
      exact IsLocalMax.hasDerivAt_eq_zero (Eventually.of_forall fun u => hbase k u) hd
  refine ⟨θ, hgen, base, fun k t ht => (hbase k t).lt_of_ne fun he => ?_, hnd⟩
  have hs : L.shadow k t = L.shadow k (base k) :=
    hθA k t (base k) (fun u => by rw [← hsh, ← hsh]; exact (hbase k u).trans_eq he.symm)
      (fun u => by rw [← hsh, ← hsh]; exact hbase k u)
  refine hnd k ⟨(k, Int.fract t), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_, ?_⟩
  · rintro ⟨-, j, hj⟩
    refine ht (⌊t⌋ - j) ?_
    simp only [← Int.self_sub_floor] at hj
    push_cast
    linarith
  · rw [← L'.shadow_eq_of_sameParam (L'.sameParam_fract' (k, t))]
    simp only [hsh, hs]

end BranchedCover
