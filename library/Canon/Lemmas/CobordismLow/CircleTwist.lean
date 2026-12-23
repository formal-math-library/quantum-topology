import Canon.CobordismLow.Framed.TwoBordism
import Canon.Lemmas.CobordismLow.FramedDiffeo
import Canon.Lemmas.CobordismLow.Rotation
import Canon.Lemmas.CobordismLow.TwistedCylinder
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Twisted cells on the framed circle

The cylinder on the framed circle, with its frame turned by an angle which is zero far below and a
multiple of `2π` far above, is a framed 2-bordism from the circle to itself. Two of them with the
same angles at the ends are isomorphic-isotopic; one that turns a nonzero number of times is not
isomorphic-isotopic to the cylinder, although the surfaces are the same. They are built without the
cylinder and composition 2-bordisms, which are compared with them in `CircleTwistComposite`.

## Main definitions

* `CobordismLow.TwistedCylinder.fullTwist n`: the cell that turns `n` times.

## Main results

* `CobordismLow.TwistedCylinder.isEquivalent_twist`, `CobordismLow.TwistedCylinder.eq_zero_of_twist`
-/

open Set Topology Filter
open scoped ContDiff Real

noncomputable section

namespace CobordismLow.TwistedCylinder

open FramedSurface

variable {φ ψ : ℝ → ℝ} {m n : ℤ} {a b : ℝ}

/-- A whole number of turns gives back the coordinate frame. -/
theorem turnedFrame_eq_of_turns {q : SurfaceSpace} (h : φ q.1 = n * (2 * π)) :
    turnedFrame φ q = turnedFrame 0 q := by
  have hs : Real.sin (n * (2 * π)) = 0 := by simpa using Real.sin_add_int_mul_two_pi 0 n
  simp [turnedFrame, h, Real.cos_int_mul_two_pi, hs]

/-- The twisted cylinder is the cylinder where the angle is a whole number of turns. -/
theorem agreeOn_turned_straight (hφ : ContDiff ℝ ∞ φ) {U : Set SurfaceSpace}
    (h : ∀ q ∈ U, φ q.1 = n * (2 * π)) : AgreeOn U (turned φ hφ) straight := fun q hq ↦ by
  refine ⟨Iff.rfl, ?_⟩
  by_cases hc : q ∈ cylinderSet <;> simp [straight, turned, hc, turnedFrame_eq_of_turns (h q hq)]

/-- The circle cylinder with the frame turned by an angle `φ` which is zero below `a` and `n`
whole turns above `b`, as a 2-bordism. -/
def twist (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hlow : ∀ s < a, φ s = 0)
    (hhigh : ∀ s, b < s → φ s = n * (2 * π)) : FramedTwoBordism circle circle where
  toSurface := turned φ hφ
  isCompact_inter _ hK := isCompact_cylinder_inter hK
  exists_bottom := ⟨a, agreeOn_turned_straight hφ (n := 0) fun q hq ↦ by simp [hlow q.1 hq]⟩
  exists_top := ⟨b, agreeOn_turned_straight hφ fun q hq ↦ hhigh q.1 hq⟩
  exists_left := ⟨1, one_pos, agreeOn_before hφ⟩
  exists_right := ⟨3, agreeOn_after hφ⟩

/-- The cell of the circle whose frame turns `n` times. -/
def fullTwist (n : ℤ) : FramedTwoBordism circle circle :=
  twist (turns n) (contDiff_turns n) (fun _ h ↦ turns_of_le_zero (n := n) h.le)
    fun _ h ↦ turns_of_one_le (n := n) h.le

/-- Twisted cylinders whose angles agree outside an interval of heights are
isomorphic-isotopic. -/
theorem isEquivalent_turned (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (h : ∀ s, s < a ∨ b < s → φ s = ψ s) :
    FramedSurface.IsEquivalent (turned φ hφ) (turned ψ hψ) := by
  refine ⟨Icc a b ×ˢ Icc 0 4, isCompact_Icc.prod isCompact_Icc, id, id,
    ⟨mapsTo_id _, mapsTo_id _, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
    ⟨contDiffOn_id, contDiffOn_id⟩, ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩,
    fun τ ↦ turnedFrame fun s ↦ (1 - τ) * φ s + τ * ψ s, ⟨?_, fun τ ↦ ?_, fun τ p hp ↦
      isTangentFrame_turnedFrame hp _, fun τ p hp hpK ↦ ?_⟩, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hθ : Continuous fun x : ℝ × SurfaceSpace ↦ (1 - x.1) * φ x.2.1 + x.1 * ψ x.2.1 := by
      have := hφ.continuous
      have := hψ.continuous
      fun_prop
    have hr : Continuous fun x : ℝ × SurfaceSpace ↦ rotation x.2 := by
      unfold rotation
      fun_prop
    refine (continuous_pi fun i ↦ ?_).continuousOn
    fin_cases i <;> simp only [turnedFrame, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> fun_prop
  · exact (contDiff_turnedFrame ((contDiff_const.mul hφ).add (contDiff_const.mul hψ))).contDiffOn
  · have ht := time_mem_Icc hp
    have hs : p.1 < a ∨ b < p.1 := by
      by_contra hc
      simp only [not_or, not_lt] at hc
      exact hpK ⟨⟨hc.1, hc.2⟩, by simp only [heightTime]; linarith [ht.1],
        by simp only [heightTime]; linarith [ht.2]⟩
    simp [turned, show p ∈ cylinderSet from hp, turnedFrame, h _ hs, ← add_mul]
  · funext i
    show turnedFrame _ p i = fderivWithin ℝ id cylinderSet p ((turned φ hφ).frame p i)
    refine Eq.symm ((fderivWithin_apply_of_eventuallyEq_id (s := cylinderSet) EventuallyEq.rfl rfl
      ((turned φ hφ).frame_mem_span hp i)).trans ?_)
    simp [turned, show p ∈ cylinderSet from hp, turnedFrame]
  · simp [turned, show p ∈ cylinderSet from hp, turnedFrame]

/-- Twisted cells with the same numbers of turns are isomorphic-isotopic. -/
theorem isEquivalent_twist {a' b' : ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hlow : ∀ s < a, φ s = 0) (hhigh : ∀ s, b < s → φ s = n * (2 * π))
    (hlow' : ∀ s < a', ψ s = 0) (hhigh' : ∀ s, b' < s → ψ s = n * (2 * π)) :
    (twist φ hφ hlow hhigh).IsEquivalent (twist ψ hψ hlow' hhigh') :=
  isEquivalent_turned hφ hψ (a := min a a') (b := max b b') fun s hs ↦ hs.elim
    (fun h ↦ by rw [hlow _ (h.trans_le (min_le_left _ _)), hlow' _ (h.trans_le (min_le_right _ _))])
    fun h ↦ by
      rw [hhigh _ ((le_max_left _ _).trans_lt h), hhigh' _ ((le_max_right _ _).trans_lt h)]

/-- A twisted cell isomorphic-isotopic to the cylinder has no turns. -/
theorem eq_zero_of_twist (hφ : ContDiff ℝ ∞ φ) (hlow : ∀ s < a, φ s = 0)
    (hhigh : ∀ s, b < s → φ s = n * (2 * π))
    (h : FramedSurface.IsEquivalent (twist φ hφ hlow hhigh).toSurface circle.toSurface) :
    n = 0 := by
  obtain ⟨K, hK, f, g, hd⟩ := h
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨H, hH, h0, h1⟩ := hd.exists_isotopy
  set R' := max (max |R| |a|) |b| + 1
  have hR' : |R| < R' ∧ |a| < R' ∧ |b| < R' := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [R'] <;>
      linarith [le_max_left (max |R| |a|) |b|, le_max_right (max |R| |a|) |b|,
        le_max_left |R| |a|, le_max_right |R| |a|]
  have hpos : 0 < R' := (abs_nonneg R).trans_lt hR'.1
  have hout : ∀ p : SurfaceSpace, R' ≤ |p.1| → heightTime p ∉ K := fun p hp hpK ↦ by
    have := mem_closedBall_zero_iff.1 (hR hpK)
    have h2 : |p.1| ≤ R := (norm_fst_le (heightTime p)).trans this
    linarith [le_abs_self R]
  have hframe : ∀ (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ), ∀ p ∈ cylinderSet,
      (turned θ hθ).frame p = turnedFrame θ p := fun θ hθ p hp ↦ indicator_of_mem hp _
  have key := twistAngle_eq (g := g) hφ hpos hd.mapsTo hd.invOn.1 hd.contDiffOn
    (fun p hp hp' ↦ hd.eq_of_notMem hp (hout p hp')) hH.1 hH.2.2.1
    (fun τ p hp hp' ↦ (hH.2.2.2 τ p hp (hout p hp')).trans (hframe 0 contDiff_const p hp))
    (fun p hp i ↦ by
      refine (congrFun (h0 (f p) (hd.mapsTo hp)) i).trans ?_
      show fderivWithin ℝ f cylinderSet (g (f p)) ((turned φ hφ).frame (g (f p)) i) = _
      rw [hd.invOn.1 hp, hframe φ hφ p hp])
    fun p hp ↦ (h1 p hp).trans (hframe 0 contDiff_const p hp)
  rw [hlow _ (by linarith [neg_abs_le a, hR'.2.1]),
    hhigh _ (by linarith [le_abs_self b, hR'.2.2])] at key
  exact_mod_cast (mul_eq_zero.1 key.symm).resolve_right Real.two_pi_pos.ne'

end CobordismLow.TwistedCylinder
