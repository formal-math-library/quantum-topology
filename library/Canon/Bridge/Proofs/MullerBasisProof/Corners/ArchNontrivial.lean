/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.Corners.Recognition.LiftedDisc
import Canon.Bridge.Proofs.MullerBasisProof.Normal.MemberDiagram
import Canon.Lemmas.Skein.MullerBasisProof.Corners.CornerCurve

/-!
# The standard curve of a corner chart is not trivial

In a glued space of ideal triangles the standard curve of a chart at a puncture is homotopic
with fixed ends to a path around the fan of a cusp, and no such path is homotopic into a boundary
side: around a fan of one corner it joins two different sides, and around a longer fan its word
of crossings is not `1`.  So the curve cuts off no half-disc.

## Main statements

* `Surface.IdealRealization.IsFanPath.not_homotopic_sideSet`: no path around a fan runs, up to
  homotopy, in one boundary side.
* `Skein.IsCornerChart.not_isTrivialArc_arch`: the standard curve is not trivial.
-/

universe u v

open scoped Manifold ContDiff unitInterval
open Set Skein Skein.PuncturedHalfPlane

noncomputable section

namespace Surface.IdealRealization

variable {F : Type u} {E : Type v} {side : F → Fin 3 → E} [Finite F]
  [hs : Fact (SideLeTwo side)]

/-- **A path around a fan is not homotopic with fixed ends into a boundary side.** -/
theorem IsFanPath.not_homotopic_sideSet (hsurj : ∀ e : E, ∃ f k, side f k = e)
    {c₀ : (F ⊕ F) × Fin 3} {n : ℕ} {a : ℕ → F} {k : ℕ → Fin 3}
    (h : IsBoundaryFan hs.out c₀ n a k) {z₀ z₁ : IdealRealization side} {q ρ : Path z₀ z₁}
    (hq : IsFanPath side n a k q.extend) (B : BoundarySide side)
    (hρ : ∀ s, ρ s ∈ ClosurePattern.sideSet B) : ¬ q.Homotopic ρ := by
  rintro ⟨H⟩
  have : Nonempty F := ⟨a 0⟩
  obtain ⟨w, hwc, hw0, hwe⟩ := exists_lift_sideSet hsurj B.2 ρ hρ
  obtain ⟨t, x, hx, hlt, hx0, hx1⟩ := id hq
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e0 : mk side B.1.1 (w 0) = mk side (a 0) (x 0 0) := by
    rw [← hwe 0 hI0, ρ.extend_zero, ← q.extend_zero]
    exact hx.eq_mk 0 (Nat.zero_le _) 0 ⟨hx.start.le, (hx.time_mem (i := 0 + 1) (by omega)).1⟩
  have e1 : mk side B.1.1 (w 1) = mk side (a (n - 1)) (x (n - 1) 1) := by
    rw [← hwe 1 hI1, ρ.extend_one, ← q.extend_one]
    exact hx.eq_mk (n - 1) le_rfl 1
      ⟨(hx.time_mem (i := n - 1) (by omega)).2, hx.finish.ge⟩
  obtain ⟨ha0, hxw0⟩ := eq_of_mk_eq_mk_of_isBoundarySide hs.out (hw0 0 hI0) B.2 e0
  obtain ⟨ha1, hxw1⟩ := eq_of_mk_eq_mk_of_isBoundarySide hs.out (hw0 1 hI1) B.2 e1
  rcases Nat.lt_or_ge n 2 with hn | hn
  · -- one corner: the two ends lie on different sides
    obtain rfl : n = 1 := by have := h.pos; omega
    rw [Nat.sub_self] at hxw1 hx1
    rw [hxw0] at hx0
    rw [hxw1] at hx1
    have h0 : B.1.2 = k 0 := side_unique (w 0).2 (hw0 0 hI0) hx0
    have h1 : B.1.2 = k 0 + 2 :=
      side_unique (w 1).2 (hw0 1 hI1) (by rwa [add_two_add_two])
    exact absurd (h0.symm.trans h1) (by generalize k 0 = i; fin_cases i <;> decide)
  · -- more corners: the word of crossings is not `1`
    have hρchain : IsCrossingChain side ρ.extend 0 (fun i => (i : ℝ)) (fun _ => B.1.1)
        (fun _ => 0) (fun _ => w) :=
      ⟨Nat.cast_zero, by simp, fun i hi => by simp, fun i hi => by
          obtain rfl : i = 0 := Nat.le_zero.1 hi
          simpa using hwc,
        fun i hi s hs' => by
          obtain rfl : i = 0 := Nat.le_zero.1 hi
          exact hwe s (by simpa using hs'),
        fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => absurd hi (Nat.not_lt_zero i),
        fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    have hword := hx.mk_word_eq_of_homotopicRel hs.out hρchain ⟨ha0.symm, hxw0.symm⟩
      ⟨ha1.symm, hxw1.symm⟩ (c := q.toContinuousMap) (c' := ρ.toContinuousMap)
      (fun s => (q.extend_apply s.2).symm) (fun s => (ρ.extend_apply s.2).symm) ⟨H⟩
    exact (fanWord_ne_one h hn hq).1 (hword.trans rfl)

end Surface.IdealRealization

namespace Skein

open Surface Surface.IdealRealization

variable {F : Type u} {E : Type v} {side : F → Fin 3 → E} [Finite F] [Nonempty F]
  [hs : Fact (Surface.SideLeTwo side)]

/-- **The standard curve of a corner chart is not trivial.** -/
theorem IsCornerChart.not_isTrivialArc_arch (hsurj : ∀ e : E, ∃ f k, side f k = e)
    {ψ : EuclideanHalfSpace 2 → IdealRealization side} (hψ : IsCornerChart (𝓡∂ 2) ψ) :
    ¬ IsTrivialArc (𝓡∂ 2) ((fun t => ψ (arch (fun t => 2 * t - 1) t)) '' Icc 0 1) := by
  intro htriv
  set g : ℝ → IdealRealization side := fun t => ψ (arch (fun t => 2 * t - 1) t) with hg
  have hgc : ContinuousOn g (Icc 0 1) :=
    hψ.1.comp (VerticalArcTangle.contMDiffOn_curve isTangleParam_returnArc).continuousOn
      fun t _ => arch_ne_zero t
  have hgb : ∀ t ∈ Icc (0 : ℝ) 1,
      g t ∈ (𝓡∂ 2).boundary (IdealRealization side) ↔ t = 0 ∨ t = 1 := by
    intro t ht
    rw [hψ.2.2 _ (arch_ne_zero t), arch_val_zero,
      max_eq_left (mul_nonneg ht.1 (by linarith [ht.2])), mul_eq_zero, sub_eq_zero]
    exact or_congr Iff.rfl eq_comm
  obtain ⟨p, ρ, B, hp, hpρ, hρ⟩ :=
    ClosurePattern.exists_homotopic_sideSet_of_isTrivialArc hsurj hgc hgb htriv
  obtain ⟨f, i, n, a, k, τ, -, -, hfan, hτ, hcurve⟩ := exists_fanPath_of_isCornerChart hsurj hψ
  rcases hτ with rfl | rfl
  · obtain ⟨q, hq, hpq⟩ := hcurve p fun t => hp t
    exact hq.not_homotopic_sideSet hsurj hfan B hρ (hpq.symm.trans hpρ)
  · obtain ⟨q, hq, hpq⟩ := hcurve p.symm fun t => by
      rw [Path.symm_apply, Function.comp_apply, hp]
      rfl
    exact hq.not_homotopic_sideSet hsurj hfan B (ρ := ρ.symm) (fun s => hρ _)
      (hpq.symm.trans hpρ.symm₂)

end Skein
