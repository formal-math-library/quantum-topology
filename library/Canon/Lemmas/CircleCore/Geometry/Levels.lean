/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Geometry.Pits
import Mathlib.Analysis.Convex.Deriv

/-!
# Conditions at the levels of a sheet with pits

At a level a surface may be prescribed, it may have passed, or it may have any convex rim.

## Main definitions

* `AdditionalLemmas.CircleCore.Agree P M A B`: heights that agree with `M` from `A` to `B`.
* `AdditionalLemmas.CircleCore.Level.window`: the surface is prescribed from `A` to `B`.
* `AdditionalLemmas.CircleCore.Level.passed`: the surface is below the level.
* `AdditionalLemmas.CircleCore.Level.rim`: the surface has a convex rim.
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {P : Set (ℝ × ℝ)} {M u : ℝ × ℝ → ℝ} {A B c : ℝ}

/-- The height `u` agrees over `P` with `M` from `A` to `B`, with its derivative. -/
structure Agree (P : Set (ℝ × ℝ)) (M : ℝ × ℝ → ℝ) (A B : ℝ) (u : ℝ × ℝ → ℝ) : Prop where
  eq : ∀ q ∈ P, M q ∈ Icc A B → u q = M q
  hasFDerivAt : ∀ q ∈ P, M q ∈ Icc A B → HasFDerivAt u (fderiv ℝ M q) q
  lt : ∀ q ∈ P, M q < A → u q < A
  gt : ∀ q ∈ P, B < M q → B < u q

theorem agree_self (hM : Differentiable ℝ M) : Agree P M A B M :=
  ⟨fun _ _ _ => rfl, fun q _ _ => (hM q).hasFDerivAt, fun _ _ => id, fun _ _ => id⟩

/-- Where the heights agree they have the same values. -/
theorem Agree.eq_iff (h : Agree P M A B u) {q : ℝ × ℝ} (hq : q ∈ P) {t : ℝ} (ht : t ∈ Icc A B) :
    u q = t ↔ M q = t := by
  rcases lt_or_ge (M q) A with h1 | h1
  · exact iff_of_false ((h.lt q hq h1).trans_le ht.1).ne (h1.trans_le ht.1).ne
  rcases lt_or_ge B (M q) with h2 | h2
  · exact iff_of_false (ht.2.trans_lt (h.gt q hq h2)).ne' (ht.2.trans_lt h2).ne'
  · rw [h.eq q hq ⟨h1, h2⟩]

/-- Heights that agree from `A` to `B` agree in between. -/
theorem Agree.mono (h : Agree P M A B u) {A' B' : ℝ} (hA : A ≤ A') (hAB : A' ≤ B') (hB : B' ≤ B) :
    Agree P M A' B' u := by
  refine ⟨fun q hq hM => h.eq q hq ⟨hA.trans hM.1, hM.2.trans hB⟩,
    fun q hq hM => h.hasFDerivAt q hq ⟨hA.trans hM.1, hM.2.trans hB⟩, fun q hq hM => ?_,
    fun q hq hM => ?_⟩
  · rcases lt_or_ge (M q) A with h1 | h1
    · exact (h.lt q hq h1).trans_le hA
    · exact (h.eq q hq ⟨h1, (hM.trans_le (hAB.trans hB)).le⟩).trans_lt hM
  · rcases lt_or_ge B (M q) with h1 | h1
    · exact hB.trans_lt (h.gt q hq h1)
    · exact hM.trans_eq (h.eq q hq ⟨((hA.trans hAB).trans_lt hM).le, h1⟩).symm

theorem Agree.subset (h : Agree P M A B u) {P' : Set (ℝ × ℝ)} (hP : P' ⊆ P) : Agree P' M A B u :=
  ⟨fun q hq => h.eq q (hP hq), fun q hq => h.hasFDerivAt q (hP hq), fun q hq => h.lt q (hP hq),
    fun q hq => h.gt q (hP hq)⟩

theorem Agree.trans {N : ℝ × ℝ → ℝ} (h : Agree P M A B N) (h' : Agree P N A B u) :
    Agree P M A B u := by
  refine ⟨fun q hq hM => ?_, fun q hq hM => ?_, fun q hq hM => h'.lt q hq (h.lt q hq hM),
    fun q hq hM => h'.gt q hq (h.gt q hq hM)⟩
  · exact (h'.eq q hq (h.eq q hq hM ▸ hM)).trans (h.eq q hq hM)
  · exact (h.hasFDerivAt q hq hM).fderiv ▸ h'.hasFDerivAt q hq (h.eq q hq hM ▸ hM)

/-- The heights that agree with a given one form a convex set. -/
theorem convex_agree : Convex ℝ {u | Agree P M A B u} := by
  intro u hu v hv a b ha hb hab
  refine ⟨fun q hq hM => ?_, fun q hq hM => ?_,
    fun q hq hM => convex_Iio A (hu.lt q hq hM) (hv.lt q hq hM) ha hb hab,
    fun q hq hM => convex_Ioi B (hu.gt q hq hM) (hv.gt q hq hM) ha hb hab⟩
  · change a * u q + b * v q = M q
    rw [hu.eq q hq hM, hv.eq q hq hM, ← add_mul, hab, one_mul]
  · have h := ((hu.hasFDerivAt q hq hM).const_smul a).add ((hv.hasFDerivAt q hq hM).const_smul b)
    rwa [← add_smul, hab, one_smul] at h

namespace Level

/-- **The surface is prescribed** from `A` to `B`, and so at the level `c`. -/
def window (P : Set (ℝ × ℝ)) (M : ℝ × ℝ → ℝ) (A B c : ℝ) (hA : A ≤ c) (hB : c + 1 ≤ B)
    (hM : ∀ q ∈ P, M q ∈ Icc c (c + 1) → ∃ v, fderiv ℝ M q v ≠ 0) : Level P where
  carrier := {c} ×ˢ {u | Agree P M A B u}
  convex := (convex_singleton c).prod convex_agree
  regular := by
    rintro ⟨c', u⟩ ⟨rfl, hu⟩ q hq hc
    change u q ∈ Icc c' (c' + 1) at hc
    have h1 : M q = u q := (Agree.eq_iff hu hq ⟨hA.trans hc.1, hc.2.trans hB⟩).1 rfl
    rw [← h1] at hc
    have h2 := hu.hasFDerivAt q hq ⟨hA.trans hc.1, hc.2.trans hB⟩
    exact h2.fderiv.symm ▸ hM q hq hc

/-- **The surface has passed** the level. -/
def passed (P : Set (ℝ × ℝ)) : Level P where
  carrier := {p | ∀ q ∈ P, p.2 q < p.1}
  convex p hp p' hp' a b ha hb hab q hq := by
    rcases ha.eq_or_lt with rfl | h
    · obtain rfl : b = 1 := by simpa using hab
      simpa using hp' q hq
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hp q hq) h)
        (mul_le_mul_of_nonneg_left (hp' q hq).le hb)
  regular p hp q hq hc := absurd (hp q hq) hc.1.not_gt

/-- A convex function is regular where it is not minimal. -/
theorem exists_fderiv_ne_zero_of_convexOn {v : ℝ × ℝ → ℝ} (hv : ConvexOn ℝ univ v) {q p : ℝ × ℝ}
    (hd : DifferentiableAt ℝ v q) (h : v p < v q) : ∃ w, fderiv ℝ v q w ≠ 0 := by
  have h1 : HasDerivAt (fun s : ℝ => v (q + s • (p - q))) (fderiv ℝ v q (p - q)) 0 := by
    have h2 := hd.hasFDerivAt.hasLineDerivAt (p - q)
    exact h2
  have h2 : ConvexOn ℝ univ fun s : ℝ => v (q + s • (p - q)) := by
    have := hv.comp_affineMap (AffineMap.lineMap q p)
    refine this.congr fun s _ => ?_
    simp [AffineMap.lineMap_apply, add_comm]
  have h3 := h2.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1) one_pos h1
  rw [slope_def_field] at h3
  simp only [one_smul, add_sub_cancel, zero_smul, add_zero, sub_zero, div_one] at h3
  exact ⟨p - q, (h3.trans_lt (sub_neg.2 h)).ne⟩

/-- **The surface has a convex rim**: it is below the level in `D` and above it in `T`; in `A` it is
a convex function that is below the level in `C`. -/
def rim {P D T A C : Set (ℝ × ℝ)} (hP : P ⊆ D ∪ T ∪ A) (hA : IsOpen A) (hC : C.Nonempty) :
    Level P where
  carrier := {c | (∀ q ∈ P ∩ D, c.2 q < c.1) ∧ (∀ q ∈ P ∩ T, c.1 + 1 < c.2 q) ∧
    ∃ v : ℝ × ℝ → ℝ, ConvexOn ℝ univ v ∧ Differentiable ℝ v ∧ (∀ q ∈ C, v q < c.1) ∧
      ∀ q ∈ A, c.2 q = v q}
  convex := by
    rintro c ⟨h1, h2, v, h3, h4, h5, h6⟩ c' ⟨h1', h2', v', h3', h4', h5', h6'⟩ a b ha hb hab
    have hlt {x x' y y' : ℝ} (h : x < y) (h' : x' < y') : a * x + b * x' < a * y + b * y' := by
      rcases ha.eq_or_lt with rfl | h0
      · obtain rfl : b = 1 := by simpa using hab
        simpa using h'
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h h0)
          (mul_le_mul_of_nonneg_left h'.le hb)
    refine ⟨fun q hq => hlt (h1 q hq) (h1' q hq), fun q hq => ?_, a • v + b • v',
      (h3.smul ha).add (h3'.smul hb), (h4.const_smul a).add (h4'.const_smul b),
      fun q hq => hlt (h5 q hq) (h5' q hq),
      fun q hq => congrArg₂ (a * · + b * ·) (h6 q hq) (h6' q hq)⟩
    have h := hlt (h2 q hq) (h2' q hq)
    change a * c.1 + b * c'.1 + 1 < a * c.2 q + b * c'.2 q
    linarith
  regular := by
    rintro c ⟨h1, h2, v, h3, h4, h5, h6⟩ q hq hc
    have hA' : q ∈ A := (hP hq).resolve_left fun h => h.elim
      (fun h => (h1 q ⟨hq, h⟩).not_ge hc.1) fun h => (h2 q ⟨hq, h⟩).not_ge hc.2
    have h7 : c.2 =ᶠ[𝓝 q] v := Filter.eventually_of_mem (hA.mem_nhds hA') h6
    obtain ⟨p, hp⟩ := hC
    rw [h7.fderiv_eq]
    exact exists_fderiv_ne_zero_of_convexOn h3 (h4 q)
      ((h5 p hp).trans_le (hc.1.trans_eq (h6 q hA')))

end Level

end AdditionalLemmas.CircleCore

end
