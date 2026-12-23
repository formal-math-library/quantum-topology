/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Checks.TangleFamilyIsotopy
import Canon.Lemmas.Tangle.FramedIsotopy

/-!
# Fixed-end isotopy is isotopy of the box

`TangleB.FixedEndIsotopic` and `FramedTangleB.FixedEndIsotopic` move the tangle and hold its end
points.  One can also move the whole box and hold its boundary, so that the tangle is carried along.
For every tangle and every framed tangle both ways give the same relation, also when an arc leaves a
face of the box tangentially.

## Main results

* `TangleB.fixedEndIsotopic_iff_exists_boxIsotopy`
* `FramedTangleB.fixedEndIsotopic_iff_exists_framedBoxIsotopy`

## See more

* S. Chmutov, S. Duzhin, J. Mostovoy, *Introduction to Vassiliev knot invariants*, §1.7.1, §1.8.2
-/

open Set Checks.TangleBoxIsotopy

namespace TangleB

variable {a c : ℕ}

/-- **Fixed-end isotopy is isotopy of the box.**  Two tangles are fixed-end isotopic exactly when an
isotopy of the box that fixes its boundary transforms the first into the second: homeomorphisms
`H u` of space that depend continuously on `u`, start at the identity, map the box `B` onto itself,
fix its boundary pointwise, and carry the first tangle through tangles `F u` to the second. -/
theorem fixedEndIsotopic_iff_exists_boxIsotopy (T T' : TangleB a c) {B : Set (ℝ × ℝ × ℝ)}
    (hB : B = Icc 0 T.width ×ˢ Icc (-1) 1 ×ˢ Icc 0 T.height) :
    T.FixedEndIsotopic T' ↔ ∃ (H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (F : ℝ → TangleB a c),
      Continuous (fun p : ℝ × ℝ × ℝ × ℝ => H p.1 p.2) ∧ H 0 = id ∧
      (∀ u, IsHomeomorph (H u) ∧ H u '' B = B ∧ ∀ x ∈ frontier B, H u x = x) ∧
      IsSmoothFamily F ∧ F 0 = T ∧ (F 1).IsReparam T' ∧
      ∀ u, (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (F u).arc i t = H u (T.arc i t)) ∧
        ∀ j t, (F u).circle j t = H u (T.circle j t) := by
  subst hB
  refine ⟨fun ⟨F, hF, hE, h0, h1⟩ => ?_, fun ⟨H, F, _, _, hH, hF, hF0, hF1, hFH⟩ => ?_⟩
  · obtain ⟨G, hG, rfl, hG1, hGE⟩ := (isSmoothFamily_const T).exists_concat hF h0
    obtain ⟨H, θ, hH, hθ, hθ0, hθ1, hFH⟩ := exists_isContinuousIsotopyRel_of_isSmoothFamily hG
      (hGE (hasFixedEnds_const _) hE)
    refine ⟨H, fun u => G (θ u), hH.1, funext hH.2.1, hH.2.2, hG.comp hθ, congrArg G hθ0, ?_, hFH⟩
    beta_reduce
    rw [hθ1]
    exact hG1.trans h1
  · subst hF0
    exact ⟨F, hF, hasFixedEnds_of_forall_eq hH fun u => (hFH u).1, .refl _, hF1⟩

end TangleB

namespace FramedTangleB

variable {a c : ℕ}

/-- **Fixed-end isotopy of framed tangles is isotopy of the box.**  Two framed tangles are fixed-end
isotopic exactly when an isotopy of the box that fixes its boundary transforms the first into the
second: homeomorphisms `H u` of space that depend continuously on `u`, start at the identity, map
the box `B` onto itself, fix its boundary pointwise, and carry the first framed tangle to the second
through framed tangles `F u`, whose framings move smoothly with them. -/
theorem fixedEndIsotopic_iff_exists_framedBoxIsotopy (T T' : FramedTangleB a c)
    {B : Set (ℝ × ℝ × ℝ)} (hB : B = Icc 0 T.width ×ˢ Icc (-1) 1 ×ˢ Icc 0 T.height) :
    T.FixedEndIsotopic T' ↔ ∃ (H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (F : ℝ → FramedTangleB a c),
      Continuous (fun p : ℝ × ℝ × ℝ × ℝ => H p.1 p.2) ∧ H 0 = id ∧
      (∀ u, IsHomeomorph (H u) ∧ H u '' B = B ∧ ∀ x ∈ frontier B, H u x = x) ∧
      IsSmoothFamily F ∧ F 0 = T ∧ (F 1).IsReparam T' ∧
      ∀ u, (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (F u).arc i t = H u (T.arc i t)) ∧
        ∀ j t, (F u).circle j t = H u (T.circle j t) := by
  subst hB
  refine ⟨fun ⟨F, hF, hE, h0, h1⟩ => ?_, fun ⟨H, F, _, _, hH, hF, hF0, hF1, hFH⟩ => ?_⟩
  · obtain ⟨G, hG, rfl, hG1, hGE⟩ := (isSmoothFamily_const T).exists_concat hF h0
    obtain ⟨H, θ, hH, hθ, hθ0, hθ1, hFH⟩ := exists_isContinuousIsotopyRel_of_isSmoothFamily hG.1
      (hGE (TangleB.hasFixedEnds_const _) hE)
    refine ⟨H, fun u => G (θ u), hH.1, funext hH.2.1, hH.2.2, hG.comp hθ, congrArg G hθ0, ?_, hFH⟩
    beta_reduce
    rw [hθ1]
    exact hG1.trans h1
  · subst hF0
    exact ⟨F, hF, hasFixedEnds_of_forall_eq hH fun u => (hFH u).1, .refl _, hF1⟩

end FramedTangleB
