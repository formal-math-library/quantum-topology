/-
The degrees of the Reeb chords between a knot and a point are Morse indices.
-/
import Canon.KnotContact.LinkChord
import Canon.Lemmas.Checks.KnotContact.MorseIndex

/-!
# The degrees of the chords of a knot and a point as Morse indices

The Reeb chords of the link of the unit conormal torus of a knot and the unit fibre sphere over a
point are the binormal chords of the knot and the point.  The degree of a nondegenerate chord that
ends on the torus is the Morse index of the corresponding critical point of the squared distance, in
the sense of `Manifold.morseIndexB`, and that of a chord from the torus to the sphere is one more
(Ekholm, Ng and Shende, *A complete knot invariant from contact homology*, Section 2).

## Main results

* `Checks.LinkChordIndex.deriv_deriv_halfSqDist`: the second derivative of the squared distance.
* `Checks.LinkChordIndex.degree_eq_morseIndex`: the degrees are Morse indices.
-/

open Module QuadraticMap
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Checks.LinkChordIndex

open KnotContact

variable (K : SpaceKnot) (p : Space)

/-- Half the squared distance to the point `p` along the knot. -/
def halfSqDist (s : ℝ) : ℝ :=
  ‖K 0 s - p‖ ^ 2 / 2

theorem contDiff_halfSqDist : ContDiff ℝ ∞ (halfSqDist K p) :=
  (((K.contDiff 0).sub contDiff_const).norm_sq ℝ).div_const 2

theorem hasDerivAt_halfSqDist (s : ℝ) :
    HasDerivAt (halfSqDist K p) ⟪K 0 s - p, deriv (K 0) s⟫ s := by
  have h := (((K.contDiff 0).differentiable (by simp) s).hasDerivAt.sub_const p).norm_sq.div_const 2
  exact h.congr_deriv (by ring)

/-- The second derivative of half the squared distance to the point. -/
theorem deriv_deriv_halfSqDist (s : ℝ) :
    deriv (deriv (halfSqDist K p)) s = footHessian K p (K 0 s) := by
  have h : deriv (halfSqDist K p) = fun s => ⟪K 0 s - p, deriv (K 0) s⟫ :=
    funext fun s => (hasDerivAt_halfSqDist K p s).deriv
  have h₁ := ((K.contDiff 0).differentiable (by simp) s).hasDerivAt.sub_const p
  have h₂ := ((contDiff_infty_iff_deriv.1 (K.contDiff 0)).2.differentiable (by simp) s).hasDerivAt
  rw [h, (h₁.inner ℝ h₂).deriv, footHessian, (deriv_parameter K s).1, (deriv_parameter K s).2,
    add_comm]

/-- The index of a smooth function of one variable is read from its second derivative. -/
theorem morseIndex_eq {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    Manifold.morseIndexB 𝓘(ℝ, ℝ) f s = if deriv (deriv f) s < 0 then 1 else 0 := by
  have h₁ := SecondDerivative.hasDerivAt_fderiv_apply (s := s) hf.contDiffAt (hasDerivAt_id s)
    (hasDerivAt_const s (1 : ℝ))
  have h₂ : fderiv ℝ (fderiv ℝ f) s 1 1 = deriv (deriv f) s := by
    rw [show deriv f = fun r => fderiv ℝ f (id r) 1 from rfl, h₁.deriv, map_zero, add_zero, id]
  have h₃ (u : ℝ) : LinearMap.BilinMap.toQuadraticMap (fderiv ℝ (fderiv ℝ f) s).toLinearMap₁₂ u =
      u ^ 2 * deriv (deriv f) s := by
    change fderiv ℝ (fderiv ℝ f) s u u = _
    rw [← h₂, ← mul_one u, ← smul_eq_mul, map_smul, map_smul, smul_apply]
    simp only [smul_eq_mul, mul_one]
    ring
  rw [Manifold.morseIndex_eq_sigNeg_fderiv]
  split_ifs with h₄
  · rw [Manifold.sigNeg_eq_finrank_of_neg fun u hu => ?_, finrank_self]
    rw [h₃]
    exact mul_neg_of_pos_of_neg (by positivity) h₄
  · exact Manifold.sigNeg_eq_zero_of_nonneg fun u => by
      rw [h₃]
      exact mul_nonneg (sq_nonneg u) (not_lt.1 h₄)

variable {K p}

/-- **The degrees of the chords.**  At nondegenerate chords the degree of a chord from the torus to
itself is the Morse index of half the squared distance on pairs of points of the knot, that of a
chord to the torus from the sphere over `p` is the Morse index of half the squared distance to `p`
along the knot, and that of a chord to the sphere from the torus is one more than this index. -/
theorem degree_eq_morseIndex (h : HasNondegenerateLinkChords K p) (c : LinkChord K p) :
    (∀ s t, c.IsPure → K 0 s = c.start.1 → K 0 t = c.finish.1 →
      c.degree = Manifold.morseIndexB 𝓘(ℝ, ℝ × ℝ) (fun x => ‖K 0 x.1 - K 0 x.2‖ ^ 2 / 2) (s, t)) ∧
    (∀ s, c.IsToKnot → K 0 s = c.finish.1 →
      c.degree = Manifold.morseIndexB 𝓘(ℝ, ℝ) (fun s => ‖K 0 s - p‖ ^ 2 / 2) s) ∧
    ∀ s, c.IsFromKnot → K 0 s = c.start.1 →
      c.degree = Manifold.morseIndexB 𝓘(ℝ, ℝ) (fun s => ‖K 0 s - p‖ ^ 2 / 2) s + 1 := by
  have hoff {x : Phase} (hx : x ∈ unitConormal K) : x ∉ unitFibre p := by
    obtain ⟨s, hs, -⟩ := hx
    exact fun hx' => h.notMem s (hs.trans hx'.1)
  have hindex {s : ℝ} {x : Phase} (hs : K 0 s = x.1) :
      Manifold.morseIndexB 𝓘(ℝ, ℝ) (fun s => ‖K 0 s - p‖ ^ 2 / 2) s =
        if footHessian K p x.1 < 0 then 1 else 0 := by
    rw [← hs, ← deriv_deriv_halfSqDist]
    exact morseIndex_eq (contDiff_halfSqDist K p) s
  refine ⟨fun s t hc hs ht => ?_, fun s hc hs => ?_, fun s hc hs => ?_⟩
  · rw [LinkChord.degree, dif_pos hc]
    exact ReebChordIndex.degree_eq_morseIndex _ (h.pure _) hs ht
  · rw [LinkChord.degree, dif_neg fun h => hoff h.1 hc.1, if_neg fun h => hoff h.1 hc.1, hindex hs]
  · rw [LinkChord.degree, dif_neg fun h => hoff h.2 hc.2, if_pos hc, hindex hs]
    split_ifs <;> rfl

end Checks.LinkChordIndex
