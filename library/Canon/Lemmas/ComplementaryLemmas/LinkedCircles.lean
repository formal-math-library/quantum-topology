/-
Three circles in Euclidean 3-space, any two of them linked: as an unoriented link they differ from
their mirror image.
-/
import Canon.Lemmas.Knot.BorromeanEllipses
import Canon.Lemmas.Knot.LinkingIntegral

/-!
# Three linked circles

An unoriented link with three components has no linking numbers of its own, but the product of its
three linking numbers is well defined: the reversal of a component changes two of the factors, and
a relabelling permutes them. The mirror image has the opposite product.

The circles `(cos t - 1/2, sin t, 0)`, `(0, cos t - 1/2, sin t)` and `(sin t, 0, cos t - 1/2)` in
the coordinate planes are pairwise linked, each pair being a Hopf link, so their product is not
zero and they are not equivalent to their mirror image.

## Main definitions and results

* `ComplementaryLemmas.LinkedCircles.triple`: the link of the three circles.
* `ComplementaryLemmas.LinkedCircles.linkingIntegral_triple`: the value `4π` of the linking integrals.
* `ComplementaryLemmas.LinkedCircles.linkingIntegral_mul_eq`: equivalent unoriented links with three
  components have the same product of linking integrals.
* `ComplementaryLemmas.LinkedCircles.not_unorientedEquivalent_mirror_triple`: the three circles and their
  mirror image are different unoriented links.
-/

open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas

namespace LinkedCircles

open Knot

/-- The unit circle in the plane of the coordinate axis `i` and the next one whose centre is the
point `-1/2` of the axis `i`. -/
def circle : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3)
  | 0, t => !₂[Real.cos t - 1 / 2, Real.sin t, 0]
  | 1, t => !₂[0, Real.cos t - 1 / 2, Real.sin t]
  | 2, t => !₂[Real.sin t, 0, Real.cos t - 1 / 2]

/-- Each of the three circles as an affine ellipse. -/
theorem circle_eq :
    circle 0 = affineEllipse ![-1 / 2, 0, 0] ![1, 0, 0] ![0, 1, 0] ∧
      circle 1 = affineEllipse ![0, -1 / 2, 0] ![0, 1, 0] ![0, 0, 1] ∧
      circle 2 = affineEllipse ![0, 0, -1 / 2] ![0, 0, 1] ![1, 0, 0] := by
  refine ⟨funext fun t => ?_, funext fun t => ?_, funext fun t => ?_⟩ <;>
    ext j <;> fin_cases j <;> simp [circle, affineEllipse] <;> ring

/-- Two of the circles meet only if some angles satisfy three equations that exclude each other. -/
theorem false_of_meet {x y : ℝ} (h1 : Real.sin x = 0) (h2 : Real.cos y = 1 / 2)
    (h3 : Real.sin y = Real.cos x - 1 / 2) : False := by
  have hx := Real.sin_sq_add_cos_sq x
  have hy := Real.sin_sq_add_cos_sq y
  rw [h1] at hx
  rw [h2, h3] at hy
  have hc : Real.cos x = 1 / 2 := by linarith
  rw [hc] at hx
  norm_num at hx

/-- Two different circles among the three are disjoint. -/
theorem circle_ne {i j : Fin 3} (hij : i ≠ j) (s t : ℝ) : circle i s ≠ circle j t := by
  intro h
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
  have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl hij
      | (simp [circle] at h0 h1 h2
         first
           | exact false_of_meet (x := s) (y := t) (by linarith) (by linarith) (by linarith)
           | exact false_of_meet (x := t) (y := s) (by linarith) (by linarith) (by linarith))

/-- Each of the three circles is smooth, has period `2π` and nowhere vanishing velocity, and is
injective modulo its period. -/
theorem circle_regular (i : Fin 3) :
    ContDiff ℝ ∞ (circle i) ∧ Function.Periodic (circle i) (2 * Real.pi) ∧
      (∀ t, deriv (circle i) t ≠ 0) ∧
      ∀ s t, circle i s = circle i t → ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨e0, e1, e2⟩ := circle_eq
  have key : ∀ a b c : Fin 3 → ℝ, (∀ x y : ℝ, (∀ j, x * b j + y * c j = 0) → x = 0 ∧ y = 0) →
      ∀ γ, γ = affineEllipse a b c → ContDiff ℝ ∞ γ ∧ Function.Periodic γ (2 * Real.pi) ∧
        (∀ t, deriv γ t ≠ 0) ∧ ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    rintro a b c h γ rfl
    exact ⟨contDiff_affineEllipse _ _ _, periodic_affineEllipse _ _ _,
      deriv_affineEllipse_ne_zero h, fun s t => affineEllipse_injective h⟩
  fin_cases i
  · exact key _ _ _ (fun x y h => ⟨by simpa using h 0, by simpa using h 1⟩) _ e0
  · exact key _ _ _ (fun x y h => ⟨by simpa using h 1, by simpa using h 2⟩) _ e1
  · exact key _ _ _ (fun x y h => ⟨by simpa using h 2, by simpa using h 0⟩) _ e2

/-- The link of the three circles. -/
def triple : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 3 :=
  Link.ofContDiff circle (fun i => (circle_regular i).1) (fun i => (circle_regular i).2.1)
    (fun i => (circle_regular i).2.2.1) fun i j s t h => by
      by_cases hij : i = j
      · subst hij
        exact ⟨rfl, (circle_regular i).2.2.2 s t h⟩
      · exact absurd h (circle_ne hij s t)

@[simp] theorem triple_apply (i : Fin 3) (t : ℝ) : triple i t = circle i t := rfl

/-- The first and the third circle form the Hopf link with its second component reversed. -/
theorem isotopic_sublink_triple :
    (triple.sublink ⟨![0, 2], by decide⟩).IsotopicB (hopfLink.reorient ![false, true]) := by
  let A : ℝ → Fin 2 → Fin 3 → ℝ := fun u => ![![-(1 - u) / 2, 0, 0], ![u, 0, -(1 - u) / 2]]
  let B : ℝ → Fin 2 → Fin 3 → ℝ := fun u => ![![1, 0, 0], ![u, 0, 1 - u]]
  let C : ℝ → Fin 2 → Fin 3 → ℝ := fun u => ![![0, 1, 0], ![1 - u, 0, -u]]
  have hind : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin 2, ∀ x y : ℝ,
      (∀ j, x * B u i j + y * C u i j = 0) → x = 0 ∧ y = 0 := by
    intro u _ i x y h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    fin_cases i
    · simp [B, C] at h0 h1
      exact ⟨h0, h1⟩
    · simp [B, C] at h0 h2
      have hd : 0 < u ^ 2 + (1 - u) ^ 2 := by nlinarith [sq_nonneg (2 * u - 1)]
      have hx : x * (u ^ 2 + (1 - u) ^ 2) = 0 := by linear_combination u * h0 + (1 - u) * h2
      have hy : y * (u ^ 2 + (1 - u) ^ 2) = 0 := by linear_combination (1 - u) * h0 - u * h2
      exact ⟨(mul_eq_zero.1 hx).resolve_right hd.ne', (mul_eq_zero.1 hy).resolve_right hd.ne'⟩
  have hsep : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t,
      affineEllipse (A u 0) (B u 0) (C u 0) s ≠ affineEllipse (A u 1) (B u 1) (C u 1) t := by
    intro u hu s t e
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) e
    have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) e
    simp only [affineEllipse_apply] at h0 h1 h2
    simp [A, B, C] at h0 h1 h2
    have hs := Real.sin_sq_add_cos_sq s
    have ht := Real.sin_sq_add_cos_sq t
    have hX : u * Real.cos t + (1 - u) * Real.sin t = Real.cos s - (1 + u) / 2 := by linarith
    have hZ : (1 - u) * Real.cos t - u * Real.sin t = (1 - u) / 2 := by linarith
    have hXZ : (Real.cos s - (1 + u) / 2) ^ 2 + ((1 - u) / 2) ^ 2 = u ^ 2 + (1 - u) ^ 2 := by
      rw [← hX, ← hZ]
      linear_combination (u ^ 2 + (1 - u) ^ 2) * ht
    have hc : (Real.cos s - 1) * (Real.cos s + 1) = 0 := by
      rw [h1] at hs
      linarith
    rcases mul_eq_zero.1 hc with hc | hc
    · rw [sub_eq_zero.1 hc] at hXZ
      nlinarith [sq_nonneg (3 * u - 1)]
    · rw [eq_neg_of_add_eq_zero_left hc] at hXZ
      nlinarith [hu.1, hu.2]
  refine Link.isotopic_of_curveFamily _ _
    (fun u i t => affineEllipse (A u i) (B u i) (C u i) t) ?_
    (fun u _ i => periodic_affineEllipse _ _ _)
    (fun u hu i t => deriv_affineEllipse_ne_zero (hind u hu i) t) ?_ ?_ ?_
  · intro i
    rw [contDiff_euclidean]
    intro j
    simp only [affineEllipse_apply]
    fin_cases i <;> fin_cases j <;> simp [A, B, C] <;> fun_prop
  · intro u hu i j s t h
    fin_cases i <;> fin_cases j
    · exact ⟨rfl, affineEllipse_injective (hind u hu 0) h⟩
    · exact absurd h (hsep u hu s t)
    · exact absurd h.symm (hsep u hu t s)
    · exact ⟨rfl, affineEllipse_injective (hind u hu 1) h⟩
  · intro i t
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, C, affineEllipse, circle, Link.sublink] <;> ring
  · intro i t
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, C, affineEllipse, Link.reorient, Link.flip, hopfLink, hopfCurve]

/-- The cyclic exchange of the coordinates, a linear map of determinant `1`, carries each of the
circles to the next one. -/
theorem isotopic_reindex_triple : (triple.reindex (finRotate 3)).IsotopicB triple := by
  have hdet : 0 < (!![0, 0, 1; 1, 0, 0; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ).det := by
    simp [Matrix.det_fin_three]
  refine Link.fixesIsotopyClasses_toLin_of_det_pos (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    hdet _ _ fun i t => ?_
  show circle (finRotate 3 i) t = Matrix.toLin _ _ _ (circle i t)
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.toLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, circle]

/-- The linking integral of any two of the circles is `4π`: their linking number is `1`. -/
theorem linkingIntegral_triple {i j : Fin 3} (hij : i ≠ j) :
    linkingIntegral (triple i) (triple j) = 4 * Real.pi := by
  have h02 : linkingIntegral (triple 0) (triple 2) = 4 * Real.pi := by
    have h := isotopic_sublink_triple.linkingIntegral_eq (i := 0) (j := 1) (by decide)
    rw [Link.linkingIntegral_reorient_of_ne _ (by decide), linkingIntegral_hopfLink (by decide),
      neg_neg] at h
    exact h
  have hrot : ∀ i j : Fin 3, i ≠ j → linkingIntegral (triple (finRotate 3 i))
      (triple (finRotate 3 j)) = linkingIntegral (triple i) (triple j) := fun i j hij =>
    isotopic_reindex_triple.linkingIntegral_eq hij
  have h10 : linkingIntegral (triple 1) (triple 0) = 4 * Real.pi :=
    (hrot 0 2 (by decide)).trans h02
  have h21 : linkingIntegral (triple 2) (triple 1) = 4 * Real.pi :=
    (hrot 1 0 (by decide)).trans h10
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact (triple.linkingIntegral_symm (by decide)).trans h10
  · exact h02
  · exact h10
  · exact absurd rfl hij
  · exact (triple.linkingIntegral_symm (by decide)).trans h21
  · exact (triple.linkingIntegral_symm (by decide)).trans h02
  · exact h21
  · exact absurd rfl hij

/-- Links with three components that are equivalent as unoriented links have the same product of
linking integrals: the reversal of a component changes the sign of two of the factors. -/
theorem linkingIntegral_mul_eq
    {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 3}
    (h : L.UnorientedEquivalent L') :
    linkingIntegral (L 0) (L 1) * linkingIntegral (L 1) (L 2) * linkingIntegral (L 2) (L 0) =
      linkingIntegral (L' 0) (L' 1) * linkingIntegral (L' 1) (L' 2) *
        linkingIntegral (L' 2) (L' 0) := by
  obtain ⟨σ, ε, hσ⟩ := h
  have key : ∀ i j : Fin 3, i ≠ j → linkingIntegral (L' i) (L' j) =
      (bif ε i then -1 else 1) * (bif ε j then -1 else 1) *
        linkingIntegral (L (σ i)) (L (σ j)) := fun i j hij => by
    rw [← hσ.linkingIntegral_eq hij, Link.linkingIntegral_reorient, Link.linkingIntegral_reindex]
  have hperm : ∀ a b c : Fin 3, a ≠ b → b ≠ c → c ≠ a →
      linkingIntegral (L a) (L b) * linkingIntegral (L b) (L c) * linkingIntegral (L c) (L a) =
        linkingIntegral (L 0) (L 1) * linkingIntegral (L 1) (L 2) *
          linkingIntegral (L 2) (L 0) := by
    have h10 := L.linkingIntegral_symm (i := 1) (j := 0) (by decide)
    have h21 := L.linkingIntegral_symm (i := 2) (j := 1) (by decide)
    have h02 := L.linkingIntegral_symm (i := 0) (j := 2) (by decide)
    intro a b c hab hbc hca
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first
        | exact absurd rfl hab
        | exact absurd rfl hbc
        | exact absurd rfl hca
        | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h10, h21, h02] <;> ring)
  rw [key 0 1 (by decide), key 1 2 (by decide), key 2 0 (by decide),
    ← hperm (σ 0) (σ 1) (σ 2) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
      (σ.injective.ne (by decide))]
  cases ε 0 <;> cases ε 1 <;> cases ε 2 <;> simp

/-- The three linked circles and their mirror image are not equivalent, even as unoriented links:
the product of the linking integrals is positive for one and negative for the other. -/
theorem not_unorientedEquivalent_mirror_triple : ¬ triple.UnorientedEquivalent triple.mirror := by
  intro h
  have h1 := linkingIntegral_mul_eq h
  simp only [Link.linkingIntegral_mirror] at h1
  rw [linkingIntegral_triple (i := 0) (j := 1) (by decide),
    linkingIntegral_triple (i := 1) (j := 2) (by decide),
    linkingIntegral_triple (i := 2) (j := 0) (by decide)] at h1
  have hpi : 0 < 4 * Real.pi * (4 * Real.pi) * (4 * Real.pi) := by positivity
  linarith

end LinkedCircles

end ComplementaryLemmas
