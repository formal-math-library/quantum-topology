/-
Tests for the standard model of the unlink.
-/
import Canon.Knot.UnlinkModel
import Canon.Knot.Standard.Sanity
import Canon.Knot.SplitLink.Sanity
import Canon.Lemmas.Knot.TrivialLink
import Canon.Lemmas.Knot.SplitIsotopy

namespace Knot

namespace UnlinkModelSanity

open Real
open scoped Manifold ContDiff
open Standard.Sanity

/-! ### The circles of the model -/

/-- The unlink `U_n` is the trivial link `Knot.trivialLink n` of the library. -/
theorem unlinkModel_eq_trivialLink (n : ℕ) : unlinkModel n = trivialLink n := rfl

/-- The component `i` of `U_n` is the curve `t ↦ (i + cos t / 4, sin t / 4, 0)`. -/
theorem unlinkModel_apply (n : ℕ) (i : Fin n) (t : ℝ) :
    unlinkModel n i t = !₂[(i : ℝ) + cos t / 4, sin t / 4, 0] := rfl

/-- The component `i` of `U_n` starts at `(i + 1/4, 0, 0)` and after a quarter of a turn is at
`(i, 1/4, 0)`. -/
theorem unlinkModel_apply_pi_div_two (n : ℕ) (i : Fin n) :
    unlinkModel n i 0 = !₂[(i : ℝ) + 1 / 4, 0, 0] ∧
      unlinkModel n i (π / 2) = !₂[(i : ℝ), 1 / 4, 0] :=
  trivialLink_apply_pi_div_two n i

/-- **Each component is a round circle of the plane `z = 0`.**  The image of the component `i`
of `U_n` is the whole circle of radius `1/4` about the lattice point `(i, 0, 0)` in the plane
`z = 0`. -/
theorem range_unlinkModel (n : ℕ) (i : Fin n) :
    Set.range (unlinkModel n i) = {p | (p 0 - (i : ℝ)) ^ 2 + p 1 ^ 2 = 1 / 16 ∧ p 2 = 0} := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨?_, rfl⟩
    show ((i : ℝ) + cos t / 4 - (i : ℝ)) ^ 2 + (sin t / 4) ^ 2 = 1 / 16
    nlinarith [sin_sq_add_cos_sq t]
  · rintro ⟨h1, h2⟩
    obtain ⟨t, hc, hs⟩ := exists_cos_eq_sin_eq
      (x := 4 * (p 0 - (i : ℝ))) (y := 4 * p 1) (by nlinarith)
    refine ⟨t, ?_⟩
    ext j
    fin_cases j
    · show (i : ℝ) + cos t / 4 = p 0
      rw [hc]
      ring
    · show sin t / 4 = p 1
      rw [hs]
      ring
    · exact h2.symm

/-- **The circles have diameter `1/2`.**  Two opposite points of a component of `U_n` are at
distance `1/2`, and no two points of it are further apart. -/
theorem dist_unlinkModel (n : ℕ) (i : Fin n) (s t : ℝ) :
    dist (unlinkModel n i t) (unlinkModel n i (t + π)) = 1 / 2 ∧
      dist (unlinkModel n i s) (unlinkModel n i t) ≤ 1 / 2 := by
  have key : ∀ a b : ℝ, dist (unlinkModel n i a) (unlinkModel n i b) =
      √((cos a / 4 - cos b / 4) ^ 2 + (sin a / 4 - sin b / 4) ^ 2) := by
    intro a b
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
    congr 1
    simp only [Real.dist_eq, sq_abs]
    show ((i : ℝ) + cos a / 4 - ((i : ℝ) + cos b / 4)) ^ 2 + (sin a / 4 - sin b / 4) ^ 2
      + ((0 : ℝ) - 0) ^ 2 = _
    ring
  constructor
  · rw [key, cos_add_pi, sin_add_pi]
    have h : (cos t / 4 - -cos t / 4) ^ 2 + (sin t / 4 - -sin t / 4) ^ 2 = (1 / 2) ^ 2 := by
      nlinarith [sin_sq_add_cos_sq t]
    rw [h, sqrt_sq (by norm_num)]
  · rw [key]
    have h : (cos s / 4 - cos t / 4) ^ 2 + (sin s / 4 - sin t / 4) ^ 2 ≤ (1 / 2) ^ 2 := by
      nlinarith [sin_sq_add_cos_sq s, sin_sq_add_cos_sq t,
        sq_nonneg (cos s + cos t), sq_nonneg (sin s + sin t)]
    calc √((cos s / 4 - cos t / 4) ^ 2 + (sin s / 4 - sin t / 4) ^ 2)
        ≤ √((1 / 2 : ℝ) ^ 2) := sqrt_le_sqrt h
      _ = 1 / 2 := sqrt_sq (by norm_num)

/-- **Each circle is oriented as the boundary of its disc**: the vector from the centre to a
point of the circle, followed by the velocity there, is a positively oriented pair of directions
of the plane `z = 0`. -/
theorem unlinkModel_boundary_orientation (n : ℕ) (i : Fin n) (t : ℝ) :
    (unlinkModel n i t 0 - (i : ℝ)) * deriv (unlinkModel n i) t 1
      - unlinkModel n i t 1 * deriv (unlinkModel n i) t 0 = 1 / 16 :=
  trivialLink_boundary_orientation n i t

/-- **The discs are disjoint.**  No component of `U_n` meets the flat disc spanned by another
one. -/
theorem unlinkModel_not_mem_disc (n : ℕ) {i j : Fin n} (h : i ≠ j) (t : ℝ) :
    1 / 16 < (unlinkModel n j t 0 - (i : ℝ)) ^ 2 + unlinkModel n j t 1 ^ 2 :=
  trivialLink_not_mem_disc n h t

/-! ### Small numbers of components -/

/-- `U_0` is the empty link. -/
theorem carrier_unlinkModel_zero : (unlinkModel 0).carrier = ∅ :=
  Link.carrier_eq_empty _

/-- `U_1` is the unknot: the round circle of radius `1/4` about the origin, isotopic to the unit
circle `Knot.unknot`. -/
theorem unlinkModel_one :
    (∀ t, unlinkModel 1 0 t = (1 / 4 : ℝ) • unknot 0 t) ∧ (unlinkModel 1).IsotopicB unknot :=
  ⟨trivialLink_one_apply, trivialLink_one_isotopic_unknot⟩

/-- Every component of `U_n` is an unknot. -/
theorem isUnknot_component_unlinkModel (n : ℕ) (i : Fin n) :
    ((unlinkModel n).component i).IsUnknot :=
  isUnknot_component_trivialLink n i

/-- **`U_n` is split exactly when `n ≥ 2`.**  In particular the two circles of `U_2` can be
pulled apart. -/
theorem isSplitLink_unlinkModel_iff (n : ℕ) : (unlinkModel n).IsSplitLink ↔ 2 ≤ n :=
  (trivialLink_isotopic_unlink n).isSplitLink_iff.trans
    (SplitLinkSanity.isSplitLink_unlink_iff n)

/-- Any two circles of `U_n` have Gauss linking integral `0`. -/
theorem linkingIntegral_unlinkModel (n : ℕ) (i j : Fin n) :
    linkingIntegral (unlinkModel n i) (unlinkModel n j) = 0 :=
  linkingIntegral_trivialLink n i j

/-- **The Hopf link is not `U_2`**: it is not isotopic to the unlink with two components. -/
theorem hopfLink_not_isotopic_unlinkModel : ¬hopfLink.IsotopicB (unlinkModel 2) :=
  hopfLink_not_isotopic_trivialLink

/-! ### Sublinks, numbering and orientation -/

/-- The first `m` components of `U_n` form `U_m`. -/
theorem sublink_unlinkModel {m n : ℕ} (h : m ≤ n) :
    (unlinkModel n).sublink (Fin.castLEEmb h) = unlinkModel m :=
  sublink_trivialLink h

/-- **Every sublink of `U_n` with `m` components is `U_m`**, up to isotopy, in the order in which
its components are listed. -/
theorem sublink_unlinkModel_isotopic {m n : ℕ} (f : Fin m ↪ Fin n) :
    ((unlinkModel n).sublink f).IsotopicB (unlinkModel m) :=
  sublink_trivialLink_isotopic f

/-- Renumbering the components of `U_n` gives an isotopic link. -/
theorem reindex_unlinkModel_isotopic (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ((unlinkModel n).reindex σ).IsotopicB (unlinkModel n) :=
  reindex_trivialLink_isotopic n σ

/-- Reversing some components of `U_n` gives an isotopic link. -/
theorem reorient_unlinkModel_isotopic (n : ℕ) (ε : Fin n → Bool) :
    ((unlinkModel n).reorient ε).IsotopicB (unlinkModel n) :=
  reorient_trivialLink_isotopic n ε

/-- `U_n` is its own mirror image. -/
theorem mirror_unlinkModel (n : ℕ) : (unlinkModel n).mirror = unlinkModel n :=
  mirror_trivialLink n

/-- Any `n` unit circles of the plane `z = 0` centred on the `x`-axis and run counterclockwise
form a link isotopic to `U_n`. -/
theorem isotopic_unlinkModel_of_circles {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (c : Fin n → ℝ)
    (hL : ∀ i t, L i t = !₂[c i + cos t, sin t, 0]) : L.IsotopicB (unlinkModel n) :=
  isotopic_trivialLink_of_circles L c hL

end UnlinkModelSanity

end Knot
