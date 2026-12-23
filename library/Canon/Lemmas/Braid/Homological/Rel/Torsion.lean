import Canon.Lemmas.Braid.Homological.Rel.BadSet
import Canon.Lemmas.Braid.Homological.Rel.DeckModule
import Canon.Lemmas.Braid.Homological.Rel.Flows
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# The homology of the ends of the Lawrence–Krammer cover is torsion

Let `P` be a finite set of marked points of the open unit disc.  The neighbourhood
`Braid.PairConfig.badSet P r δ` of the ends of the configuration space of pairs of points of the
punctured disc is the union of three kinds of open pieces: the pairs with exactly one point
within `δ` of a marked point, the pairs with both points within `2 δ` of a marked point, and
the pairs of points within `δ` of each other whose midpoint is away from the marked points.  For
a small radius `δ`, a circle acts on each piece and on each intersection of pieces, and the
orbits lift to paths in the cover from a point to its image under one of the covering
transformations `q`, `q² t²`, `t` (`Canon.Lemmas.Braid.Homological.Rel.Flows`).  Hence the
element `(q - 1) (q² t² - 1) (t - 1)` of the group ring kills the homology of the part of the
cover above each piece and each intersection, and by the Mayer–Vietoris sequence a power of it
kills the homology of the part of the cover above the whole neighbourhood of the ends.

## Main definitions and results

* `Braid.LKCover.thinKiller R`: the element `(q - 1) (q² t² - 1) (t - 1)` of the group ring; its
  powers are not zero over a domain (`Braid.LKCover.thinKiller_pow_ne_zero`).
* `Braid.LKCover.isKilledBy_over_badSet`: the power `2 ^ (P.card + 2)` of this element kills the
  homology, with any coefficients, of the part of the cover above `badSet P r δ`, for a small
  radius `δ` and a radius `r` such that the discs of radius `2 δ` about the marked points lie in
  the disc of radius `r`.
* `Braid.LKCover.smul_subHomology_badSet_eq_zero`: the same for the module
  `Braid.LKCover.subHomology` over the integral group ring.
* `Braid.LKCover.exists_smul_subHomology_badSet_eq_zero`: if the marked points lie in the open
  disc of radius `r`, one nonzero element of the group ring kills the homology of the part of
  the cover above `badSet P r δ` for all sufficiently small `δ`.
-/

open Real SingularHomology

universe v t

namespace Braid

namespace LKCover

variable {P : Finset (Metric.ball (0 : ℂ) 1)}

/-! ### The three kinds of pieces, as conditions on a pair of points -/

/-- One of the points `a`, `b` is at distance less than `δ` from `p`, the other at distance more
than `δ`. -/
def IsNearOne (p : ℂ) (δ : ℝ) (a b : ℂ) : Prop :=
  (‖a - p‖ < δ ∧ δ < ‖b - p‖) ∨ (‖b - p‖ < δ ∧ δ < ‖a - p‖)

/-- Both points `a`, `b` are at distance less than `2 δ` from `p`. -/
def IsNearBoth (p : ℂ) (δ : ℝ) (a b : ℂ) : Prop :=
  ‖a - p‖ < 2 * δ ∧ ‖b - p‖ < 2 * δ

variable (P) in
/-- The points `a`, `b` are at distance less than `δ` from each other, and their midpoint is at
distance more than `3 δ / 2` from every marked point and at distance less than `r` from the
origin. -/
def IsNearDiag (r δ : ℝ) (a b : ℂ) : Prop :=
  ‖a - b‖ < δ ∧ (∀ p ∈ P, 3 * δ / 2 < ‖(a + b) / 2 - (p : ℂ)‖) ∧ ‖(a + b) / 2‖ < r

/-- The condition `IsNearOne` is symmetric in the two points. -/
theorem IsNearOne.symm {p : ℂ} {δ : ℝ} {a b : ℂ} (h : IsNearOne p δ a b) : IsNearOne p δ b a :=
  Or.symm h

/-- The condition `IsNearBoth` is symmetric in the two points. -/
theorem IsNearBoth.symm {p : ℂ} {δ : ℝ} {a b : ℂ} (h : IsNearBoth p δ a b) :
    IsNearBoth p δ b a :=
  ⟨h.2, h.1⟩

/-- The condition `IsNearDiag` is symmetric in the two points. -/
theorem IsNearDiag.symm {r δ : ℝ} {a b : ℂ} (h : IsNearDiag P r δ a b) :
    IsNearDiag P r δ b a := by
  refine ⟨by rw [norm_sub_rev]; exact h.1, fun p hp => ?_, ?_⟩
  · rw [add_comm]
    exact h.2.1 p hp
  · rw [add_comm]
    exact h.2.2

/-- A point of the cover lies above a set of configurations exactly when the configuration of
the ordered pair under it belongs to the set. -/
theorem mem_over_iff_of_rep {X : Set (PairConfig P)} {e : LKCover P} {w : orderedConfig P}
    (hw : (Quotient.mk (swapSetoid P) w : PairConfig P) = e.1.1) :
    e ∈ over P X ↔ (Quotient.mk (swapSetoid P) w : PairConfig P) ∈ X := by
  rw [hw]
  rfl

/-- The part of the cover above the pairs with one point near `p` and the other not. -/
theorem over_nearOne (p : ℂ) (δ : ℝ) :
    over P (PairConfig.nearOne P p δ) = pairSet P (IsNearOne p δ) := by
  ext e
  obtain ⟨w, hw, h1, h2⟩ := exists_rep_firstPt P e
  rw [mem_over_iff_of_rep hw, mem_pairSet, h1, h2]
  exact PairConfig.mk_mem_nearOne_iff

/-- The part of the cover above the pairs with both points near `p`. -/
theorem over_nearBoth (p : ℂ) (δ : ℝ) :
    over P (PairConfig.nearBoth P p δ) = pairSet P (IsNearBoth p δ) := by
  ext e
  obtain ⟨w, hw, h1, h2⟩ := exists_rep_firstPt P e
  rw [mem_over_iff_of_rep hw, mem_pairSet, h1, h2]
  exact PairConfig.mk_mem_nearBoth_iff

/-- The part of the cover above the pairs of points near each other. -/
theorem over_nearDiag (r δ : ℝ) :
    over P (PairConfig.nearDiag P r δ) = pairSet P (IsNearDiag P r δ) := by
  ext e
  obtain ⟨w, hw, h1, h2⟩ := exists_rep_firstPt P e
  rw [mem_over_iff_of_rep hw, mem_pairSet, h1, h2]
  exact PairConfig.mk_mem_nearDiag_iff

/-- The intersection of two sets given by conditions on the pair is given by their conjunction. -/
theorem pairSet_inter (S S' : ℂ → ℂ → Prop) :
    pairSet P S ∩ pairSet P S' = pairSet P fun a b => S a b ∧ S' a b :=
  rfl

/-! ### The element of the group ring that kills the homology of the pieces -/

/-- The element `(q - 1) (q² t² - 1) (t - 1)` of the group ring of the covering group, where `q`
and `t` are the covering transformations `(1, 0)` and `(0, 1)`. -/
noncomputable def thinKiller (R : Type v) [CommRing R] :
    MonoidAlgebra R (Multiplicative (ℤ × ℤ)) :=
  (MonoidAlgebra.of R (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) - 1) *
    (MonoidAlgebra.of R (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd ((2 : ℤ), (2 : ℤ))) - 1) *
    (MonoidAlgebra.of R (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))) - 1)

/-- The element `(q - 1) (q² t² - 1) (t - 1)` and its powers are not zero, over a domain. -/
theorem thinKiller_pow_ne_zero (R : Type v) [CommRing R] [IsDomain R] (N : ℕ) :
    thinKiller R ^ N ≠ 0 := by
  have key : ∀ g : ℤ × ℤ, g ≠ 0 →
      MonoidAlgebra.of R (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd g) - 1 ≠ 0 := by
    intro g hg h
    rw [sub_eq_zero] at h
    have h1 : Multiplicative.ofAdd g = 1 :=
      MonoidAlgebra.of_injective (h.trans (map_one (MonoidAlgebra.of R _)).symm)
    exact hg (Multiplicative.ofAdd.injective h1)
  refine pow_ne_zero N (mul_ne_zero (mul_ne_zero (key _ ?_) (key _ ?_)) (key _ ?_))
  · exact fun h => one_ne_zero (congrArg Prod.fst h)
  · exact fun h => two_ne_zero (congrArg Prod.fst h)
  · exact fun h => one_ne_zero (congrArg Prod.snd h)

section Pieces

variable {R : Type v} [CommRing R] (M : ModuleCat.{t} R) {S : ℂ → ℂ → Prop}
  (hS : ∀ a b, S a b → S b a)

/-- A part of the cover on which the covering transformation `q` is homotopic to the identity
has homology killed by `(q - 1) (q² t² - 1) (t - 1)`. -/
theorem isKilledBy_of_homotopic_q
    (h : (ContinuousMap.id (pairSet P S)).Homotopic
      (restrictAct (deck P) (mapsTo_deck_pairSet hS)
        (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))))) :
    IsKilledBy (deck P) M (pairSet P S) (thinKiller R) :=
  ((isKilledBy_of_homotopic (deck P) M _ h).mul_right _).mul_right _

/-- A part of the cover on which the covering transformation `q² t²` is homotopic to the
identity has homology killed by `(q - 1) (q² t² - 1) (t - 1)`. -/
theorem isKilledBy_of_homotopic_qt
    (h : (ContinuousMap.id (pairSet P S)).Homotopic
      (restrictAct (deck P) (mapsTo_deck_pairSet hS)
        (Multiplicative.ofAdd ((2 : ℤ), (2 : ℤ))))) :
    IsKilledBy (deck P) M (pairSet P S) (thinKiller R) :=
  ((isKilledBy_of_homotopic (deck P) M _ h).mul_left _).mul_right _

/-- A part of the cover on which the covering transformation `t` is homotopic to the identity
has homology killed by `(q - 1) (q² t² - 1) (t - 1)`. -/
theorem isKilledBy_of_homotopic_t
    (h : (ContinuousMap.id (pairSet P S)).Homotopic
      (restrictAct (deck P) (mapsTo_deck_pairSet hS)
        (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))))) :
    IsKilledBy (deck P) M (pairSet P S) (thinKiller R) :=
  (isKilledBy_of_homotopic (deck P) M _ h).mul_left _

end Pieces

/-! ### The pieces and their intersections -/

/-- If exactly one of two points is within `δ` of `p`, one of the two is within `δ` of `p`. -/
theorem IsNearOne.near {p : ℂ} {δ : ℝ} {a b : ℂ} (h : IsNearOne p δ a b) :
    ‖a - p‖ < δ ∨ ‖b - p‖ < δ :=
  h.imp (fun h => h.1) (fun h => h.1)

/-- Rotating the point near `p` about `p` keeps one point near `p` and the other not. -/
theorem IsNearOne.rot_near {p : ℂ} {δ : ℝ} {a b : ℂ} (h : IsNearOne p δ a b) (ha : ‖a - p‖ < δ)
    (θ : ℝ) : IsNearOne p δ (rot p θ a) b := by
  rcases h with h | h
  · exact Or.inl ⟨by rw [norm_rot_sub]; exact h.1, h.2⟩
  · exact absurd ha (not_lt.2 h.2.le)

/-- Rotating both points about `p` keeps one point near `p` and the other not. -/
theorem IsNearOne.rot_both {p : ℂ} {δ : ℝ} {a b : ℂ} (h : IsNearOne p δ a b) (θ : ℝ) :
    IsNearOne p δ (rot p θ a) (rot p θ b) := by
  unfold IsNearOne
  rw [norm_rot_sub, norm_rot_sub]
  exact h

/-- Rotating both points about `p` keeps both points near `p`. -/
theorem IsNearBoth.rot_both {p : ℂ} {δ : ℝ} {a b : ℂ} (h : IsNearBoth p δ a b) (θ : ℝ) :
    IsNearBoth p δ (rot p θ a) (rot p θ b) := by
  unfold IsNearBoth
  rw [norm_rot_sub, norm_rot_sub]
  exact h

/-- A pair with one point within `δ` of `p` and its points within `δ` of each other has both
points within `2 δ` of `p`. -/
theorem IsNearOne.nearBoth_of_nearDiag {p : ℂ} {r δ : ℝ} {a b : ℂ} (h : IsNearOne p δ a b)
    (h' : IsNearDiag P r δ a b) : IsNearBoth p δ a b := by
  have h1 := h'.1
  have h2 : ‖b - p‖ ≤ ‖a - b‖ + ‖a - p‖ := by
    have h3 := norm_sub_le (a - p) (a - b)
    rw [show a - p - (a - b) = b - p by ring] at h3
    linarith
  have h4 : ‖a - p‖ ≤ ‖a - b‖ + ‖b - p‖ := by
    have h3 := norm_add_le (a - b) (b - p)
    rwa [show a - b + (b - p) = a - p by ring] at h3
  have h5 := norm_nonneg (a - p)
  have h6 := norm_nonneg (b - p)
  rcases h with h | h
  · exact ⟨by linarith [h.1], by linarith [h.1]⟩
  · exact ⟨by linarith [h.1], by linarith [h.1]⟩

section Geometry

variable {δ : ℝ} (hδ : IsThinRadius P δ) {p p' p'' : Metric.ball (0 : ℂ) 1}

include hδ

/-- No point is within `δ` of two distinct marked points. -/
theorem IsThinRadius.not_near_two (hp : p ∈ P) (hp' : p' ∈ P) (hne : p' ≠ p) {a : ℂ}
    (ha : ‖a - (p : ℂ)‖ < 2 * δ) (ha' : ‖a - (p' : ℂ)‖ < 2 * δ) : False := by
  have h0 := hδ.pos
  have h1 := hδ.le_norm_sub_of_near hp hp' hne (a := a) (by linarith)
  linarith

/-- No pair has one point near each of three distinct marked points. -/
theorem IsThinRadius.not_nearOne_three (hp : p ∈ P) (hp' : p' ∈ P) (hp'' : p'' ∈ P)
    (h1 : p ≠ p') (h2 : p ≠ p'') (h3 : p' ≠ p'') {a b : ℂ} (h : IsNearOne p δ a b)
    (h' : IsNearOne p' δ a b) (h'' : IsNearOne p'' δ a b) : False := by
  have h0 := hδ.pos
  rcases h.near with k | k <;> rcases h'.near with k' | k' <;> rcases h''.near with k'' | k''
  · exact hδ.not_near_two hp hp' h1.symm (by linarith) (by linarith)
  · exact hδ.not_near_two hp hp' h1.symm (by linarith) (by linarith)
  · exact hδ.not_near_two hp hp'' h2.symm (by linarith) (by linarith)
  · exact hδ.not_near_two hp' hp'' h3.symm (by linarith) (by linarith)
  · exact hδ.not_near_two hp' hp'' h3.symm (by linarith) (by linarith)
  · exact hδ.not_near_two hp hp'' h2.symm (by linarith) (by linarith)
  · exact hδ.not_near_two hp hp' h1.symm (by linarith) (by linarith)
  · exact hδ.not_near_two hp hp' h1.symm (by linarith) (by linarith)

/-- No pair has both points near each of two distinct marked points. -/
theorem IsThinRadius.not_nearBoth_two (hp : p ∈ P) (hp' : p' ∈ P) (hne : p' ≠ p) {a b : ℂ}
    (h : IsNearBoth p δ a b) (h' : IsNearBoth p' δ a b) : False :=
  hδ.not_near_two hp hp' hne h.1 h'.1

/-- No pair has a point near one marked point and both points near another. -/
theorem IsThinRadius.not_nearOne_nearBoth (hp : p ∈ P) (hp' : p' ∈ P) (hne : p' ≠ p) {a b : ℂ}
    (h : IsNearOne p' δ a b) (h' : IsNearBoth p δ a b) : False := by
  have h0 := hδ.pos
  rcases h.near with k | k
  · exact hδ.not_near_two hp hp' hne h'.1 (by linarith)
  · exact hδ.not_near_two hp hp' hne h'.2 (by linarith)

variable {R : Type v} [CommRing R] (M : ModuleCat.{t} R)

/-- The part of the cover above the pairs with one point near `p` and the other not: rotate the
near point about `p`. -/
theorem isKilledBy_nearOne (hp : p ∈ P) :
    IsKilledBy (deck P) M (pairSet P (IsNearOne p δ)) (thinKiller R) :=
  isKilledBy_of_homotopic_q M (fun _ _ h => h.symm)
    (homotopic_deck_of_rotNear hδ hp (fun _ _ h => h.symm)
      (fun _ _ h => h.imp (fun h => ⟨h.1, h.1.trans h.2⟩) (fun h => ⟨h.1, h.1.trans h.2⟩))
      (fun _ _ θ ha _ h => h.rot_near ha θ))

/-- The part of the cover above the pairs with a point near each of two marked points: rotate
the point near the first about it. -/
theorem isKilledBy_nearOne_nearOne (hp : p ∈ P) (hp' : p' ∈ P) (hne : p' ≠ p) :
    IsKilledBy (deck P) M (pairSet P fun a b => IsNearOne p δ a b ∧ IsNearOne p' δ a b)
      (thinKiller R) := by
  have h0 := hδ.pos
  have hS : ∀ a b, IsNearOne p δ a b ∧ IsNearOne p' δ a b →
      IsNearOne p δ b a ∧ IsNearOne p' δ b a := fun a b h => ⟨h.1.symm, h.2.symm⟩
  refine isKilledBy_of_homotopic_q M hS (homotopic_deck_of_rotNear hδ hp hS
    (fun _ _ h => h.1.imp (fun h => ⟨h.1, h.1.trans h.2⟩) (fun h => ⟨h.1, h.1.trans h.2⟩))
    (fun a b θ ha _ h => ⟨h.1.rot_near ha θ, ?_⟩))
  have h1 := hδ.le_norm_sub_of_near hp hp' hne (a := a) (by linarith)
  have h2 := hδ.le_norm_sub_of_near hp hp' hne (a := rot p θ a)
    (by rw [norm_rot_sub]; linarith)
  rcases h.2 with h3 | h3
  · linarith [h3.1]
  · exact Or.inr ⟨h3.1, by linarith⟩

/-- The part of the cover above the pairs with both points near `p`: rotate both about `p`. -/
theorem isKilledBy_nearBoth (hp : p ∈ P) :
    IsKilledBy (deck P) M (pairSet P (IsNearBoth p δ)) (thinKiller R) :=
  isKilledBy_of_homotopic_qt M (fun _ _ h => h.symm)
    (homotopic_deck_of_rotBoth hδ hp (fun _ _ h => h.symm)
      (fun _ _ h => ⟨by linarith [h.1, hδ.pos], by linarith [h.2, hδ.pos]⟩)
      (fun _ _ θ h => h.rot_both θ))

/-- The part of the cover above the pairs with both points near `p`, one of them nearer than
`δ` and the other not: rotate both about `p`. -/
theorem isKilledBy_nearOne_nearBoth (hp : p ∈ P) :
    IsKilledBy (deck P) M (pairSet P fun a b => IsNearOne p δ a b ∧ IsNearBoth p δ a b)
      (thinKiller R) := by
  have hS : ∀ a b, IsNearOne p δ a b ∧ IsNearBoth p δ a b →
      IsNearOne p δ b a ∧ IsNearBoth p δ b a := fun a b h => ⟨h.1.symm, h.2.symm⟩
  exact isKilledBy_of_homotopic_qt M hS (homotopic_deck_of_rotBoth hδ hp hS
    (fun _ _ h => ⟨by linarith [h.2.1, hδ.pos], by linarith [h.2.2, hδ.pos]⟩)
    (fun _ _ θ h => ⟨h.1.rot_both θ, h.2.rot_both θ⟩))

/-- The part of the cover above the pairs of points near each other and both near `p`: rotate
both about `p`. -/
theorem isKilledBy_nearBoth_nearDiag (hp : p ∈ P) {r : ℝ} (hr : ‖(p : ℂ)‖ + 2 * δ ≤ r) :
    IsKilledBy (deck P) M (pairSet P fun a b => IsNearBoth p δ a b ∧ IsNearDiag P r δ a b)
      (thinKiller R) := by
  have h0 := hδ.pos
  have hS : ∀ a b, IsNearBoth p δ a b ∧ IsNearDiag P r δ a b →
      IsNearBoth p δ b a ∧ IsNearDiag P r δ b a := fun a b h => ⟨h.1.symm, h.2.symm⟩
  refine isKilledBy_of_homotopic_qt M hS (homotopic_deck_of_rotBoth hδ hp hS
    (fun _ _ h => ⟨by linarith [h.1.1], by linarith [h.1.2]⟩)
    (fun a b θ h => ⟨h.1.rot_both θ, ?_⟩))
  have emid : (rot p θ a + rot p θ b) / 2 = rot p θ ((a + b) / 2) := by
    unfold rot
    ring
  have hmid : ‖(a + b) / 2 - (p : ℂ)‖ < 2 * δ := by
    have e1 : (a + b) / 2 - (p : ℂ) = (a - p) / 2 + (b - p) / 2 := by ring
    have h1 := norm_add_le ((a - (p : ℂ)) / 2) ((b - (p : ℂ)) / 2)
    rw [← e1, norm_div, norm_div, Complex.norm_ofNat] at h1
    linarith [h.1.1, h.1.2]
  have hmid' : ‖rot p θ ((a + b) / 2) - (p : ℂ)‖ < 2 * δ := by
    rw [norm_rot_sub]
    exact hmid
  refine ⟨?_, fun p'' hp'' => ?_, ?_⟩
  · have e1 : rot p θ a - rot p θ b =
        Complex.exp ((θ : ℂ) * (2 * π * Complex.I)) * (a - b) := by
      unfold rot
      ring
    rw [e1, norm_mul, norm_exp_mul_two_pi_I, one_mul]
    exact h.2.1
  · rw [emid]
    by_cases hpp : p'' = p
    · rw [hpp, norm_rot_sub]
      exact h.2.2.1 p hp
    · have h1 := hδ.le_norm_sub_of_near hp hp'' hpp (a := rot p θ ((a + b) / 2)) (by linarith)
      linarith
  · rw [emid]
    have h1 : ‖rot p θ ((a + b) / 2)‖ ≤ ‖rot p θ ((a + b) / 2) - (p : ℂ)‖ + ‖(p : ℂ)‖ := by
      have h2 := norm_add_le (rot p θ ((a + b) / 2) - (p : ℂ)) (p : ℂ)
      rwa [sub_add_cancel] at h2
    linarith

end Geometry

/-- The part of the cover above the pairs of points near each other and away from the marked
points: shrink the pair and turn it about its midpoint. -/
theorem isKilledBy_nearDiag {R : Type v} [CommRing R] (M : ModuleCat.{t} R) {δ : ℝ}
    (hδ : 0 < δ) (r : ℝ) :
    IsKilledBy (deck P) M (pairSet P (IsNearDiag P r δ)) (thinKiller R) := by
  refine isKilledBy_of_homotopic_t M (fun _ _ h => h.symm)
    (homotopic_deck_of_shrinkTurn (fun _ _ h => h.symm) (fun a b h p hp => ?_)
      (fun a b c η hc0 hc1 hη h => ⟨?_, fun p hp => ?_, ?_⟩))
  · rw [norm_div, Complex.norm_ofNat]
    linarith [h.1, h.2.1 p hp]
  · have e1 : (a + b) / 2 + (c : ℂ) * η * ((a - b) / 2) -
        ((a + b) / 2 - (c : ℂ) * η * ((a - b) / 2)) = (c : ℂ) * η * (a - b) := by ring
    rw [e1, norm_mul, norm_mul, hη, mul_one, Complex.norm_real, Real.norm_of_nonneg hc0.le]
    have h1 : c * ‖a - b‖ ≤ 1 * ‖a - b‖ := mul_le_mul_of_nonneg_right hc1 (norm_nonneg _)
    linarith [h.1]
  · have e1 : ((a + b) / 2 + (c : ℂ) * η * ((a - b) / 2) +
        ((a + b) / 2 - (c : ℂ) * η * ((a - b) / 2))) / 2 = (a + b) / 2 := by ring
    rw [e1]
    exact h.2.1 p hp
  · have e1 : ((a + b) / 2 + (c : ℂ) * η * ((a - b) / 2) +
        ((a + b) / 2 - (c : ℂ) * η * ((a - b) / 2))) / 2 = (a + b) / 2 := by ring
    rw [e1]
    exact h.2.2

/-! ### The union of the pieces -/

/-- **The homology of the ends of the cover is torsion.**  Let `δ` be a small radius for the
marked points `P` and let `r` be such that the discs of radius `2 δ` about the marked points lie
in the disc of radius `r`.  Then the element `((q - 1) (q² t² - 1) (t - 1)) ^ (2 ^ (n + 2))` of
the group ring, `n` the number of marked points, kills the homology, in every degree and with
coefficients in any module, of the part of the Lawrence–Krammer cover above the neighbourhood
`Braid.PairConfig.badSet P r δ` of the ends of the configuration space. -/
theorem isKilledBy_over_badSet {R : Type v} [CommRing R] (M : ModuleCat.{t} R) {δ : ℝ}
    (hδ : IsThinRadius P δ) {r : ℝ} (hr : ∀ p ∈ P, ‖(p : ℂ)‖ + 2 * δ ≤ r) :
    IsKilledBy (deck P) M (over P (PairConfig.badSet P r δ))
      (thinKiller R ^ 2 ^ (P.card + 2)) := by
  have hAo : ∀ p : Metric.ball (0 : ℂ) 1, IsOpen (pairSet P (IsNearOne (p : ℂ) δ)) := by
    intro p
    rw [← over_nearOne]
    exact (PairConfig.isOpen_nearOne P _ δ).preimage (continuous_proj P)
  have hDo : ∀ p : Metric.ball (0 : ℂ) 1, IsOpen (pairSet P (IsNearBoth (p : ℂ) δ)) := by
    intro p
    rw [← over_nearBoth]
    exact (PairConfig.isOpen_nearBoth P _ δ).preimage (continuous_proj P)
  have hBo : IsOpen (pairSet P (IsNearDiag P r δ)) := by
    rw [← over_nearDiag]
    exact (PairConfig.isOpen_nearDiag P r δ).preimage (continuous_proj P)
  -- the pieces of the first kind
  have hA : IsKilledBy (deck P) M (⋃ p ∈ P, pairSet P (IsNearOne (p : ℂ) δ))
      (thinKiller R ^ (2 ^ P.card - 1)) := by
    refine IsKilledBy.biUnion_of_pairwise P _ (fun p _ => hAo p)
      (fun p hp => isKilledBy_nearOne hδ M hp)
      (fun p hp p' hp' hne => ?_) (fun p hp p' hp' p'' hp'' h1 h2 h3 => ?_)
    · rw [pairSet_inter]
      exact isKilledBy_nearOne_nearOne hδ M hp hp' (Ne.symm hne)
    · exact Set.eq_empty_iff_forall_notMem.2 fun e he =>
        hδ.not_nearOne_three hp hp' hp'' h1 h2 h3 he.1.1 he.1.2 he.2
  -- the pieces of the second kind
  have hD : IsKilledBy (deck P) M (⋃ p ∈ P, pairSet P (IsNearBoth (p : ℂ) δ))
      (thinKiller R ^ (2 ^ P.card - 1)) := by
    refine IsKilledBy.biUnion_of_pairwise P _ (fun p _ => hDo p)
      (fun p hp => isKilledBy_nearBoth hδ M hp)
      (fun p hp p' hp' hne => ?_) (fun p hp p' hp' p'' hp'' h1 h2 h3 => ?_)
    · exact isKilledBy_of_eq_empty _ _ (Set.eq_empty_iff_forall_notMem.2 fun e he =>
        hδ.not_nearBoth_two hp hp' (Ne.symm hne) he.1 he.2) _
    · exact Set.eq_empty_iff_forall_notMem.2 fun e he =>
        hδ.not_nearBoth_two hp hp' h1.symm he.1.1 he.1.2
  -- the intersection of the unions of the pieces of the first and of the second kind
  have hAD : IsKilledBy (deck P) M
      ((⋃ p ∈ P, pairSet P (IsNearOne (p : ℂ) δ)) ∩ ⋃ p ∈ P, pairSet P (IsNearBoth (p : ℂ) δ))
      (thinKiller R ^ (2 ^ P.card - 1)) := by
    have e : ((⋃ p ∈ P, pairSet P (IsNearOne (p : ℂ) δ)) ∩
        ⋃ p ∈ P, pairSet P (IsNearBoth (p : ℂ) δ)) =
        ⋃ p ∈ P, pairSet P (IsNearOne (p : ℂ) δ) ∩ pairSet P (IsNearBoth (p : ℂ) δ) := by
      ext e
      simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨⟨p, hp, h1⟩, ⟨p', hp', h2⟩⟩
        by_cases hne : p = p'
        · subst hne
          exact ⟨p, hp, h1, h2⟩
        · exact (hδ.not_nearOne_nearBoth hp' hp hne h1 h2).elim
      · rintro ⟨p, hp, h1, h2⟩
        exact ⟨⟨p, hp, h1⟩, ⟨p, hp, h2⟩⟩
    rw [e]
    refine IsKilledBy.biUnion_of_pairwise P _ (fun p _ => (hAo p).inter (hDo p))
      (fun p hp => ?_) (fun p hp p' hp' hne => ?_) (fun p hp p' hp' p'' hp'' h1 h2 h3 => ?_)
    · rw [pairSet_inter]
      exact isKilledBy_nearOne_nearBoth hδ M hp
    · exact isKilledBy_of_eq_empty _ _ (Set.eq_empty_iff_forall_notMem.2 fun e he =>
        hδ.not_nearBoth_two hp hp' (Ne.symm hne) he.1.2 he.2.2) _
    · exact Set.eq_empty_iff_forall_notMem.2 fun e he =>
        hδ.not_nearBoth_two hp hp' h1.symm he.1.1.2 he.1.2.2
  have hAuD := IsKilledBy.union (isOpen_biUnion fun p _ => hAo p)
    (isOpen_biUnion fun p _ => hDo p) hA hD hAD
  -- the piece of the third kind and its intersection with the others
  have hB := isKilledBy_nearDiag (P := P) M hδ.pos r
  have hABD : IsKilledBy (deck P) M
      (((⋃ p ∈ P, pairSet P (IsNearOne (p : ℂ) δ)) ∪
        ⋃ p ∈ P, pairSet P (IsNearBoth (p : ℂ) δ)) ∩ pairSet P (IsNearDiag P r δ))
      (thinKiller R ^ (2 ^ P.card - 1)) := by
    have e : (((⋃ p ∈ P, pairSet P (IsNearOne (p : ℂ) δ)) ∪
        ⋃ p ∈ P, pairSet P (IsNearBoth (p : ℂ) δ)) ∩ pairSet P (IsNearDiag P r δ)) =
        ⋃ p ∈ P, pairSet P (IsNearBoth (p : ℂ) δ) ∩ pairSet P (IsNearDiag P r δ) := by
      ext e
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨⟨p, hp, h1⟩ | ⟨p, hp, h1⟩, h2⟩
        · exact ⟨p, hp, IsNearOne.nearBoth_of_nearDiag h1 h2, h2⟩
        · exact ⟨p, hp, h1, h2⟩
      · rintro ⟨p, hp, h1, h2⟩
        exact ⟨Or.inr ⟨p, hp, h1⟩, h2⟩
    rw [e]
    refine IsKilledBy.biUnion_of_pairwise P _ (fun p _ => (hDo p).inter hBo)
      (fun p hp => ?_) (fun p hp p' hp' hne => ?_) (fun p hp p' hp' p'' hp'' h1 h2 h3 => ?_)
    · rw [pairSet_inter]
      exact isKilledBy_nearBoth_nearDiag hδ M hp (hr p hp)
    · exact isKilledBy_of_eq_empty _ _ (Set.eq_empty_iff_forall_notMem.2 fun e he =>
        hδ.not_nearBoth_two hp hp' (Ne.symm hne) he.1.1 he.2.1) _
    · exact Set.eq_empty_iff_forall_notMem.2 fun e he =>
        hδ.not_nearBoth_two hp hp' h1.symm he.1.1.1 he.1.2.1
  have hall := IsKilledBy.union ((isOpen_biUnion fun p _ => hAo p).union
    (isOpen_biUnion fun p _ => hDo p)) hBo hAuD hB hABD
  -- the part above the neighbourhood of the ends is the union of the pieces
  have hover : over P (PairConfig.badSet P r δ) =
      ((⋃ p ∈ P, pairSet P (IsNearOne (p : ℂ) δ)) ∪
        ⋃ p ∈ P, pairSet P (IsNearBoth (p : ℂ) δ)) ∪ pairSet P (IsNearDiag P r δ) := by
    have e1 : over P (PairConfig.badSet P r δ) =
        ((⋃ p ∈ P, over P (PairConfig.nearOne P (p : ℂ) δ)) ∪
          ⋃ p ∈ P, over P (PairConfig.nearBoth P (p : ℂ) δ)) ∪
          over P (PairConfig.nearDiag P r δ) := by
      unfold over PairConfig.badSet
      simp only [Set.preimage_union, Set.preimage_iUnion]
    simp only [over_nearOne, over_nearBoth, over_nearDiag] at e1
    exact e1
  rw [hover]
  have e : thinKiller R ^ (2 ^ P.card - 1) * thinKiller R ^ (2 ^ P.card - 1) *
      thinKiller R ^ (2 ^ P.card - 1) * thinKiller R * thinKiller R ^ (2 ^ P.card - 1) =
      thinKiller R ^ (4 * (2 ^ P.card - 1) + 1) := by
    ring
  rw [e] at hall
  refine hall.pow_of_le ?_
  have h1 := Nat.one_le_two_pow (n := P.card)
  rw [pow_add]
  omega

/-! ### The statement for the modules over the group ring -/

/-- A positive radius below a small radius is small. -/
theorem IsThinRadius.mono {δ δ' : ℝ} (h : IsThinRadius P δ) (h0 : 0 < δ') (hle : δ' ≤ δ) :
    IsThinRadius P δ' :=
  ⟨h0, fun p hp => by have := h.norm_add_le p hp; linarith,
    fun p hp p' hp' hne => by have := h.le_norm_sub p hp p' hp' hne; linarith⟩

/-- If the marked points lie in the open disc of radius `r`, then every sufficiently small
positive radius `δ` is small for the marked points, and the discs of radius `2 δ` about the
marked points lie in the closed disc of radius `r`. -/
theorem exists_forall_isThinRadius {r : ℝ} (hr : ∀ p ∈ P, ‖(p : ℂ)‖ < r) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      IsThinRadius P δ ∧ ∀ p ∈ P, ‖(p : ℂ)‖ + 2 * δ ≤ r := by
  classical
  have h1 : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ p ∈ P, ‖(p : ℂ)‖ + 2 * δ₁ ≤ r := by
    induction P using Finset.induction_on with
    | empty => exact ⟨1, one_pos, fun p hp => absurd hp (Finset.notMem_empty p)⟩
    | insert q s _ ih =>
      obtain ⟨δ₁, h0, h⟩ := ih (fun p hp => hr p (Finset.mem_insert_of_mem hp))
      have hq := hr q (Finset.mem_insert_self q s)
      refine ⟨min δ₁ ((r - ‖(q : ℂ)‖) / 2), lt_min h0 (by linarith), fun p hp => ?_⟩
      rcases Finset.mem_insert.1 hp with rfl | hp
      · have := min_le_right δ₁ ((r - ‖(p : ℂ)‖) / 2)
        linarith
      · have := min_le_left δ₁ ((r - ‖(q : ℂ)‖) / 2)
        have := h p hp
        linarith
  obtain ⟨δ₁, h0, h⟩ := h1
  obtain ⟨ε, hε⟩ := exists_isThinRadius (P := P)
  refine ⟨min ε δ₁, lt_min hε.pos h0, fun δ hδ hle =>
    ⟨hε.mono hδ (hle.trans (min_le_left _ _)), fun p hp => ?_⟩⟩
  have := h p hp
  have := min_le_right ε δ₁
  linarith

/-- **The homology of the part of the cover above the ends is torsion.**  For a small radius
`δ` and a radius `r` such that the discs of radius `2 δ` about the marked points lie in the disc
of radius `r`, the power `2 ^ (P.card + 2)` of the element `(q - 1) (q² t² - 1) (t - 1)` of the
group ring kills the homology of the part of the cover above `badSet P r δ`, as a module over
the group ring. -/
theorem smul_subHomology_badSet_eq_zero {r δ : ℝ} (hδ : IsThinRadius P δ)
    (hr : ∀ p ∈ P, ‖(p : ℂ)‖ + 2 * δ ≤ r) (k : ℕ)
    (y : subHomology P (PairConfig.badSet P r δ) k) :
    thinKiller ℤ ^ 2 ^ (P.card + 2) • y = 0 := by
  obtain ⟨hW, h⟩ := isKilledBy_over_badSet (ModuleCat.of ℤ (ULift.{0} ℤ)) hδ hr
  have e : subRep P ℤ (PairConfig.badSet P r δ) k =
      subspaceHomologyRep (deck P) (ModuleCat.of ℤ (ULift.{0} ℤ)) hW k :=
    MonoidHom.ext fun g => rfl
  have h2 : (subRep P ℤ (PairConfig.badSet P r δ) k).asAlgebraHom
      (thinKiller ℤ ^ 2 ^ (P.card + 2)) = 0 :=
    (congrArg (fun ρ => Representation.asAlgebraHom ρ (thinKiller ℤ ^ 2 ^ (P.card + 2))) e).trans
      (h k)
  exact LinearMap.congr_fun h2 y

/-- If the marked points lie in the open disc of radius `r`, there is a nonzero element of the
group ring of the covering group that kills the homology of the part of the cover above
`badSet P r δ` for every sufficiently small positive `δ`. -/
theorem exists_smul_subHomology_badSet_eq_zero (P : Finset (Metric.ball (0 : ℂ) 1)) {r : ℝ}
    (hr : ∀ p ∈ P, ‖(p : ℂ)‖ < r) :
    ∃ lam : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)), lam ≠ 0 ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ (k : ℕ) (y : subHomology P (PairConfig.badSet P r δ) k),
        lam • y = 0 := by
  obtain ⟨δ₀, h0, h⟩ := exists_forall_isThinRadius hr
  exact ⟨thinKiller ℤ ^ 2 ^ (P.card + 2), thinKiller_pow_ne_zero ℤ _, δ₀, h0,
    fun δ hδ hle k y => smul_subHomology_badSet_eq_zero (h δ hδ hle).1 (h δ hδ hle).2 k y⟩

end LKCover

end Braid
