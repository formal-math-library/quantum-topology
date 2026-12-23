import Canon.Bordism.Higher.Stable
import Canon.CobordismSingularities.Proofs.Generic.AdaptedCoordinates

/-!
# Coordinates which respect exact collars and doubles

On finitely many positions the adapted coordinates with squared radials do not change when
radials are negated, and in a collar only see the stratum and the radial.  On the orthant off
the plateaus they lose no direction along a piece, so they are features of pieces which
polynomials move to general position.

## Main definitions

* `CobordismSingularities.Generic.evenCoords k d e N`: the coordinates.
* `CobordismSingularities.Generic.orthantPiece k d e N S`: the points off the plateaus.

## Main results

* `CobordismSingularities.Generic.eq_zero_of_fderiv_evenCoords`.
-/

open Set Function
open HigherBord (extendZero)
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Generic

variable {k N n : ℕ} {d e : ℕ → ℝ}

/-- The adapted coordinates of finitely many positions. -/
def adaptedFin (k : ℕ) (d e : ℕ → ℝ) (N : ℕ) (y : Fin N → ℝ) (p : Fin N) : ℝ :=
  adapted k d e (extendZero N y) p

/-- The radials squared. -/
def squareFin (k N : ℕ) (x : Fin N → ℝ) (p : Fin N) : ℝ := if (p : ℕ) < k then x p ^ 2 else x p

/-- The adapted coordinates with squared radials: the same on all copies in a double. -/
def evenCoords (k : ℕ) (d e : ℕ → ℝ) (N : ℕ) (x : Fin N → ℝ) : Fin N → ℝ :=
  adaptedFin k d e N (squareFin k N x)

/-- The points of the orthant supported in `S` and off the plateaus. -/
def orthantPiece (k : ℕ) (d e : ℕ → ℝ) (N : ℕ) (S : Set ℕ) : Set (Fin N → ℝ) :=
  {x | (∀ p : Fin N, (p : ℕ) < k → 0 ≤ x p) ∧ (∀ p : Fin N, (p : ℕ) ∉ S → x p = 0) ∧
    extendZero N (squareFin k N x) ∈ offPlateau k d e S}

/-- A position among the first `N`. -/
theorem extendZero_val (x : Fin N → ℝ) (p : Fin N) : extendZero N x p = x p := by
  unfold extendZero
  rw [dif_pos p.2]

/-- Negating radials changes nothing. -/
theorem evenCoords_eq_of_sq {x x' : Fin N → ℝ}
    (h : ∀ p : Fin N, if (p : ℕ) < k then x p ^ 2 = x' p ^ 2 else x p = x' p) :
    evenCoords k d e N x = evenCoords k d e N x' := by
  refine congrArg (adaptedFin k d e N) (funext fun p ↦ ?_)
  have hp := h p
  unfold squareFin
  split <;> simp_all

/-- In a collar only the stratum and the switched radial are seen. -/
theorem evenCoords_eq_of_collar {i : ℕ} (hi : i ∈ Finset.Icc 1 k) (he : 0 < e i)
    {x x' : Fin N → ℝ} (heq : ∀ p : Fin N, InLevel k i p → x p = x' p)
    (hr : extendZero N (squareFin k N x) (k - i) ≤ e i)
    (hr' : extendZero N (squareFin k N x') (k - i) ≤ e i)
    (hrad : extendZero N (squareFin k N x) (k - i) *
        switch (d i) (extendZero N (squareFin k N x) (k - i)) =
      extendZero N (squareFin k N x') (k - i) *
        switch (d i) (extendZero N (squareFin k N x') (k - i))) :
    evenCoords k d e N x = evenCoords k d e N x' := by
  refine funext fun p ↦ congrFun (adapted_eq_of_collar hi he (fun q hq ↦ ?_) hr hr' hrad) p
  by_cases hqN : q < N
  · simp only [extendZero, dif_pos hqN, squareFin, heq ⟨q, hqN⟩ hq]
  · simp [extendZero, hqN]

/-- Padding with zeros is smooth in each position. -/
theorem contDiff_extendZero_apply (q : ℕ) :
    ContDiff ℝ ∞ fun y : Fin N → ℝ ↦ extendZero N y q := by
  by_cases h : q < N
  · simpa [extendZero, h] using contDiff_apply ℝ ℝ (⟨q, h⟩ : Fin N)
  · simpa [extendZero, h] using contDiff_const

/-- The adapted coordinates of finitely many positions are smooth. -/
theorem contDiff_adaptedFin (hd : ∀ i ∈ Finset.Icc 1 k, 0 < d i)
    (he : ∀ i ∈ Finset.Icc 1 k, 0 < e i) : ContDiff ℝ ∞ (adaptedFin k d e N) :=
  contDiff_pi.2 fun p ↦ contDiffOn_univ.1 fun _ _ ↦ contDiffWithinAt_adapted
    (D := fun _ ↦ d) (W := fun _ ↦ e) (X := fun z ↦ extendZero N z)
    (fun i hi ↦ ⟨contDiffWithinAt_const, (hd i hi).ne'⟩)
    (fun i hi ↦ ⟨contDiffWithinAt_const, (he i hi).ne'⟩)
    (fun q ↦ (contDiff_extendZero_apply q).contDiffWithinAt) p

/-- Squaring radials is smooth. -/
theorem contDiff_squareFin : ContDiff ℝ ∞ (squareFin k N) :=
  contDiff_pi.2 fun p ↦ by
    unfold squareFin
    split
    · exact (contDiff_apply ℝ ℝ p).pow 2
    · exact contDiff_apply ℝ ℝ p

/-- The coordinates are smooth. -/
theorem contDiff_evenCoords (hd : ∀ i ∈ Finset.Icc 1 k, 0 < d i)
    (he : ∀ i ∈ Finset.Icc 1 k, 0 < e i) : ContDiff ℝ ∞ (evenCoords k d e N) :=
  (contDiff_adaptedFin hd he).comp contDiff_squareFin

/-- Off the plateaus no direction along a piece is lost. -/
theorem eq_zero_of_fderiv_evenCoords (hd : ∀ i ∈ Finset.Icc 1 k, 0 < d i)
    (he : ∀ i ∈ Finset.Icc 1 k, 0 < e i) {S : Set ℕ} {x : Fin N → ℝ}
    (hx : x ∈ orthantPiece k d e N S) {v : Fin N → ℝ} (hv : ∀ p : Fin N, (p : ℕ) ∉ S → v p = 0)
    (h : fderiv ℝ (evenCoords k d e N) x v = 0) : v = 0 := by
  let w : Fin N → ℝ := fun p ↦ if (p : ℕ) < k then 2 * x p * v p else v p
  have hA := (contDiff_adaptedFin (N := N) hd he).differentiable
    (by norm_num : (∞ : WithTop ℕ∞) ≠ 0)
  have hQ := (contDiff_squareFin (k := k) (N := N)).differentiable
    (by norm_num : (∞ : WithTop ℕ∞) ≠ 0)
  have hline : ∀ z u : Fin N → ℝ, HasDerivAt (fun t : ℝ ↦ z + t • u) u 0 := fun z u ↦ by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add z
  have hw : fderiv ℝ (squareFin k N) x v = w := by
    have h₁ := (hQ (x + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 (hline x v)
    have h₂ : HasDerivAt (fun t : ℝ ↦ squareFin k N (x + t • v)) w 0 := by
      refine hasDerivAt_pi.2 fun p ↦ ?_
      have hp : HasDerivAt (fun t : ℝ ↦ (x + t • v) p) (v p) 0 := hasDerivAt_pi.1 (hline x v) p
      simp only [squareFin, w]
      split
      · simpa [mul_assoc] using hp.fun_pow 2
      · exact hp
    simpa using h₁.unique h₂
  have hAw : fderiv ℝ (adaptedFin k d e N) (squareFin k N x) w = 0 := by
    rw [← h, ← hw]
    unfold evenCoords
    rw [show (fun y ↦ adaptedFin k d e N (squareFin k N y)) =
      adaptedFin k d e N ∘ squareFin k N from rfl, fderiv_comp x (hA _) (hQ _)]
    rfl
  have hw0 : extendZero N w = 0 := by
    refine eq_zero_of_hasDerivAt_adapted hd hx.2.2 (fun p hp ↦ ?_) fun p ↦ ?_
    · by_cases hpN : p < N
      · simp [extendZero, hpN, w, hv ⟨p, hpN⟩ hp]
      · simp [extendZero, hpN]
    · have hext : ∀ (z : Fin N → ℝ) (t : ℝ),
          (fun q ↦ extendZero N z q + t * extendZero N w q) = extendZero N (z + t • w) := by
        intro z t
        funext q
        by_cases hq : q < N <;> simp [extendZero, hq]
      simp only [hext]
      by_cases hp : p < N
      · have h' := (hA (squareFin k N x + (0 : ℝ) • w)).hasFDerivAt.comp_hasDerivAt 0
          (hline (squareFin k N x) w)
        simp only [zero_smul, add_zero, hAw] at h'
        exact hasDerivAt_pi.1 h' ⟨p, hp⟩
      · have hz : ∀ z : Fin N → ℝ, adapted k d e (extendZero N z) p = 0 := fun z ↦ by
          simp [adapted, extendZero, hp]
        simp only [hz]
        exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  funext p
  by_cases hp : (p : ℕ) ∈ S
  · have hwp := congrFun hw0 p
    rw [extendZero_val] at hwp
    simp only [w, Pi.zero_apply] at hwp
    by_cases hpk : (p : ℕ) < k
    · rw [if_pos hpk] at hwp
      have hlt := lt_of_weight_pos hd hpk (hx.2.2.2 p hp)
      have hx0 : x p ≠ 0 := by
        intro h0
        rw [extendZero_val, squareFin, if_pos hpk, h0] at hlt
        norm_num at hlt
        exact absurd hlt (hd _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).le.not_gt
      exact (mul_eq_zero.1 hwp).resolve_left (mul_ne_zero two_ne_zero hx0)
    · rwa [if_neg hpk] at hwp
  · exact hv p hp

end CobordismSingularities.Generic
