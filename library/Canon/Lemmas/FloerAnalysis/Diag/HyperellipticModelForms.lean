/-
The hyperelliptic curve of every genus meets the hypotheses of a hyperelliptic surface.
-/
import Canon.Lemmas.FloerAnalysis.Diag.HyperellipticForms
import Canon.Lemmas.FloerAnalysis.Diag.HyperellipticModel

/-!
# The forms of the hyperelliptic curve

The affine coordinates of the curve of genus `g` make it a hyperelliptic surface in the sense of
`IsHyperellipticModel`, so it carries the forms `x ^ k dx / y` and generic divisors.

## Main results

* `FloerAnalysis.Diag.Hyperelliptic.exists_isHyperellipticModel`.
-/

open Set Filter Topology

open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Diag.Hyperelliptic

variable {g : ℕ}

/-- The affine coordinates of a piece are an affine piece of a hyperelliptic surface. -/
theorem isAffinePiece {k : Bool} {P : Polynomial ℂ} (hP : ∀ z, poly g k z = P.eval z) :
    IsAffinePiece P (fun r : Curve g => (coords k r).1) (fun r => (coords k r).2) (piece k) where
  isOpen := isOpen_piece k
  mdifferentiableAt_x t ht :=
    (mdifferentiableAt_iff_differentiableAt.2 differentiableAt_fst).comp t
      ((mdifferentiableOn_coords k t ht).mdifferentiableAt ((isOpen_piece k).mem_nhds ht))
  mdifferentiableAt_y t ht :=
    (mdifferentiableAt_iff_differentiableAt.2 differentiableAt_snd).comp t
      ((mdifferentiableOn_coords k t ht).mdifferentiableAt ((isOpen_piece k).mem_nhds ht))
  sq_eq t ht := by rw [(coords_spec ht).1, hP]
  derivative_ne_zero z hz := by
    have h := deriv_poly_ne_zero (g := g) (k := k) (x := z) (by rw [hP]; exact hz)
    rwa [funext hP, Polynomial.deriv] at h

/-- The curve has a point at which the second coordinate of the finite piece is not zero. -/
theorem exists_snd_ne_zero (g : ℕ) :
    ∃ r : Curve g, r ∈ piece false ∧ (coords false r).2 ≠ 0 := by
  obtain ⟨P, hP⟩ := exists_polynomial g false
  have hP0 : P ≠ 0 := fun h => by
    have hz : ∀ z, poly g false z = 0 := fun z => by rw [hP, h, Polynomial.eval_zero]
    have := deriv_poly_ne_zero (g := g) (k := false) (hz 0)
    rw [funext hz, deriv_const] at this
    exact this rfl
  obtain ⟨z, hz⟩ := P.exists_eval_ne_zero_of_natDegree_lt_card hP0
    (lt_of_lt_of_le (Cardinal.natCast_lt_aleph0) (Cardinal.aleph0_le_mk ℂ))
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (poly g false z) two_pos
  obtain ⟨r, -, hr, hc⟩ := exists_point (g := g) (k := false) (c := (z, w)) hw
  refine ⟨r, hr, fun h => hz ?_⟩
  rw [hc] at h
  rw [← hP, ← hw, show w = 0 from h, zero_pow two_ne_zero]

instance : Nonempty (Curve g) := (exists_snd_ne_zero g).nonempty

/-- The affine coordinates of the curve make it a hyperelliptic surface. -/
theorem exists_isHyperellipticModel (g : ℕ) :
    ∃ p q : Polynomial ℂ, IsHyperellipticModel g p q (fun r : Curve g => (coords false r).1)
      (fun r => (coords false r).2) (fun r => (coords true r).1) (fun r => (coords true r).2)
      (piece false) (piece true) := by
  obtain ⟨p, hp⟩ := exists_polynomial g false
  obtain ⟨q, hq⟩ := exists_polynomial g true
  refine ⟨p, q, isAffinePiece hp, isAffinePiece hq, ?_, fun z hz => ?_, fun t ht => ?_,
    fun t ht => ?_, fun t ht hy => ?_, ?_⟩
  · refine eq_univ_of_forall fun r => ?_
    obtain ⟨k, hk⟩ := exists_mem_piece r
    cases k
    · exact Or.inl hk
    · exact Or.inr hk
  · rw [← hq, ← hp, poly_true_eq hz, Nat.mul_add]
  · obtain ⟨h0, h⟩ := coords_of_ne (k := false) (k' := true) (by simp) ht.1 ht.2
    simp only [h]
    exact inv_mul_cancel₀ h0
  · obtain ⟨h0, h⟩ := coords_of_ne (k := false) (k' := true) (by simp) ht.1 ht.2
    simp only [h, inv_pow]
    exact div_eq_mul_inv _ _
  · exact deriv_fst_coords_ne_zero (e := chartAt ℂ t) (chart_mem_atlas ℂ t) (mem_chart_target ℂ t)
      (by rwa [(chartAt ℂ t).left_inv (mem_chart_source ℂ t)])
      (by rwa [(chartAt ℂ t).left_inv (mem_chart_source ℂ t)])
  · obtain ⟨r, hr, hy⟩ := exists_snd_ne_zero g
    exact ⟨r, hr, hy⟩

end FloerAnalysis.Diag.Hyperelliptic
