import Canon.Hyperbolic.UpperHalfSpace
import Canon.Hyperbolic.PoincareExtension.Sanity
import Canon.Lemmas.FurtherNotions.MathlibLinks.HyperbolicPlane

/-!
# Tests for the metric of hyperbolic 3-space and the isometries given by `SL(2, ℂ)`

The tests of the Poincaré extension itself are in `Canon.Hyperbolic.PoincareExtension.Sanity`;
they are used here in the proofs.
-/

namespace Hyperbolic.UpperHalfSpaceSanity

open ComplexConjugate UpperHalfSpace

/-- The matrix `!![a, b; c, d]` of determinant one as an element of `SL(2, ℂ)`. -/
noncomputable def sl2 (a b c d : ℂ) (h : a * d - b * c = 1) :
    Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![a, b; c, d], (Matrix.det_fin_two_of a b c d).trans h⟩

/-- The reflection `(z, t) ↦ (conj z, t)` of hyperbolic 3-space in the vertical plane over the
real axis. -/
noncomputable def reflection : UpperHalfSpace ≃ᵢ UpperHalfSpace where
  toFun p := mk (conj p.z) p.t p.t_pos
  invFun p := mk (conj p.z) p.t p.t_pos
  left_inv p := UpperHalfSpace.ext (Complex.conj_conj _) rfl
  right_inv p := UpperHalfSpace.ext (Complex.conj_conj _) rfl
  isometry_toFun := Isometry.of_dist_eq fun p q => by
    change hyperbolicDist (mk (conj p.z) p.t p.t_pos) (mk (conj q.z) q.t q.t_pos) =
      hyperbolicDist p q
    simp only [hyperbolicDist, mk_z, mk_t]
    rw [← map_sub, Complex.normSq_conj]

/-! ### The metric -/

/-- The distance of the metric space structure is the hyperbolic distance. -/
theorem dist_eq_hyperbolicDist (p q : UpperHalfSpace) : dist p q = hyperbolicDist p q :=
  rfl

/-- The points `(0, 1)` and `(0, e)` are at distance one. -/
theorem dist_one_exp : dist (mk 0 1 one_pos) (mk 0 (Real.exp 1) (Real.exp_pos 1)) = 1 := by
  have h := HalfSpaceAux.rawDist_vertical (0 : ℂ) one_pos (Real.exp_pos 1)
  rw [Real.log_one, Real.log_exp, zero_sub, abs_neg, abs_one] at h
  exact h

/-- Mathlib's upper half-plane, with its metric, is the half-plane of hyperbolic 3-space over the
real line. -/
theorem isometry_halfPlane :
    Isometry fun w : UpperHalfPlane => mk (w.re : ℂ) w.im w.im_pos :=
  FurtherNotions.MathlibLinks.isometry_halfPlane

/-! ### The homomorphism `moebius` -/

/-- On this half-plane the real matrices act as they do on Mathlib's upper half-plane. -/
theorem moebius_halfPlane (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (w : UpperHalfPlane) :
    moebius (g.map Complex.ofRealHom) (mk (w.re : ℂ) w.im w.im_pos) =
      mk ((g • w).re : ℂ) (g • w).im (g • w).im_pos :=
  FurtherNotions.MathlibLinks.moebius_halfPlane g w

/-- The isometry of a matrix is the Poincaré extension of its Möbius transformation. -/
theorem moebius_apply (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : UpperHalfSpace) :
    moebius g p = poincareExtension g p :=
  rfl

/-- The isometry of a matrix preserves the hyperbolic distance, which is the distance of the
metric space structure of the upper half-space. -/
theorem dist_moebius (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p q : UpperHalfSpace) :
    dist (moebius g p) (moebius g q) = hyperbolicDist p q :=
  (moebius g).dist_eq p q

/-- The matrix `!![1, b; 0, 1]` acts as the horizontal translation `(z, t) ↦ (z + b, t)`. -/
theorem moebius_translation (b : ℂ) (p : UpperHalfSpace) :
    moebius (sl2 1 b 0 1 (by ring)) p = mk (p.z + b) p.t p.t_pos :=
  PoincareExtensionSanity.poincareExtension_translation b p

/-- The matrix `!![a, 0; 0, a⁻¹]` acts as `(z, t) ↦ (a² z, |a|² t)`: it maps the vertical line
over `0` to itself, along which it translates if `|a| ≠ 1`. -/
theorem moebius_diagonal {a : ℂ} (ha : a ≠ 0) (p : UpperHalfSpace) :
    moebius (sl2 a 0 0 a⁻¹ (by field_simp; ring)) p =
      mk (a ^ 2 * p.z) (Complex.normSq a * p.t) (mul_pos (Complex.normSq_pos.mpr ha) p.t_pos) :=
  PoincareExtensionSanity.poincareExtension_diagonal ha p

/-- The elliptic matrix `!![exp (i θ), 0; 0, exp (-i θ)]` rotates hyperbolic 3-space about the
vertical line over `0` by the angle `2 θ`, fixing this line pointwise. -/
theorem moebius_rotation (θ : ℝ) (p : UpperHalfSpace) :
    moebius (sl2 (Complex.exp (θ * Complex.I)) 0 0 (Complex.exp (θ * Complex.I))⁻¹
      (by field_simp [Complex.exp_ne_zero]; ring)) p =
      mk (Complex.exp (2 * θ * Complex.I) * p.z) p.t p.t_pos :=
  PoincareExtensionSanity.poincareExtension_rotation θ p

/-- On the boundary plane the isometry of a matrix `!![a, b; c, d]` is the Möbius transformation
`w ↦ (a w + b) / (c w + d)`: the image of a point of the upper half-space tends to
`((a w + b) / (c w + d), 0)` as the point tends to `(w, 0)`, if `c w + d ≠ 0`. -/
theorem moebius_boundary (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (w : ℂ)
    (h : g 1 0 * w + g 1 1 ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p : UpperHalfSpace, dist ((p.z, p.t) : ℂ × ℝ) (w, 0) < δ →
      dist (((moebius g p).z, (moebius g p).t) : ℂ × ℝ)
        ((g 0 0 * w + g 0 1) / (g 1 0 * w + g 1 1), 0) < ε :=
  PoincareExtensionSanity.poincareExtension_boundary g w h hε

/-- The isometries of `SL(2, ℂ)` act transitively on hyperbolic 3-space. -/
theorem exists_moebius_apply_eq (p q : UpperHalfSpace) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℂ, moebius g p = q :=
  PoincareExtensionSanity.exists_poincareExtension_eq p q

/-- A matrix and its negative give the same isometry, so that `moebius` factors through
`PSL(2, ℂ)`. -/
theorem moebius_neg (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : moebius (-g) = moebius g :=
  IsometryEquiv.ext fun p => PoincareExtensionSanity.poincareExtension_neg g p

/-- The kernel of `moebius` consists of the two matrices `1` and `-1`. -/
theorem moebius_eq_one_iff (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    moebius g = 1 ↔ g = 1 ∨ g = -1 := by
  rw [← PoincareExtensionSanity.poincareExtension_eq_self_iff]
  exact ⟨fun h p => DFunLike.congr_fun h p, fun h => IsometryEquiv.ext h⟩

/-- The reflection `(z, t) ↦ (conj z, t)`, an isometry that reverses the orientation, is not the
isometry of any matrix of `SL(2, ℂ)`. -/
theorem reflection_notMem_range_moebius : reflection ∉ moebius.range := by
  rintro ⟨g, hg⟩
  have hp : ∀ p : UpperHalfSpace, poincareExtension g p = mk (conj p.z) p.t p.t_pos :=
    fun p => DFunLike.congr_fun hg p
  obtain ⟨-, -, hd, hz⟩ := PoincareExtensionSanity.poincareExtension_of_heights g
    (congrArg UpperHalfSpace.t (hp (mk 0 1 one_pos)))
    (congrArg UpperHalfSpace.t (hp (mk 0 2 two_pos)))
  have hd0 : conj (g 1 1) ≠ 0 := fun h0 => by simp [h0] at hd
  have hb : g 0 1 = 0 := by
    have := (hz (mk 0 1 one_pos)).symm.trans (congrArg UpperHalfSpace.z (hp (mk 0 1 one_pos)))
    simpa [hd0] using this
  have h1 : g 0 0 * conj (g 1 1) = 1 := by
    have := (hz (mk 1 1 one_pos)).symm.trans (congrArg UpperHalfSpace.z (hp (mk 1 1 one_pos)))
    simpa [hb] using this
  have hI : g 0 0 * Complex.I * conj (g 1 1) = -Complex.I := by
    have := (hz (mk Complex.I 1 one_pos)).symm.trans
      (congrArg UpperHalfSpace.z (hp (mk Complex.I 1 one_pos)))
    simpa [hb] using this
  have h2 : Complex.I = -Complex.I := by
    calc Complex.I = g 0 0 * conj (g 1 1) * Complex.I := by rw [h1, one_mul]
      _ = g 0 0 * Complex.I * conj (g 1 1) := by ring
      _ = -Complex.I := hI
  have h3 : (2 : ℂ) * Complex.I = 0 := by linear_combination h2
  simp at h3

end Hyperbolic.UpperHalfSpaceSanity
