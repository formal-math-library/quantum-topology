/-
The theta graph as a graph clasper: two nodes joined by three bands, on a torus in `ℝ × ℂ`.
-/
import Canon.Lemmas.Clasper.HexLattice
import Canon.Lemmas.Clasper.SurgeryTube
import Canon.Lemmas.Clasper.MoebiusLoop

/-!
# The theta clasper

The hexagonal lattice of mesh `26/5`, divided by its translations, is the theta graph drawn on a
torus.  The quotient map is the map `Clasper.torusFold` of `ℝ × ℂ`, which rolls the plane up
around both directions onto a torus of revolution and takes the height across the plane to the
distance from the core of the solid torus.  It turns the rigid star charts of two neighbouring
nodes into an atlas of a graph clasper with two nodes and three edges.

## Main definitions and results

* `Clasper.torusFold`, `Clasper.torusShift`, `Clasper.torusFold_eq_iff`: the fold, and the
  translations that generate its identifications.
* `Clasper.isAtlas_theta`, `Clasper.thetaClasper`: the graph clasper.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-! ### The fold -/

/-- The first angle of the fold, `π (x / (39/5) - y / L)` at `ζ = x + y i`, where `L = 13 √3/5`. -/
def torusLongitude (p : ℝ × ℂ) : ℝ :=
  Real.pi * (p.2.re * (5 / 39) - p.2.im * (5 / (13 * Real.sqrt 3)))

/-- The second angle of the fold, `π (x / (39/5) + y / L)` at `ζ = x + y i`, where `L = 13 √3/5`. -/
def torusLatitude (p : ℝ × ℂ) : ℝ :=
  Real.pi * (p.2.re * (5 / 39) + p.2.im * (5 / (13 * Real.sqrt 3)))

/-- The fold of `ℝ × ℂ` onto a torus of revolution: the two angles run around the torus and the
height, plus `2`, is the distance from the core. -/
def torusFold (p : ℝ × ℂ) : ℝ × ℂ :=
  ((2 + p.1) * Real.sin (torusLatitude p),
    ((6 + (2 + p.1) * Real.cos (torusLatitude p) : ℝ) : ℂ) *
      Complex.exp ((torusLongitude p : ℂ) * Complex.I))

/-- The fold is smooth. -/
theorem contDiff_torusFold : ContDiff ℝ ∞ torusFold := by
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have hA : ContDiff ℝ ∞ torusLongitude :=
    contDiff_const.mul ((hre.mul contDiff_const).sub (him.mul contDiff_const))
  have hB : ContDiff ℝ ∞ torusLatitude :=
    contDiff_const.mul ((hre.mul contDiff_const).add (him.mul contDiff_const))
  have hr : ContDiff ℝ ∞ fun p : ℝ × ℂ => 2 + p.1 := contDiff_const.add contDiff_fst
  unfold torusFold
  refine ContDiff.prodMk (hr.mul (Real.contDiff_sin.comp hB)) (ContDiff.mul ?_ ?_)
  · exact Complex.ofRealCLM.contDiff.comp
      (contDiff_const.add (hr.mul (Real.contDiff_cos.comp hB)))
  · exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hA).mul contDiff_const)

/-- The Jacobian determinant of the fold. -/
theorem det_fderiv_torusFold (p : ℝ × ℂ) :
    (fderiv ℝ torusFold p).det = 2 * (Real.pi * (5 / 39)) * (Real.pi * (5 / (13 * Real.sqrt 3))) *
      (2 + p.1) * (6 + (2 + p.1) * Real.cos (torusLatitude p)) := by
  have h1 : HasFDerivAt (fun y : ℝ × ℂ => y.1) (ContinuousLinearMap.fst ℝ ℝ ℂ) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun y : ℝ × ℂ => y.2) (ContinuousLinearMap.snd ℝ ℝ ℂ) p := hasFDerivAt_snd
  have hre := Complex.reCLM.hasFDerivAt.comp p h2
  have him := Complex.imCLM.hasFDerivAt.comp p h2
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 5 / (13 * Real.sqrt 3) := ⟨_, rfl⟩
  have hA : HasFDerivAt torusLongitude (Real.pi • ((5 / 39 : ℝ) •
      Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ) -
      c • Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) p := by
    unfold torusLongitude
    rw [hc]
    exact ((hre.mul_const (5 / 39 : ℝ)).sub
      (him.mul_const (5 / (13 * Real.sqrt 3)))).const_mul Real.pi
  have hB : HasFDerivAt torusLatitude (Real.pi • ((5 / 39 : ℝ) •
      Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ) +
      c • Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) p := by
    unfold torusLatitude
    rw [hc]
    exact ((hre.mul_const (5 / 39 : ℝ)).add
      (him.mul_const (5 / (13 * Real.sqrt 3)))).const_mul Real.pi
  have hr := h1.const_add (2 : ℝ)
  have hH := hr.mul hB.sin
  have hR := (hr.mul hB.cos).const_add (6 : ℝ)
  have hexp := ((Complex.ofRealCLM.hasFDerivAt.comp p hA).mul_const Complex.I).cexp
  have h := hH.prodMk ((Complex.ofRealCLM.hasFDerivAt.comp p hR).mul hexp)
  have hst : HasFDerivAt torusFold _ p := h
  rw [hst.fderiv, ← hc]
  rw [ContinuousLinearMap.det, Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp [Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
    Manifold3.realComplexBasis_repr_two, Manifold3.realComplexBasis_zero,
    Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.cos_ofReal_re,
    Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  generalize torusLongitude p = A
  generalize torusLatitude p = B
  linear_combination (2 * Real.pi ^ 2 * (5 / 39) * c * (2 + p.1) * (6 + (2 + p.1) * Real.cos B)) *
    (Real.sin_sq_add_cos_sq B * (Real.sin A ^ 2 + Real.cos A ^ 2) + Real.sin_sq_add_cos_sq A)

/-- The fold preserves the standard orientation where the height is less than `1` in absolute
value. -/
theorem preservesAt_torusFold {p : ℝ × ℂ} (hp : |p.1| < 1) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      torusFold p := by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [det_fderiv_torusFold]
  obtain ⟨h1, h2⟩ := abs_lt.1 hp
  have hc := Real.neg_one_le_cos (torusLatitude p)
  have hR : 0 < 6 + (2 + p.1) * Real.cos (torusLatitude p) := by nlinarith
  have hr : 0 < 2 + p.1 := by linarith
  have := Real.pi_pos
  have : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  positivity

/-! ### The translations -/

/-- The translation of the plane by `a u + b v`, where `u = 26/5 (1 - e^{2πi/3})` and
`v = 26/5 (1 - e^{4πi/3})` span the lattice of the translations of the hexagonal lattice. -/
def torusShift (n : ℤ × ℤ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1, p.2 + ⟨39 / 5 * (n.1 + n.2), 13 * Real.sqrt 3 / 5 * (n.2 - n.1)⟩)

/-- On the heights less than `1` in absolute value the fold identifies two points exactly when a
translation of the lattice carries one to the other. -/
theorem torusFold_eq_iff {p p' : ℝ × ℂ} (hp : |p.1| < 1) (hp' : |p'.1| < 1) :
    torusFold p = torusFold p' ↔ ∃ n, torusShift n p = p' := by
  obtain ⟨a1, a2⟩ := abs_lt.1 hp
  obtain ⟨a1', a2'⟩ := abs_lt.1 hp'
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs0 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'
  constructor
  · intro h
    have h1 : (2 + p.1) * Real.sin (torusLatitude p) = (2 + p'.1) * Real.sin (torusLatitude p') :=
      congrArg Prod.fst h
    have h2 : ((6 + (2 + p.1) * Real.cos (torusLatitude p) : ℝ) : ℂ) *
          Complex.exp ((torusLongitude p : ℂ) * Complex.I) =
        ((6 + (2 + p'.1) * Real.cos (torusLatitude p') : ℝ) : ℂ) *
          Complex.exp ((torusLongitude p' : ℂ) * Complex.I) := congrArg Prod.snd h
    have hc := Real.neg_one_le_cos (torusLatitude p)
    have hc' := Real.neg_one_le_cos (torusLatitude p')
    have hR : 0 < 6 + (2 + p.1) * Real.cos (torusLatitude p) := by nlinarith
    have hR' : 0 < 6 + (2 + p'.1) * Real.cos (torusLatitude p') := by nlinarith
    have h4 := congrArg norm h2
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one,
      mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hR.le,
      Real.norm_of_nonneg hR'.le] at h4
    rw [h4] at h2
    have h5 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hR'.ne') h2
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h5
    have hA : torusLongitude p' = torusLongitude p - k * (2 * Real.pi) := by
      have := congrArg Complex.im hk
      simp at this
      linarith
    have hcos : (2 + p.1) * Real.cos (torusLatitude p) =
        (2 + p'.1) * Real.cos (torusLatitude p') := by linarith
    have hrr : p'.1 = p.1 := by
      have e := Real.sin_sq_add_cos_sq (torusLatitude p)
      have e' := Real.sin_sq_add_cos_sq (torusLatitude p')
      have : (2 + p'.1) ^ 2 = (2 + p.1) ^ 2 := by
        linear_combination -((2 + p.1) * Real.sin (torusLatitude p) +
            (2 + p'.1) * Real.sin (torusLatitude p')) * h1 -
          ((2 + p.1) * Real.cos (torusLatitude p) +
            (2 + p'.1) * Real.cos (torusLatitude p')) * hcos +
          (2 + p.1) ^ 2 * e - (2 + p'.1) ^ 2 * e'
      nlinarith
    rw [hrr] at h1 hcos
    have hang : (torusLatitude p' : Real.Angle) = torusLatitude p :=
      Real.Angle.cos_sin_inj (mul_left_cancel₀ (by linarith) hcos.symm)
        (mul_left_cancel₀ (by linarith) h1.symm)
    obtain ⟨l, hl⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
    refine ⟨(-k, l), Prod.ext hrr.symm ?_⟩
    have hπ := Real.pi_ne_zero
    unfold torusLongitude at hA
    unfold torusLatitude at hl
    have hA' : (p'.2.re - p.2.re) * (5 / 39) - (p'.2.im - p.2.im) * (5 / (13 * Real.sqrt 3)) =
        -2 * k := mul_left_cancel₀ hπ (by linear_combination hA)
    have hB' : (p'.2.re - p.2.re) * (5 / 39) + (p'.2.im - p.2.im) * (5 / (13 * Real.sqrt 3)) =
        2 * l := mul_left_cancel₀ hπ (by linear_combination hl)
    have hq : (5 : ℝ) / (13 * Real.sqrt 3) * (13 * Real.sqrt 3 / 5) = 1 := by field_simp
    apply Complex.ext
    · show p.2.re + 39 / 5 * ((-k : ℤ) + (l : ℤ) : ℝ) = p'.2.re
      push_cast
      linear_combination -(39 / 10) * hA' - (39 / 10) * hB'
    · show p.2.im + 13 * Real.sqrt 3 / 5 * ((l : ℤ) - (-k : ℤ) : ℝ) = p'.2.im
      push_cast
      linear_combination (13 * Real.sqrt 3 / 10) * hA' - (13 * Real.sqrt 3 / 10) * hB' +
        (p'.2.im - p.2.im) * hq
  · rintro ⟨n, rfl⟩
    have hA : torusLongitude (torusShift n p) = torusLongitude p + n.1 * (2 * Real.pi) := by
      simp only [torusLongitude, torusShift, Complex.add_re, Complex.add_im]
      field_simp
      ring
    have hB : torusLatitude (torusShift n p) = torusLatitude p + n.2 * (2 * Real.pi) := by
      simp only [torusLatitude, torusShift, Complex.add_re, Complex.add_im]
      field_simp
      ring
    unfold torusFold
    rw [hA, hB, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
    have he : Complex.exp (((torusLongitude p + n.1 * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((torusLongitude p : ℂ) * Complex.I) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨n.1, by push_cast; ring⟩
    rw [he]
    rfl

/-! ### The theta clasper -/

/-- The incidences of the theta clasper: the edge `k` joins slot `k` of the node `0`, at its end
`false`, with slot `k` of the node `1`, at its end `true`. -/
def thetaEnds : Fin 0 ⊕ Fin 0 ⊕ Fin 2 × Fin 3 ≃ Fin 3 × Bool where
  toFun := Sum.elim (fun l => l.elim0) (Sum.elim (fun d => d.elim0)
    (fun vs => (vs.2, decide (vs.1 = 1))))
  invFun eb := Sum.inr (Sum.inr (if eb.2 then 1 else 0, eb.1))
  left_inv := by decide
  right_inv := by decide

/-- The positions of the two nodes before folding: at `0`, and at `26/5` facing the first. -/
def thetaPlace : Fin 0 ⊕ Fin 0 ⊕ Fin 2 → ℝ × ℂ → ℝ × ℂ :=
  Sum.elim (fun l => l.elim0) (Sum.elim (fun d => d.elim0)
    (fun v => if v = 0 then id else rigidChart (-1) (26 / 5)))

/-- The star charts of the theta clasper. -/
def thetaChart (c : Fin 0 ⊕ Fin 0 ⊕ Fin 2) : ℝ × ℂ → ℝ × ℂ := torusFold ∘ thetaPlace c

/-- The translation by which the band at slot `k` of the first node is the band at slot `k` of the
second one. -/
def thetaShift (k : Fin 3) : ℤ × ℤ := if k = 0 then (0, 0) else if k = 1 then (1, 0) else (0, 1)

/-- The translation `thetaShift k` is by `26/5 (1 - e^{2πik/3})`. -/
theorem torusShift_thetaShift (k : Fin 3) (p : ℝ × ℂ) :
    torusShift (thetaShift k) p = (p.1, p.2 + 26 / 5 * (1 - slotDir k)) := by
  fin_cases k
  all_goals
    refine Prod.ext rfl (Complex.ext ?_ ?_)
    all_goals simp [torusShift, thetaShift, slotDir_eq_cases] <;> ring

/-- The translation `-thetaShift k` is by `26/5 (e^{2πik/3} - 1)`. -/
theorem torusShift_neg_thetaShift (k : Fin 3) (p : ℝ × ℂ) :
    torusShift (-thetaShift k) p = (p.1, p.2 - 26 / 5 * (1 - slotDir k)) := by
  fin_cases k
  all_goals
    refine Prod.ext rfl (Complex.ext ?_ ?_)
    all_goals simp [torusShift, thetaShift, slotDir_eq_cases] <;> ring

/-- Different ends of the theta graph at one place are the two ends of one edge. -/
private theorem mem_pair_of_thetaEnds {x y : Fin 0 ⊕ Fin 0 ⊕ Fin 2 × Fin 3} (hxy : x ≠ y)
    (he : (thetaEnds x).1 = (thetaEnds y).1) :
    ∃ k, (x = Sum.inr (Sum.inr (0, k)) ∧ y = Sum.inr (Sum.inr (1, k))) ∨
      (x = Sum.inr (Sum.inr (1, k)) ∧ y = Sum.inr (Sum.inr (0, k))) := by
  rcases x with l | d | ⟨v, k⟩
  · exact l.elim0
  · exact d.elim0
  rcases y with l | d | ⟨v', k'⟩
  · exact l.elim0
  · exact d.elim0
  obtain rfl : k = k' := he
  refine ⟨k, ?_⟩
  fin_cases v <;> fin_cases v'
  exacts [absurd rfl hxy, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, absurd rfl hxy]

/-- The chart of the first node and that of the second agree on the band at slot `k`. -/
theorem torusShift_slotRot (k : Fin 3) (q : ℝ × ℂ) :
    torusShift (thetaShift k) (slotRot k q) =
      rigidChart (-1) (26 / 5) (slotRot k (stdFlip false q)) := by
  rw [torusShift_thetaShift]
  refine Prod.ext (by simp [rigidChart, slotRot, stdFlip]) ?_
  simp [rigidChart, slotRot, stdFlip]
  ring

/-- The chart of the second node and that of the first agree on the band at slot `k`. -/
theorem torusShift_rigidChart (k : Fin 3) (q : ℝ × ℂ) :
    torusShift (-thetaShift k) (rigidChart (-1) (26 / 5) (slotRot k q)) =
      slotRot k (stdFlip false q) := by
  rw [torusShift_neg_thetaShift]
  refine Prod.ext (by simp [rigidChart, slotRot, stdFlip]) ?_
  simp [rigidChart, slotRot, stdFlip]
  ring

/-- A short vector of the lattice is `0`. -/
private theorem shift_eq_zero {n : ℤ × ℤ}
    (h : ‖(⟨39 / 5 * (n.1 + n.2), 13 * Real.sqrt 3 / 5 * (n.2 - n.1)⟩ : ℂ)‖ < 42 / 5) :
    n = 0 := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h1 := mul_self_lt_mul_self (norm_nonneg _) h
  rw [← sq, Complex.sq_norm, Complex.normSq_apply] at h1
  dsimp only at h1
  have h2 : 3 * ((n.1 + n.2 : ℤ) : ℝ) ^ 2 + ((n.2 - n.1 : ℤ) : ℝ) ^ 2 < 4 := by
    push_cast
    nlinarith
  have h3 : 3 * (n.1 + n.2) ^ 2 + (n.2 - n.1) ^ 2 < 4 := by exact_mod_cast h2
  obtain ⟨a, b⟩ := n
  have hb1 : -1 ≤ a + b ∧ a + b ≤ 1 := by constructor <;> nlinarith [sq_nonneg (b - a)]
  have hb2 : -1 ≤ b - a ∧ b - a ≤ 1 := by constructor <;> nlinarith [sq_nonneg (a + b)]
  obtain ⟨c1, c2⟩ := hb1
  obtain ⟨d1, d2⟩ := hb2
  have hs' : a + b = -1 ∨ a + b = 0 ∨ a + b = 1 := by omega
  have hd' : b - a = -1 ∨ b - a = 0 ∨ b - a = 1 := by omega
  have : a = 0 ∧ b = 0 := by
    rcases hs' with hs' | hs' | hs' <;> rcases hd' with hd' | hd' | hd' <;>
      first
        | omega
        | (simp only [hs', hd'] at h3; norm_num at h3)
  simp [this.1, this.2]

/-- A vector of the lattice at distance less than `42/5` from `26/5` is `26/5 (1 - e^{2πik/3})`
for some slot `k`. -/
private theorem shift_eq_thetaShift {n : ℤ × ℤ}
    (h : ‖(⟨39 / 5 * (n.1 + n.2), 13 * Real.sqrt 3 / 5 * (n.2 - n.1)⟩ : ℂ) - 26 / 5‖ < 42 / 5) :
    ∃ k, n = thetaShift k := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h1 := mul_self_lt_mul_self (norm_nonneg _) h
  rw [← sq, Complex.sq_norm, Complex.normSq_apply] at h1
  simp at h1
  have h2 : ((3 * (n.1 + n.2) - 2 : ℤ) : ℝ) ^ 2 + 3 * ((n.2 - n.1 : ℤ) : ℝ) ^ 2 < 11 := by
    push_cast
    nlinarith
  have h3 : (3 * (n.1 + n.2) - 2) ^ 2 + 3 * (n.2 - n.1) ^ 2 < 11 := by exact_mod_cast h2
  obtain ⟨a, b⟩ := n
  have hb1 : 0 ≤ a + b ∧ a + b ≤ 1 := by constructor <;> nlinarith [sq_nonneg (b - a)]
  have hb2 : -1 ≤ b - a ∧ b - a ≤ 1 := by constructor <;> nlinarith [sq_nonneg (3 * (a + b) - 2)]
  obtain ⟨c1, c2⟩ := hb1
  obtain ⟨d1, d2⟩ := hb2
  have : (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-- The placement of a node keeps the first coordinate. -/
private theorem thetaPlace_fst (c : Fin 0 ⊕ Fin 0 ⊕ Fin 2) (p : ℝ × ℂ) :
    (thetaPlace c p).1 = p.1 := by
  rcases c with l | d | v
  · exact l.elim0
  · exact d.elim0
  · fin_cases v <;> rfl

/-- The folded star charts of the two nodes form an atlas of a surface with two nodes and three
edges. -/
theorem isAtlas_theta :
    IsAtlas (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex) ∅
      (fun l : Fin 0 => thetaChart (Sum.inl l) '' stdAnnulus)
      (fun d : Fin 0 => thetaChart (Sum.inr (Sum.inl d)) '' stdDisc)
      (fun v => thetaChart (Sum.inr (Sum.inr v)) '' stdDisc)
      (fun e => thetaChart (endConstituent (thetaEnds.symm (e, false))) ''
        (slotRot (endSlot (thetaEnds.symm (e, false))) '' stdBand))
      thetaEnds (fun _ => false) thetaChart := by
  have hplace : ∀ c : Fin 0 ⊕ Fin 0 ⊕ Fin 2, ∃ a b : ℂ, a ≠ 0 ∧ thetaPlace c = rigidChart a b := by
    rintro (l | d | v)
    · exact l.elim0
    · exact d.elim0
    · fin_cases v
      · exact ⟨1, 0, one_ne_zero, funext fun p => by simp [thetaPlace, rigidChart]⟩
      · exact ⟨-1, 26 / 5, by simp, rfl⟩
  refine isAtlas_folded ∅ thetaEnds _ thetaPlace torusShift torusFold ?_ ?_ ?_ ?_ ?_ ?_
    (fun l => l.elim0) (fun _ _ _ => id) (fun d => d.elim0)
  · intro c
    obtain ⟨a, b, ha, h⟩ := hplace c
    rw [h]
    exact rigidChart_injective ha b
  · intro c
    obtain ⟨a, b, ha, h⟩ := hplace c
    rw [h]
    exact (contDiff_torusFold.comp (contDiff_rigidChart a b)).contMDiff.contMDiffOn
  · intro c p hp
    obtain ⟨a, b, ha, h⟩ := hplace c
    rw [h]
    exact (preservesAt_torusFold (p := rigidChart a b p)
      (show |p.1| < 1 from abs_fst_lt_one_of_mem_chartDomain c hp)).comp
        (preservesAt_rigidChart ha b p)
      (contDiff_torusFold.contMDiff.mdifferentiableAt (by simp))
      ((contDiff_rigidChart a b).contMDiff.mdifferentiableAt (by simp))
  · intro c c' p p' hp hp'
    exact torusFold_eq_iff (by rw [thetaPlace_fst]; exact abs_fst_lt_one_of_mem_chartDomain c hp)
      (by rw [thetaPlace_fst]; exact abs_fst_lt_one_of_mem_chartDomain c' hp')
  · intro x y hxy he
    obtain ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := mem_pair_of_thetaEnds hxy he
    · exact ⟨thetaShift k, torusShift_slotRot k⟩
    · exact ⟨-thetaShift k, torusShift_rigidChart k⟩
  · rintro n (l | d | v) (l' | d' | v') p p' hp hp' h
    all_goals first | exact l.elim0 | exact d.elim0 | exact l'.elim0 | exact d'.elim0 | skip
    have hn := norm_lt_of_mem_chartDomain _ hp
    have hn' := norm_lt_of_mem_chartDomain _ hp'
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    fin_cases v <;> fin_cases v'
    · left
      simp [thetaPlace, torusShift] at h1 h2
      have hn0 : n = 0 := shift_eq_zero (by
        have e := congrArg (fun z => z - p.2) h2
        simp only [add_sub_cancel_left] at e
        rw [e]
        exact lt_of_le_of_lt (norm_sub_le _ _) (by linarith))
      subst hn0
      refine ⟨rfl, Prod.ext h1 (Complex.ext ?_ ?_)⟩
      · simpa using congrArg Complex.re h2
      · simpa using congrArg Complex.im h2
    · simp [thetaPlace, torusShift, rigidChart] at h1 h2
      obtain ⟨k, rfl⟩ := shift_eq_thetaShift (n := n) (by
        rw [show (_ : ℂ) - 26 / 5 = -p'.2 - p.2 by linear_combination h2]
        exact lt_of_le_of_lt (norm_sub_le _ _) (by rw [norm_neg]; linarith))
      exact Or.inr ⟨Sum.inr (Sum.inr (0, k)), Sum.inr (Sum.inr (1, k)), by simp, rfl, rfl, rfl,
        torusShift_slotRot k⟩
    · simp [thetaPlace, torusShift, rigidChart] at h1 h2
      obtain ⟨k, hk⟩ := shift_eq_thetaShift (n := -n) (by
        refine lt_of_le_of_lt (le_of_eq (congrArg norm (?_ : _ = -p'.2 - p.2)))
          (lt_of_le_of_lt (norm_sub_le (-p'.2) p.2) (by rw [norm_neg]; linarith))
        apply Complex.ext
        · have := congrArg Complex.re h2
          simp at this ⊢
          linarith
        · have := congrArg Complex.im h2
          simp at this ⊢
          linarith)
      obtain rfl : n = -thetaShift k := by rw [← hk, neg_neg]
      exact Or.inr ⟨Sum.inr (Sum.inr (1, k)), Sum.inr (Sum.inr (0, k)), by simp, rfl, rfl, rfl,
        torusShift_rigidChart k⟩
    · left
      simp [thetaPlace, torusShift, rigidChart] at h1 h2
      have hn0 : n = 0 := shift_eq_zero (by
        refine lt_of_le_of_lt (le_of_eq (congrArg norm (?_ : _ = p.2 - p'.2)))
          (lt_of_le_of_lt (norm_sub_le _ _) (by linarith))
        linear_combination h2)
      subst hn0
      refine ⟨rfl, Prod.ext h1 (Complex.ext ?_ ?_)⟩
      · simpa using congrArg Complex.re h2
      · simpa using congrArg Complex.im h2

/-- The theta clasper: two nodes joined by three edges, in `ℝ × ℂ`. -/
def thetaClasper :
    GraphClasper (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (∅ : Set (ℝ × ℂ)) where
  numLeaves := 0
  numDiskLeaves := 0
  numNodes := 2
  numEdges := 3
  leaf l := thetaChart (Sum.inl l) '' stdAnnulus
  diskLeaf d := thetaChart (Sum.inr (Sum.inl d)) '' stdDisc
  node v := thetaChart (Sum.inr (Sum.inr v)) '' stdDisc
  edge e := thetaChart (endConstituent (thetaEnds.symm (e, false))) ''
    (slotRot (endSlot (thetaEnds.symm (e, false))) '' stdBand)
  exists_atlas' := ⟨thetaEnds, fun _ => false, thetaChart, isAtlas_theta⟩

end Clasper
