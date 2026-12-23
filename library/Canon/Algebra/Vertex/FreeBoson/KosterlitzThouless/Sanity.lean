import Canon.Algebra.Vertex.FreeBoson.KosterlitzThouless

namespace FreeBoson

/-- Unfolding of the momentum-winding map.
Catalogue: qt-con-kosterlitz-thouless-point-of-the-c-1-compactified-boson. -/
private lemma mw' (R : ℝ) (nm : ℤ × ℤ) :
    momentumWinding R nm = (nm.1 / R + nm.2 * R / 2, nm.1 / R - nm.2 * R / 2) := rfl

/-- `√2 · √2 = 2`.
Catalogue: qt-con-kosterlitz-thouless-point-of-the-c-1-compactified-boson. -/
private lemma sqrt_two_mul_self' : Real.sqrt 2 * Real.sqrt 2 = 2 :=
  Real.mul_self_sqrt (by norm_num)

/-- `√2 > 0`.
Catalogue: qt-con-kosterlitz-thouless-point-of-the-c-1-compactified-boson. -/
private lemma sqrt_two_pos' : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos

/-- Dividing by `√2/2` is multiplying by `√2`.
Catalogue: qt-con-kosterlitz-thouless-point-of-the-c-1-compactified-boson. -/
private lemma div_half_sqrt_two (x : ℝ) : x / (Real.sqrt 2 / 2) = x * Real.sqrt 2 := by
  rw [div_eq_iff (by positivity)]
  linear_combination (-x / 2) * sqrt_two_mul_self'

/-- The electric operator `V_{1,0}` is marginal at the Kosterlitz–Thouless radius: its conformal
weights are `(1, 1)`.
Catalogue: qt-con-kosterlitz-thouless-point-of-the-c-1-compactified-boson. -/
theorem conformalWeight_kosterlitzThoulessRadius_electric :
    conformalWeight kosterlitzThoulessRadius (1, 0) = (1, 1) := by
  have hp : momentumWinding kosterlitzThoulessRadius (1, 0) = (Real.sqrt 2, Real.sqrt 2) := by
    rw [mw', kosterlitzThoulessRadius]
    ext <;> simp only [Int.cast_one, Int.cast_zero, div_half_sqrt_two] <;> ring
  rw [conformalWeight, hp]
  ext <;> norm_num [Real.sq_sqrt]

/-- The magnetic operator `V_{0,4}` is marginal at the Kosterlitz–Thouless radius: its conformal
weights are `(1, 1)`.
Catalogue: qt-con-kosterlitz-thouless-point-of-the-c-1-compactified-boson. -/
theorem conformalWeight_kosterlitzThoulessRadius_magnetic :
    conformalWeight kosterlitzThoulessRadius (0, 4) = (1, 1) := by
  have hp : momentumWinding kosterlitzThoulessRadius (0, 4) = (Real.sqrt 2, -Real.sqrt 2) := by
    rw [mw', kosterlitzThoulessRadius]
    ext <;> push_cast <;> ring
  rw [conformalWeight, hp]
  ext <;> norm_num [neg_sq, Real.sq_sqrt]

/-- The Kosterlitz–Thouless point is where the gaussian line meets the orbifold line: it is the
`ℤ₂`-orbifold at its self-dual radius `√2`.
Catalogue: qt-con-kosterlitz-thouless-point-of-the-c-1-compactified-boson. -/
theorem kosterlitzThoulessPoint_eq_orbifoldPoint :
    (kosterlitzThoulessPoint : ℝ × ℝ) = orbifoldPoint (Real.sqrt 2) := by
  show gaussianPoint kosterlitzThoulessRadius = orbifoldPoint (Real.sqrt 2)
  have h : Real.sqrt 2 / 2 ≤ 2 * Real.sqrt 2 := by linarith [sqrt_two_pos']
  simp only [gaussianPoint, orbifoldPoint, kosterlitzThoulessRadius, div_half_sqrt_two,
    Real.div_sqrt, max_self, sub_self]
  rw [max_eq_right h]

/-- The Kosterlitz–Thouless point is not the self-dual (`SU(2) × SU(2)`) point `R = √2`, the
other multicritical point of the gaussian line.
Catalogue: qt-con-kosterlitz-thouless-point-of-the-c-1-compactified-boson. -/
theorem kosterlitzThoulessPoint_ne_selfDual :
    (kosterlitzThoulessPoint : ℝ × ℝ) ≠ gaussianPoint (Real.sqrt 2) := by
  show gaussianPoint kosterlitzThoulessRadius ≠ gaussianPoint (Real.sqrt 2)
  intro h
  have h1 := congrArg Prod.fst h
  have hle : Real.sqrt 2 / 2 ≤ 2 * Real.sqrt 2 := by linarith [sqrt_two_pos']
  simp only [gaussianPoint, kosterlitzThoulessRadius,
    div_half_sqrt_two, Real.div_sqrt, max_self] at h1
  rw [max_eq_right hle] at h1
  linarith [sqrt_two_pos']

/-- The unit-winding charge `(p, p̄) = (√2/4, -√2/4)` of `V_{0,1}` lies in the lattice.
Catalogue: qt-con-kosterlitz-thouless-point-of-the-c-1-compactified-boson. -/
theorem winding_mem_kosterlitzThoulessLattice :
    (Real.sqrt 2 / 4, -(Real.sqrt 2 / 4)) ∈ kosterlitzThoulessLattice := by
  unfold kosterlitzThoulessLattice momentumLattice
  refine AddMonoidHom.mem_range.mpr ⟨(0, 1), ?_⟩
  rw [mw', kosterlitzThoulessRadius]
  ext <;> push_cast <;> ring

/-- The charge `(√2/4, √2/4)` (the unit momentum charge of the dual radius `2√2`) is not in the
lattice.
Catalogue: qt-con-kosterlitz-thouless-point-of-the-c-1-compactified-boson. -/
theorem dualMomentum_not_mem_kosterlitzThoulessLattice :
    (Real.sqrt 2 / 4, Real.sqrt 2 / 4) ∉ kosterlitzThoulessLattice := by
  unfold kosterlitzThoulessLattice momentumLattice
  rintro h
  obtain ⟨⟨n, m⟩, hnm⟩ := AddMonoidHom.mem_range.mp h
  rw [mw', kosterlitzThoulessRadius] at hnm
  have e1 := congrArg Prod.fst hnm
  have e2 := congrArg Prod.snd hnm
  simp only [div_half_sqrt_two] at e1 e2
  have h4 : Real.sqrt 2 * (4 * n) = Real.sqrt 2 * 1 := by linear_combination 2 * e1 + 2 * e2
  have h4' : ((4 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
    push_cast
    exact mul_left_cancel₀ sqrt_two_pos'.ne' h4
  have := Int.cast_injective h4'
  omega

end FreeBoson
