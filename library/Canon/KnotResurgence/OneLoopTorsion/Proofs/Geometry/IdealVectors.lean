/-
Vectors at the vertices of ideal tetrahedra and the matrices that pair their faces.
-/
import Canon.Bridge.Proofs.Hyperbolic.Space
import Canon.Geometry.Hyperbolic.TetrahedronShape
import Canon.KnotResurgence.CuspLoop
import Canon.KnotResurgence.ShapeHolonomy
import Canon.Lemmas.Hyperbolic.MoebiusAction
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEightRigidity
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealGluing.EdgeWalk
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.CrossRatio

/-!
# Null vectors at ideal vertices

A point at infinity is a line in `ℂ²`, and a vector on the line a horosphere at the point.  Two
triples of vectors whose determinants agree in absolute value pair by pair differ by phases and a
matrix of determinant one, unique up to its action.  For the standard vertices `∞, 0, 1, z` the
cross ratio in an even order of the vertices is the parameter of the first edge.

## Main results

* `SpineCalculus.exists_nullForm_mulVec_eq`: triples of horospheres are congruent.
* `SpineCalculus.toIsometryEquiv_eq_of_nullForm_mulVec_eq`: uniquely.
* `SpineCalculus.crossRatio_standardVector`: the parameters as cross ratios.
* `SpineCalculus.sq_eq_one_of_mulVec_eq`: without fixed points, a horosphere is kept by
  parabolics only.
-/

noncomputable section

open Matrix Canon Canon.IdealTetrahedron
open scoped MatrixGroups ComplexConjugate OnePoint

namespace SpineCalculus

variable {v w x y : Fin 2 → ℂ}

/-- The determinant is linear in the first vector. -/
@[simp]
theorem vecDet_smul_left (c : ℂ) (v w : Fin 2 → ℂ) : vecDet (c • v) w = c * vecDet v w := by
  simp [vecDet]
  ring

/-- The determinant is linear in the second vector. -/
@[simp]
theorem vecDet_smul_right (c : ℂ) (v w : Fin 2 → ℂ) : vecDet v (c • w) = c * vecDet v w := by
  simp [vecDet]
  ring

/-- The determinant changes sign with the order. -/
theorem vecDet_swap (v w : Fin 2 → ℂ) : vecDet v w = -vecDet w v := by
  simp [vecDet]
  ring

/-- A vector has non-zero determinant only with non-zero vectors. -/
theorem ne_zero_of_vecDet_ne_zero (h : vecDet v w ≠ 0) : v ≠ 0 ∧ w ≠ 0 :=
  ⟨fun e => h (by simp [e, vecDet]), fun e => h (by simp [e, vecDet])⟩

/-- A third vector in the basis of two independent ones. -/
theorem eq_smul_add_smul (h : vecDet v w ≠ 0) (x : Fin 2 → ℂ) :
    x = (vecDet x w / vecDet v w) • v + (vecDet v x / vecDet v w) • w := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← add_div]
  rw [eq_div_iff h]
  fin_cases i <;> simp [vecDet] <;> ring

/-- Rescaling a vector rescales its null form by the squared absolute value. -/
theorem nullForm_smul (c : ℂ) (v : Fin 2 → ℂ) :
    nullForm (c • v) = Complex.normSq c • nullForm v := by
  ext a b
  simp [nullForm_apply, Complex.normSq_eq_conj_mul_self]
  ring

/-- Phases do not change the horosphere. -/
theorem nullForm_smul_of_norm_eq_one {c : ℂ} (hc : ‖c‖ = 1) (v : Fin 2 → ℂ) :
    nullForm (c • v) = nullForm v := by
  rw [nullForm_smul, Complex.normSq_eq_norm_sq, hc, one_pow, one_smul]

/-- Equal null forms come from vectors that differ by a phase. -/
theorem exists_phase_smul_eq (hw : w ≠ 0) (h : nullForm v = nullForm w) :
    ∃ ε : ℂ, ‖ε‖ = 1 ∧ v = ε • w := by
  obtain ⟨ε, -, rfl⟩ := IdealGluing.exists_smul_of_nullForm_eq hw h
  refine ⟨ε, ?_, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := Function.ne_iff.1 hw
  rw [nullForm_smul] at h
  have h' := congrFun₂ h i i
  simp [nullForm_apply, hi] at h'
  have h1 : Complex.normSq ε = 1 := by exact_mod_cast h'
  rw [Complex.normSq_eq_norm_sq] at h1
  nlinarith [norm_nonneg ε]

/-- Two triples of vectors whose determinants agree in absolute value pair by pair are congruent:
some matrix of determinant one carries the null forms of one to those of the other. -/
theorem exists_nullForm_mulVec_eq {p q : Fin 3 → Fin 2 → ℂ}
    (hp : ∀ i j, i ≠ j → vecDet (p i) (p j) ≠ 0)
    (hnorm : ∀ i j, ‖vecDet (p i) (p j)‖ = ‖vecDet (q i) (q j)‖) :
    ∃ g : SL(2, ℂ), ∀ i,
      nullForm ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ p i) = nullForm (q i) := by
  have hn : ∀ i j, i ≠ j → 0 < ‖vecDet (p i) (p j)‖ := fun i j h => norm_pos_iff.2 (hp i j h)
  have hq : ∀ i j, i ≠ j → vecDet (q i) (q j) ≠ 0 := fun i j h =>
    norm_pos_iff.1 (hnorm i j ▸ hn i j h)
  -- the coordinates of the third vectors
  set a := vecDet (p 2) (p 1) / vecDet (p 0) (p 1) with ha
  set b := vecDet (p 0) (p 2) / vecDet (p 0) (p 1) with hb
  set a' := vecDet (q 2) (q 1) / vecDet (q 0) (q 1) with ha'
  set b' := vecDet (q 0) (q 2) / vecDet (q 0) (q 1) with hb'
  set κ := vecDet (p 0) (p 1) / vecDet (q 0) (q 1) with hκdef
  have ha0 : a ≠ 0 := div_ne_zero (hp _ _ (by decide)) (hp _ _ (by decide))
  have hb0 : b ≠ 0 := div_ne_zero (hp _ _ (by decide)) (hp _ _ (by decide))
  have ha0' : a' ≠ 0 := div_ne_zero (hq _ _ (by decide)) (hq _ _ (by decide))
  have hb0' : b' ≠ 0 := div_ne_zero (hq _ _ (by decide)) (hq _ _ (by decide))
  have hna : ‖a'‖ = ‖a‖ := by simp [ha, ha', hnorm]
  have hnb : ‖b'‖ = ‖b‖ := by simp [hb, hb', hnorm]
  have hκ : ‖κ‖ = 1 := by
    rw [hκdef, norm_div, hnorm, div_self (norm_ne_zero_iff.2 (hq _ _ (by decide)))]
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (κ * (a' / a * (b / b'))) two_pos
  have hu1 : ‖u‖ = 1 := by
    have h := congrArg norm hu
    rw [norm_pow, norm_mul, norm_mul, norm_div a', norm_div b, hna, hnb, hκ,
      div_self (norm_ne_zero_iff.2 ha0), div_self (norm_ne_zero_iff.2 hb0)] at h
    nlinarith [norm_nonneg u, sq_nonneg (‖u‖ - 1)]
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu1]; exact one_ne_zero)
  set u' := κ / u with hu'
  set w₀ := u • q 0
  set w₁ := u' • q 1
  -- the linear map with `p 0 ↦ w₀`, `p 1 ↦ w₁`
  let G : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i k =>
    if k = 0 then (p 1 1 * w₀ i - p 0 1 * w₁ i) / vecDet (p 0) (p 1)
    else (p 0 0 * w₁ i - p 1 0 * w₀ i) / vecDet (p 0) (p 1)
  have hd := hp 0 1 (by decide)
  have hG0 : G *ᵥ p 0 = w₀ := by
    funext i
    fin_cases i <;> simp [G] <;> field_simp <;> simp [vecDet] <;> ring
  have hG1 : G *ᵥ p 1 = w₁ := by
    funext i
    fin_cases i <;> simp [G] <;> field_simp <;> simp [vecDet] <;> ring
  have hdetw : vecDet w₀ w₁ = vecDet (p 0) (p 1) := by
    simp only [w₀, w₁, hu', hκdef, vecDet_smul_left, vecDet_smul_right]
    field_simp [hq 0 1 (by decide)]
  have hmul : vecDet (G *ᵥ p 0) (G *ᵥ p 1) = G.det * vecDet (p 0) (p 1) := by
    simp [vecDet, Matrix.det_fin_two]
    ring
  have hdet : G.det = 1 := by
    rw [hG0, hG1, hdetw] at hmul
    exact (mul_eq_right₀ hd).1 hmul.symm
  refine ⟨⟨G, hdet⟩, Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩⟩
  · show nullForm (G *ᵥ p 0) = _
    rw [hG0, nullForm_smul_of_norm_eq_one hu1]
  · show nullForm (G *ᵥ p 1) = _
    rw [hG1, nullForm_smul_of_norm_eq_one (by rw [hu', norm_div, hκ, hu1, div_one])]
    rfl
  · show nullForm (G *ᵥ p 2) = nullForm (q 2)
    have h : G *ᵥ p 2 = (a * u / a') • q 2 := by
      conv_lhs => rw [eq_smul_add_smul hd (p 2)]
      rw [mulVec_add, mulVec_smul, mulVec_smul, hG0, hG1, ← ha, ← hb]
      conv_rhs => rw [eq_smul_add_smul (hq 0 1 (by decide)) (q 2), ← ha', ← hb']
      simp only [w₀, w₁, smul_add, smul_smul, hu']
      congr 1
      · congr 1
        field_simp
      · congr 1
        field_simp at hu ⊢
        linear_combination -hu
    rw [h, nullForm_smul_of_norm_eq_one]
    rw [norm_div, norm_mul, hu1, hna, mul_one, div_self (norm_ne_zero_iff.2 ha0)]

/-- A matrix of determinant one that fixes three independent lines is `1` or `-1`. -/
theorem eq_one_or_eq_neg_one_of_eigenvectors {g : SL(2, ℂ)} {p : Fin 3 → Fin 2 → ℂ}
    (hp : ∀ i j, i ≠ j → vecDet (p i) (p j) ≠ 0)
    (hg : ∀ i, ∃ c : ℂ, (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ p i = c • p i) : g = 1 ∨ g = -1 := by
  choose c hc using hg
  have hij : ∀ i j, i ≠ j → c i * c j = 1 := fun i j h => by
    have := IdealGluing.vecDet_mulVec g (p i) (p j)
    rw [hc, hc, vecDet_smul_left, vecDet_smul_right, ← mul_assoc] at this
    exact (mul_eq_right₀ (hp i j h)).1 this
  have h01 := hij 0 1 (by decide)
  have h02 := hij 0 2 (by decide)
  have h12 := hij 1 2 (by decide)
  have h0 : c 0 ≠ 0 := left_ne_zero_of_mul_eq_one h01
  have hsq : c 1 * c 1 = 1 := by
    have : c 2 = c 1 := mul_left_cancel₀ h0 (h02.trans h01.symm)
    rwa [this] at h12
  have heq : c 0 = c 1 := by linear_combination c 1 * h01 - c 0 * hsq
  have hG : ∀ x, (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x = c 1 • x := fun x => by
    conv_lhs => rw [eq_smul_add_smul (hp 0 1 (by decide)) x]
    conv_rhs => rw [eq_smul_add_smul (hp 0 1 (by decide)) x]
    rw [mulVec_add, mulVec_smul, mulVec_smul, hc, hc, heq, smul_add, smul_comm (c 1),
      smul_comm (c 1)]
  have e00 := congrFun (hG ![1, 0]) 0
  have e10 := congrFun (hG ![1, 0]) 1
  have e01 := congrFun (hG ![0, 1]) 0
  have e11 := congrFun (hG ![0, 1]) 1
  simp at e00 e10 e01 e11
  rcases mul_self_eq_one_iff.1 hsq with h | h
  · refine Or.inl (Subtype.ext ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e00, e01, e10, e11, h]
  · refine Or.inr (Subtype.ext ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e00, e01, e10, e11, h]

/-- The isometry of a matrix is that of its negative. -/
theorem toIsometryEquiv_eq_of_eq_or_eq_neg {g h : SL(2, ℂ)} (e : g = h ∨ g = -h) :
    UpperHalfSpace3.toIsometryEquiv g = UpperHalfSpace3.toIsometryEquiv h := by
  rcases e with rfl | rfl
  · rfl
  · exact UpperHalfSpace3.toIsometryEquiv_neg h

/-- Congruences of triples of horospheres are unique as isometries. -/
theorem toIsometryEquiv_eq_of_nullForm_mulVec_eq {g h : SL(2, ℂ)} {p : Fin 3 → Fin 2 → ℂ}
    (hp : ∀ i j, i ≠ j → vecDet (p i) (p j) ≠ 0)
    (hgh : ∀ i, nullForm ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ p i) =
      nullForm ((h : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ p i)) :
    UpperHalfSpace3.toIsometryEquiv g = UpperHalfSpace3.toIsometryEquiv h := by
  refine toIsometryEquiv_eq_of_eq_or_eq_neg ?_
  have hne : ∀ i, (h : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ p i ≠ 0 := fun i e => by
    obtain ⟨j, hj⟩ : ∃ j, i ≠ j := exists_ne i |>.imp fun _ => Ne.symm
    refine hp i j hj ?_
    rw [← IdealGluing.vecDet_mulVec h, e]
    simp [vecDet]
  have key := eq_one_or_eq_neg_one_of_eigenvectors (g := h⁻¹ * g) hp fun i => by
    obtain ⟨ε, -, he⟩ := exists_phase_smul_eq (hne i) (hgh i)
    refine ⟨ε, ?_⟩
    rw [Matrix.SpecialLinearGroup.coe_mul, ← mulVec_mulVec, he, mulVec_smul, mulVec_mulVec,
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
      one_mulVec]
  rcases key with e | e
  · exact Or.inl (inv_mul_eq_one.1 e).symm
  · exact Or.inr (by rw [eq_mul_of_inv_mul_eq e, mul_neg, mul_one])

/-! ### Cross ratios -/

/-- Rescaling the four vectors keeps the cross ratio. -/
theorem crossRatio_smul {a b c d : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (v w x y : Fin 2 → ℂ) :
    crossRatio (a • v) (b • w) (c • x) (d • y) = crossRatio v w x y := by
  simp only [crossRatio, vecDet_smul_left, vecDet_smul_right]
  field_simp

/-- Matrices of determinant one keep the cross ratio. -/
theorem crossRatio_mulVec (g : SL(2, ℂ)) (v w x y : Fin 2 → ℂ) :
    crossRatio ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w)
      ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x) ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ y) =
      crossRatio v w x y := by
  simp only [crossRatio, IdealGluing.vecDet_mulVec]

/-- Exchanging the last two vectors inverts the cross ratio. -/
theorem crossRatio_inv (v w x y : Fin 2 → ℂ) :
    (crossRatio v w x y)⁻¹ = crossRatio v w y x := by
  simp only [crossRatio, inv_div]
  ring

/-- Cross ratios along one edge multiply. -/
theorem crossRatio_mul_crossRatio (v w x : Fin 2 → ℂ) {y z : Fin 2 → ℂ}
    (hv : vecDet v y ≠ 0) (hw : vecDet w y ≠ 0) :
    crossRatio v w x y * crossRatio v w y z = crossRatio v w x z := by
  simp only [crossRatio]
  field_simp

/-- The vectors of the standard vertices `∞, 0, 1, z`. -/
def standardVector (z : ℂ) : Fin 4 → Fin 2 → ℂ :=
  ![![1, 0], ![0, 1], ![1, 1], ![z, 1]]

/-- The standard vertices are distinct lines. -/
theorem vecDet_standardVector_ne_zero {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) {a b : Fin 4}
    (hab : a ≠ b) : vecDet (standardVector z a) (standardVector z b) ≠ 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [standardVector, vecDet, h0, sub_eq_zero, h1, Ne.symm h1] at hab ⊢

/-- In an even order of the vertices the cross ratio is the parameter of the first edge. -/
theorem crossRatio_standardVector {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) {π : Equiv.Perm (Fin 4)}
    (hπ : Equiv.Perm.sign π = 1) :
    crossRatio (standardVector z (π 0)) (standardVector z (π 1)) (standardVector z (π 2))
      (standardVector z (π 3)) =
      UpperHalfSpace.edgeParameters z (TuraevViro.leadingEdge π).parameterIndex := by
  have key : ∀ π : Equiv.Perm (Fin 4), Equiv.Perm.sign π = 1 →
      (π 0, π 1, π 2, π 3, (TuraevViro.leadingEdge π).parameterIndex) ∈
        [((0 : Fin 4), (1 : Fin 4), (2 : Fin 4), (3 : Fin 4), (0 : Fin 3)),
          (1, 0, 3, 2, 0), (2, 3, 0, 1, 0), (3, 2, 1, 0, 0),
          (0, 2, 3, 1, 1), (2, 0, 1, 3, 1), (3, 1, 0, 2, 1), (1, 3, 2, 0, 1),
          (0, 3, 1, 2, 2), (3, 0, 2, 1, 2), (1, 2, 0, 3, 2), (2, 1, 3, 0, 2)] := by
    decide +kernel
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.2 h1
  have hz2 : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have h := key π hπ
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;>
  · obtain ⟨e0, e1, e2, e3, ej⟩ := h
    rw [e0, e1, e2, e3, ej]
    simp [standardVector, crossRatio, vecDet, UpperHalfSpace.edgeParameters]
    try field_simp
    try ring

/-- The point at infinity of a line. -/
def vecPoint (v : Fin 2 → ℂ) : OnePoint ℂ :=
  if v 1 = 0 then ∞ else ((v 0 / v 1 : ℂ) : OnePoint ℂ)

/-- Proportional vectors have the same point. -/
theorem vecPoint_smul {c : ℂ} (hc : c ≠ 0) (v : Fin 2 → ℂ) : vecPoint (c • v) = vecPoint v := by
  simp [vecPoint, hc, mul_div_mul_left]

/-- The points of the standard vectors are the ideal vertices. -/
theorem vecPoint_standardVector (z : ℂ) (a : Fin 4) :
    vecPoint (standardVector z a) = TuraevViro.GluedTetrahedra.idealVertices z a := by
  fin_cases a <;> simp [vecPoint, standardVector, TuraevViro.GluedTetrahedra.idealVertices]

/-- Möbius transformations move the point of a line to that of its image. -/
theorem moebiusAtInfinity_vecPoint (g : SL(2, ℂ)) {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    Hyperbolic.moebiusAtInfinity g (vecPoint v) =
      vecPoint ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) := by
  have hg := g.det_coe
  rw [det_fin_two] at hg
  by_cases h1 : v 1 = 0
  · have h0 : v 0 ≠ 0 := fun h => hv (funext fun i => by fin_cases i <;> assumption)
    simp [Hyperbolic.moebiusAtInfinity, vecPoint, h1, OnePoint.smul_infty_eq_ite, h0,
      mul_div_mul_right]
    rfl
  · rw [Hyperbolic.moebiusAtInfinity, vecPoint, if_neg h1, OnePoint.smul_some_eq_ite]
    have e : ∀ i, (g : Matrix (Fin 2) (Fin 2) ℂ) i 0 * (v 0 / v 1) +
        (g : Matrix (Fin 2) (Fin 2) ℂ) i 1 =
        ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) i / v 1 := fun i => by
      fin_cases i <;> simp <;> field_simp
    show (if (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * (v 0 / v 1) +
        (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 then (∞ : OnePoint ℂ) else
        (((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (v 0 / v 1) + (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) /
          ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * (v 0 / v 1) +
            (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) : ℂ)) = _
    rw [e, e, div_div_div_cancel_right₀ h1]
    simp only [vecPoint, div_eq_zero_iff, h1, or_false]

/-- A matrix without fixed point, other than `±1`, keeps a horosphere only if it is parabolic:
its eigenvalue there is `±1`. -/
theorem sq_eq_one_of_mulVec_eq (g : SL(2, ℂ)) {v : Fin 2 → ℂ} (hv : v ≠ 0) {u : ℂ}
    (hu : ‖u‖ = 1) (h : (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v = u • v)
    (hfree : ∀ p : Hyperbolic.UpperHalfSpace, g • p = p → g = 1 ∨ g = -1) : u ^ 2 = 1 := by
  have hg := g.det_coe
  rw [det_fin_two] at hg
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  simp at e0 e1
  have hchar : u ^ 2 - (g 0 0 + g 1 1) * u + 1 = 0 := by
    by_contra hne
    refine hv (funext fun i => ?_)
    fin_cases i
    · have : (u ^ 2 - (g 0 0 + g 1 1) * u + 1) * v 0 = 0 := by
        linear_combination (g 1 1 - u) * e0 - g 0 1 * e1 - v 0 * hg
      simpa [hne] using this
    · have : (u ^ 2 - (g 0 0 + g 1 1) * u + 1) * v 1 = 0 := by
        linear_combination (g 0 0 - u) * e1 - g 1 0 * e0 - v 1 * hg
      simpa [hne] using this
  have huc : u * conj u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    norm_num
  have htr : g 0 0 + g 1 1 = u + conj u := by
    have hu0 : u ≠ 0 := left_ne_zero_of_mul_eq_one huc
    refine mul_right_cancel₀ hu0 ?_
    linear_combination -hchar + (-1 : ℂ) * huc
  have hre : u.re * u.re + u.im * u.im = 1 := by
    have := congrArg Complex.re huc
    simpa using this
  by_cases hone : |u.re| < 1
  · obtain ⟨p, hp⟩ := Hyperbolic.UpperHalfSpace.exists_smul_eq_self_of_trace g (by simp [htr])
      (by rw [htr]; simp only [Complex.add_re, Complex.conj_re]; rw [← two_mul, abs_mul, abs_two]
          linarith)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    rcases hfree p hp with rfl | rfl
    · rw [Matrix.SpecialLinearGroup.coe_one, one_mulVec] at h
      have := congrFun h i
      rw [Pi.smul_apply, smul_eq_mul] at this
      simp [(mul_eq_right₀ hi).1 this.symm]
    · rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one, neg_mulVec,
        one_mulVec] at h
      have := congrFun h i
      rw [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, ← neg_one_mul (v i)] at this
      simp [← mul_right_cancel₀ hi this]
  · have him : u.im = 0 := by
      push Not at hone
      nlinarith [sq_abs u.re, sq_nonneg u.im, abs_nonneg u.re]
    rw [Complex.ext_iff]
    simp [pow_two, him]
    nlinarith

end SpineCalculus

end
