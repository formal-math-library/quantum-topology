/-
Tests for the Chern–Simons invariant term of a spin connection and a vielbein.
-/
import Canon.Gauge.ChernSimonsInvariantTerm
import Canon.Gauge.ChernSimonsActionAtLevel.Sanity
import Canon.Lemmas.Gauge.ChernSimons.Pair

/-!
# Tests for `Gauge.chernSimonsInvariantTerm`

* With the vielbein zero the term is `2 π` times the Chern–Simons functional of the spin
  connection, for a group of unitary matrices; with both zero it is zero.
* It changes sign with the orientation and vanishes when the dimension is not three.
* The terms `w ∧ dw` and `e ∧ de`: for `w = a A` and `e = b A`, where `A = χ (dx₀ + x₂ dx₁) I`
  over `ℝ³` has commuting values, the term is `(a² - b²) / (2 π) ∫ χ²`.
* The terms `w ∧ w ∧ w` and `w ∧ e ∧ e` on a closed three-manifold: for `w = a A` and
  `e = b A`, where `A = I dx₀ + J dx₁ + K dx₂` on the flat torus, the term is
  `-2 (a³ - 3 a b²) / π`.
* The decomposition of the complex action: in this example the term is the real part of the
  Chern–Simons action at level one of the `SL(2, ℂ)` gauge field `w + i e`.
* Both examples exist: the pairs are exhibited, and on the torus the term of the pair `(A, A)`
  is `4 / π`, not zero.
-/

namespace Gauge.ChernSimonsInvariantTermSanity

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open MeasureTheory Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SigmaCompactSpace M] in
/-- With the vielbein zero the three-form is `Re trace (w ∧ dw + (2 / 3) w ∧ w ∧ w)`, the real
part of the Chern–Simons form of `w`. -/
theorem chernSimonsInvariantTerm_form_trivial_right (w : Connection I M G) (x : M) :
    chernSimonsInvariantTerm.form w (Connection.trivial I M G) x =
      Complex.reCLM.compContinuousAlternatingMap (chernSimons.form w x) := by
  have hw : w = Connection.smul 1 w := Connection.eq_of_toFun_eq (one_smul ℝ w.toFun).symm
  have he : Connection.trivial I M G = Connection.smul 0 w :=
    Connection.eq_of_toFun_eq (zero_smul ℝ w.toFun).symm
  unfold chernSimonsInvariantTerm.form
  rw [sub_add_smul_sub_smul_eq]
  have h := Connection.comp_pair (reTrace n) w 1 0 1 (-1) (2 / 3) (-2) x
  rw [← hw, ← he] at h
  refine h.trans ?_
  have h2 : Complex.reCLM.compContinuousAlternatingMap (chernSimons.form w x) =
      w.csFormOf (reTrace n) (2 / 3) x :=
    rfl
  rw [h2, Connection.csFormOf_eq_add (reTrace n) (2 / 3)]
  norm_num

/-- **The Chern–Simons invariant.**  For a group of unitary matrices, as `SU(n)`, and the
vielbein zero, the term is `2 π` times the Chern–Simons functional of the spin connection. -/
theorem chernSimonsInvariantTerm_trivial_right (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (o : Manifold.Orientation I M) (w : Connection I M G) :
    ((chernSimonsInvariantTerm o w (Connection.trivial I M G) : ℝ) : ℂ) =
      2 * Real.pi * chernSimons o w := by
  rw [chernSimons_of_le_unitaryGroup hG o w]
  unfold chernSimonsInvariantTerm
  rw [funext (chernSimonsInvariantTerm_form_trivial_right w)]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-- The term of the zero spin connection and the zero vielbein is zero. -/
theorem chernSimonsInvariantTerm_trivial (o : Manifold.Orientation I M) :
    chernSimonsInvariantTerm o (Connection.trivial I M G) (Connection.trivial I M G) = 0 := by
  unfold chernSimonsInvariantTerm
  have h : chernSimonsInvariantTerm.form (Connection.trivial I M G) (Connection.trivial I M G) =
      fun x => (0 : ℝ) • (Connection.trivial I M G).csFormOf (reTrace n) (2 / 3) x := by
    funext x
    rw [chernSimonsInvariantTerm_form_trivial_right, zero_smul]
    exact Connection.csFormOf_trivial (reTrace n) (2 / 3) x
  rw [h, Manifold.integral_smul, zero_smul, mul_zero]

/-- The term depends on the orientation: reversing the orientation changes its sign. -/
theorem chernSimonsInvariantTerm_neg_orientation (o : Manifold.Orientation I M)
    (w e : Connection I M G) :
    chernSimonsInvariantTerm (-o) w e = -chernSimonsInvariantTerm o w e := by
  unfold chernSimonsInvariantTerm
  rw [Manifold.integral_neg_orientation, mul_neg]

/-- Convention: on a manifold whose dimension is not three the term is zero. -/
theorem chernSimonsInvariantTerm_of_finrank_ne (o : Manifold.Orientation I M)
    (w e : Connection I M G) (h : Module.finrank ℝ E ≠ 3) :
    chernSimonsInvariantTerm o w e = 0 := by
  unfold chernSimonsInvariantTerm
  rw [Manifold.integral_of_degree_ne I o _ (Ne.symm h), mul_zero]

end General

section Euclidean

/-- **The quadratic terms.**  Let `A = χ (dx₀ + x₂ dx₁) I` over `ℝ³`, where `I` is the diagonal
matrix with entries `i`, `-i` and `χ` is smooth of compact support.  For the spin connection
`w = a A` and the vielbein `e = b A`, whose values commute, the term is
`(a² - b²) / (2 π) ∫ χ²`: the form `w ∧ dw` enters with the sign `+` and `e ∧ de` with the
sign `-`. -/
theorem chernSimonsInvariantTerm_abelian (a b : ℝ) (χ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (w e : Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hw : ∀ x v : EuclideanSpace ℝ (Fin 3),
      w x ![v] = a • (χ x • ((v 0 + x 2 * v 1) • !![Complex.I, 0; 0, -Complex.I])))
    (he : ∀ x v : EuclideanSpace ℝ (Fin 3),
      e x ![v] = b • (χ x • ((v 0 + x 2 * v 1) • !![Complex.I, 0; 0, -Complex.I]))) :
    chernSimonsInvariantTerm (Manifold.Orientation.euclidean 3) w e =
      (a ^ 2 - b ^ 2) / (2 * Real.pi) * ∫ x, χ x ^ 2 := by
  have hwe : w = Connection.smul a (Connection.abelianSU2 χ hχ) :=
    Connection.ext_of_apply fun x v =>
      (hw x v).trans (Connection.smul_abelianSU2_apply χ hχ a x v).symm
  have hee : e = Connection.smul b (Connection.abelianSU2 χ hχ) :=
    Connection.ext_of_apply fun x v =>
      (he x v).trans (Connection.smul_abelianSU2_apply χ hχ b x v).symm
  subst hwe hee
  unfold chernSimonsInvariantTerm chernSimonsInvariantTerm.form
  rw [sub_add_smul_sub_smul_eq]
  refine (congrArg (fun t : ℝ => 1 / (4 * Real.pi) * t)
    (integral_comp_pair_abelianSU2 χ hχ hc a b 1 (-1) (2 / 3) (-2))).trans ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- **The example exists.**  Over `ℝ³` there are a spin connection `w = a A` and a vielbein
`e = b A` with the values above, for every smooth `χ` of compact support, and their term is
`(a² - b²) / (2 π) ∫ χ²`. -/
theorem exists_chernSimonsInvariantTerm_abelian (a b : ℝ) (χ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ w e : Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3))
        (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      (∀ x v : EuclideanSpace ℝ (Fin 3),
        w x ![v] = a • (χ x • ((v 0 + x 2 * v 1) • !![Complex.I, 0; 0, -Complex.I]))) ∧
      (∀ x v : EuclideanSpace ℝ (Fin 3),
        e x ![v] = b • (χ x • ((v 0 + x 2 * v 1) • !![Complex.I, 0; 0, -Complex.I]))) ∧
      chernSimonsInvariantTerm (Manifold.Orientation.euclidean 3) w e =
        (a ^ 2 - b ^ 2) / (2 * Real.pi) * ∫ x, χ x ^ 2 :=
  ⟨Connection.smul a (Connection.abelianSU2 χ hχ), Connection.smul b (Connection.abelianSU2 χ hχ),
    Connection.smul_abelianSU2_apply χ hχ a, Connection.smul_abelianSU2_apply χ hχ b,
    chernSimonsInvariantTerm_abelian a b χ hχ hc _ _ (Connection.smul_abelianSU2_apply χ hχ a)
      (Connection.smul_abelianSU2_apply χ hχ b)⟩

end Euclidean

section Torus

/-- **A closed three-manifold: the cubic terms.**  Let `A = I dx₀ + J dx₁ + K dx₂` on the flat
torus `ℝ³ / ℤ³`, where `I`, `J`, `K` are the matrices with rows `(i, 0), (0, -i)`,
`(0, 1), (-1, 0)` and `(0, i), (i, 0)`.  For the spin connection `w = a A` and the vielbein
`e = b A`, with values in `su(2)`, the term is `-2 (a³ - 3 a b²) / π`. -/
theorem chernSimonsInvariantTerm_flatTorus (a b : ℝ)
    (w e : Connection (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hw : ∀ (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)),
      w q ![v] = a •
        !![(v 0 : ℂ) * Complex.I, (v 1 : ℂ) + (v 2 : ℂ) * Complex.I;
          -(v 1 : ℂ) + (v 2 : ℂ) * Complex.I, -((v 0 : ℂ) * Complex.I)])
    (he : ∀ (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)),
      e q ![v] = b •
        !![(v 0 : ℂ) * Complex.I, (v 1 : ℂ) + (v 2 : ℂ) * Complex.I;
          -(v 1 : ℂ) + (v 2 : ℂ) * Complex.I, -((v 0 : ℂ) * Complex.I)]) :
    chernSimonsInvariantTerm (FlatTorus.orientation 3) w e =
      -(2 * (a ^ 3 - 3 * a * b ^ 2) / Real.pi) := by
  have hwe : w = Connection.smul a Connection.flatTorusSU2 := Connection.ext_of_apply hw
  have hee : e = Connection.smul b Connection.flatTorusSU2 := Connection.ext_of_apply he
  subst hwe hee
  unfold chernSimonsInvariantTerm chernSimonsInvariantTerm.form
  rw [sub_add_smul_sub_smul_eq]
  refine (congrArg (fun t : ℝ => 1 / (4 * Real.pi) * t)
    (integral_comp_pair_flatTorusSU2 a b 1 (-1) (2 / 3) (-2))).trans ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- **The example exists.**  On the flat torus there are a spin connection `w = a A` and a
vielbein `e = b A` with the values above, for all real `a` and `b`, and their term is
`-2 (a³ - 3 a b²) / π`. -/
theorem exists_chernSimonsInvariantTerm_flatTorus (a b : ℝ) :
    ∃ w e : Connection (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      (∀ (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)),
        w q ![v] = a •
          !![(v 0 : ℂ) * Complex.I, (v 1 : ℂ) + (v 2 : ℂ) * Complex.I;
            -(v 1 : ℂ) + (v 2 : ℂ) * Complex.I, -((v 0 : ℂ) * Complex.I)]) ∧
      (∀ (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)),
        e q ![v] = b •
          !![(v 0 : ℂ) * Complex.I, (v 1 : ℂ) + (v 2 : ℂ) * Complex.I;
            -(v 1 : ℂ) + (v 2 : ℂ) * Complex.I, -((v 0 : ℂ) * Complex.I)]) ∧
      chernSimonsInvariantTerm (FlatTorus.orientation 3) w e =
        -(2 * (a ^ 3 - 3 * a * b ^ 2) / Real.pi) :=
  ⟨Connection.smul a Connection.flatTorusSU2, Connection.smul b Connection.flatTorusSU2,
    Connection.smul_flatTorusSU2_apply a, Connection.smul_flatTorusSU2_apply b,
    chernSimonsInvariantTerm_flatTorus a b _ _ (Connection.smul_flatTorusSU2_apply a)
      (Connection.smul_flatTorusSU2_apply b)⟩

/-- **A pair with a nonzero term.**  On the flat torus the spin connection `A` and the vielbein
`A`, both `I dx₀ + J dx₁ + K dx₂`, have the term `4 / π`, which is not zero. -/
theorem exists_chernSimonsInvariantTerm_flatTorus_eq_four_div_pi :
    ∃ w e : Connection (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      chernSimonsInvariantTerm (FlatTorus.orientation 3) w e = 4 / Real.pi ∧
        chernSimonsInvariantTerm (FlatTorus.orientation 3) w e ≠ 0 := by
  obtain ⟨w, e, -, -, h⟩ := exists_chernSimonsInvariantTerm_flatTorus 1 1
  have h4 : chernSimonsInvariantTerm (FlatTorus.orientation 3) w e = 4 / Real.pi := by
    rw [h]
    ring
  exact ⟨w, e, h4, h4 ▸ div_ne_zero four_ne_zero Real.pi_ne_zero⟩

/-- **The decomposition of the complex action.**  In the example on the flat torus, the term
of `w = a A` and `e = b A` is the real part of the Chern–Simons action at level one of the
gauge field `w + i e = (a + i b) A` with values in `sl(2, ℂ)`. -/
theorem chernSimonsInvariantTerm_flatTorus_eq_re (a b : ℝ)
    (w e : Connection (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hw : ∀ (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)),
      w q ![v] = a •
        !![(v 0 : ℂ) * Complex.I, (v 1 : ℂ) + (v 2 : ℂ) * Complex.I;
          -(v 1 : ℂ) + (v 2 : ℂ) * Complex.I, -((v 0 : ℂ) * Complex.I)])
    (he : ∀ (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)),
      e q ![v] = b •
        !![(v 0 : ℂ) * Complex.I, (v 1 : ℂ) + (v 2 : ℂ) * Complex.I;
          -(v 1 : ℂ) + (v 2 : ℂ) * Complex.I, -((v 0 : ℂ) * Complex.I)])
    (A : Connection (𝓡 3) (FlatTorus 3)
      (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ)))
    (hA : ∀ (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)),
      A q ![v] = ((a : ℂ) + b * Complex.I) •
        !![(v 0 : ℂ) * Complex.I, (v 1 : ℂ) + (v 2 : ℂ) * Complex.I;
          -(v 1 : ℂ) + (v 2 : ℂ) * Complex.I, -((v 0 : ℂ) * Complex.I)]) :
    chernSimonsInvariantTerm (FlatTorus.orientation 3) w e =
      (chernSimonsActionAtLevel (FlatTorus.orientation 3) 1 A).re := by
  rw [chernSimonsInvariantTerm_flatTorus a b w e hw he,
    ChernSimonsActionAtLevelSanity.chernSimonsActionAtLevel_flatTorus 1 _ A hA]
  have h : (-(2 * ((1 : ℕ) : ℂ) * ((a : ℂ) + b * Complex.I) ^ 3 / (Real.pi : ℂ))) =
      ((-(2 * (a ^ 3 - 3 * a * b ^ 2) / Real.pi) : ℝ) : ℂ) +
        ((-(2 * (3 * a ^ 2 * b - b ^ 3) / Real.pi) : ℝ) : ℂ) * Complex.I := by
    have hI : Complex.I ^ 3 = -Complex.I := by
      rw [pow_succ, Complex.I_sq]
      ring
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp
    ring_nf
    rw [hI, Complex.I_sq]
    ring
  rw [h, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
    add_zero]

end Torus

end Gauge.ChernSimonsInvariantTermSanity
