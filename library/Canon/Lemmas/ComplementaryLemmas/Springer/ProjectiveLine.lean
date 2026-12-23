import Canon.Lemmas.ComplementaryLemmas.Springer.SphereMaps
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Instances.Matrix

/-!
# The projective line as a quotient of `GL₂(ℂ)`

The quotient of `GL₂(ℂ)` by the upper triangular matrices is homeomorphic to the sphere. Its
homology is that of the sphere, and two maps to it which are nowhere equal are opposite on second
homology.
-/

open Matrix ComplexConjugate Metric Topology CategoryTheory AlgebraicTopology

noncomputable section

namespace ComplementaryLemmas.Springer

/-- The matrix with first column `(a, c)` and second column orthogonal to it. -/
def frameOf (a c : ℂ) (h : a * conj a + c * conj c ≠ 0) : GL (Fin 2) ℂ where
  val := !![a, -conj c; c, conj a]
  inv := (a * conj a + c * conj c)⁻¹ • !![conj a, conj c; -c, a]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
      ring
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
      ring

theorem continuous_frameOf {X : Type*} [TopologicalSpace X] {a c : X → ℂ} (ha : Continuous a)
    (hc : Continuous c) (h : ∀ x, a x * conj (a x) + c x * conj (c x) ≠ 0) :
    Continuous fun x => frameOf (a x) (c x) (h x) := by
  have ha' := Complex.continuous_conj.comp ha
  have hc' := Complex.continuous_conj.comp hc
  have hN := ((ha.mul ha').add (hc.mul hc')).inv₀ h
  refine Units.continuous_iff.2 ⟨continuous_matrix fun i j => ?_, continuous_matrix fun i j => ?_⟩
  · fin_cases i <;> fin_cases j
    exacts [ha, hc'.neg, hc, ha']
  · fin_cases i <;> fin_cases j
    exacts [hN.mul ha', hN.mul hc', hN.mul hc.neg, hN.mul ha]

theorem normSq_column_ne_zero (g : GL (Fin 2) ℂ) :
    g 0 0 * conj (g 0 0) + g 1 0 * conj (g 1 0) ≠ 0 := by
  rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add]
  intro h
  have h1 := Complex.ofReal_eq_zero.1 h
  have h2 : Complex.normSq (g 0 0) = 0 := by
    nlinarith [Complex.normSq_nonneg (g 0 0), Complex.normSq_nonneg (g 1 0)]
  have h3 : Complex.normSq (g 1 0) = 0 := by
    nlinarith [Complex.normSq_nonneg (g 0 0), Complex.normSq_nonneg (g 1 0)]
  rw [Complex.normSq_eq_zero] at h2 h3
  have h4 := (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit |>.ne_zero
  rw [Matrix.det_fin_two, h2, h3] at h4
  simp at h4

/-- The point of the sphere of the projective line that belongs to the line spanned by `(a, c)`. -/
def linePoint (a c : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  (Complex.normSq a + Complex.normSq c)⁻¹ •
    !₂[2 * (a * conj c).re, 2 * (a * conj c).im, Complex.normSq a - Complex.normSq c]

theorem linePoint_mul {a c l : ℂ} (hl : l ≠ 0) : linePoint (a * l) (c * l) = linePoint a c := by
  have hn : Complex.normSq l ≠ 0 := Complex.normSq_eq_zero.not.2 hl
  have h : a * l * conj (c * l) = (Complex.normSq l : ℂ) * (a * conj c) := by
    rw [map_mul, ← Complex.mul_conj]
    ring
  rw [linePoint, linePoint, h, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.normSq_mul,
    Complex.normSq_mul]
  have h1 : Complex.normSq a * Complex.normSq l + Complex.normSq c * Complex.normSq l =
      Complex.normSq l * (Complex.normSq a + Complex.normSq c) := by ring
  rw [h1, mul_inv]
  ext i
  fin_cases i <;> simp <;> field_simp

theorem normSq_add_ne_zero {a c : ℂ} (h : a * conj a + c * conj c ≠ 0) :
    Complex.normSq a + Complex.normSq c ≠ 0 := by
  rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add] at h
  exact Complex.ofReal_ne_zero.1 h

theorem linePoint_mem_sphere {a c : ℂ} (h : a * conj a + c * conj c ≠ 0) :
    linePoint a c ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have hN := normSq_add_ne_zero h
  have hp : (a * conj c).re ^ 2 + (a * conj c).im ^ 2 = Complex.normSq a * Complex.normSq c := by
    rw [← Complex.normSq_conj c, ← Complex.normSq_mul, Complex.normSq_apply]
    ring
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three,
    linePoint]
  simp only [PiLp.smul_apply, Real.norm_eq_abs, sq_abs, smul_eq_mul]
  change ((Complex.normSq a + Complex.normSq c)⁻¹ * (2 * (a * conj c).re)) ^ 2 +
    ((Complex.normSq a + Complex.normSq c)⁻¹ * (2 * (a * conj c).im)) ^ 2 +
    ((Complex.normSq a + Complex.normSq c)⁻¹ * (Complex.normSq a - Complex.normSq c)) ^ 2 = 1
  field_simp
  linear_combination 4 * hp

theorem continuous_linePoint {X : Type*} [TopologicalSpace X] {a c : X → ℂ} (ha : Continuous a)
    (hc : Continuous c) (h : ∀ x, a x * conj (a x) + c x * conj (c x) ≠ 0) :
    Continuous fun x => linePoint (a x) (c x) := by
  unfold linePoint
  refine Continuous.smul (Continuous.inv₀ ?_ fun x => normSq_add_ne_zero (h x)) ?_
  · exact (Complex.continuous_normSq.comp ha).add (Complex.continuous_normSq.comp hc)
  · have h1 := ha.mul (Complex.continuous_conj.comp hc)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    exacts [continuous_const.mul (Complex.continuous_re.comp h1),
      continuous_const.mul (Complex.continuous_im.comp h1),
      (Complex.continuous_normSq.comp ha).sub (Complex.continuous_normSq.comp hc)]

theorem eq_of_linePoint_eq {a c a' c' : ℂ} (h : a * conj a + c * conj c ≠ 0)
    (h' : a' * conj a' + c' * conj c' ≠ 0) (he : linePoint a c = linePoint a' c') :
    a * c' = a' * c := by
  have hN := normSq_add_ne_zero h
  have hN' := normSq_add_ne_zero h'
  have h0 : (Complex.normSq a + Complex.normSq c)⁻¹ * (2 * (a * conj c).re) =
      (Complex.normSq a' + Complex.normSq c')⁻¹ * (2 * (a' * conj c').re) :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) he
  have h1 : (Complex.normSq a + Complex.normSq c)⁻¹ * (2 * (a * conj c).im) =
      (Complex.normSq a' + Complex.normSq c')⁻¹ * (2 * (a' * conj c').im) :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) he
  have h2 : (Complex.normSq a + Complex.normSq c)⁻¹ * (Complex.normSq a - Complex.normSq c) =
      (Complex.normSq a' + Complex.normSq c')⁻¹ * (Complex.normSq a' - Complex.normSq c') :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) he
  field_simp at h0 h1 h2
  have e2 : a * conj c * (a' * conj a' + c' * conj c') =
      a' * conj c' * (a * conj a + c * conj c) := by
    rw [Complex.mul_conj a', Complex.mul_conj c', Complex.mul_conj a, Complex.mul_conj c,
      ← Complex.ofReal_add, ← Complex.ofReal_add]
    apply Complex.ext
    · rw [Complex.re_mul_ofReal, Complex.re_mul_ofReal]
      linear_combination h0
    · rw [Complex.im_mul_ofReal, Complex.im_mul_ofReal]
      linear_combination h1
  have e3 : c * conj a * (a' * conj a' + c' * conj c') =
      c' * conj a' * (a * conj a + c * conj c) := by
    have := congrArg conj e2
    simp only [map_mul, map_add, Complex.conj_conj] at this
    linear_combination this
  have e1 : a * conj a * (a' * conj a' + c' * conj c') =
      a' * conj a' * (a * conj a + c * conj c) := by
    rw [Complex.mul_conj a', Complex.mul_conj c', Complex.mul_conj a, Complex.mul_conj c]
    norm_cast
    linear_combination h2 / 2
  have e4 : c * conj c * (a' * conj a' + c' * conj c') =
      c' * conj c' * (a * conj a + c * conj c) := by
    linear_combination -e1
  refine mul_left_cancel₀ (mul_ne_zero h h') ?_
  linear_combination a * c' * e1 + c * c' * e2 - a * a' * e3 - c * a' * e4

theorem exists_linePoint_eq (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ a c : ℂ, a * conj a + c * conj c ≠ 0 ∧ linePoint a c = p := by
  have hp := norm_eq_of_mem_sphere p
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at hp
  simp only [Real.norm_eq_abs, sq_abs] at hp
  by_cases hz : p.1 2 = -1
  · refine ⟨0, 1, by simp, ?_⟩
    rw [hz] at hp
    have h0 : p.1 0 = 0 := by nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1)]
    have h1 : p.1 1 = 0 := by nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1)]
    ext i
    fin_cases i
    · simp [linePoint, h0]
    · simp [linePoint, h1]
    · simp [linePoint, hz]
  · have hz' : 1 + p.1 2 ≠ 0 := fun h => hz (by linarith)
    have ha : Complex.normSq ((1 + p.1 2 : ℝ) : ℂ) = (1 + p.1 2) ^ 2 := by
      rw [Complex.normSq_ofReal]
      ring
    have hc : Complex.normSq ⟨p.1 0, -p.1 1⟩ = 1 - p.1 2 ^ 2 := by
      rw [Complex.normSq_mk]
      linear_combination hp
    refine ⟨((1 + p.1 2 : ℝ) : ℂ), ⟨p.1 0, -p.1 1⟩, ?_, ?_⟩
    · rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, ha, hc, Complex.ofReal_ne_zero]
      intro h
      exact hz' (by linear_combination h / 2)
    · rw [linePoint, ha, hc, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      have hN : (1 + p.1 2) ^ 2 + (1 - p.1 2 ^ 2) = 2 * (1 + p.1 2) := by ring
      rw [hN]
      ext i
      fin_cases i
      · change (2 * (1 + p.1 2))⁻¹ * (2 * ((1 + p.1 2) * p.1 0)) = p.1 0
        field_simp
      · change (2 * (1 + p.1 2))⁻¹ * (2 * ((1 + p.1 2) * -(-p.1 1))) = p.1 1
        field_simp
      · change (2 * (1 + p.1 2))⁻¹ * ((1 + p.1 2) ^ 2 - (1 - p.1 2 ^ 2)) = p.1 2
        field_simp
        ring

variable {B : Subgroup (GL (Fin 2) ℂ)}

theorem column_mul (hB : ∀ g, g ∈ B ↔ g 1 0 = 0) (g : GL (Fin 2) ℂ) {b : GL (Fin 2) ℂ}
    (hb : b ∈ B) : (g * b : GL (Fin 2) ℂ) 0 0 = g 0 0 * b 0 0 ∧
      (g * b : GL (Fin 2) ℂ) 1 0 = g 1 0 * b 0 0 := by
  rw [hB] at hb
  constructor <;> rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hb, mul_zero, add_zero]

theorem inv_mul_mem_iff (hB : ∀ g, g ∈ B ↔ g 1 0 = 0) (g h : GL (Fin 2) ℂ) :
    g⁻¹ * h ∈ B ↔ g 0 0 * h 1 0 = h 0 0 * g 1 0 := by
  obtain ⟨b, rfl⟩ : ∃ b, h = g * b := ⟨g⁻¹ * h, by group⟩
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit |>.ne_zero
  rw [Matrix.det_fin_two] at hd
  rw [inv_mul_cancel_left, hB, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_two]
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    refine (mul_eq_zero.1 ?_).resolve_left hd
    linear_combination h

/-- The line spanned by the first column, as a point of the sphere. -/
def toSphere (hB : ∀ g, g ∈ B ↔ g 1 0 = 0) :
    C(GL (Fin 2) ℂ ⧸ B, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  toFun := Quotient.lift (fun g : GL (Fin 2) ℂ => ⟨linePoint (g 0 0) (g 1 0),
    linePoint_mem_sphere (normSq_column_ne_zero g)⟩) fun g h hgh => Subtype.ext (by
      obtain ⟨b, rfl⟩ : ∃ b, h = g * b := ⟨g⁻¹ * h, by group⟩
      have hb : b ∈ B := by
        have := QuotientGroup.leftRel_apply.1 hgh
        rwa [inv_mul_cancel_left] at this
      obtain ⟨h0, h1⟩ := column_mul hB g hb
      have hd := (Matrix.isUnit_iff_isUnit_det _).1 b.isUnit |>.ne_zero
      rw [Matrix.det_fin_two, (hB b).1 hb, mul_zero, sub_zero] at hd
      change linePoint (g 0 0) (g 1 0) =
        linePoint ((g * b : GL (Fin 2) ℂ) 0 0) ((g * b : GL (Fin 2) ℂ) 1 0)
      rw [h0, h1, linePoint_mul (left_ne_zero_of_mul hd)])
  continuous_toFun := by
    have hc : ∀ i j, Continuous fun g : GL (Fin 2) ℂ => (g : Matrix (Fin 2) (Fin 2) ℂ) i j :=
      fun i j => Units.continuous_val.matrix_elem i j
    exact ((continuous_linePoint (hc 0 0) (hc 1 0)
      normSq_column_ne_zero).subtype_mk _).quotient_lift _

theorem bijective_toSphere (hB : ∀ g, g ∈ B ↔ g 1 0 = 0) : Function.Bijective (toSphere hB) := by
  constructor
  · intro x y hxy
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
    exact QuotientGroup.eq.2 ((inv_mul_mem_iff hB g h).2 (eq_of_linePoint_eq
      (normSq_column_ne_zero g) (normSq_column_ne_zero h) (congrArg Subtype.val hxy)))
  · intro p
    obtain ⟨a, c, h, hp⟩ := exists_linePoint_eq p
    exact ⟨(frameOf a c h : GL (Fin 2) ℂ ⧸ B), Subtype.ext hp⟩

theorem compactSpace_quotient (hB : ∀ g, g ∈ B ↔ g 1 0 = 0) : CompactSpace (GL (Fin 2) ℂ ⧸ B) := by
  have h : ∀ v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      v.1 0 * conj (v.1 0) + v.1 1 * conj (v.1 1) ≠ 0 := fun v => by
    have := norm_eq_of_mem_sphere v
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two] at this
    rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_add, this, Complex.ofReal_one]
    exact one_ne_zero
  have hs : Function.Surjective fun v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
      (frameOf (v.1 0) (v.1 1) (h v) : GL (Fin 2) ℂ ⧸ B) := fun x => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have hv : !₂[g 0 0, g 1 0] ≠ (0 : EuclideanSpace ℂ (Fin 2)) := fun h0 => by
      refine normSq_column_ne_zero g ?_
      have h1 : g 0 0 = 0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) h0
      have h2 : g 1 0 = 0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 1) h0
      rw [h1, h2, zero_mul, add_zero]
    refine ⟨⟨((‖(!₂[g 0 0, g 1 0] : EuclideanSpace ℂ (Fin 2))‖⁻¹ : ℝ) : ℂ) • !₂[g 0 0, g 1 0], ?_⟩,
      QuotientGroup.eq.2 ((inv_mul_mem_iff hB _ g).2 ?_)⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
    · change _ * g 0 0 * g 1 0 = g 0 0 * (_ * g 1 0)
      ring
  have hc : ∀ i, Continuous fun v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 => v.1 i := by fun_prop
  refine ⟨?_⟩
  rw [← hs.range_eq]
  exact isCompact_range (QuotientGroup.continuous_mk.comp (continuous_frameOf (hc 0) (hc 1) h))

/-- The quotient of `GL₂(ℂ)` by the upper triangular matrices is the sphere. -/
def homeomorphSphere (hB : ∀ g, g ∈ B ↔ g 1 0 = 0) :
    GL (Fin 2) ℂ ⧸ B ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  have := compactSpace_quotient hB
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (bijective_toSphere hB))
    (toSphere hB).continuous

/-- Two maps to the projective line which are nowhere equal are opposite on second homology. -/
theorem map_quotient_of_ne (hB : ∀ g, g ∈ B ↔ g 1 0 = 0) {X : Type} [TopologicalSpace X]
    (f g : C(X, GL (Fin 2) ℂ ⧸ B)) (h : ∀ x, f x ≠ g x)
    (z : (TopCat.singularHomology ℤ 2).obj (TopCat.of X)) :
    (TopCat.singularHomology ℤ 2).map (TopCat.ofHom g) z =
      -(TopCat.singularHomology ℤ 2).map (TopCat.ofHom f) z := by
  let σ : C(GL (Fin 2) ℂ ⧸ B, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := homeomorphSphere hB
  let τ : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, GL (Fin 2) ℂ ⧸ B) := (homeomorphSphere hB).symm
  have hτ : ∀ k : C(X, GL (Fin 2) ℂ ⧸ B), τ.comp (σ.comp k) = k := fun k =>
    ContinuousMap.ext fun x => (homeomorphSphere hB).symm_apply_apply (k x)
  have := congrArg ((TopCat.singularHomology ℤ 2).map (TopCat.ofHom τ)) (map_sphere_of_ne (σ.comp f)
    (σ.comp g) (fun x hx => h x ((homeomorphSphere hB).injective hx)) z)
  rwa [map_neg, ← map_comp_apply, ← map_comp_apply, hτ, hτ] at this

theorem pathConnectedSpace_quotient (hB : ∀ g, g ∈ B ↔ g 1 0 = 0) :
    PathConnectedSpace (GL (Fin 2) ℂ ⧸ B) := by
  have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  exact (homeomorphSphere hB).symm.surjective.pathConnectedSpace
    (homeomorphSphere hB).symm.continuous

theorem subsingleton_homology_quotient (hB : ∀ g, g ∈ B ↔ g 1 0 = 0) {i : ℕ} (h0 : i ≠ 0)
    (h2 : i ≠ 2) :
    Subsingleton ((TopCat.singularHomology ℤ i).obj (TopCat.of (GL (Fin 2) ℂ ⧸ B))) :=
  have := subsingleton_singularHomology_sphere (M := ModuleCat.of ℤ ℤ) (d := 2) h0 h2
  (singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ ℤ) i
    (homeomorphSphere hB)).toEquiv.subsingleton

theorem nonempty_homology_quotient_equiv (hB : ∀ g, g ∈ B ↔ g 1 0 = 0) :
    Nonempty ((TopCat.singularHomology ℤ 2).obj (TopCat.of (GL (Fin 2) ℂ ⧸ B)) ≃+ ℤ) :=
  (nonempty_singularHomology_sphere_linearEquiv (ModuleCat.of ℤ ℤ) (d := 2) two_ne_zero).map
    fun φ => ((singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ ℤ) 2
      (homeomorphSphere hB)).trans φ).toAddEquiv

end ComplementaryLemmas.Springer
