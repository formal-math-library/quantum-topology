/-
Ideal tetrahedra with ordered vertices, up to Möbius transformations, are the numbers in
`ℂ ∖ {0, 1}`.
-/
import Canon.RingTheory.KTheory.PreBloch
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# The cross-ratio classifies ideal tetrahedra

An ideal tetrahedron with ordered vertices is given by four distinct points of `ℂ ∪ {∞}`, and its
congruences are the Möbius transformations. Two such tetrahedra are congruent exactly when they
have the same shape, and every number other than `0` and `1` is a shape.

## Main results

* `Checks.IdealTetrahedra.exists_smul_normalForm`: a Möbius transformation takes `0, ∞, 1` to three
  given distinct points and the cross-ratio to the fourth.
* `Checks.IdealTetrahedra.shape_eq_iff`: equal shapes are congruences.
* `Checks.IdealTetrahedra.eq_shape_mul`: for the vertices `0` and `∞`, multiplication by the shape
  takes the third vertex to the fourth.
* `Checks.IdealTetrahedra.congruenceClasses`: congruence classes of tetrahedra are shapes.
-/

open PreBloch OnePoint

namespace Checks.IdealTetrahedra

variable [DecidableEq ℂ]

/-- A matrix takes the coordinates of a point to a multiple, not zero, of those of its image. -/
theorem exists_coord_smul (g : GL (Fin 2) ℂ) (p : OnePoint ℂ) : ∃ l : ℂ, l ≠ 0 ∧
    g 0 0 * (coord p).1 + g 0 1 * (coord p).2 = l * (coord (g • p)).1 ∧
    g 1 0 * (coord p).1 + g 1 1 * (coord p).2 = l * (coord (g • p)).2 := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 ≠ 0 := by
    have := g.det_ne_zero
    rwa [Matrix.det_fin_two] at this
  induction p using OnePoint.rec with
  | infty =>
    by_cases h : g 1 0 = 0
    · exact ⟨g 0 0, fun h0 => hdet (by rw [h, h0]; ring), by simp [smul_infty_eq_ite, h, coord],
        by simp [smul_infty_eq_ite, h, coord]⟩
    · exact ⟨g 1 0, h, by simp [smul_infty_eq_ite, h, coord, mul_div_cancel₀],
        by simp [smul_infty_eq_ite, h, coord]⟩
  | coe k =>
    by_cases h : g 1 0 * k + g 1 1 = 0
    · refine ⟨g 0 0 * k + g 0 1, fun h0 => hdet ?_, by simp [smul_some_eq_ite, h, coord],
        by simp [smul_some_eq_ite, h, coord]⟩
      linear_combination (g 0 0) * h - (g 1 0) * h0
    · exact ⟨g 1 0 * k + g 1 1, h, by simp [smul_some_eq_ite, h, coord, mul_div_cancel₀],
        by simp [smul_some_eq_ite, h, coord]⟩

/-- The image of a point is the point whose coordinates are proportional to the product. -/
theorem smul_eq_iff (g : GL (Fin 2) ℂ) (p q : OnePoint ℂ) : g • p = q ↔
    (g 0 0 * (coord p).1 + g 0 1 * (coord p).2) * (coord q).2 =
      (g 1 0 * (coord p).1 + g 1 1 * (coord p).2) * (coord q).1 := by
  obtain ⟨l, hl, h₁, h₂⟩ := exists_coord_smul g p
  rw [← det_eq_zero_iff, h₁, h₂, det, sub_eq_zero, mul_assoc, mul_assoc, mul_right_inj' hl]

/-- The cross-ratio is unchanged by a Möbius transformation. -/
theorem crossRatio_smul (g : GL (Fin 2) ℂ) (a b c d : OnePoint ℂ) :
    crossRatio (g • a) (g • b) (g • c) (g • d) = crossRatio a b c d := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 ≠ 0 := by
    have := g.det_ne_zero
    rwa [Matrix.det_fin_two] at this
  choose l hl₀ h₁ h₂ using exists_coord_smul g
  have hd : ∀ p q : OnePoint ℂ, det (g • p) (g • q) =
      (g 0 0 * g 1 1 - g 0 1 * g 1 0) * det p q / (l p * l q) := by
    intro p q
    rw [eq_div_iff (mul_ne_zero (hl₀ p) (hl₀ q)), det, det]
    linear_combination (-(l q * (coord (g • q)).2)) * h₁ p + (l q * (coord (g • q)).1) * h₂ p
      + (g 1 0 * (coord p).1 + g 1 1 * (coord p).2) * h₁ q
      - (g 0 0 * (coord p).1 + g 0 1 * (coord p).2) * h₂ q
  have := hl₀ a
  have := hl₀ b
  have := hl₀ c
  have := hl₀ d
  simp only [crossRatio, hd]
  field_simp

/-- Three distinct points are the images of `0`, `∞` and `1` under a Möbius transformation, and it
takes the cross-ratio to the fourth point. -/
theorem exists_smul_normalForm {a b c d : OnePoint ℂ} (h : Function.Injective ![a, b, c, d]) :
    ∃ g : GL (Fin 2) ℂ, g • ((0 : ℂ) : OnePoint ℂ) = a ∧ g • (∞ : OnePoint ℂ) = b ∧
      g • ((1 : ℂ) : OnePoint ℂ) = c ∧ g • (crossRatio a b c d : OnePoint ℂ) = d := by
  have n : ∀ i j : Fin 4, i ≠ j → det (![a, b, c, d] i) (![a, b, c, d] j) ≠ 0 := fun i j hij hd =>
    hij (h ((det_eq_zero_iff _ _).1 hd))
  have hac : det c a ≠ 0 := n 2 0 (by decide)
  have hcb : det c b ≠ 0 := n 2 1 (by decide)
  have hab : det a b ≠ 0 := n 0 1 (by decide)
  have hdb : det d b ≠ 0 := n 3 1 (by decide)
  let m : Matrix (Fin 2) (Fin 2) ℂ := !![-(det c a * (coord b).1), det c b * (coord a).1;
    -(det c a * (coord b).2), det c b * (coord a).2]
  have hm : m.det ≠ 0 := by
    have : m.det = det c a * det c b * det a b := by
      simp only [m, Matrix.det_fin_two_of, det]
      ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero hac hcb) hab
  have e : ∀ z : ℂ, coord (z : OnePoint ℂ) = (z, 1) := fun _ => rfl
  have e' : coord ∞ = (1, 0) := rfl
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero m hm, ?_, ?_, ?_, ?_⟩ <;> rw [smul_eq_iff] <;>
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, m, e, e', crossRatio]
  · ring
  · ring
  · simp only [det]
    ring
  · field_simp
    simp only [det]
    ring

/-- Two ideal tetrahedra with ordered vertices have the same shape exactly when a Möbius
transformation takes the vertices of the first to those of the second, in their order. -/
theorem shape_eq_iff {v w : Fin 4 → OnePoint ℂ} (hv : Function.Injective v)
    (hw : Function.Injective w) :
    shape v hv = shape w hw ↔ ∃ g : GL (Fin 2) ℂ, ∀ i, g • v i = w i := by
  constructor
  · intro h
    have e : ∀ u : Fin 4 → OnePoint ℂ, ![u 0, u 1, u 2, u 3] = u := fun u =>
      funext fun i => by fin_cases i <;> rfl
    obtain ⟨g, g₀, g₁, g₂, g₃⟩ := exists_smul_normalForm (a := v 0) (b := v 1) (c := v 2)
      (d := v 3) (by rwa [e])
    obtain ⟨k, k₀, k₁, k₂, k₃⟩ := exists_smul_normalForm (a := w 0) (b := w 1) (c := w 2)
      (d := w 3) (by rwa [e])
    have hz : crossRatio (v 0) (v 1) (v 2) (v 3) = crossRatio (w 0) (w 1) (w 2) (w 3) :=
      congrArg Subtype.val h
    refine ⟨k * g⁻¹, Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2
      ⟨?_, ?_⟩⟩⟩⟩ <;> rw [mul_smul]
    · exact (congrArg _ (inv_smul_eq_iff.2 g₀.symm)).trans k₀
    · exact (congrArg _ (inv_smul_eq_iff.2 g₁.symm)).trans k₁
    · exact (congrArg _ (inv_smul_eq_iff.2 g₂.symm)).trans k₂
    · exact (congrArg _ (inv_smul_eq_iff.2 g₃.symm)).trans (hz ▸ k₃)
  · rintro ⟨g, hg⟩
    refine Subtype.ext ?_
    change crossRatio (v 0) (v 1) (v 2) (v 3) = crossRatio (w 0) (w 1) (w 2) (w 3)
    rw [← hg, ← hg, ← hg, ← hg, crossRatio_smul]

omit [DecidableEq ℂ] in
/-- When the first two vertices are `0` and `∞`, the last vertex is the product of the third with
the shape. -/
theorem eq_shape_mul {v : Fin 4 → OnePoint ℂ} (hv : Function.Injective v) (h₀ : v 0 = (0 : ℂ))
    (h₁ : v 1 = ∞) {x y : ℂ} (h₂ : v 2 = x) (h₃ : v 3 = y) : y = (shape v hv).1 * x := by
  have hx : x ≠ 0 := fun h => absurd (hv (h₂.trans (h ▸ h₀.symm))) (by decide)
  have : (shape v hv).1 = y / x := by
    change crossRatio (v 0) (v 1) (v 2) (v 3) = _
    simp [h₀, h₁, h₂, h₃, crossRatio, det, coord]
  rw [this, div_mul_cancel₀ _ hx]

/-- The congruence classes of ideal tetrahedra with ordered vertices are the numbers in
`ℂ ∖ {0, 1}`. -/
noncomputable def congruenceClasses :
    MulAction.orbitRel.Quotient (GL (Fin 2) ℂ) (Fin 4 ↪ OnePoint ℂ) ≃ Shape :=
  Equiv.ofBijective (Quotient.lift (fun v => shape v v.injective) fun v w h => by
      obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 h
      exact ((shape_eq_iff w.injective v.injective).2 ⟨g, fun i => DFunLike.congr_fun hg i⟩).symm)
    ⟨by
      rintro ⟨v⟩ ⟨w⟩ h
      obtain ⟨g, hg⟩ := (shape_eq_iff w.injective v.injective).1 h.symm
      exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, DFunLike.ext _ _ hg⟩), fun z => by
      have hz : Function.Injective ![((0 : ℂ) : OnePoint ℂ), ∞, ((1 : ℂ) : OnePoint ℂ), z.1] :=
        fun i j h => by
          fin_cases i <;> fin_cases j <;> simp [z.2.1, z.2.1.symm, z.2.2, z.2.2.symm] at h ⊢
      refine ⟨Quotient.mk _ ⟨_, hz⟩, Subtype.ext ?_⟩
      exact ((eq_shape_mul hz rfl rfl rfl rfl).trans (mul_one _)).symm⟩

/-- The congruence class of a tetrahedron corresponds to its shape. -/
theorem congruenceClasses_mk (v : Fin 4 ↪ OnePoint ℂ) :
    congruenceClasses (Quotient.mk _ v) = shape v v.injective :=
  rfl

end Checks.IdealTetrahedra
