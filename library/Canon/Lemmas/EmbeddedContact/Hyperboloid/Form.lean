/-
A contact form of three-space whose Reeb flow is linear on a hyperboloid in four-space.
-/
import Canon.EmbeddedContact.Current
import Canon.Lemmas.Manifold3.RadialForm
import Canon.Lemmas.Manifold3.ReebVector
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The hyperboloid contact form

On the hyperboloid `|z|² + ξ² - η² = 1` of four-space less the line `z = 0`, `ξ < 0` there are
coordinates `p` with `η = p₂`, `z = 2 N (p₀ + i p₁) / D` and `ξ = N (1 - p₀² - p₁²) / D`, where
`N = √(1 + p₂²)` and `D = 1 + p₀² + p₁²`.  The form `Im (z̄ dz) + ξ dη - η dξ` is then a contact
form of three-space.  Its Reeb flow turns `z` at unit speed and moves `(ξ, η)` by hyperbolic
rotations, so the unit circle of the plane `η = 0` is a hyperbolic closed orbit.

## Main definitions

* `EmbeddedContact.Hyperboloid.form`: the form.
* `EmbeddedContact.Hyperboloid.reeb`: its Reeb field.
* `EmbeddedContact.Hyperboloid.structureMap`: a compatible almost complex structure.
-/

open scoped Manifold ContDiff Topology
open Set Module Filter Manifold3 Manifold3.RadialForm

noncomputable section

namespace EmbeddedContact.Hyperboloid

/-- The root `√(1 + η²)`. -/
def root (η : ℝ) : ℝ := Real.sqrt (1 + η ^ 2)

theorem root_pos (η : ℝ) : 0 < root η := Real.sqrt_pos.2 (by positivity)

theorem sq_root (η : ℝ) : root η ^ 2 = 1 + η ^ 2 := Real.sq_sqrt (by positivity)

theorem root_zero : root 0 = 1 := by simp [root]

theorem hasDerivAt_root (η : ℝ) : HasDerivAt root (η / root η) η := by
  have h := (((hasDerivAt_id η).pow 2).const_add 1).sqrt (by positivity : (1 : ℝ) + η ^ 2 ≠ 0)
  refine h.congr_deriv ?_
  simp [root]
  field_simp

theorem contDiff_root : ContDiff ℝ ∞ root :=
  (contDiff_const.add (contDiff_id.pow 2)).sqrt fun η => by positivity

/-- The square of the distance from the axis. -/
def radiusSq (p : Space3) : ℝ := p 0 ^ 2 + p 1 ^ 2

theorem radiusSq_nonneg (p : Space3) : 0 ≤ radiusSq p := by
  unfold radiusSq
  positivity

theorem one_add_radiusSq_pos (p : Space3) : 0 < 1 + radiusSq p := by
  linarith [radiusSq_nonneg p]

/-- The coefficients of the form. -/
def coeff : Fin 3 → Space3 → ℝ :=
  ![fun p => 4 * root (p 2) * (p 2 * p 0 - root (p 2) * p 1) / (1 + radiusSq p) ^ 2,
    fun p => 4 * root (p 2) * (root (p 2) * p 0 + p 2 * p 1) / (1 + radiusSq p) ^ 2,
    fun p => (1 - radiusSq p) / (root (p 2) * (1 + radiusSq p))]

/-- The contact form. -/
def form : (x : Space3) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ := RadialForm.form coeff

theorem form_eq (p v : Space3) :
    form p (fun _ => v) = coeff 0 p * v 0 + coeff 1 p * v 1 + coeff 2 p * v 2 := by
  have h : (fun _ : Fin 1 => v) = ![v] := by funext i; fin_cases i; rfl
  rw [h]
  exact form_apply _ p v

/-- The Reeb field. -/
def reeb (p : Space3) : Space3 :=
  !₂[-p 1 - p 0 * p 2 / root (p 2), p 0 - p 1 * p 2 / root (p 2),
    root (p 2) * (1 - radiusSq p) / (1 + radiusSq p)]

/-- The factor between the exterior derivative and the Reeb field. -/
def density (p : Space3) : ℝ := 8 * root (p 2) / (1 + radiusSq p) ^ 2

theorem density_pos (p : Space3) : 0 < density p :=
  div_pos (mul_pos (by norm_num) (root_pos _)) (pow_pos (one_add_radiusSq_pos p) 2)

theorem form_reeb (p : Space3) : form p (fun _ => reeb p) = 1 := by
  rw [form_eq]
  have hN := (root_pos (p 2)).ne'
  have hD := (one_add_radiusSq_pos p).ne'
  simp [coeff, reeb]
  field_simp
  simp only [radiusSq]
  linear_combination (4 * (p 0 ^ 2 + p 1 ^ 2)) * sq_root (p 2)

/-- The three components of a cross product paired with a vector. -/
def triple (r u v : Space3) : ℝ :=
  r 0 * (u 1 * v 2 - u 2 * v 1) + r 1 * (u 2 * v 0 - u 0 * v 2) + r 2 * (u 0 * v 1 - u 1 * v 0)

theorem contDiff_coeff (i : Fin 3) : ContDiff ℝ ∞ (coeff i) := by
  have hp : ∀ j : Fin 3, ContDiff ℝ ∞ fun p : Space3 => p j := fun j =>
    (EuclideanSpace.proj j : Space3 →L[ℝ] ℝ).contDiff
  have hN : ContDiff ℝ ∞ fun p : Space3 => root (p 2) := contDiff_root.comp (hp 2)
  have hu : ContDiff ℝ ∞ radiusSq := ((hp 0).pow 2).add ((hp 1).pow 2)
  have hD : ∀ p, (1 + radiusSq p) ^ 2 ≠ 0 := fun p => (pow_pos (one_add_radiusSq_pos p) 2).ne'
  fin_cases i
  · exact (((contDiff_const.mul hN).mul (((hp 2).mul (hp 0)).sub (hN.mul (hp 1))))).div
      ((contDiff_const.add hu).pow 2) hD
  · exact (((contDiff_const.mul hN).mul ((hN.mul (hp 0)).add ((hp 2).mul (hp 1))))).div
      ((contDiff_const.add hu).pow 2) hD
  · exact (contDiff_const.sub hu).div (hN.mul (contDiff_const.add hu)) fun p =>
      mul_ne_zero (root_pos _).ne' (one_add_radiusSq_pos p).ne'

/-- The exterior derivative is the contraction of the volume with a multiple of the Reeb field. -/
theorem extDeriv_form (p u v : Space3) :
    Manifold.extDeriv (𝓡 3) form p ![u, v] = density p * triple (reeb p) u v := by
  have hp : ∀ j : Fin 3, HasFDerivAt (fun q : Space3 => q j)
      (EuclideanSpace.proj j : Space3 →L[ℝ] ℝ) p := fun j =>
    (EuclideanSpace.proj j : Space3 →L[ℝ] ℝ).hasFDerivAt
  have hN0 := (root_pos (p 2)).ne'
  have hD0 := (one_add_radiusSq_pos p).ne'
  have hN := (hasDerivAt_root (p 2)).comp_hasFDerivAt p (hp 2)
  have hu := ((hp 0).pow 2).fun_add ((hp 1).pow 2)
  have hd := hu.const_add 1
  have hinv := (hasDerivAt_inv (pow_ne_zero 2 hD0)).comp_hasFDerivAt p (hd.pow 2)
  have hinv' := (hasDerivAt_inv (mul_ne_zero hN0 hD0)).comp_hasFDerivAt p (hN.mul hd)
  have h0 := (((hN.const_mul 4).mul (((hp 2).mul (hp 0)).fun_sub (hN.mul (hp 1)))).mul hinv)
  have h1 := (((hN.const_mul 4).mul ((hN.mul (hp 0)).fun_add ((hp 2).mul (hp 1)))).mul hinv)
  have h2 := (hu.const_sub 1).mul hinv'
  have h : HasFDerivAt (RadialForm.form coeff) _ p :=
    (((h0.smul_const (dx 0)).fun_add (h1.smul_const (dx 1))).fun_add
      (h2.smul_const (dx 2))).congr_of_eventuallyEq (Eventually.of_forall fun q => by
      simp [RadialForm.form, coeff, radiusSq, Fin.sum_univ_three, div_eq_mul_inv])
  have hd' : Manifold.extDeriv (𝓡 3) form p ![u, v] =
      _root_.extDeriv (RadialForm.form coeff) p ![u, v] :=
    congrArg (fun η : Space3 [⋀^Fin 2]→L[ℝ] ℝ => η ![u, v])
      (congrFun (Manifold.extDeriv_self (E := Space3) (V := ℝ) (k := 1)
        (RadialForm.form coeff)) p)
  rw [hd', ← extDerivWithin_univ, Manifold.extDerivWithin_apply_pair, fderivWithin_univ, h.fderiv]
  have hN2 := sq_root (p 2)
  simp [dx_apply, density, triple, reeb, radiusSq] at *
  field_simp
  have hs : p 2 ^ 2 = root (p 2) ^ 2 - 1 := by linarith
  ring_nf
  simp only [hs]
  ring

theorem isReebVector_reeb (p : Space3) : IsReebVector form p (reeb p) :=
  ⟨form_reeb p, fun w => by
    refine (extDeriv_form p (reeb p) w).trans ?_
    simp only [triple]
    ring⟩

/-- The form is smooth. -/
theorem isSmoothForm_form : Manifold.IsSmoothForm (𝓡 3) form := by
  refine (Manifold.isSmoothForm_self_iff (V := ℝ) (k := 1) _).2 ?_
  show ContDiff ℝ ∞ fun q : Space3 => ∑ i, coeff i q • dx i
  exact ContDiff.sum fun i _ => (contDiff_coeff i).smul contDiff_const

/-- The form is a positive contact form of three-space. -/
theorem isContactForm_form : IsContactForm (Manifold.Orientation.euclidean 3) form := by
  refine ⟨isSmoothForm_form, fun x b hb => ?_⟩
  have hpos := (Basis.orientation_eq_iff_det_pos stdBasis b).1
    ((stdBasis_orientation x).trans hb.symm)
  let Ω : Space3 [⋀^Fin 3]→L[ℝ] ℝ := Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) form
    (Manifold.extDeriv (𝓡 3) form) x
  let Ω' := Ω.toAlternatingMap.domDomCongr (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)
  have hdet : Ω' (b : Fin (finrank ℝ Space3) → Space3) = Ω' stdBasis * stdBasis.det b :=
    congrArg (fun f : Space3 [⋀^Fin (finrank ℝ Space3)]→ₗ[ℝ] ℝ =>
      f (b : Fin (finrank ℝ Space3) → Space3)) (Ω'.eq_smul_basis_det stdBasis)
  refine lt_of_lt_of_eq (mul_pos ?_ hpos) hdet.symm
  have e : (fun i => stdBasis (finCongr finrank_euclideanSpace_fin.symm i)) =
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 (1 : ℝ)] := by
    funext i
    fin_cases i <;> exact stdBasis_apply _
  show 0 < Ω fun i => stdBasis (finCongr finrank_euclideanSpace_fin.symm i)
  rw [e]
  refine lt_of_lt_of_eq (density_pos x) (Eq.symm ?_)
  refine (Manifold.wedgeOne_apply_two (I := 𝓘(ℝ, Space3)) (M := Space3)
    (ContinuousLinearMap.mul ℝ ℝ) form (Manifold.extDeriv 𝓘(ℝ, Space3) form) x _ _ _).trans ?_
  have hα : ∀ y : Space3, (form x : Space3 [⋀^Fin 1]→L[ℝ] ℝ) ![y] =
      coeff 0 x * y 0 + coeff 1 x * y 1 + coeff 2 x * y 2 := form_apply coeff x
  simp only [ContinuousLinearMap.mul_apply']
  erw [extDeriv_form, extDeriv_form, extDeriv_form, hα, hα, hα]
  have h1 := form_reeb x
  rw [form_eq] at h1
  simp [triple]
  linear_combination density x * h1

/-- The horizontal factor of the metric that turns the almost complex structure into a rotation. -/
def scale (p : Space3) : ℝ := 2 / (1 + radiusSq p)

theorem scale_pos (p : Space3) : 0 < scale p := div_pos two_pos (one_add_radiusSq_pos p)

/-- The conormal of the contact plane in the metric `diag (scale², scale², 1)`. -/
def normal (p : Space3) : Fin 3 → ℝ := ![coeff 0 p / scale p, coeff 1 p / scale p, coeff 2 p]

/-- The length of the conormal. -/
def normalNorm (p : Space3) : ℝ :=
  Real.sqrt (normal p 0 ^ 2 + normal p 1 ^ 2 + normal p 2 ^ 2)

theorem normalSq_pos (p : Space3) : 0 < normal p 0 ^ 2 + normal p 1 ^ 2 + normal p 2 ^ 2 := by
  refine lt_of_le_of_ne (by positivity) fun h => ?_
  have h0 : normal p 0 = 0 := by nlinarith [sq_nonneg (normal p 1), sq_nonneg (normal p 2)]
  have h1 : normal p 1 = 0 := by nlinarith [sq_nonneg (normal p 0), sq_nonneg (normal p 2)]
  have h2 : normal p 2 = 0 := by nlinarith [sq_nonneg (normal p 0), sq_nonneg (normal p 1)]
  have hr := form_reeb p
  simp [normal, (scale_pos p).ne'] at h0 h1 h2
  rw [form_eq, h0, h1, h2] at hr
  simp at hr

theorem normalNorm_pos (p : Space3) : 0 < normalNorm p := Real.sqrt_pos.2 (normalSq_pos p)

theorem sq_normalNorm (p : Space3) :
    normalNorm p ^ 2 = normal p 0 ^ 2 + normal p 1 ^ 2 + normal p 2 ^ 2 :=
  Real.sq_sqrt (normalSq_pos p).le

/-- The projection to the contact plane along the Reeb field, in orthonormal coordinates. -/
def planar (p v : Space3) : Fin 3 → ℝ :=
  ![scale p * (v 0 - form p (fun _ => v) * reeb p 0),
    scale p * (v 1 - form p (fun _ => v) * reeb p 1), v 2 - form p (fun _ => v) * reeb p 2]

/-- The quarter turn of the contact plane. -/
def turn (p v : Space3) : Space3 :=
  !₂[(normal p 1 * planar p v 2 - normal p 2 * planar p v 1) / (scale p * normalNorm p),
    (normal p 2 * planar p v 0 - normal p 0 * planar p v 2) / (scale p * normalNorm p),
    (normal p 0 * planar p v 1 - normal p 1 * planar p v 0) / normalNorm p]

/-- The almost complex structure, linear in the vector. -/
def structureMap (p : Space3) : TangentSpace (𝓡 3) p →L[ℝ] TangentSpace (𝓡 3) p :=
  show Space3 →L[ℝ] Space3 from LinearMap.toContinuousLinearMap
    { toFun := turn p
      map_add' := fun u v => by
        ext i
        fin_cases i <;> simp [turn, planar, form_eq] <;> ring
      map_smul' := fun c v => by
        ext i
        fin_cases i <;> simp [turn, planar, form_eq] <;> ring }

theorem structureMap_apply (p v : Space3) : (structureMap p v : Space3) = turn p v := rfl

theorem turn_reeb (p : Space3) : turn p (reeb p) = 0 := by
  ext i
  fin_cases i <;> simp [turn, planar, form_reeb]

theorem form_turn (p v : Space3) : form p (fun _ => turn p v) = 0 := by
  have hs := (scale_pos p).ne'
  have hn := (normalNorm_pos p).ne'
  rw [form_eq]
  simp [turn, normal]
  field_simp
  ring

/-- On the contact plane the turn is a rotation by a right angle. -/
theorem turn_turn {p v : Space3} (hv : form p (fun _ => v) = 0) : turn p (turn p v) = -v := by
  have hs := (scale_pos p).ne'
  have hn := (normalNorm_pos p).ne'
  have h2 := sq_normalNorm p
  have hv' : normal p 0 * (scale p * v 0) + normal p 1 * (scale p * v 1) + normal p 2 * v 2 = 0 
      := by
    rw [form_eq] at hv
    simp [normal]
    field_simp
    linarith
  have hp : ∀ w : Space3, form p (fun _ => w) = 0 →
      planar p w = ![scale p * w 0, scale p * w 1, w 2] := fun w hw => by simp [planar, hw]
  have e : turn p (turn p v) =
      !₂[(normal p 1 * turn p v 2 - normal p 2 * (scale p * turn p v 1)) / (scale p * normalNorm p),
        (normal p 2 * (scale p * turn p v 0) - normal p 0 * turn p v 2) / (scale p * normalNorm p),
        (normal p 0 * (scale p * turn p v 1) - normal p 1 * (scale p * turn p v 0)) /
          normalNorm p] := by
    rw [turn, hp _ (form_turn p v)]
    rfl
  rw [e]
  ext i
  fin_cases i <;> simp [turn, hp v hv] <;> field_simp
  · linear_combination (normal p 0) * hv' + (scale p * v 0) * h2
  · linear_combination (normal p 1) * hv' + (scale p * v 1) * h2
  · linear_combination (normal p 2) * hv' + (v 2) * h2

/-- The turn is positive. -/
theorem extDeriv_turn_pos {p v : Space3} (hv : form p (fun _ => v) = 0) (hv0 : v ≠ 0) :
    0 < Manifold.extDeriv (𝓡 3) form p ![v, turn p v] := by
  have hs := (scale_pos p).ne'
  have hn := (normalNorm_pos p).ne'
  have hR := form_reeb p
  rw [form_eq] at hR hv
  have key : triple (reeb p) v (turn p v) =
      ((scale p * v 0) ^ 2 + (scale p * v 1) ^ 2 + v 2 ^ 2) / (scale p ^ 2 * normalNorm p) := by
    simp [triple, turn, planar, form_eq, hv, normal]
    field_simp
    linear_combination ((scale p * v 0) ^ 2 + (scale p * v 1) ^ 2 + v 2 ^ 2) * hR -
      (scale p ^ 2 * (reeb p 0 * v 0 + reeb p 1 * v 1) + reeb p 2 * v 2) * hv
  refine lt_of_lt_of_eq ?_ (extDeriv_form p v (turn p v)).symm
  rw [key]
  refine mul_pos (density_pos p) (div_pos (lt_of_le_of_ne (by positivity) fun h => hv0 ?_)
    (mul_pos (pow_pos (scale_pos p) 2) (normalNorm_pos p)))
  have h0 : scale p * v 0 = 0 := by nlinarith [sq_nonneg (scale p * v 1), sq_nonneg (v 2)]
  have h1 : scale p * v 1 = 0 := by nlinarith [sq_nonneg (scale p * v 0), sq_nonneg (v 2)]
  have h2 : v 2 = 0 := by nlinarith [sq_nonneg (scale p * v 0), sq_nonneg (scale p * v 1)]
  ext i
  fin_cases i
  · simpa [hs] using h0
  · simpa [hs] using h1
  · simpa using h2

theorem contDiff_turn (v : Space3) : ContDiff ℝ ∞ fun p => turn p v := by
  have hp : ∀ j : Fin 3, ContDiff ℝ ∞ fun p : Space3 => p j := fun j =>
    (EuclideanSpace.proj j : Space3 →L[ℝ] ℝ).contDiff
  have hu : ContDiff ℝ ∞ radiusSq := ((hp 0).pow 2).add ((hp 1).pow 2)
  have hN : ContDiff ℝ ∞ fun p : Space3 => root (p 2) := contDiff_root.comp (hp 2)
  have hd : ContDiff ℝ ∞ fun p => 1 + radiusSq p := contDiff_const.add hu
  have hs : ContDiff ℝ ∞ scale :=
    contDiff_const.div hd fun p => (one_add_radiusSq_pos p).ne'
  have hR : ∀ i, ContDiff ℝ ∞ fun p => reeb p i := fun i => by
    fin_cases i
    · exact (hp 1).neg.sub (((hp 0).mul (hp 2)).div hN fun p => (root_pos _).ne')
    · exact (hp 0).sub (((hp 1).mul (hp 2)).div hN fun p => (root_pos _).ne')
    · exact (hN.mul (contDiff_const.sub hu)).div hd fun p => (one_add_radiusSq_pos p).ne'
  have hα : ContDiff ℝ ∞ fun p => form p (fun _ => v) := by
    simp only [form_eq]
    exact (((contDiff_coeff 0).mul contDiff_const).add ((contDiff_coeff 1).mul contDiff_const)).add
      ((contDiff_coeff 2).mul contDiff_const)
  have hB : ∀ i, ContDiff ℝ ∞ fun p => normal p i := fun i => by
    fin_cases i
    · exact (contDiff_coeff 0).div hs fun p => (scale_pos p).ne'
    · exact (contDiff_coeff 1).div hs fun p => (scale_pos p).ne'
    · exact contDiff_coeff 2
  have hW : ∀ i, ContDiff ℝ ∞ fun p => planar p v i := fun i => by
    fin_cases i
    · exact hs.mul (contDiff_const.sub (hα.mul (hR 0)))
    · exact hs.mul (contDiff_const.sub (hα.mul (hR 1)))
    · exact contDiff_const.sub (hα.mul (hR 2))
  have hn : ContDiff ℝ ∞ normalNorm :=
    ((((hB 0).pow 2).add ((hB 1).pow 2)).add ((hB 2).pow 2)).sqrt fun p => (normalSq_pos p).ne'
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (((hB 1).mul (hW 2)).sub ((hB 2).mul (hW 1))).div (hs.mul hn) fun p =>
      mul_ne_zero (scale_pos p).ne' (normalNorm_pos p).ne'
  · exact (((hB 2).mul (hW 0)).sub ((hB 0).mul (hW 2))).div (hs.mul hn) fun p =>
      mul_ne_zero (scale_pos p).ne' (normalNorm_pos p).ne'
  · exact (((hB 0).mul (hW 1)).sub ((hB 1).mul (hW 0))).div hn fun p => (normalNorm_pos p).ne'

theorem eq_reeb {p v : Space3} (h : IsReebVector form p v) : v = reeb p :=
  (Reeb.existsUnique_isReebVector isContactForm_form p).unique h (isReebVector_reeb p)

/-- The turn gives a compatible almost complex structure. -/
theorem isCompatibleStructure_structureMap : IsCompatibleStructure form structureMap := by
  refine ⟨fun x₀ => ?_, fun p v hv => ?_, form_turn, fun p v hv =>
    ⟨turn_turn hv, extDeriv_turn_pos hv⟩⟩
  · refine ((contDiff_clm_apply_iff (f := fun p : Space3 =>
      (show Space3 →L[ℝ] Space3 from structureMap p))).2 contDiff_turn
        ).contDiffOn.congr fun z _ => ?_
    simp [tangentCoordChange]
    rfl
  · rw [eq_reeb hv]
    exact turn_reeb p

end EmbeddedContact.Hyperboloid

end
