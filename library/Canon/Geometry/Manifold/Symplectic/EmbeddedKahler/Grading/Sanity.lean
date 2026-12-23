/-
Tests for gradings of Lagrangian submanifolds and degrees of intersection points.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Grading
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Sanity
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Tests for gradings

On a Lagrangian submanifold of a complex one every orthonormal basis of a tangent space gives the
squared phase.  The line of angle `π α` in `ℂ` has squared phase `exp (2πi α)`, and the angles of a
plane in `ℂᵈ` add up.  Any two transverse graded Lagrangian planes have exactly one degree.  A small
push of the real line by the differential of a function meets it in degree one at a minimum and in
degree zero at a maximum.
-/

namespace EmbeddedKahler.GradingTest

open Set Polynomial
open scoped InnerProductSpace

noncomputable section

/-- The volume form `dz` of `ℂ`. -/
def dz : ℂ → ℂ [⋀^Fin 1]→ₗ[ℂ] ℂ := fun _ =>
  AlternatingMap.ofSubsingleton ℂ ℂ ℂ (0 : Fin 1) LinearMap.id

/-- The real line through the origin of angle `π α`. -/
def line (α : ℝ) : Submodule ℝ ℂ :=
  Submodule.span ℝ {(Circle.exp (Real.pi * α) : ℂ)}

theorem tangent_univ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (y : E) :
    tangent univ y = ⊤ := by
  rw [tangent, tangentConeAt_univ, Submodule.span_univ]

theorem line_zero : line 0 = Submodule.span ℝ {(1 : ℂ)} := by
  simp [line]

/-- The values of a complex alternating form on two real bases of a plane differ by a real
factor, the determinant. -/
theorem apply_basis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
    (η : E [⋀^Fin d]→ₗ[ℂ] ℂ) {Λ : Submodule ℝ E} (b b' : Module.Basis (Fin d) ℝ Λ) :
    η (fun i => (b' i : E)) = (b.det b' : ℂ) * η (fun i => (b i : E)) := by
  let ηr : E [⋀^Fin d]→ₗ[ℝ] ℂ :=
    { η.toMultilinearMap.restrictScalars ℝ with map_eq_zero_of_eq' := η.map_eq_zero_of_eq' }
  have hηr : ∀ v, ηr v = η v := fun _ => rfl
  set f : Λ [⋀^Fin d]→ₗ[ℝ] ℂ := ηr.compLinearMap Λ.subtype with hf
  have hg (g : ℂ →ₗ[ℝ] ℝ) : g (f ⇑b') = g (f ⇑b) * b.det b' := by
    simpa using DFunLike.congr_fun ((g.compAlternatingMap f).eq_smul_basis_det b) ⇑b'
  have hre := hg Complex.reLm
  have him := hg Complex.imLm
  simp only [hf, hηr, AlternatingMap.compLinearMap_apply, Submodule.coe_subtype, Complex.reLm_coe,
    Complex.imLm_coe] at hre him
  rw [← Complex.real_smul]
  refine Complex.ext ?_ ?_
  · rw [Complex.smul_re, smul_eq_mul, mul_comm]; exact hre
  · rw [Complex.smul_im, smul_eq_mul, mul_comm]; exact him

/-- Every real basis of a plane computes its squared phase, orthonormal or not. -/
theorem hasSquaredPhase_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
    (η : E [⋀^Fin d]→ₗ[ℂ] ℂ) {Λ : Submodule ℝ E} (b : Module.Basis (Fin d) ℝ Λ) (z : Circle) :
    HasSquaredPhase η Λ z ↔ η (fun i => (b i : E)) ≠ 0 ∧
      (z : ℂ) = η (fun i => (b i : E)) ^ 2 / (‖η (fun i => (b i : E))‖ : ℂ) ^ 2 := by
  refine ⟨?_, fun h => ⟨b, h⟩⟩
  rintro ⟨b', h0, hz⟩
  have e := apply_basis η b b'
  beta_reduce at h0 hz e ⊢
  have hd : (b.det b' : ℂ) ≠ 0 := fun h => h0 (by rw [e, h, zero_mul])
  have hb : η (fun i => (b i : E)) ≠ 0 := fun h => h0 (by rw [e, h, mul_zero])
  refine ⟨hb, hz.trans ?_⟩
  have hn : (‖η (fun i => (b i : E))‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hb
  rw [e, norm_mul, Complex.norm_real, Complex.ofReal_mul, mul_pow, mul_pow, ← Complex.ofReal_pow
    (‖b.det b'‖), Real.norm_eq_abs, sq_abs, Complex.ofReal_pow]
  field_simp

/-- For an alternating form the squared phase of a plane is unique: it does not depend on the
basis, orthonormal or not. -/
theorem squaredPhase_unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
    (η : E [⋀^Fin d]→ₗ[ℂ] ℂ) (Λ : Submodule ℝ E) (z z' : Circle)
    (h : HasSquaredPhase η Λ z) (h' : HasSquaredPhase η Λ z') :
    z = z' := by
  obtain ⟨b, hb⟩ := h
  exact Circle.ext (hb.2.trans ((hasSquaredPhase_iff η b z').1 h').2.symm)

attribute [local instance] InnerProductSpace.complexToReal in
/-- For a Lagrangian plane in a complex space `T` of dimension `d` and a volume form `η` of `T`
the squared phase is the normalised square of the value of `η` on any orthonormal basis. -/
theorem hasSquaredPhase_iff_orthonormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {d : ℕ} {T : Submodule ℂ E} (hT : Module.finrank ℂ T = d) {η : E [⋀^Fin d]→ₗ[ℂ] ℂ}
    (hη : η.compLinearMap T.subtype ≠ 0) {Λ : Submodule ℝ E} (hΛT : Λ ≤ T.restrictScalars ℝ)
    (hΛ : ∀ v ∈ Λ, ∀ w ∈ Λ, symplecticForm v w = 0) (ξ : OrthonormalBasis (Fin d) ℝ Λ)
    (z : Circle) :
    HasSquaredPhase η Λ z ↔
      (z : ℂ) = η (fun i => (ξ i : E)) ^ 2 / (‖η (fun i => (ξ i : E))‖ : ℂ) ^ 2 := by
  have hξ : Orthonormal ℂ fun i => (⟨ξ i, hΛT (ξ i).2⟩ : T) := orthonormal_iff_ite.2 fun i j => by
    have h1 : (⟪(ξ i : E), ξ j⟫_ℂ).re = if i = j then 1 else 0 :=
      orthonormal_iff_ite.1 ξ.orthonormal i j
    refine Complex.ext (h1.trans ?_) ((hΛ _ (ξ i).2 _ (ξ j).2).trans ?_) <;> split_ifs <;> simp
  have hne : η (fun i => (ξ i : E)) ≠ 0 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · intro h0
      refine hη (AlternatingMap.ext fun v => ?_)
      simpa [AlternatingMap.compLinearMap_apply] using
        (congrArg η (Subsingleton.elim (fun i => (v i : E)) fun i => (ξ i : E))).trans h0
    · have := Fin.pos_iff_nonempty.1 hd
      have h2 := ((η.compLinearMap T.subtype).map_basis_ne_zero_iff
        (basisOfLinearIndependentOfCardEqFinrank hξ.linearIndependent (by simp [hT]))).2 hη
      simpa using h2
  have h3 := hasSquaredPhase_iff η ξ.toBasis z
  simp only [OrthonormalBasis.coe_toBasis] at h3
  rw [h3, and_iff_right hne]

/-- The line of angle `π α` has squared phase `exp (2πi α)`: twice the angle, in the positive
sense. -/
theorem line_squaredPhase (y : ℂ) (α : ℝ) :
    HasSquaredPhase (dz y) (line α) (Circle.exp (2 * Real.pi * α)) := by
  have hli : LinearIndependent ℝ fun _ : Fin 1 => (Circle.exp (Real.pi * α) : ℂ) :=
    linearIndependent_unique_iff.2 (by simp)
  have hspan : line α = Submodule.span ℝ (range fun _ : Fin 1 => (Circle.exp (Real.pi * α) : ℂ)) := by
    rw [line, range_const]
  refine ⟨(Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan.symm), ?_, ?_⟩
  · exact fun h => Module.Basis.ne_zero _ 0 (Subtype.ext h)
  · simp only [dz, AlternatingMap.ofSubsingleton_apply_apply, LinearMap.id_apply, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, Module.Basis.span_apply,
      Circle.norm_coe, Complex.ofReal_one, div_one, mul_one, sq]
    rw [← Circle.coe_mul, ← Circle.exp_add]
    rw [show Real.pi * α + Real.pi * α = 2 * Real.pi * α by ring]

/-- The real line has squared phase one and no other. -/
theorem realLine_squaredPhase_iff (z : Circle) :
    HasSquaredPhase (dz 0) (line 0) z ↔ z = 1 := by
  have h1 : HasSquaredPhase (dz 0) (line 0) 1 := by simpa using line_squaredPhase 0 0
  refine ⟨fun h => ?_, fun h => h ▸ h1⟩
  exact squaredPhase_unique (dz 0) (line 0) z 1 h h1

/-- In every dimension, for the determinant as volume form, the plane in `ℂᵈ` with the real basis
`exp (iπ α_j) e_j` has the squared phase `exp (2πi ∑ α_j)` and no other. -/
theorem diagonal_squaredPhase_iff (d : ℕ) (α : Fin d → ℝ) (z : Circle) :
    let e := (EuclideanSpace.basisFun (Fin d) ℂ).toBasis
    HasSquaredPhase e.det (Submodule.span ℝ (range fun j => (Circle.exp (Real.pi * α j) : ℂ) • e j))
      z ↔ z = Circle.exp (2 * Real.pi * ∑ j, α j) := by
  intro e
  have hli : LinearIndependent ℝ fun j => (Circle.exp (Real.pi * α j) : ℂ) • e j :=
    (e.linearIndependent.units_smul fun j => Units.mk0 _
      (Circle.coe_ne_zero (Circle.exp (Real.pi * α j)))).restrict_scalars'
        (R := ℝ)
  have hdet : e.det (fun j => (Module.Basis.span hli j : EuclideanSpace ℂ (Fin d))) =
      Circle.exp (Real.pi * ∑ j, α j) := by
    simp only [Module.Basis.span_apply]
    refine (e.det.toMultilinearMap.map_smul_univ _ _).trans ?_
    rw [AlternatingMap.coe_multilinearMap, e.det_self, smul_eq_mul, mul_one, Finset.mul_sum]
    simp only [Circle.coe_exp, ← Complex.exp_sum, ← Finset.sum_mul, Complex.ofReal_sum]
  have h : HasSquaredPhase e.det (Submodule.span ℝ (range fun j =>
      (Circle.exp (Real.pi * α j) : ℂ) • e j)) (Circle.exp (2 * Real.pi * ∑ j, α j)) := by
    refine ⟨Module.Basis.span hli, by rw [hdet]; exact Circle.coe_ne_zero _, ?_⟩
    rw [hdet, Circle.norm_coe, Complex.ofReal_one, one_pow, div_one, sq, ← Circle.coe_mul,
      ← Circle.exp_add, mul_assoc, two_mul]
  exact ⟨fun h' => squaredPhase_unique _ _ _ _ h' h, fun h' => h' ▸ h⟩

/-- The real axis as a subset of `ℂ`. -/
def realAxis : Set ℂ := range fun x : ℝ => (x : ℂ)

theorem tangent_realAxis {y : ℂ} (hy : y ∈ realAxis) : tangent realAxis y = line 0 := by
  obtain ⟨a, rfl⟩ := hy
  refine le_antisymm (Submodule.span_le.2 fun v hv => ?_) ?_
  · have hd : HasFDerivWithinAt (fun z : ℂ => z.im) Complex.imCLM realAxis (a : ℂ) :=
      Complex.imCLM.hasFDerivWithinAt
    have hc : HasFDerivWithinAt (fun _ : ℂ => (0 : ℝ)) (0 : ℂ →L[ℝ] ℝ) realAxis (a : ℂ) :=
      hasFDerivWithinAt_const _ _ _
    have h0 := (hc.congr (fun x hx => by obtain ⟨t, rfl⟩ := hx; simp) (by simp) :
      HasFDerivWithinAt (fun z : ℂ => z.im) (0 : ℂ →L[ℝ] ℝ) realAxis (a : ℂ))
    have him : v.im = 0 := by simpa using hd.unique_on h0 hv
    rw [SetLike.mem_coe, line_zero, Submodule.mem_span_singleton]
    exact ⟨v.re, Complex.ext (by simp) (by simp [him])⟩
  · rw [line_zero, Submodule.span_singleton_le_iff_mem]
    refine Submodule.subset_span ?_
    rw [← add_sub_cancel_left (a : ℂ) 1]
    refine mem_tangentConeAt_of_segment_subset ?_
    rintro z ⟨r, s, -, -, hrs, rfl⟩
    exact ⟨r * a + s * (a + 1), by simp [Complex.real_smul, mul_add]⟩

/-- The constant `0` grades the real axis. -/
theorem realAxis_isGrading : IsGrading dz realAxis fun _ => 0 := by
  refine ⟨continuousOn_const, fun y hy => ?_⟩
  rw [tangent_realAxis hy]
  exact line_squaredPhase y 0

/-- An integer shift of a grading is a grading. -/
theorem realAxis_isGrading_shift (m : ℤ) : IsGrading dz realAxis fun _ => (m : ℝ) := by
  refine ⟨continuousOn_const, fun y hy => ?_⟩
  rw [tangent_realAxis hy, show (2 * Real.pi * (m : ℝ)) = m * (2 * Real.pi) by ring,
    Circle.exp_int_mul_two_pi]
  simpa using line_squaredPhase y 0

/-- Values off the submanifold are not used, so a grading may jump there: the function with value
`0` on the real axis and `1 / 2` elsewhere is a grading. -/
theorem realAxis_isGrading_off :
    IsGrading dz realAxis fun z => if z.im = 0 then 0 else 1 / 2 := by
  have h : ∀ z ∈ realAxis, (if z.im = 0 then (0 : ℝ) else 1 / 2) = 0 := by
    rintro _ ⟨x, rfl⟩
    exact if_pos (Complex.ofReal_im x)
  refine ⟨continuousOn_const.congr h, fun y hy => ?_⟩
  beta_reduce
  rw [h y hy]
  exact realAxis_isGrading.2 y hy

/-- A shift by one half is not a grading. -/
theorem half_not_isGrading : ¬ IsGrading dz realAxis fun _ => (1 / 2 : ℝ) := by
  intro h
  have h0 := h.2 0 ⟨0, by simp⟩
  rw [tangent_realAxis ⟨0, by simp⟩, realLine_squaredPhase_iff] at h0
  rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring] at h0
  have := congrArg (fun z : Circle => (z : ℂ).re) h0
  simp at this
  norm_num at this

/-- A lift with a jump is not a grading. -/
theorem jump_not_isGrading : ¬ IsGrading dz realAxis fun z => if z.re < 0 then 1 else 0 := by
  intro h
  have hc : Continuous fun x : ℝ => if x < 0 then (1 : ℝ) else 0 := by
    have := h.1.comp_continuous Complex.continuous_ofReal fun x => ⟨x, rfl⟩
    simpa [Function.comp_def] using this
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := (0 : ℝ))) (1 / 2) (by norm_num)
  have := hb (x := -(δ / 2)) (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos] <;> linarith)
  rw [if_pos (by linarith), if_neg (lt_irrefl _)] at this
  norm_num at this

/-- The tangent spaces of a real subspace are the subspace. -/
theorem tangent_submodule {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (Λ : Submodule ℝ E) {y : E} (hy : y ∈ Λ) :
    tangent (Λ : Set E) y = Λ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  refine le_antisymm (Submodule.span_le.2 fun v hv => ?_) fun v hv => ?_
  · obtain ⟨ι, l, hl, c, d, -, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hv
    exact Λ.closed_of_finiteDimensional.mem_of_tendsto hcd
      (hds.mono fun n hn => Λ.smul_mem (c n) ((Λ.add_mem_iff_right hy).1 hn))
  · refine Submodule.subset_span ?_
    rw [← add_sub_cancel_left y v]
    exact mem_tangentConeAt_of_segment_subset
      (Λ.convex.segment_subset hy (Λ.add_mem hy hv))

/-- The plane in `ℂᵈ` spanned over the reals by the vectors `exp (iπ αⱼ) eⱼ`. -/
def plane {d : ℕ} (α : Fin d → ℝ) : Submodule ℝ (EuclideanSpace ℂ (Fin d)) :=
  Submodule.span ℝ
    (range fun j => (Circle.exp (Real.pi * α j) : ℂ) • EuclideanSpace.basisFun (Fin d) ℂ j)

/-- The volume form `dz₁ ∧ … ∧ dz_d` of `ℂᵈ`. -/
def volume (d : ℕ) : EuclideanSpace ℂ (Fin d) [⋀^Fin d]→ₗ[ℂ] ℂ :=
  (EuclideanSpace.basisFun (Fin d) ℂ).toBasis.det

/-- The angles of a plane in `ℂᵈ` add up: its squared phase is `exp (2πi ∑ αⱼ)`. -/
theorem plane_squaredPhase {d : ℕ} (α : Fin d → ℝ) :
    HasSquaredPhase (volume d) (plane α) (Circle.exp (2 * Real.pi * ∑ j, α j)) := by
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Fin d) ℝ (plane α), ∀ j, (b j : EuclideanSpace ℂ (Fin d)) =
      (Circle.exp (Real.pi * α j) : ℂ) • EuclideanSpace.basisFun (Fin d) ℂ j := by
    have h := ((EuclideanSpace.basisFun (Fin d) ℂ).toBasis.linearIndependent.units_smul fun j =>
      Units.mk0 (Circle.exp (Real.pi * α j) : ℂ) (Circle.coe_ne_zero _)).restrict_scalars
        (R := ℝ) fun a b hab => by simpa using hab
    exact ⟨.span (by simpa [Units.smul_def, Pi.smul_def'] using h), fun j =>
      congrArg Subtype.val (Module.Basis.span_apply _ j)⟩
  have hη : volume d (fun i => (b i : EuclideanSpace ℂ (Fin d))) =
      Circle.exp (Real.pi * ∑ j, α j) := by
    have h := (volume d).map_smul_univ (fun j => (Circle.exp (Real.pi * α j) : ℂ))
      (EuclideanSpace.basisFun (Fin d) ℂ)
    have h1 : volume d (EuclideanSpace.basisFun (Fin d) ℂ) = 1 := by
      simpa [volume] using (EuclideanSpace.basisFun (Fin d) ℂ).toBasis.det_self
    simp only [hb]
    refine h.trans ?_
    rw [h1, smul_eq_mul, mul_one]
    simp only [Circle.coe_exp, ← Complex.exp_sum]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
  refine ⟨b, ?_, ?_⟩
  · rw [hη]
    exact Circle.coe_ne_zero _
  · rw [hη, Circle.norm_coe, Complex.ofReal_one, one_pow, div_one, sq, ← Circle.coe_mul,
      ← Circle.exp_add]
    ring_nf

/-- The constant sum of the angles grades a plane in `ℂᵈ`. -/
theorem plane_isGrading {d : ℕ} (α : Fin d → ℝ) :
    IsGrading (fun _ => volume d) (plane α : Set (EuclideanSpace ℂ (Fin d)))
      fun _ => ∑ j, α j := by
  refine ⟨continuousOn_const, fun y hy => ?_⟩
  rw [tangent_submodule _ hy]
  exact plane_squaredPhase α

attribute [local instance] InnerProductSpace.complexToReal in
/-- On a Lagrangian submanifold `L` of a complex submanifold `Y` of dimension `d` with the volume
forms `η`, the gradings are the continuous functions `θ` with `exp (2πi θ)` the normalised square
of the value of `η` on the orthonormal bases of the tangent spaces. -/
theorem isGrading_iff_orthonormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {d : ℕ} {Y L : Set E} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ}
    (hY : ∀ y ∈ Y, ∃ T : Submodule ℂ E, T.restrictScalars ℝ = tangent Y y ∧
      Module.finrank ℂ T = d ∧ (η y).compLinearMap T.subtype ≠ 0)
    (hL : HigherBord.IsSubmanifold d L) (hLY : L ⊆ Y)
    (hω : ∀ y ∈ L, ∀ v ∈ tangent L y, ∀ w ∈ tangent L y, symplecticForm v w = 0) (θ : E → ℝ) :
    IsGrading η L θ ↔ ContinuousOn θ L ∧
      ∀ y ∈ L, ∀ ξ : OrthonormalBasis (Fin d) ℝ (tangent L y),
        (Circle.exp (2 * Real.pi * θ y) : ℂ) =
          η y (fun i => (ξ i : E)) ^ 2 / (‖η y (fun i => (ξ i : E))‖ : ℂ) ^ 2 := by
  have key : ∀ y ∈ L, ∀ ξ : OrthonormalBasis (Fin d) ℝ (tangent L y), ∀ z : Circle,
      HasSquaredPhase (η y) (tangent L y) z ↔
        (z : ℂ) = η y (fun i => (ξ i : E)) ^ 2 / (‖η y (fun i => (ξ i : E))‖ : ℂ) ^ 2 :=
    fun y hy ξ z => by
      obtain ⟨T, hT, hd, hη⟩ := hY y (hLY hy)
      exact hasSquaredPhase_iff_orthonormal hd hη
        (hT ▸ Submodule.span_mono (tangentConeAt_mono hLY)) (hω y hy) ξ z
  refine and_congr_right fun _ => forall₂_congr fun y hy => ⟨fun h ξ => (key y hy ξ _).1 h,
    fun h => ?_⟩
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  let ξ : OrthonormalBasis (Fin d) ℝ (tangent L y) := (stdOrthonormalBasis ℝ (tangent L y)).reindex
    (finCongr (Sanity.finrank_tangent hL hy))
  exact (key y hy ξ _).2 (h ξ)

/-- In `ℂ` the real line and the line of angle `π α`, graded by `a₀` and `a₁`, have the degree
`a₁ - a₀ + 1 - α`. -/
theorem line_maslovDegree (a₀ a₁ α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) (k : ℤ)
    (hk : (k : ℝ) = a₁ - a₀ + 1 - α) :
    HasMaslovDegree univ 0 (line 0) a₀ (line α) a₁ k := by
  refine ⟨1, fun _ => (1 : ℂ), fun _ => α, ⟨fun _ => by simp, fun i j h => ?_⟩, ?_, fun _ => hα,
    by rw [line_zero, range_const], by simp [line, range_const], by simp [hk]⟩
  · exact absurd (Subsingleton.elim i j) h
  · rw [tangent_univ, range_const, Ideal.submodule_span_eq, Ideal.span_singleton_one]
    rfl

/-- The degree of a pair of graded planes is unique: the angles do not depend on the adapted
orthonormal basis. -/
theorem maslovDegree_unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {Y : Set E}
    {y : E} {Λ₀ Λ₁ : Submodule ℝ E} {a₀ a₁ : ℝ} {k k' : ℤ}
    (h : HasMaslovDegree Y y Λ₀ a₀ Λ₁ a₁ k) (h' : HasMaslovDegree Y y Λ₀ a₀ Λ₁ a₁ k') :
    k = k' := by
  obtain ⟨d, e, α, he, hsp, hα, h0, h1, hk⟩ := h
  obtain ⟨d', e', α', he', hsp', hα', h0', h1', hk'⟩ := h'
  have hspan : Submodule.span ℂ (range e') = Submodule.span ℂ (range e) :=
    Submodule.restrictScalars_injective ℝ ℂ E (hsp'.trans hsp.symm)
  obtain rfl : d = d' := by
    have h2 := finrank_span_eq_card he.linearIndependent
    rw [← hspan, finrank_span_eq_card he'.linearIndependent] at h2
    simpa using h2.symm
  set μ : Fin d → ℂ := fun j => (Circle.exp (Real.pi * α j) : ℂ) with hμ
  set ν : Fin d → ℂ := fun j => (Circle.exp (Real.pi * α' j) : ℂ) with hν
  have hμc : ∀ j, (starRingEnd ℂ) (μ j) * μ j = 1 := fun j => by
    simp only [hμ, ← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one]
  have hνc : ∀ j, (starRingEnd ℂ) (ν j) * ν j = 1 := fun j => by
    simp only [hν, ← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one]
  have real0 : ∀ x ∈ Λ₀, ∀ j, (starRingEnd ℂ) ⟪e j, x⟫_ℂ = ⟪e j, x⟫_ℂ := fun x hx j => by
    rw [h0, Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, rfl⟩ := hx
    simp only [← Complex.coe_smul, he.inner_right_fintype]
    exact Complex.conj_ofReal _
  have real1 : ∀ x ∈ Λ₁, ∀ j, (starRingEnd ℂ) ⟪e j, x⟫_ℂ * (μ j * μ j) = ⟪e j, x⟫_ℂ :=
    fun x hx j => by
      rw [h1, Submodule.mem_span_range_iff_exists_fun] at hx
      obtain ⟨c, rfl⟩ := hx
      simp only [← Complex.coe_smul, smul_smul, he.inner_right_fintype, map_mul, Complex.conj_ofReal]
      linear_combination (c j : ℂ) * μ j * hμc j
  -- the squares of the exponentials are eigenvalues of one map, determined by the two planes
  have key : ∀ i j, μ i * μ i * ⟪e i, e' j⟫_ℂ = ν j * ν j * ⟪e i, e' j⟫_ℂ := fun i j => by
    have hx : e' j ∈ Λ₀ := h0' ▸ Submodule.subset_span (mem_range_self j)
    have hy : ν j • e' j ∈ Λ₁ := h1' ▸ Submodule.subset_span ⟨j, rfl⟩
    have r0 := real0 _ hx i
    have r1 := real1 _ hy i
    rw [inner_smul_right, map_mul, r0] at r1
    linear_combination ν j * r1 - μ i * μ i * ⟪e i, e' j⟫_ℂ * hνc j
  set M : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => ⟪e i, e' j⟫_ℂ with hM
  set N : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => ⟪e' i, e j⟫_ℂ with hN
  have hMN : M * N = 1 := by
    ext i l
    rw [Matrix.mul_apply]
    simp only [hM, hN, Matrix.of_apply]
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun (R := ℂ).1
      (hspan.symm ▸ Submodule.subset_span (mem_range_self l) : e l ∈ Submodule.span ℂ (range e'))
    rw [← hc]
    simp only [he'.inner_right_fintype]
    rw [show ∑ x, ⟪e i, e' x⟫_ℂ * c x = ⟪e i, ∑ x, c x • e' x⟫_ℂ by
      simp only [inner_sum, inner_smul_right, mul_comm], hc, Matrix.one_apply,
      orthonormal_iff_ite.1 he]
  have hconj : Matrix.diagonal (fun i => μ i * μ i) =
      M * Matrix.diagonal (fun j => ν j * ν j) * N := by
    have : Matrix.diagonal (fun i => μ i * μ i) * M =
        M * Matrix.diagonal (fun j => ν j * ν j) := by
      ext i j
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, hM, Matrix.of_apply]
      linear_combination key i j
    rw [← this, Matrix.mul_assoc, hMN, mul_one]
  have hpoly : (Matrix.diagonal (fun i => μ i * μ i)).charpoly =
      (Matrix.diagonal (fun j => ν j * ν j)).charpoly := by
    rw [hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, mul_eq_one_comm.1 hMN, one_mul]
  rw [Matrix.charpoly_diagonal, Matrix.charpoly_diagonal] at hpoly
  have hr : ∀ g : Fin d → ℂ, (∏ i, (X - C (g i))).roots = Finset.univ.val.map g := fun g => by
    rw [Finset.prod_eq_multiset_prod,
      ← Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map g), Multiset.map_map]
    rfl
  have hmult := congrArg roots hpoly
  rw [hr, hr] at hmult
  have harg : ∀ β : Fin d → ℝ, (∀ j, β j ∈ Ioo (0 : ℝ) 1) → ∀ j,
      Int.fract (Complex.arg ((Circle.exp (Real.pi * β j) : ℂ) * Circle.exp (Real.pi * β j)) /
        (2 * Real.pi)) = β j := fun β hβ j => by
    rw [← Circle.coe_mul, ← Circle.exp_add, Circle.coe_exp, Complex.arg_exp_mul_I,
      ← self_sub_toIocDiv_zsmul, zsmul_eq_mul, sub_div, mul_div_assoc, div_self (by positivity),
      mul_one, Int.fract_sub_intCast, show (Real.pi * β j + Real.pi * β j) / (2 * Real.pi) = β j by
        field_simp; ring, Int.fract_eq_self.2 ⟨(hβ j).1.le, (hβ j).2⟩]
  have hsum := congrArg (fun s : Multiset ℂ =>
    (s.map fun z => Int.fract (Complex.arg z / (2 * Real.pi))).sum) hmult
  simp only [Multiset.map_map, Function.comp_def, hμ, hν, harg α hα, harg α' hα',
    ← Finset.sum_eq_multiset_sum] at hsum
  exact_mod_cast (show (k : ℝ) = k' by rw [hk, hk', hsum])

/-- A small push of the real line by the differential of a function meets it in degree one at a
minimum and in degree zero at a maximum, and in no other degree. -/
theorem push_degrees (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) (k : ℤ) :
    (HasMaslovDegree univ 0 (line 0) 0 (line ε) ε k ↔ k = 1) ∧
      (HasMaslovDegree univ 0 (line 0) 0 (line (1 - ε)) (-ε) k ↔ k = 0) := by
  have hmin := line_maslovDegree 0 ε ε hε 1 (by push_cast; ring)
  have hmax := line_maslovDegree 0 (-ε) (1 - ε) ⟨by linarith [hε.2], by linarith [hε.1]⟩ 0
    (by push_cast; ring)
  exact ⟨⟨fun h => maslovDegree_unique h hmin, fun h => h ▸ hmin⟩,
    ⟨fun h => maslovDegree_unique h hmax, fun h => h ▸ hmax⟩⟩

/-- Lowering the second grading by one lowers the degree by one, and so does raising the first. -/
theorem shift_degree (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    HasMaslovDegree univ 0 (line 0) 0 (line ε) (ε - 1) 0 ∧
      HasMaslovDegree univ 0 (line 0) 1 (line ε) ε 0 :=
  ⟨line_maslovDegree 0 (ε - 1) ε hε 0 (by push_cast; ring),
    line_maslovDegree 1 ε ε hε 0 (by push_cast; ring)⟩

/-- Planes that are not transverse have no degree. -/
theorem equal_planes_no_degree (a₀ a₁ : ℝ) (k : ℤ) :
    ¬ HasMaslovDegree univ (0 : ℂ) (line 0) a₀ (line 0) a₁ k := by
  rintro ⟨d, e, α, he, -, hα, h0, h1, -⟩
  rcases d with _ | d
  · have h2 : (1 : ℂ) ∈ line 0 := line_zero ▸ Submodule.mem_span_singleton_self 1
    rw [h0] at h2
    simp [range_eq_empty] at h2
  · have h2 : (Circle.exp (Real.pi * α 0) : ℂ) • e 0 ∈ Submodule.span ℝ (range e) :=
      h0 ▸ h1 ▸ Submodule.subset_span ⟨0, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at h2
    obtain ⟨c, hc⟩ := h2
    have h3 := congrArg (fun x => ⟪e 0, x⟫_ℂ) hc
    simp only [← Complex.coe_smul, he.inner_right_fintype, inner_smul_right,
      orthonormal_iff_ite.1 he, if_true, mul_one] at h3
    have h4 := congrArg Complex.im h3
    rw [Complex.ofReal_im, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at h4
    exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (hα 0).1)
      (mul_lt_of_lt_one_right Real.pi_pos (hα 0).2)).ne h4

/-- Planes that do not fill the tangent space have no degree. -/
theorem small_planes_no_degree (a₀ a₁ : ℝ) (k : ℤ) :
    ¬ HasMaslovDegree univ (0 : ℂ) ⊥ a₀ ⊥ a₁ k := by
  rintro ⟨d, e, α, he, hsp, -, h0, -, -⟩
  rcases d with _ | d
  · rw [tangent_univ, range_eq_empty, Submodule.span_empty, Submodule.restrictScalars_bot] at hsp
    exact bot_ne_top hsp
  · have h2 : e 0 ∈ (⊥ : Submodule ℝ ℂ) := h0 ▸ Submodule.subset_span (mem_range_self 0)
    exact he.ne_zero 0 (Submodule.mem_bot ℝ |>.1 h2)

/-- Turning the vectors of an orthonormal family by phases leaves it orthonormal. -/
theorem orthonormal_turned {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
    {e : Fin d → E} (he : Orthonormal ℂ e) (c : Fin d → Circle) :
    Orthonormal ℂ fun j => (c j : ℂ) • e j := by
  refine orthonormal_iff_ite.2 fun i j => ?_
  rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.1 he]
  split_ifs with hij
  · rw [hij, mul_one, ← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one]
  · simp

/-- Planes with a degree are Lagrangian: the inner products of their vectors are real. -/
theorem isLagrangian_of_maslovDegree {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Y : Set E} {y : E} {Λ₀ Λ₁ : Submodule ℝ E} {a₀ a₁ : ℝ} {k : ℤ}
    (h : HasMaslovDegree Y y Λ₀ a₀ Λ₁ a₁ k) :
    (∀ v ∈ Λ₀, ∀ w ∈ Λ₀, (⟪v, w⟫_ℂ).im = 0) ∧ ∀ v ∈ Λ₁, ∀ w ∈ Λ₁, (⟪v, w⟫_ℂ).im = 0 := by
  obtain ⟨d, e, α, he, -, -, rfl, rfl, -⟩ := h
  have key : ∀ f : Fin d → E, Orthonormal ℂ f → ∀ v ∈ Submodule.span ℝ (range f),
      ∀ w ∈ Submodule.span ℝ (range f), (⟪v, w⟫_ℂ).im = 0 := fun f hf v hv w hw => by
    obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hw
    simp only [← Complex.coe_smul, hf.inner_sum, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum, Complex.ofReal_im]
  exact ⟨key e he, key _ (orthonormal_turned he _)⟩

/-- Planes with a degree lie in the tangent space of the submanifold. -/
theorem le_tangent_of_maslovDegree {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Y : Set E} {y : E} {Λ₀ Λ₁ : Submodule ℝ E} {a₀ a₁ : ℝ} {k : ℤ}
    (h : HasMaslovDegree Y y Λ₀ a₀ Λ₁ a₁ k) : Λ₀ ≤ tangent Y y ∧ Λ₁ ≤ tangent Y y := by
  obtain ⟨d, e, α, -, hsp, -, rfl, rfl, -⟩ := h
  rw [← hsp, Submodule.span_le, Submodule.span_le]
  exact ⟨Submodule.subset_span, range_subset_iff.2 fun j =>
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j))⟩

/-- Transverse lines in `ℂ` have no degree at a point, which they are not tangent to. -/
theorem lines_no_degree_at_point (a₀ a₁ α : ℝ) (k : ℤ) :
    ¬ HasMaslovDegree ({0} : Set ℂ) 0 (line 0) a₀ (line α) a₁ k := fun h => by
  have h0 := (le_tangent_of_maslovDegree h).1 (line_zero ▸ Submodule.mem_span_singleton_self 1)
  simp [EmbeddedKahler.Sanity.tangent_singleton] at h0

/-- The real span of `(1, 0)` and `(i, 1)` is not Lagrangian, so it has no degree with its multiple
by `i`. -/
theorem skew_planes_no_degree (a₀ a₁ : ℝ) (k : ℤ) :
    let v : Fin 2 → EuclideanSpace ℂ (Fin 2) := ![!₂[1, 0], !₂[Complex.I, 1]]
    ¬ HasMaslovDegree univ 0 (Submodule.span ℝ (range v)) a₀
      (Submodule.span ℝ (range fun j => Complex.I • v j)) a₁ k := by
  intro v h
  have := (isLagrangian_of_maslovDegree h).1 _ (Submodule.subset_span ⟨0, rfl⟩) _
    (Submodule.subset_span ⟨1, rfl⟩)
  simp [v, PiLp.inner_apply] at this

/-- Any lifts of the squared phases of two transverse lines give an integer degree. -/
theorem lifts_have_degree (a₀ a₁ α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1)
    (h₀ : HasSquaredPhase (dz 0) (line 0) (Circle.exp (2 * Real.pi * a₀)))
    (h₁ : HasSquaredPhase (dz 0) (line α) (Circle.exp (2 * Real.pi * a₁))) :
    ∃ k, HasMaslovDegree univ 0 (line 0) a₀ (line α) a₁ k := by
  have h0' := (realLine_squaredPhase_iff _).1 h₀
  have h1' := squaredPhase_unique (dz 0) (line α) _ _ h₁
    (line_squaredPhase 0 α)
  rw [← Circle.exp_zero, Circle.exp_eq_exp] at h0'
  rw [Circle.exp_eq_exp] at h1'
  obtain ⟨m₀, hm₀⟩ := h0'
  obtain ⟨m₁, hm₁⟩ := h1'
  refine ⟨m₁ - m₀ + 1, line_maslovDegree a₀ a₁ α hα _ ?_⟩
  have e₀ : a₀ = m₀ :=
    mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) (by linarith)
  have e₁ : a₁ = α + m₁ :=
    mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) (by linarith)
  push_cast
  linarith

attribute [local instance] InnerProductSpace.complexToReal in
/-- Two transverse Lagrangian planes of a complex tangent space are in normal position: the first
has an orthonormal basis whose vectors, turned by angles between `0` and `π`, span the second. -/
theorem exists_normal_position {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {d : ℕ} {T : Submodule ℂ E} (hd : Module.finrank ℂ T = d)
    {Λ₀ Λ₁ : Submodule ℝ E} (h₀ : Λ₀ ≤ T.restrictScalars ℝ) (h₁ : Λ₁ ≤ T.restrictScalars ℝ)
    (hd₀ : Module.finrank ℝ Λ₀ = d) (hd₁ : Module.finrank ℝ Λ₁ = d)
    (hω₀ : ∀ v ∈ Λ₀, ∀ w ∈ Λ₀, symplecticForm v w = 0)
    (hω₁ : ∀ v ∈ Λ₁, ∀ w ∈ Λ₁, symplecticForm v w = 0) (hΛ : Disjoint Λ₀ Λ₁) :
    ∃ (e : Module.Basis (Fin d) ℝ Λ₀) (α : Fin d → ℝ), Orthonormal ℂ (fun j => (e j : E)) ∧
      (∀ j, α j ∈ Ioo (0 : ℝ) 1) ∧
      ∀ j, (Circle.exp (Real.pi * α j) : ℂ) • (e j : E) ∈ Λ₁ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  -- multiplication by `i` on the first plane, followed by the decomposition along the two planes
  let J : Λ₀ →ₗ[ℝ] T.restrictScalars ℝ :=
    { toFun x := ⟨Complex.I • (x : E), T.smul_mem _ (h₀ x.2)⟩
      map_add' x y := Subtype.ext (smul_add _ _ _)
      map_smul' r x := Subtype.ext (smul_comm _ _ _) }
  let φ : Λ₀ × Λ₁ →ₗ[ℝ] T.restrictScalars ℝ :=
    LinearMap.coprod (-Submodule.inclusion h₀) (Submodule.inclusion h₁)
  have hφ : ∀ x w, (φ (x, w) : E) = w - x := fun x w => by
    simp [φ, sub_eq_neg_add]
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun p hp => ?_
    have h : (p.2 : E) = p.1 := sub_eq_zero.1 ((hφ p.1 p.2).symm.trans (congrArg Subtype.val hp))
    have h0 := Submodule.disjoint_def.1 hΛ _ p.1.2 (h ▸ p.2.2)
    exact Prod.ext (Subtype.ext h0) (Subtype.ext (h.trans h0))
  have hrank : Module.finrank ℝ (Λ₀ × Λ₁) = Module.finrank ℝ (T.restrictScalars ℝ) := by
    have h2 : Module.finrank ℝ T = 2 * Module.finrank ℂ T := finrank_real_of_complex T
    rw [Module.finrank_prod, hd₀, hd₁]
    exact (two_mul d).symm.trans ((congrArg (2 * ·) hd.symm).trans h2.symm)
  let ψ := LinearEquiv.ofBijective φ ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).1 hinj⟩
  let B : Λ₀ →ₗ[ℝ] Λ₀ := LinearMap.fst ℝ Λ₀ Λ₁ ∘ₗ ψ.symm.toLinearMap ∘ₗ J
  have hB : ∀ x : Λ₀, (B x : E) + Complex.I • (x : E) ∈ Λ₁ := fun x => by
    have h : φ (ψ.symm (J x)) = J x := ψ.apply_symm_apply (J x)
    have h' := (hφ (ψ.symm (J x)).1 (ψ.symm (J x)).2).symm.trans (congrArg Subtype.val h)
    have : (B x : E) + Complex.I • (x : E) = (ψ.symm (J x)).2 := by
      rw [eq_comm, ← sub_eq_iff_eq_add']
      exact h'
    rw [this]
    exact (ψ.symm (J x)).2.2
  have hsymm : B.IsSymmetric := fun x x' => by
    have h := hω₁ _ (hB x) _ (hB x')
    have h1 := hω₀ _ (B x).2 _ (B x').2
    have h2 := hω₀ _ x.2 _ x'.2
    simp only [symplecticForm, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.conj_I,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im] at h h1 h2
    change (⟪(B x : E), x'⟫_ℂ).re = (⟪(x : E), B x'⟫_ℂ).re
    linarith
  let e := hsymm.eigenvectorBasis hd₀
  let z : Fin d → ℂ := fun j => (hsymm.eigenvalues hd₀ j : ℂ) + Complex.I
  have hz : ∀ j, (z j).im = 1 := fun j => by simp [z]
  have hz0 : ∀ j, z j ≠ 0 := fun j h => by simpa [h] using hz j
  refine ⟨e.toBasis, fun j => (z j).arg / Real.pi, ?_, fun j => ?_, fun j => ?_⟩
  · refine orthonormal_iff_ite.2 fun i j => ?_
    have h1 : (⟪(e i : E), e j⟫_ℂ).re = if i = j then 1 else 0 :=
      orthonormal_iff_ite.1 e.orthonormal i j
    simp only [OrthonormalBasis.coe_toBasis]
    refine Complex.ext (h1.trans ?_) ((hω₀ _ (e i).2 _ (e j).2).trans ?_) <;> split_ifs <;> simp
  · have h0 : 0 < (z j).arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.2 (by simp [hz]))
      fun h => by simpa [hz] using (Complex.arg_eq_zero_iff.1 h.symm).2
    have h1 : (z j).arg < Real.pi := Complex.arg_lt_pi_iff.2 (Or.inr (by simp [hz]))
    exact ⟨div_pos h0 Real.pi_pos, (div_lt_one Real.pi_pos).2 h1⟩
  · have h := hB (e j)
    have hbe : B (e j) = hsymm.eigenvalues hd₀ j • e j := hsymm.apply_eigenvectorBasis hd₀ j
    have hc : (Circle.exp (Real.pi * ((z j).arg / Real.pi)) : ℂ) = (‖z j‖⁻¹ : ℝ) * z j := by
      rw [mul_div_cancel₀ _ Real.pi_ne_zero, Circle.coe_exp]
      nth_rw 3 [← Complex.norm_mul_exp_arg_mul_I (z j)]
      rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hz0 j)),
        Complex.ofReal_one, one_mul]
    rw [hc, mul_smul, Complex.coe_smul]
    refine Λ₁.smul_mem _ ?_
    rw [hbe] at h
    simpa [z, add_smul] using h

/-- Any two transverse Lagrangian planes in a complex tangent space have a degree, whatever lifts of
their squared phases grade them. -/
theorem exists_maslovDegree {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {d : ℕ} {Y : Set E} {y : E} {T : Submodule ℂ E}
    (hT : T.restrictScalars ℝ = tangent Y y) (hd : Module.finrank ℂ T = d)
    (η : E [⋀^Fin d]→ₗ[ℂ] ℂ) {Λ₀ Λ₁ : Submodule ℝ E} (h₀ : Λ₀ ≤ tangent Y y)
    (h₁ : Λ₁ ≤ tangent Y y) (hω₀ : ∀ v ∈ Λ₀, ∀ w ∈ Λ₀, symplecticForm v w = 0)
    (hω₁ : ∀ v ∈ Λ₁, ∀ w ∈ Λ₁, symplecticForm v w = 0) (hΛ : Disjoint Λ₀ Λ₁) {a₀ a₁ : ℝ}
    (ha₀ : HasSquaredPhase η Λ₀ (Circle.exp (2 * Real.pi * a₀)))
    (ha₁ : HasSquaredPhase η Λ₁ (Circle.exp (2 * Real.pi * a₁))) :
    ∃ k : ℤ, HasMaslovDegree Y y Λ₀ a₀ Λ₁ a₁ k := by
  have hd₀ : Module.finrank ℝ Λ₀ = d := by
    obtain ⟨b, -⟩ := ha₀
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hd₁ : Module.finrank ℝ Λ₁ = d := by
    obtain ⟨b, -⟩ := ha₁
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨e, α, he, hα, hmem⟩ := exists_normal_position hd (hT ▸ h₀) (hT ▸ h₁) hd₀ hd₁ hω₀ hω₁ hΛ
  have hturned := orthonormal_turned he fun j => Circle.exp (Real.pi * α j)
  have hli : LinearIndependent ℝ fun j => (Circle.exp (Real.pi * α j) : ℂ) • (e j : E) :=
    hturned.linearIndependent.restrict_scalars' (R := ℝ)
  have hspan : Λ₁ = Submodule.span ℝ
      (range fun j => (Circle.exp (Real.pi * α j) : ℂ) • (e j : E)) := by
    refine (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.2 (range_subset_iff.2 hmem)) ?_).symm
    rw [finrank_span_eq_card hli, Fintype.card_fin, hd₁]
  let f : Module.Basis (Fin d) ℝ Λ₁ :=
    (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan.symm)
  have hf : (fun j => (f j : E)) = fun j => (Circle.exp (Real.pi * α j) : ℂ) • (e j : E) := by
    funext j
    simp only [f, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, Module.Basis.span_apply]
  have hη : η (fun j => (f j : E)) = Circle.exp (Real.pi * ∑ j, α j) * η fun j => (e j : E) := by
    rw [hf]
    refine (η.toMultilinearMap.map_smul_univ _ _).trans ?_
    simp only [Circle.coe_exp, ← Complex.exp_sum, AlternatingMap.coe_multilinearMap, smul_eq_mul]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
  have p₀ := ((hasSquaredPhase_iff η e _).1 ha₀).2
  have p₁ := ((hasSquaredPhase_iff η f _).1 ha₁).2
  have hphase : Circle.exp (2 * Real.pi * a₁) = Circle.exp (2 * Real.pi * (∑ j, α j + a₀)) := by
    refine Circle.ext (p₁.trans ?_)
    rw [mul_add, Circle.exp_add, Circle.coe_mul, p₀, hη, norm_mul, Circle.norm_coe, one_mul,
      mul_pow, mul_div_assoc, sq (Circle.exp _ : ℂ), ← Circle.coe_mul, ← Circle.exp_add]
    ring_nf
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hphase
  have hm' : a₁ = ∑ j, α j + a₀ + m :=
    mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) (by linarith)
  refine ⟨m + d, d, fun j => e j, α, he, ?_, hα, ?_, hspan, ?_⟩
  · rw [← hT]
    refine congrArg _ (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2
      (range_subset_iff.2 fun j => ?_)) ?_)
    · exact (hT ▸ h₀ : Λ₀ ≤ T.restrictScalars ℝ) (e j).2
    · rw [finrank_span_eq_card he.linearIndependent, Fintype.card_fin, hd]
  · have h := congrArg (Submodule.map Λ₀.subtype) e.span_eq
    rw [Submodule.map_subtype_top, Submodule.map_span, ← range_comp] at h
    exact h.symm
  · push_cast
    linarith

/-- In every dimension, the push of the real subspace of `ℂᵈ` by a quadratic function meets it
in the degree equal to the number of directions in which the function has a minimum, so in every
degree from zero to `d`. -/
theorem push_degrees_dimension (d : ℕ) (S : Finset (Fin d)) (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    let e : Fin d → EuclideanSpace ℂ (Fin d) := EuclideanSpace.basisFun (Fin d) ℂ
    HasMaslovDegree univ 0 (Submodule.span ℝ (range e)) 0
      (Submodule.span ℝ (range fun j =>
        (Circle.exp (Real.pi * if j ∈ S then ε else 1 - ε) : ℂ) • e j))
      (∑ j, if j ∈ S then ε else -ε) S.card := by
  intro e
  refine ⟨d, e, fun j => if j ∈ S then ε else 1 - ε,
    (EuclideanSpace.basisFun (Fin d) ℂ).orthonormal, ?_, fun j => ?_, rfl, rfl, ?_⟩
  · rw [tangent_univ]
    simp only [e, ← OrthonormalBasis.coe_toBasis, Module.Basis.span_eq,
      Submodule.restrictScalars_top]
  · dsimp only; split
    · exact hε
    · exact ⟨by linarith [hε.2], by linarith [hε.1]⟩
  · have h : ∀ j, (if j ∈ S then ε else -ε) - (if j ∈ S then ε else 1 - ε) =
        (if j ∈ S then (1 : ℝ) else 0) - 1 := fun j => by split <;> ring
    have hs := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin d)) = _) fun j _ => h j
    simp only [Finset.sum_sub_distrib, Finset.sum_boole, Finset.filter_univ_mem, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
    push_cast
    linarith

/-- Lowering either grading shifts the degree, in any submanifold. -/
theorem maslovDegree_shift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {Y : Set E}
    {y : E} {Λ₀ Λ₁ : Submodule ℝ E} {a₀ a₁ : ℝ} {k : ℤ}
    (h : HasMaslovDegree Y y Λ₀ a₀ Λ₁ a₁ k) :
    HasMaslovDegree Y y Λ₀ a₀ Λ₁ (a₁ - 1) (k - 1) ∧
      HasMaslovDegree Y y Λ₀ (a₀ - 1) Λ₁ a₁ (k + 1) := by
  obtain ⟨d, e, α, he, hsp, hα, h0, h1, hk⟩ := h
  exact ⟨⟨d, e, α, he, hsp, hα, h0, h1, by push_cast; linarith⟩,
    ⟨d, e, α, he, hsp, hα, h0, h1, by push_cast; linarith⟩⟩

/-- Two planes in the other order have the complementary degree. -/
theorem maslovDegree_swap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {Y : Set E}
    {y : E} {Λ₀ Λ₁ : Submodule ℝ E} {a₀ a₁ : ℝ} {k : ℤ}
    (h : HasMaslovDegree Y y Λ₀ a₀ Λ₁ a₁ k) :
    HasMaslovDegree Y y Λ₁ a₁ Λ₀ a₀ (Module.finrank ℝ Λ₀ - k) := by
  obtain ⟨d, e, α, he, hsp, hα, rfl, rfl, hk⟩ := h
  have hd : Module.finrank ℝ (Submodule.span ℝ (range e)) = d := by
    have := he.linearIndependent.restrict_scalars (R := ℝ) fun a b hab => by simpa using hab
    rw [finrank_span_eq_card this, Fintype.card_fin]
  refine ⟨d, fun j => (Circle.exp (Real.pi * α j) : ℂ) • e j, fun j => 1 - α j,
    orthonormal_turned he _, ?_, fun j => ⟨by linarith [(hα j).2], by linarith [(hα j).1]⟩, rfl,
    ?_, ?_⟩
  · rw [← hsp]
    refine congrArg _ (le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)) <;>
      rintro _ ⟨j, rfl⟩
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · have h := Submodule.smul_mem _ (Circle.exp (Real.pi * α j) : ℂ)⁻¹
        (Submodule.subset_span (R := ℂ) ⟨j, rfl⟩ : (Circle.exp (Real.pi * α j) : ℂ) • e j ∈
          Submodule.span ℂ (range fun j => (Circle.exp (Real.pi * α j) : ℂ) • e j))
      rwa [inv_smul_smul₀ (Circle.coe_ne_zero _)] at h
  · have h : (fun j => (Circle.exp (Real.pi * (1 - α j)) : ℂ) •
        (Circle.exp (Real.pi * α j) : ℂ) • e j) = -e := by
      funext j
      rw [smul_smul, ← Circle.coe_mul, ← Circle.exp_add, show Real.pi * (1 - α j) + Real.pi * α j =
        Real.pi by ring]
      simp
    have hr : range (-e) = -range e := by
      ext x
      simp [neg_eq_iff_eq_neg]
    rw [h, hr, Submodule.span_neg]
  · rw [hd]
    push_cast
    simp only [hk, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    ring

/-- The degree is taken in the tangent space of the submanifold: in a point, two graded points
meet in the degree given by the difference of their gradings. -/
theorem point_degree (m : ℤ) : HasMaslovDegree ({0} : Set ℂ) 0 ⊥ 0 ⊥ m m :=
  ⟨0, ![], ![], ⟨fun i => i.elim0, fun i => i.elim0⟩,
    by simp [EmbeddedKahler.Sanity.tangent_singleton], fun i => i.elim0, by simp, by simp,
    by simp⟩

/-- An integer shift of a grading is a grading, and two gradings for alternating forms differ by
integers. -/
theorem isGrading_shift_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
    (η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ) {L : Set E} {θ θ' : E → ℝ}
    (h : IsGrading η L θ) :
    (∀ m : ℤ, IsGrading η L fun y => θ y + m) ∧
      (IsGrading η L θ' → ∀ y ∈ L, ∃ m : ℤ, θ' y = θ y + m) := by
  refine ⟨fun m => ⟨h.1.add continuousOn_const, fun y hy => ?_⟩, fun h' y hy => ?_⟩
  · rw [show 2 * Real.pi * (θ y + m) = 2 * Real.pi * θ y + m * (2 * Real.pi) by ring,
      Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    exact h.2 y hy
  · obtain ⟨m, hm⟩ :=
      Circle.exp_eq_exp.1 (squaredPhase_unique (η y) _ _ _ (h'.2 y hy) (h.2 y hy))
    exact ⟨m, mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) (by linarith)⟩

/-- The volume form `exp (iπ x) dz` on `ℂ`, whose phase varies along the real axis. -/
def turningForm : ℂ → ℂ [⋀^Fin 1]→ₗ[ℂ] ℂ := fun y => (Circle.exp (Real.pi * y.re) : ℂ) • dz y

/-- Its phase on the real axis turns once in each unit, and so does the grading. -/
theorem realAxis_isGrading_turning : IsGrading turningForm realAxis fun y => y.re := by
  refine ⟨Complex.continuous_re.continuousOn, fun y hy => ?_⟩
  have hli : LinearIndependent ℝ fun _ : Fin 1 => (1 : ℂ) :=
    linearIndependent_unique_iff.2 one_ne_zero
  have hspan : tangent realAxis y = Submodule.span ℝ (range fun _ : Fin 1 => (1 : ℂ)) := by
    rw [tangent_realAxis hy, line_zero, range_const]
  refine ⟨(Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan.symm), ?_, ?_⟩
  · simp [turningForm, dz]
  · simp only [turningForm, dz, AlternatingMap.smul_apply, AlternatingMap.ofSubsingleton_apply_apply, LinearMap.id_apply, smul_eq_mul, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
      Module.Basis.span_apply, mul_one, Circle.norm_coe, Complex.ofReal_one, div_one, sq]
    rw [← Circle.coe_mul, ← Circle.exp_add]
    rw [show Real.pi * y.re + Real.pi * y.re = 2 * Real.pi * y.re by ring]

/-- The volume form `z dw - w dz` of the conic `z² + w² = 1` in `ℂ²`. -/
def conicForm (p : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) [⋀^Fin 1]→ₗ[ℂ] ℂ :=
  AlternatingMap.ofSubsingleton ℂ _ ℂ (0 : Fin 1)
    (p 0 • EuclideanSpace.proj 1 - p 1 • EuclideanSpace.proj 0 :
      EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).toLinearMap

/-- The real points of the conic, a compact exact Lagrangian circle in it, are graded by `0` for the
volume form of the conic. -/
theorem realCircle_isGrading : IsGrading conicForm Sanity.realCircle fun _ => 0 := by
  refine ⟨continuousOn_const, fun p hp => ?_⟩
  have hu : p 0 ^ 2 + p 1 ^ 2 = 1 := hp.1
  obtain ⟨d, hL, hd⟩ := Sanity.isCompactExactLagrangian_realCircle.exists_isSubmanifold
  have h1 : Module.finrank ℝ (tangent Sanity.realCircle p) = 1 := by
    have h2 := hd p hp
    change Module.finrank ℝ (tangent Sanity.conic p) = 2 * d at h2
    rw [Sanity.conic_tangent_eq hp.1] at h2
    change Module.finrank ℝ ↥(Submodule.span ℂ {Sanity.circleVelocity p}) = 2 * d at h2
    rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex,
      finrank_span_singleton (Sanity.circleVelocity_ne_zero hp.1)] at h2
    exact (Sanity.finrank_tangent hL hp).trans (by omega)
  let b : Module.Basis (Fin 1) ℝ (tangent Sanity.realCircle p) := Module.finBasisOfFinrankEq _ _ h1
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (Sanity.tangent_realCircle_le hp (b 0).2)
  have hb : conicForm p (fun i => (b i : EuclideanSpace ℂ (Fin 2))) = r := by
    change p 0 * (b 0 : EuclideanSpace ℂ (Fin 2)) 1 - p 1 * (b 0 : EuclideanSpace ℂ (Fin 2)) 0 = r
    rw [← hr]
    simp [Sanity.circleVelocity]
    linear_combination (r : ℂ) * hu
  have hr0 : (r : ℂ) ≠ 0 := fun h => b.ne_zero 0 (Subtype.ext (by
    rw [← hr, Complex.ofReal_eq_zero.1 h, zero_smul]; rfl))
  refine ⟨b, hb ▸ hr0, ?_⟩
  rw [hb, mul_zero, Circle.exp_zero, Circle.coe_one, Complex.norm_real, Real.norm_eq_abs,
    ← Complex.ofReal_pow |r|, sq_abs, Complex.ofReal_pow, div_self (pow_ne_zero 2 hr0)]

/-- The unit circle has no grading for `dz`: its phase winds twice. -/
theorem circle_not_isGrading (θ : ℂ → ℝ) : ¬ IsGrading dz (Metric.sphere 0 1) θ := by
  intro h
  set c : ℝ → ℂ := fun t => Complex.exp (t * Complex.I) with hc
  have hmem : ∀ t, c t ∈ Metric.sphere (0 : ℂ) 1 := fun t => by simp [hc]
  have hline : ∀ t, tangent (Metric.sphere (0 : ℂ) 1) (c t) = line (t / Real.pi + 1 / 2) :=
    fun t => by
    have he : (Circle.exp (Real.pi * (t / Real.pi + 1 / 2)) : ℂ) = Complex.I * c t := by
      rw [Circle.coe_exp, show ((Real.pi * (t / Real.pi + 1 / 2) : ℝ) : ℂ) * Complex.I =
        (Real.pi : ℂ) / 2 * Complex.I + t * Complex.I by
          push_cast; field_simp [Complex.ofReal_ne_zero.2 Real.pi_ne_zero]; ring, Complex.exp_add,
        Complex.exp_pi_div_two_mul_I]
    rw [line, he]
    refine le_antisymm (fun v hv => ?_) ?_
    · have hk := LinearMap.mem_ker.1 (EmbeddedKahler.Sanity.tangent_le_ker
        ((hasStrictFDerivAt_norm_sq (c t)).hasFDerivAt)
        (fun x hx => by rw [mem_sphere_zero_iff_norm.1 hx, mem_sphere_zero_iff_norm.1 (hmem t)]) hv)
      have h' : (v * (starRingEnd ℂ) (c t)).re = 0 := by
        simp [Complex.inner] at hk ⊢
        linarith
      have hn : (starRingEnd ℂ) (c t) * c t = 1 := by
        rw [Complex.conj_mul', mem_sphere_zero_iff_norm.1 (hmem t)]
        simp
      refine Submodule.mem_span_singleton.2 ⟨(v * (starRingEnd ℂ) (c t)).im, ?_⟩
      have e : v * (starRingEnd ℂ) (c t) =
          ((v * (starRingEnd ℂ) (c t)).im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [h']
      rw [Complex.real_smul]
      linear_combination v * hn - c t * e
    · rw [Submodule.span_singleton_le_iff_mem]
      simpa [hc] using EmbeddedKahler.Sanity.I_mul_mem_tangent_sphere zero_le_one t
  have hint : ∀ t, ∃ m : ℤ, θ (c t) - (t / Real.pi + 1 / 2) = m := fun t => by
    have h1 := h.2 _ (hmem t)
    rw [hline t] at h1
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (squaredPhase_unique (dz (c t))
      _ _ _ h1 (line_squaredPhase (c t) _))
    exact ⟨m, mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) (by linarith)⟩
  have hg : Continuous fun t => θ (c t) - (t / Real.pi + 1 / 2) :=
    (h.1.comp_continuous (by fun_prop) hmem).sub (by fun_prop)
  choose m hm using hint
  have hm' : Continuous m :=
    Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2
      (by simpa [Function.comp_def, ← hm] using hg)
  have h0 : m (2 * Real.pi) = m 0 := PreconnectedSpace.constant inferInstance hm'
  have hc0 : c (2 * Real.pi) = c 0 := by simp [hc, Complex.exp_two_pi_mul_I]
  have := congrArg (fun k : ℤ => (k : ℝ)) h0
  simp only [← hm, hc0, mul_div_assoc, div_self Real.pi_ne_zero] at this
  norm_num at this

end

end EmbeddedKahler.GradingTest
