import Canon.RepresentationTheory.Semisimplification
import Canon.Lemmas.ComplementaryLemmas.ReductiveEnvelope.Pairing
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# The reductive envelope of the additive group in the plane

Over a field of characteristic zero the group of the matrices of determinant one is a reductive
envelope of the group of the upper unitriangular matrices with two rows.
-/

open ReductiveEnvelope Matrix
open scoped TensorProduct

namespace ComplementaryLemmas.ReductiveEnvelope

/-- The equations `x₀₀ = 1`, `x₁₁ = 1` and `x₁₀ = 0` of the upper unitriangular matrices. -/
def unipotentEquations (R : Type*) [CommRing R] : Set (MvPolynomial (Fin 2 × Fin 2) R) :=
  {MvPolynomial.X (0, 0) - 1, MvPolynomial.X (1, 1) - 1, MvPolynomial.X (1, 0)}

/-- The equation `x₀₀ x₁₁ - x₀₁ x₁₀ = 1` of the matrices of determinant one. -/
def specialLinearEquations (R : Type*) [CommRing R] : Set (MvPolynomial (Fin 2 × Fin 2) R) :=
  {MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
    MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) - 1}

/-- The group of the upper unitriangular matrices with two rows. -/
def unipotent (A : Type*) [CommRing A] : Subgroup (GL (Fin 2) A) :=
  (GeneralLinearGroup.upperRightHom (R := A)).toMonoidHom.range

/-- Over every commutative ring the solutions of the equations are the upper unitriangular
matrices. -/
theorem mem_unipotent_iff {R A : Type*} [CommRing R] [CommRing A] (φ : R →+* A)
    (g : GL (Fin 2) A) : g ∈ unipotent A ↔ ∀ f ∈ unipotentEquations R,
      MvPolynomial.eval₂ φ (fun ij => (g : Matrix _ _ A) ij.1 ij.2) f = 0 := by
  simp only [unipotentEquations, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, MvPolynomial.eval₂_one, sub_eq_zero]
  refine ⟨?_, fun ⟨h0, h1, h2⟩ => ⟨Multiplicative.ofAdd (g 0 1), Units.ext ?_⟩⟩
  · rintro ⟨t, rfl⟩
    simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [h0, h1, h2]

/-- Over every commutative ring the solutions of the equation are the matrices of determinant
one. -/
theorem mem_ker_det_iff {R A : Type*} [CommRing R] [CommRing A] (φ : R →+* A)
    (g : GL (Fin 2) A) : g ∈ (GeneralLinearGroup.det (n := Fin 2) (R := A)).ker ↔
      ∀ f ∈ specialLinearEquations R,
        MvPolynomial.eval₂ φ (fun ij => (g : Matrix _ _ A) ij.1 ij.2) f = 0 := by
  simp [specialLinearEquations, MonoidHom.mem_ker, Units.ext_iff, Matrix.det_fin_two, sub_eq_zero]

/-- The upper unitriangular matrices have determinant one. -/
theorem unipotent_le_ker_det (A : Type*) [CommRing A] :
    unipotent A ≤ (GeneralLinearGroup.det (n := Fin 2) (R := A)).ker := by
  rintro _ ⟨t, rfl⟩
  rw [MonoidHom.mem_ker, Units.ext_iff]
  simp [Matrix.det_fin_two]

/-- The points of the group defined by the equations of the upper unitriangular matrices. -/
theorem pointsSubgroup_unipotentEquations {R A : Type*} [CommRing R] [CommRing A] (φ : R →+* A) :
    ReductionModP.pointsSubgroup (unipotentEquations R) φ = unipotent A :=
  (congrArg Subgroup.closure (Set.ext fun g => (mem_unipotent_iff φ g).symm)).trans
    (Subgroup.closure_eq _)

/-- The points of the group defined by the equation of the matrices of determinant one. -/
theorem pointsSubgroup_specialLinearEquations {R A : Type*} [CommRing R] [CommRing A]
    (φ : R →+* A) : ReductionModP.pointsSubgroup (specialLinearEquations R) φ =
      (GeneralLinearGroup.det (n := Fin 2) (R := A)).ker :=
  (congrArg Subgroup.closure (Set.ext fun g => (mem_ker_det_iff φ g).symm)).trans
    (Subgroup.closure_eq _)

section Field

variable {k : Type*} [Field k]

/-- The basis vectors of a tensor power of the plane. -/
noncomputable abbrev tensorBasis (k : Type*) [Field k] (m : ℕ) :
    Module.Basis (Fin m → Fin 2) k (⨂[k]^m (Fin 2 → k)) :=
  Basis.piTensorProduct fun _ => Pi.basisFun k (Fin 2)

/-- The matrix of the action of a matrix on a tensor power. -/
theorem toMatrix_tensorAct (g : GL (Fin 2) k) (m : ℕ) :
    LinearMap.toMatrix (tensorBasis k m) (tensorBasis k m)
      (tensorAct (GeneralLinearGroup.toLin g) m) = power (g : Matrix (Fin 2) (Fin 2) k) m := by
  ext s' s
  rw [LinearMap.toMatrix_apply, tensorBasis, Basis.piTensorProduct_apply, tensorAct,
    PiTensorProduct.map_tprod, Basis.piTensorProduct_repr_tprod_apply, power]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.basisFun_repr, Pi.basisFun_apply, GeneralLinearGroup.toLin_apply, Matrix.mulVecLin_apply,
    Matrix.mulVec_single_one]
  rfl

/-- Equivariance of a linear map in terms of its matrix. -/
theorem commutes_toMatrix_iff (g : GL (Fin 2) k) {m n : ℕ}
    (f : ⨂[k]^m (Fin 2 → k) →ₗ[k] ⨂[k]^n (Fin 2 → k)) :
    Commutes (LinearMap.toMatrix (tensorBasis k m) (tensorBasis k n) f)
        (g : Matrix (Fin 2) (Fin 2) k) ↔
      f ∘ₗ tensorAct (GeneralLinearGroup.toLin g) m =
        tensorAct (GeneralLinearGroup.toLin g) n ∘ₗ f := by
  rw [Commutes, ← toMatrix_tensorAct, ← toMatrix_tensorAct, ← LinearMap.toMatrix_comp,
    ← LinearMap.toMatrix_comp]
  exact (LinearMap.toMatrix _ _).injective.eq_iff

/-- The maps that are equivariant for the upper unitriangular matrices. -/
theorem isEquivariant_unipotent_iff {m n : ℕ}
    (f : ⨂[k]^m (Fin 2 → k) →ₗ[k] ⨂[k]^n (Fin 2 → k)) :
    IsEquivariant ((unipotent k).map GeneralLinearGroup.toLin.toMonoidHom) f ↔
      ∀ t : k, Commutes (LinearMap.toMatrix (tensorBasis k m) (tensorBasis k n) f) (upper t) := by
  refine ⟨fun h t => ?_, ?_⟩
  · exact (commutes_toMatrix_iff (GeneralLinearGroup.upperRightHom t) f).2
      (h _ ⟨_, ⟨Multiplicative.ofAdd t, rfl⟩, rfl⟩)
  · rintro h _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact (commutes_toMatrix_iff (GeneralLinearGroup.upperRightHom t.toAdd) f).1 (h _)

/-- The maps that are equivariant for the matrices of determinant one. -/
theorem isEquivariant_ker_det_iff {m n : ℕ}
    (f : ⨂[k]^m (Fin 2 → k) →ₗ[k] ⨂[k]^n (Fin 2 → k)) :
    IsEquivariant ((GeneralLinearGroup.det (n := Fin 2) (R := k)).ker.map
        GeneralLinearGroup.toLin.toMonoidHom) f ↔
      ∀ g : Matrix (Fin 2) (Fin 2) k, g.det = 1 →
        Commutes (LinearMap.toMatrix (tensorBasis k m) (tensorBasis k n) f) g := by
  refine ⟨fun h g hg => ?_, ?_⟩
  · have h1 : GeneralLinearGroup.mkOfDetNeZero g (by rw [hg]; exact one_ne_zero) ∈
        (GeneralLinearGroup.det (n := Fin 2) (R := k)).ker := by
      rw [MonoidHom.mem_ker, Units.ext_iff]
      exact hg
    exact (commutes_toMatrix_iff _ f).2 (h _ ⟨_, h1, rfl⟩)
  · rintro h _ ⟨g, hg, rfl⟩
    exact (commutes_toMatrix_iff g f).1 (h _ (congrArg Units.val hg))

/-- The determinant as a map from the tensor square of the plane to the scalars. -/
def determinantForm (k : Type*) [Field k] : Matrix (Fin 0 → Fin 2) (Fin 2 → Fin 2) k :=
  fun _ s => if s 0 = s 1 then 0 else if s 0 = 0 then 1 else -1

/-- The determinant is equivariant for the matrices of determinant one only. -/
theorem commutes_determinantForm_iff (g : Matrix (Fin 2) (Fin 2) k) :
    Commutes (determinantForm k) g ↔ g.det = 1 := by
  have h1 (u : Fin 0 → Fin 2) (s : Fin 2 → Fin 2) : (determinantForm k * power g 2) u s =
      g 0 (s 0) * g 1 (s 1) - g 1 (s 0) * g 0 (s 1) := by
    rw [Matrix.mul_apply, ← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
    simp [determinantForm, power, Fin.sum_univ_two, Fin.prod_univ_two]
    ring
  have h2 : power g 0 * determinantForm k = determinantForm k := by
    have h3 : power g 0 = 1 := by
      ext u v
      rw [Subsingleton.elim u v, Matrix.one_apply_eq]
      exact Finset.prod_empty
    rw [h3, Matrix.one_mul]
  rw [Commutes, h2, Matrix.det_fin_two]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h3 := congrFun (congrFun h Fin.elim0) ![0, 1]
    rw [h1] at h3
    simp [determinantForm] at h3
    linear_combination h3
  · ext u s
    rw [h1, determinantForm]
    generalize s 0 = a
    generalize s 1 = b
    fin_cases a <;> fin_cases b <;> simp <;>
      first | ring1 | linear_combination h | linear_combination -h

/-- Over a field of characteristic zero the group of the matrices of determinant one is a reductive
envelope of the group of the upper unitriangular matrices. -/
theorem isReductiveEnvelope_specialLinear (k : Type*) [Field k] [CharZero k] :
    ((unipotent k).map GeneralLinearGroup.toLin.toMonoidHom).IsReductiveEnvelope
      ((GeneralLinearGroup.det (n := Fin 2) (R := k)).ker.map
        GeneralLinearGroup.toLin.toMonoidHom) := by
  refine ⟨Subgroup.map_mono (unipotent_le_ker_det k), fun g hg => ?_, fun m n f hf hneg => ?_,
    fun m n f hf => ?_⟩
  · obtain ⟨g, rfl⟩ := GeneralLinearGroup.toLin.surjective g
    refine ⟨g, Units.ext ?_, rfl⟩
    let F := Matrix.toLin (tensorBasis k 2) (tensorBasis k 0) (determinantForm k)
    have hF : LinearMap.toMatrix (tensorBasis k 2) (tensorBasis k 0) F = determinantForm k :=
      LinearMap.toMatrix_toLin _ _ _
    have h1 := (commutes_toMatrix_iff g F).2 (hg 2 0 F ((isEquivariant_ker_det_iff F).2
      fun g hg => by rw [hF]; exact (commutes_determinantForm_iff g).2 hg))
    rw [hF] at h1
    exact (commutes_determinantForm_iff _).1 h1
  · rw [isEquivariant_ker_det_iff] at hf
    refine (LinearMap.toMatrix (tensorBasis k m) (tensorBasis k n)).injective ?_
    rw [map_zero]
    refine eq_zero_of_trace_eq_zero (hf _ (by simp [lower])) fun H hH => ?_
    have h1 := hneg.2 (Matrix.toLin (tensorBasis k n) (tensorBasis k m) H)
      ((isEquivariant_unipotent_iff _).2 fun t => by rw [LinearMap.toMatrix_toLin]; exact hH t)
    rwa [LinearMap.trace_eq_matrix_trace k (tensorBasis k m),
      LinearMap.toMatrix_comp _ (tensorBasis k n), LinearMap.toMatrix_toLin] at h1
  · have hF := (isEquivariant_unipotent_iff f).1 hf
    have h1 := LinearMap.toMatrix_toLin (tensorBasis k m) (tensorBasis k n)
      (component 0 (LinearMap.toMatrix (tensorBasis k m) (tensorBasis k n) f))
    have h2 (f' : ⨂[k]^m (Fin 2 → k) →ₗ[k] ⨂[k]^n (Fin 2 → k)) :
        LinearMap.toMatrix (tensorBasis k m) (tensorBasis k n) (f - f') =
          LinearMap.toMatrix (tensorBasis k m) (tensorBasis k n) f -
            LinearMap.toMatrix (tensorBasis k m) (tensorBasis k n) f' := by
      rw [eq_sub_iff_add_eq, ← map_add]
      exact congrArg _ (sub_add_cancel f f')
    refine ⟨Matrix.toLin (tensorBasis k m) (tensorBasis k n)
      (component 0 (LinearMap.toMatrix (tensorBasis k m) (tensorBasis k n) f)),
      (isEquivariant_ker_det_iff _).2 fun g hg => ?_, (isEquivariant_unipotent_iff _).2 fun t => ?_,
      fun h hh => ?_⟩
    · rw [h1]
      exact commutes_of_det_eq_one (commutes_component hF 0) (commutes_lower_component hF) g hg
    · rw [h2, h1, Commutes, Matrix.sub_mul, Matrix.mul_sub, hF t, commutes_component hF 0 t]
    · rw [LinearMap.trace_eq_matrix_trace k (tensorBasis k m),
        LinearMap.toMatrix_comp _ (tensorBasis k n), h2, h1]
      exact trace_mul_sub_component hF ((isEquivariant_unipotent_iff h).1 hh)

end Field

end ComplementaryLemmas.ReductiveEnvelope
