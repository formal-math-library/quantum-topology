import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Instances.Matrix

open scoped Kronecker Matrix TensorProduct

noncomputable section

universe u

namespace OrthogonalSpace

abbrev IsometricEmbedding (n m : ℕ) : Type := {φ : Matrix (Fin m) (Fin n) ℝ // φᴴ * φ = 1}

namespace IsometricEmbedding

def id (n : ℕ) : IsometricEmbedding n n :=
  ⟨1, by simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_one, mul_one]⟩

def comp {n m k : ℕ} (ψ : IsometricEmbedding m k) (φ : IsometricEmbedding n m) :
    IsometricEmbedding n k :=
  ⟨ψ.1 * φ.1, by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (ψ.1)ᴴ, ψ.2,
    Matrix.one_mul, φ.2]⟩

def ofEmbedding {n m : ℕ} (σ : Fin n ↪ Fin m) : IsometricEmbedding n m :=
  ⟨Matrix.of fun i j => if i = σ j then 1 else 0, by
    ext j j'
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, σ.injective.eq_iff, Matrix.one_apply]
    exact if_congr eq_comm rfl rfl⟩

def inl (n m : ℕ) : IsometricEmbedding n (n + m) := ofEmbedding (Fin.castAddEmb m)

def inr (n m : ℕ) : IsometricEmbedding m (n + m) := ofEmbedding (Fin.natAddEmb n)

def complexify {n m : ℕ} (φ : IsometricEmbedding n m) :
    {ψ : Matrix (Fin m) (Fin n) ℂ // ψᴴ * ψ = 1} :=
  ⟨φ.1.map Complex.ofRealHom, by rw [← Matrix.conjTranspose_map _ (fun _ => by
      simp only [star_trivial, Complex.ofRealHom_eq_coe, RCLike.star_def, Complex.conj_ofReal]),
    ← Matrix.map_mul, φ.2, Matrix.map_one _ (map_zero _) (map_one _)]⟩

end IsometricEmbedding

end OrthogonalSpace

open OrthogonalSpace

structure MonoidValuedOrthogonalSpace where
  obj : ℕ → Type u
  [instMonoid : ∀ n, Monoid (obj n)]
  [instTopologicalSpace : ∀ n, TopologicalSpace (obj n)]
  [instContinuousMul : ∀ n, ContinuousMul (obj n)]
  map {n m : ℕ} : IsometricEmbedding n m → obj n →* obj m
  map_id (n : ℕ) (x : obj n) : map (IsometricEmbedding.id n) x = x
  map_comp {n m k : ℕ} (φ : IsometricEmbedding n m) (ψ : IsometricEmbedding m k) (x : obj n) :
    map (ψ.comp φ) x = map ψ (map φ x)
  continuous_map (n m : ℕ) : Continuous fun p : IsometricEmbedding n m × obj n => map p.1 p.2

attribute [instance] MonoidValuedOrthogonalSpace.instMonoid
  MonoidValuedOrthogonalSpace.instTopologicalSpace MonoidValuedOrthogonalSpace.instContinuousMul

def MonoidValuedOrthogonalSpace.IsSymmetric (M : MonoidValuedOrthogonalSpace.{u}) : Prop :=
  ∀ (n m : ℕ) (x : M.obj n) (y : M.obj m),
    Commute (M.map (IsometricEmbedding.inl n m) x) (M.map (IsometricEmbedding.inr n m) y)

structure MonoidValuedOrthogonalSpace.Hom (M N : MonoidValuedOrthogonalSpace.{u}) where
  app (n : ℕ) : M.obj n →* N.obj n
  continuous_app (n : ℕ) : Continuous (app n)
  naturality {n m : ℕ} (φ : IsometricEmbedding n m) (x : M.obj n) :
    app m (M.map φ x) = N.map φ (app n x)

namespace Matrix

variable {R : Type*} [CommRing R] [StarRing R] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

def UnitaryGroup.conjExtend (φ : Matrix κ ι R) (hφ : φᴴ * φ = 1) :
    unitaryGroup ι R →* unitaryGroup κ R :=
  have aux : ∀ X Y : Matrix ι ι R,
      (1 + φ * X * φᴴ) * (1 + φ * Y * φᴴ) = 1 + φ * (X + Y + X * Y) * φᴴ := fun X Y => by
    have h : φ * X * φᴴ * (φ * Y * φᴴ) = φ * (X * Y) * φᴴ := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc φᴴ φ, hφ, Matrix.one_mul]
    rw [add_mul, one_mul, mul_add, mul_one, h]; simp only [Matrix.mul_add, Matrix.add_mul]; abel
  { toFun := fun A => ⟨1 + φ * ((A : Matrix ι ι R) - 1) * φᴴ, by
      have hA := mem_unitaryGroup_iff.1 A.2
      rw [star_eq_conjTranspose] at hA
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, show (1 + φ * ((A : Matrix ι ι R) - 1) * φᴴ)ᴴ
        = 1 + φ * ((A : Matrix ι ι R)ᴴ - 1) * φᴴ by
          simp only [Matrix.mul_assoc, conjTranspose_add, conjTranspose_one, conjTranspose_mul,
            conjTranspose_conjTranspose, conjTranspose_sub], aux,
        show (A : Matrix ι ι R) - 1 + ((A : Matrix ι ι R)ᴴ - 1)
          + ((A : Matrix ι ι R) - 1) * ((A : Matrix ι ι R)ᴴ - 1) = 0 by
          calc _ = (A : Matrix ι ι R) * (A : Matrix ι ι R)ᴴ - 1 := by noncomm_ring
            _ = 0 := by rw [hA, sub_self]]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]⟩
    map_one' := Subtype.ext (by
      simp only [OneMemClass.coe_one, sub_self, Matrix.mul_zero, Matrix.zero_mul, add_zero])
    map_mul' := fun A B => Subtype.ext <| by
      change 1 + φ * ((A : Matrix ι ι R) * (B : Matrix ι ι R) - 1) * φᴴ
        = (1 + φ * ((A : Matrix ι ι R) - 1) * φᴴ) * (1 + φ * ((B : Matrix ι ι R) - 1) * φᴴ)
      rw [aux, show (A : Matrix ι ι R) - 1 + ((B : Matrix ι ι R) - 1) + ((A : Matrix ι ι R) - 1)
        * ((B : Matrix ι ι R) - 1) = (A : Matrix ι ι R) * (B : Matrix ι ι R) - 1 by noncomm_ring] }

def specialUnitaryGroup.conjExtend (φ : Matrix κ ι R) (hφ : φᴴ * φ = 1) :
    specialUnitaryGroup ι R →* specialUnitaryGroup κ R :=
  ((unitaryGroup κ R).subtype.comp ((UnitaryGroup.conjExtend φ hφ).comp
    (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup))).codRestrict _ fun A =>
    mem_specialUnitaryGroup_iff.2 ⟨Subtype.property _, by
      change det (1 + φ * ((A : Matrix ι ι R) - 1) * φᴴ) = 1
      rw [det_one_add_mul_comm, ← Matrix.mul_assoc, hφ, Matrix.one_mul, add_sub_cancel]
      exact (mem_specialUnitaryGroup_iff.1 A.2).2⟩

def realify (n : ℕ) : Matrix (Fin n) (Fin n) ℂ →+* Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ :=
  (compRingEquiv (Fin n) (Fin 2) ℝ).toRingHom.comp
    (Algebra.leftMulMatrix Complex.basisOneI).toRingHom.mapMatrix

end Matrix

def TensorProduct.complexConjSemilinear (V : Type*) [AddCommGroup V] [Module ℝ V] :
    ℂ ⊗[ℝ] V →ₗ⋆[ℂ] ℂ ⊗[ℝ] V where
  toFun := (Complex.conjAe.toLinearMap).rTensor V
  map_add' := map_add _
  map_smul' c x := by
    change (Complex.conjAe.toLinearMap.rTensor V) (c • x)
      = starRingEnd ℂ c • (Complex.conjAe.toLinearMap.rTensor V) x
    induction x using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | tmul z v =>
      simp only [smul_tmul', smul_eq_mul, LinearMap.rTensor_tmul, AlgEquiv.toLinearMap_apply,
        Complex.conjAe_coe, map_mul]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

def InnerProductSpace.complexificationInner (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] : ℂ ⊗[ℝ] V →ₗ⋆[ℂ] ℂ ⊗[ℝ] V →ₗ[ℂ] ℂ :=
  LinearMap.comp (LinearMap.BilinForm.baseChange ℂ (innerₗ V))
    (TensorProduct.complexConjSemilinear V)

namespace MonoidValuedOrthogonalSpace

def ofConjExtend {R : Type} [CommRing R] [StarRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [ContinuousStar R] (ι : ℕ → Type) [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    (G : ∀ n, Submonoid (Matrix (ι n) (ι n) R))
    (e : ∀ {n m : ℕ}, IsometricEmbedding n m → Matrix (ι m) (ι n) R)
    (e_id : ∀ n, e (IsometricEmbedding.id n) = 1)
    (e_comp : ∀ {n m k : ℕ} (φ : IsometricEmbedding n m) (ψ : IsometricEmbedding m k),
      e (ψ.comp φ) = e ψ * e φ)
    (e_cont : ∀ n m : ℕ, Continuous (@e n m)) (f : ∀ {n m : ℕ}, IsometricEmbedding n m → G n →* G m)
    (hf : ∀ {n m : ℕ} (φ : IsometricEmbedding n m) (A : G n),
      (f φ A : Matrix (ι m) (ι m) R) = 1 + e φ * ((A : Matrix (ι n) (ι n) R) - 1) * (e φ)ᴴ) :
    MonoidValuedOrthogonalSpace.{0} where
  obj n := G n
  map φ := f φ
  map_id n A := Subtype.ext <| by
    rw [hf, e_id]
    simp only [one_mul, Matrix.conjTranspose_one, mul_one, add_sub_cancel]
  map_comp φ ψ A := Subtype.ext <| by
    simp only [hf, e_comp, Matrix.mul_assoc, Matrix.conjTranspose_mul, add_sub_cancel_left]
  continuous_map n m := by
    refine continuous_induced_rng.2 ?_
    simp only [Function.comp_def, hf]
    exact continuous_const.add ((((e_cont n m).comp continuous_fst).matrix_mul
      ((continuous_subtype_val.comp continuous_snd).sub continuous_const)).matrix_mul
      ((e_cont n m).comp continuous_fst).matrix_conjTranspose)

def orthogonalGroup : MonoidValuedOrthogonalSpace.{0} :=
  ofConjExtend (fun n => Fin n) (fun n => Matrix.orthogonalGroup (Fin n) ℝ) (fun φ => φ.1)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => continuous_subtype_val)
    (fun φ => Matrix.UnitaryGroup.conjExtend φ.1 φ.2) (fun _ _ => rfl)

def specialOrthogonalGroup : MonoidValuedOrthogonalSpace.{0} :=
  ofConjExtend (fun n => Fin n) (fun n => Matrix.specialOrthogonalGroup (Fin n) ℝ) (fun φ => φ.1)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => continuous_subtype_val)
    (fun φ => Matrix.specialUnitaryGroup.conjExtend φ.1 φ.2) (fun _ _ => rfl)

def unitaryGroup : MonoidValuedOrthogonalSpace.{0} :=
  ofConjExtend (fun n => Fin n) (fun n => Matrix.unitaryGroup (Fin n) ℂ) (fun φ => φ.complexify.1)
    (fun _ => Matrix.map_one _ (map_zero _) (map_one _)) (fun _ _ => Matrix.map_mul)
    (fun _ _ => continuous_subtype_val.matrix_map Complex.continuous_ofReal)
    (fun φ => Matrix.UnitaryGroup.conjExtend φ.complexify.1 φ.complexify.2) (fun _ _ => rfl)

def specialUnitaryGroup : MonoidValuedOrthogonalSpace.{0} :=
  ofConjExtend (fun n => Fin n) (fun n => Matrix.specialUnitaryGroup (Fin n) ℂ)
    (fun φ => φ.complexify.1) (fun _ => Matrix.map_one _ (map_zero _) (map_one _))
    (fun _ _ => Matrix.map_mul)
    (fun _ _ => continuous_subtype_val.matrix_map Complex.continuous_ofReal)
    (fun φ => Matrix.specialUnitaryGroup.conjExtend φ.complexify.1 φ.complexify.2) (fun _ _ => rfl)

def complexShiftSpecialOrthogonalGroup : MonoidValuedOrthogonalSpace.{0} :=
  ofConjExtend (fun n => Fin n × Fin 2) (fun n => Matrix.specialOrthogonalGroup (Fin n × Fin 2) ℝ)
    (fun φ => φ.1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ => Matrix.one_kronecker_one)
    (fun φ ψ => by show (ψ.1 * φ.1) ⊗ₖ _ = _; rw [← Matrix.mul_kronecker_mul, Matrix.mul_one])
    (fun _ _ => continuous_matrix fun _ _ => (continuous_subtype_val.matrix_elem _ _).mul
      continuous_const)
    (fun φ => Matrix.specialUnitaryGroup.conjExtend (φ.1 ⊗ₖ 1)
      (by rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, φ.2,
        Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_kronecker_one]))
    (fun _ _ => rfl)

def complexification : Hom orthogonalGroup unitaryGroup where
  app n := (Unitary.map
    { toMonoidHom := (Complex.ofRealHom.mapMatrix : Matrix (Fin n) (Fin n) ℝ →+* _).toMonoidHom,
      map_star' := fun A => by
        ext i j
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_coe, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.star_apply,
          star_trivial, Complex.ofRealHom_eq_coe, RCLike.star_def,
          Complex.conj_ofReal] }).toMonoidHom
  continuous_app n :=
    (continuous_subtype_val.matrix_map Complex.continuous_ofReal).subtype_mk _
  naturality {n m} φ A := Subtype.ext <| by
    change (1 + φ.1 * (A.1 - 1) * φ.1ᴴ : Matrix (Fin m) (Fin m) ℝ).map Complex.ofRealHom
      = 1 + φ.complexify.1 * (A.1.map Complex.ofRealHom - 1) * φ.complexify.1ᴴ
    rw [Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_mul,
      Matrix.map_mul, Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.conjTranspose_map _ (fun _ => by
        simp only [star_trivial, Complex.ofRealHom_eq_coe, RCLike.star_def, Complex.conj_ofReal])]
    rfl

def conjugation : Hom unitaryGroup unitaryGroup where
  app n := (Unitary.map
    { toMonoidHom := ((starRingEnd ℂ).mapMatrix : Matrix (Fin n) (Fin n) ℂ →+* _).toMonoidHom,
      map_star' := fun A => by
        ext i j
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_coe, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.star_apply,
          RCLike.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply] }).toMonoidHom
  continuous_app n :=
    (continuous_subtype_val.matrix_map Complex.continuous_conj).subtype_mk _
  naturality {n m} φ A := Subtype.ext <| by
    have hφ : φ.complexify.1.map (starRingEnd ℂ) = φ.complexify.1 := by
      ext i j
      simp only [IsometricEmbedding.complexify, Matrix.map_apply, Complex.ofRealHom_eq_coe,
        Complex.conj_ofReal]
    have hφH : (φ.complexify.1ᴴ).map (starRingEnd ℂ) = φ.complexify.1ᴴ := by
      rw [Matrix.conjTranspose_map (starRingEnd ℂ) (fun _ => rfl), hφ]
    change (1 + φ.complexify.1 * (A.1 - 1) * φ.complexify.1ᴴ : Matrix (Fin m) (Fin m) ℂ).map
        (starRingEnd ℂ)
      = 1 + φ.complexify.1 * (A.1.map (starRingEnd ℂ) - 1) * φ.complexify.1ᴴ
    rw [Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_mul,
      Matrix.map_mul, Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), hφ,
      hφH]

def realification : Hom unitaryGroup complexShiftSpecialOrthogonalGroup where
  app n := {
    toFun A := ⟨Matrix.realify n A.1, by
      have hT : ∀ B : Matrix (Fin n) (Fin n) ℂ,
          (Matrix.realify n B)ᴴ = Matrix.realify n (star B) := fun B => by
        ext ⟨i, k⟩ ⟨j, l⟩
        fin_cases k <;> fin_cases l <;>
          simp only [Matrix.realify, RingEquiv.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe,
            RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, RingHom.mapMatrix_apply,
            Matrix.compRingEquiv_apply, Fin.zero_eta, Fin.isValue, Fin.mk_one,
            Matrix.conjTranspose_apply, Matrix.comp_apply, Matrix.map_apply,
            Algebra.leftMulMatrix_complex, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, star_trivial, Matrix.star_apply,
            RCLike.star_def, Complex.conj_re, Complex.conj_im, neg_neg]
      refine Matrix.mem_specialUnitaryGroup_iff.2 ⟨?_, ?_⟩
      · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hT, ← map_mul,
          Matrix.mem_unitaryGroup_iff.1 A.2, map_one]
      · have h1 : (Matrix.realify n A.1).det = (Algebra.leftMulMatrix Complex.basisOneI
            A.1.det).det :=
          (Matrix.det_det A.1
            (Algebra.leftMulMatrix Complex.basisOneI).toRingHom).symm
        have h2 := Complex.normSq_eq_conj_mul_self (z := A.1.det)
        rw [starRingEnd_apply, (Matrix.det_of_mem_unitary A.2).1] at h2
        rw [h1, ← Algebra.norm_eq_matrix_det, Algebra.norm_complex_apply]
        exact_mod_cast h2⟩
    map_one' := Subtype.ext (map_one _)
    map_mul' := fun A B => Subtype.ext (map_mul _ A.1 B.1) }
  continuous_app n := by
    have hL : Continuous (Algebra.leftMulMatrix Complex.basisOneI) :=
      (Algebra.leftMulMatrix Complex.basisOneI).toLinearMap.continuous_of_finiteDimensional
    refine Continuous.subtype_mk (continuous_matrix fun p q => ?_) _
    exact (hL.comp (continuous_subtype_val.matrix_elem p.1 q.1)).matrix_elem p.2 q.2
  naturality {n m} φ A := Subtype.ext <| by
    let L := (Algebra.leftMulMatrix Complex.basisOneI).toRingHom
    have hcomp : ∀ {a b c : Type} [Fintype b] (M : Matrix a b (Matrix (Fin 2) (Fin 2) ℝ))
        (N : Matrix b c (Matrix (Fin 2) (Fin 2) ℝ)), Matrix.comp a c (Fin 2) (Fin 2) ℝ (M * N)
          = Matrix.comp a b (Fin 2) (Fin 2) ℝ M * Matrix.comp b c (Fin 2) (Fin 2) ℝ N :=
      fun M N => by
        ext
        exact Matrix.sum_apply .. |>.trans <| .symm <| Fintype.sum_prod_type ..
    have hr : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ),
        Matrix.comp _ _ _ _ ℝ ((M.map Complex.ofRealHom).map L)
          = M ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      intro a b M
      ext ⟨i, k⟩ ⟨j, l⟩
      fin_cases k <;> fin_cases l <;>
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Matrix.map_map, Fin.zero_eta,
          Fin.isValue, Fin.mk_one, Matrix.comp_apply, Matrix.map_apply, Function.comp_apply,
          Complex.ofRealHom_eq_coe, AlgHom.map_coe_real_complex, Matrix.algebraMap_matrix_apply,
          zero_ne_one, one_ne_zero, ↓reduceIte, Algebra.algebraMap_self, RingHom.id_apply,
          Matrix.kroneckerMap_apply, ne_eq, not_false_eq_true, Matrix.one_apply_eq,
          Matrix.one_apply_ne, mul_one, mul_zero, L]
    have key : ∀ X : Matrix (Fin n) (Fin n) ℂ,
        Matrix.realify m (φ.complexify.1 * X * φ.complexify.1ᴴ)
          = (φ.1 ⊗ₖ 1) * Matrix.realify n X * (φ.1 ⊗ₖ 1)ᴴ := fun X => by
      change Matrix.comp _ _ _ _ ℝ ((φ.complexify.1 * X * φ.complexify.1ᴴ).map L)
        = (φ.1 ⊗ₖ 1) * Matrix.comp _ _ _ _ ℝ (X.map L) * (φ.1 ⊗ₖ 1)ᴴ
      rw [Matrix.map_mul, Matrix.map_mul, hcomp, hcomp, IsometricEmbedding.complexify,
        ← Matrix.conjTranspose_map _ (fun _ => by
          simp only [star_trivial, Complex.ofRealHom_eq_coe, RCLike.star_def,
            Complex.conj_ofReal]), hr, hr, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    change Matrix.realify m (1 + φ.complexify.1 * (A.1 - 1) * φ.complexify.1ᴴ)
      = 1 + (φ.1 ⊗ₖ 1) * (Matrix.realify n A.1 - 1) * (φ.1 ⊗ₖ 1)ᴴ
    rw [map_add, map_one, key, map_sub, map_one]

end MonoidValuedOrthogonalSpace
