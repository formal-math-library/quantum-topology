import Canon.AlgebraicGeometry.Group.Algebraic.LieAlgebra
import Canon.AlgebraicGeometry.Group.Linear.Torus
import Canon.AlgebraicGeometry.Group.Representation
import Canon.Lemmas.AlgebraicGroup.ClosedEmbedding
import Canon.Lemmas.AlgebraicGroup.GeneralLinear
import Canon.Lemmas.AlgebraicGroup.SL2

/-!
# The special linear group on the plane

The group scheme `SL₂` over a field `K` acts on the plane `K²`.

* `plane K`: the representation; `lid_plane_apply`: a matrix over `K` acts by its product with a
  vector.
* `plane_app_injective`, `isFaithful_plane`: the representation is faithful, and so `SL₂` is linear
  (`isLinear_functor`).
* `isReductive_functor`: over a perfect field `SL₂` is reductive.
-/

universe u

open CategoryTheory AlgebraicGeometry.AffineGroupScheme TensorProduct Module.GeneralLinearBasis

noncomputable section

namespace ComplementaryLemmas.SpecialLinearPlane

variable (K : Type u) [Field K]

/-- The basis of `R ⊗ K²`. -/
abbrev planeBasis (R : Type u) [CommRing R] [Algebra K R] :
    Module.Basis (Fin 2) R (R ⊗[K] (Fin 2 → K)) :=
  (Pi.basisFun K (Fin 2)).baseChange R

/-- A matrix in `SL(2, R)` as an automorphism of `R ⊗ K²`. -/
def planeHom (R : Type u) [CommRing R] [Algebra K R] :
    Matrix.SpecialLinearGroup (Fin 2) R →* (Module.End R (R ⊗[K] (Fin 2 → K)))ˣ :=
  (matEquiv (Pi.basisFun K (Fin 2)) R).symm.toMonoidHom.comp Matrix.SpecialLinearGroup.toGL

/-- The representation of `SL₂` on the plane: a matrix acts on column vectors. -/
def plane : Representation (AlgebraicGroup.SL2.functor K) (Fin 2 → K) where
  app R := GrpCat.ofHom (planeHom K R)
  naturality R S φ := by
    refine GrpCat.hom_ext (MonoidHom.ext fun g ↦ (matEquiv (Pi.basisFun K (Fin 2)) S).injective ?_)
    change matEquiv (Pi.basisFun K (Fin 2)) S ((matEquiv (Pi.basisFun K (Fin 2)) S).symm _) =
      matEquiv (Pi.basisFun K (Fin 2)) S (Units.map (Module.End.baseChangeAlgHom φ.hom)
        ((matEquiv (Pi.basisFun K (Fin 2)) R).symm _))
    rw [matEquiv_map, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    exact Units.ext rfl

variable {K} {R : Type u} [CommRing R] [Algebra K R]

theorem matEquiv_planeHom (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    matEquiv (Pi.basisFun K (Fin 2)) R (planeHom K R g) = Matrix.SpecialLinearGroup.toGL g :=
  MulEquiv.apply_symm_apply _ _

theorem coe_matEquiv (E : (Module.End R (R ⊗[K] (Fin 2 → K)))ˣ) :
    (matEquiv (Pi.basisFun K (Fin 2)) R E).1 = LinearMap.toMatrixAlgEquiv (planeBasis K R) E :=
  rfl

/-- The matrix of the automorphism that belongs to a matrix. -/
theorem toMatrixAlgEquiv_planeHom (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    LinearMap.toMatrixAlgEquiv (planeBasis K R) (planeHom K R g) = g.1 := by
  rw [← coe_matEquiv, matEquiv_planeHom]
  rfl

/-- In coordinates a matrix acts by its product with a vector. -/
theorem repr_planeHom (g : Matrix.SpecialLinearGroup (Fin 2) R) (w : R ⊗[K] (Fin 2 → K)) :
    ⇑((planeBasis K R).repr ((planeHom K R g : Module.End R _) w)) =
      g.1.mulVec ((planeBasis K R).repr w) := by
  rw [← toMatrixAlgEquiv_planeHom (K := K) g]
  exact (LinearMap.toMatrix_mulVec_repr _ _ _ w).symm

/-- Different matrices act differently. -/
theorem planeHom_injective : Function.Injective (planeHom K R) :=
  (matEquiv (Pi.basisFun K (Fin 2)) R).symm.injective.comp
    Matrix.SpecialLinearGroup.toGL_injective

variable (K) in
/-- The group `SL₂` acts faithfully on the plane. -/
theorem plane_app_injective (R : CommAlgCat.{u} K) :
    Function.Injective ((plane K).app R).hom :=
  planeHom_injective

/-- The coordinates of a vector of the plane. -/
theorem planeBasis_repr_tmul (r : R) (v : Fin 2 → K) (i : Fin 2) :
    (planeBasis K R).repr (r ⊗ₜ v) i = v i • r := by
  rw [Module.Basis.baseChange_repr_tmul, Pi.basisFun_repr]

theorem lid_apply (w : K ⊗[K] (Fin 2 → K)) (i : Fin 2) :
    TensorProduct.lid K (Fin 2 → K) w i = (planeBasis K K).repr w i := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    rw [lid_tmul, planeBasis_repr_tmul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  | add x y hx hy => simp only [map_add, Pi.add_apply, Finsupp.add_apply, hx, hy]

/-- A matrix over `K` acts on the plane by its product with a vector. -/
theorem lid_plane_apply (g : (AlgebraicGroup.SL2.functor K).obj (.of K K)) (v : Fin 2 → K) :
    TensorProduct.lid K (Fin 2 → K) ((((plane K).app (.of K K)).hom g).1 (1 ⊗ₜ v)) =
      g.1.mulVec v := by
  have h := repr_planeHom (K := K) (R := K) g (1 ⊗ₜ v)
  have hv : ⇑((planeBasis K K).repr (1 ⊗ₜ v)) = v := by
    funext i
    rw [planeBasis_repr_tmul, smul_eq_mul, mul_one]
  rw [hv] at h
  rw [← h]
  funext i
  exact lid_apply _ i

variable (K) in
/-- The representation on the plane is a closed embedding. -/
theorem isFaithful_plane : (plane K).IsFaithful := by
  refine (isClosedEmbedding_iff_surjective (plane K) (AlgebraicGroup.SL2.corep K)
    (corep (Pi.basisFun K (Fin 2)))).2 ?_
  let φ : CoordRing K 2 →ₐ[K] AlgebraicGroup.SL2.CoordRing K :=
    (points K 2 (AlgebraicGroup.SL2.CoordRing K)).symm (Matrix.SpecialLinearGroup.toGL
      (AlgebraicGroup.SL2.matrixOfHom K (AlgHom.id K (AlgebraicGroup.SL2.CoordRing K))))
  have hφ : ((corep (Pi.basisFun K (Fin 2))).homEquiv.symm
      (((plane K).app (.of K (AlgebraicGroup.SL2.CoordRing K))).hom
        ((AlgebraicGroup.SL2.corep K).homEquiv (𝟙 _)))).hom = φ :=
    congrArg (points K 2 (AlgebraicGroup.SL2.CoordRing K)).symm (MulEquiv.apply_symm_apply _ _)
  rw [hφ]
  let ψ : AlgebraicGroup.SL2.EntryPoly K →ₐ[K] CoordRing K 2 :=
    MvPolynomial.aeval fun ij ↦ Ideal.Quotient.mk _ (MvPolynomial.X (false, ij.1, ij.2))
  have h : φ.comp ψ = Ideal.Quotient.mkₐ K _ := by
    ext ij
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, points_symm_apply]
    rfl
  intro f
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective f
  exact ⟨ψ p, congrArg (fun χ ↦ χ p) h⟩

variable (K) in
/-- The group `SL₂` is linear. -/
theorem isLinear_functor : IsLinear (AlgebraicGroup.SL2.functor K) :=
  ⟨Fin 2 → K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, plane K,
    isFaithful_plane K⟩

theorem coe_mul_apply (x y : Matrix.SpecialLinearGroup (Fin 2) R) (i j : Fin 2) :
    (x * y).1 i j = x.1 i 0 * y.1 0 j + x.1 i 1 * y.1 1 j :=
  (Matrix.mul_apply ..).trans (Fin.sum_univ_two _)

/-- A normal subgroup of `SL(2, F)` that consists of unipotent matrices is trivial. -/
theorem eq_bot_of_normal_of_isNilpotent {F : Type*} [Field F]
    (S : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F)) (hS : S.Normal)
    (hu : ∀ u ∈ S, IsNilpotent (u.1 - 1)) : S = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall S).2 fun u hu' ↦ ?_
  have htr (v) (hv : v ∈ S) : v.1 0 0 + v.1 1 1 = 2 := by
    have h := (Matrix.isNilpotent_trace_of_isNilpotent (hu v hv)).eq_zero
    rw [Matrix.trace_fin_two] at h
    simp at h
    linear_combination h
  let w : Matrix.SpecialLinearGroup (Fin 2) F := ⟨!![0, 1; -1, 0], by simp⟩
  let t : Matrix.SpecialLinearGroup (Fin 2) F := ⟨!![1, 1; 0, 1], by simp⟩
  have h₀ := htr u hu'
  have h₁ := htr _ (S.mul_mem hu' (hS.conj_mem u hu' w))
  have h₂ := htr _ (S.mul_mem hu' (hS.conj_mem u hu' t))
  have hdet := u.det_coe
  rw [Matrix.det_fin_two] at hdet
  have hw : w⁻¹.1 = !![0, -1; 1, 0] := (Matrix.adjugate_fin_two _).trans (by simp [w])
  have ht : t⁻¹.1 = !![1, -1; 0, 1] := (Matrix.adjugate_fin_two _).trans (by simp [t])
  simp only [coe_mul_apply, hw] at h₁
  simp only [coe_mul_apply, ht] at h₂
  simp [w] at h₁
  simp [t] at h₂
  have hc : u.1 1 0 = 0 := by
    refine pow_eq_zero_iff two_ne_zero |>.1 ?_
    linear_combination (u.1 0 0 + u.1 1 1 + 2) * h₀ - 2 * hdet - h₂
  have hb : u.1 0 1 = 0 := by
    refine pow_eq_zero_iff two_ne_zero |>.1 ?_
    linear_combination 2 * hdet - h₁ + (2 * u.1 0 1 - u.1 1 0) * hc
  have ha : u.1 0 0 = 1 := by
    refine sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
    linear_combination u.1 0 0 * h₀ - hdet - u.1 0 1 * hc
  ext i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact hc
  · change u.1 1 1 = 1
    linear_combination h₀ - ha

variable (K) in
/-- The group `SL₂` is reductive. -/
theorem isReductive_functor [PerfectField K] :
    AlgebraicGroup.IsReductive (AlgebraicGroup.SL2.functor K) := by
  refine ⟨(AlgebraicGroup.SL2.isSmooth_functor K).1, (AlgebraicGroup.SL2.isSmooth_functor K).2,
    fun I H _ hN _ _ hU ↦ ?_⟩
  refine eq_bot_of_normal_of_isNilpotent (F := AlgebraicClosure K) _ (hN _) fun h hh ↦ ?_
  rw [← toMatrixAlgEquiv_planeHom (K := K) h, ← map_one (LinearMap.toMatrixAlgEquiv
    (planeBasis K (AlgebraicClosure K))), ← map_sub]
  exact (hU h hh (Fin 2 → K) (plane K)).map _

end ComplementaryLemmas.SpecialLinearPlane
