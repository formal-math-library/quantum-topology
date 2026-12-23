import Canon.Lemmas.CategoryTheory.GeneralLinearLine
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The coordinate spaces of the finite-dimensional rational vector spaces

Computations for the general linear group scheme of the space `ℚⁿ` of the finite-dimensional
rational vector spaces, with the standard basis `eⱼ` and its dual basis `eⁱ`:

* the object `(ℚⁿ)* ⊗ ℚⁿ` has the basis `eⁱ ⊗ eⱼ`, so that a morphism `x` out of it is a matrix
  of values `x (eⁱ ⊗ eⱼ)`;
* the coevaluation of `ℚⁿ` sends `1` to `∑ eₖ ⊗ eᵏ`, and the morphism `δ = id ⊗ coev ⊗ id`
  sends `eⁱ ⊗ eⱼ` to `∑ (eⁱ ⊗ eₖ) ⊗ (eᵏ ⊗ eⱼ)`, so that the two relations between two morphisms
  `x`, `y` out of `(ℚⁿ)* ⊗ ℚⁿ` compare the two products of their matrices of values with the
  identity matrix;
* the polynomials in the entries of two `n × n` matrices `X`, `Y`, and their quotient by the
  ideal of the entries of `X * Y - 1` and `Y * X - 1`; a morphism of commutative algebras out of
  a commutative rational algebra that vanishes on a set factors uniquely through the quotient by
  the ideal that the set generates.
-/

noncomputable section

open CategoryTheory MonoidalCategory Module
open scoped MonObj TensorProduct ModuleCat.MonModuleEquivalenceAlgebra

namespace CategoryTheory.GeneralLinearCoordinate

open GeneralLinearLine

/-- The sum `∑ bᵢ ⊗ bⁱ` over a basis and its dual does not depend on the basis. -/
theorem sum_tmul_coord_eq {V : Type} [AddCommGroup V] [Module ℚ V] {ι κ : Type} [Fintype ι]
    [Fintype κ] [DecidableEq ι] [DecidableEq κ] (b : Basis ι ℚ V) (b' : Basis κ ℚ V) :
    ∑ i, b i ⊗ₜ[ℚ] b.coord i = ∑ j, b' j ⊗ₜ[ℚ] b'.coord j := by
  apply (TensorProduct.comm ℚ V (Module.Dual ℚ V)).injective
  apply (dualTensorHomEquivOfBasis (N := V) b).injective
  ext v
  simp [map_sum, dualTensorHom_apply, b.sum_repr, b'.sum_repr]

/-- The coevaluation of `ℚⁿ` sends `1` to `∑ eₖ ⊗ eᵏ`. -/
theorem coevaluation_pi (n : ℕ) :
    coevaluation ℚ (Fin n → ℚ) 1 =
      ∑ k, Pi.basisFun ℚ (Fin n) k ⊗ₜ[ℚ] (Pi.basisFun ℚ (Fin n)).coord k := by
  classical
  rw [coevaluation_apply_one]
  exact sum_tmul_coord_eq _ _

/-- The space `ℚⁿ` of the finite-dimensional rational vector spaces. -/
abbrev space (n : ℕ) : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ (Fin n → ℚ)

/-- The element `eⁱ ⊗ eⱼ` of `(ℚⁿ)* ⊗ ℚⁿ`. -/
def coordTmul {n : ℕ} (i j : Fin n) : Module.Dual ℚ (Fin n → ℚ) ⊗[ℚ] (Fin n → ℚ) :=
  (Pi.basisFun ℚ (Fin n)).coord i ⊗ₜ[ℚ] Pi.basisFun ℚ (Fin n) j

/-- The linear map `δ = id ⊗ coev ⊗ id` of `ℚⁿ` sends `eⁱ ⊗ eⱼ` to `∑ (eⁱ ⊗ eₖ) ⊗ (eᵏ ⊗ eⱼ)`. -/
theorem glComul_space_aux {n : ℕ} (i j : Fin n) :
    ((TensorProduct.assoc ℚ (Module.Dual ℚ (Fin n → ℚ)) (Fin n → ℚ)
        (Module.Dual ℚ (Fin n → ℚ) ⊗[ℚ] (Fin n → ℚ))).symm.toLinearMap ∘ₗ
      LinearMap.lTensor (Module.Dual ℚ (Fin n → ℚ))
        ((TensorProduct.assoc ℚ (Fin n → ℚ) (Module.Dual ℚ (Fin n → ℚ))
            (Fin n → ℚ)).toLinearMap ∘ₗ
          LinearMap.rTensor (Fin n → ℚ) (coevaluation ℚ (Fin n → ℚ)) ∘ₗ
            (TensorProduct.lid ℚ (Fin n → ℚ)).symm.toLinearMap))
      (coordTmul i j) = ∑ k, coordTmul i k ⊗ₜ[ℚ] coordTmul k j := by
  simp only [coordTmul, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe]
  rw [TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul, coevaluation_pi,
    TensorProduct.sum_tmul, map_sum, TensorProduct.tmul_sum, map_sum]
  rfl

/-- The morphism `δ` of `ℚⁿ` sends `eⁱ ⊗ eⱼ` to `∑ (eⁱ ⊗ eₖ) ⊗ (eᵏ ⊗ eⱼ)`. -/
theorem map_glComul_space {n : ℕ} (i j : Fin n) :
    (vecι.map (glComul (space n))).hom (coordTmul i j) =
      ∑ k, coordTmul i k ⊗ₜ[ℚ] coordTmul k j :=
  glComul_space_aux i j

/-- The first relation of the general linear group scheme of `ℚⁿ`, at `eⁱ ⊗ eⱼ`: the entry
`(i, j)` of the product of the matrix of values of `x` with the matrix of values of `y`. -/
theorem comul_mul_coordTmul {n : ℕ} (B : CommMon (ModuleCat.{0} ℚ))
    (x y : vecι.obj ((space n)ᘁ ⊗ space n) ⟶ B.X) (i j : Fin n) :
    (vecι.map (glComul (space n)) ≫ Functor.OplaxMonoidal.δ vecι _ _ ≫ (x ⊗ₘ y) ≫
      μ[B.X]).hom (coordTmul i j) = ∑ k, x.hom (coordTmul i k) * y.hom (coordTmul k j) := by
  change μ[B.X].hom ((x ⊗ₘ y).hom ((vecι.map (glComul (space n))).hom (coordTmul i j))) = _
  rw [map_glComul_space]
  exact (map_sum (μ[B.X].hom ∘ₗ (x ⊗ₘ y).hom) (fun k => coordTmul i k ⊗ₜ[ℚ] coordTmul k j)
    Finset.univ).trans (Finset.sum_congr rfl fun k _ => rfl)

/-- The second relation of the general linear group scheme of `ℚⁿ`, at `eⁱ ⊗ eⱼ`: the two
factors of `δ` are exchanged. -/
theorem comul_braiding_mul_coordTmul {n : ℕ} (B : CommMon (ModuleCat.{0} ℚ))
    (x y : vecι.obj ((space n)ᘁ ⊗ space n) ⟶ B.X) (i j : Fin n) :
    (vecι.map (glComul (space n) ≫ (β_ _ _).hom) ≫ Functor.OplaxMonoidal.δ vecι _ _ ≫
      (x ⊗ₘ y) ≫ μ[B.X]).hom (coordTmul i j) =
      ∑ k, x.hom (coordTmul k j) * y.hom (coordTmul i k) := by
  change μ[B.X].hom ((x ⊗ₘ y).hom
    ((β_ (vecι.obj ((space n)ᘁ ⊗ space n)) (vecι.obj ((space n)ᘁ ⊗ space n))).hom.hom
      ((vecι.map (glComul (space n))).hom (coordTmul i j)))) = _
  rw [map_glComul_space]
  exact (map_sum (μ[B.X].hom ∘ₗ (x ⊗ₘ y).hom ∘ₗ
      (β_ (vecι.obj ((space n)ᘁ ⊗ space n)) (vecι.obj ((space n)ᘁ ⊗ space n))).hom.hom)
    (fun k => coordTmul i k ⊗ₜ[ℚ] coordTmul k j) Finset.univ).trans
      (Finset.sum_congr rfl fun k _ => rfl)

/-- The evaluation of `ℚⁿ` followed by the unit of a commutative algebra sends `eⁱ ⊗ eⱼ` to `1`
if `i = j` and to `0` otherwise. -/
theorem evaluation_one_coordTmul {n : ℕ} (B : CommMon (ModuleCat.{0} ℚ)) (i j : Fin n) :
    (vecι.map (ε_ (space n) (space n)ᘁ) ≫ Functor.OplaxMonoidal.η vecι ≫ η[B.X]).hom
      (coordTmul i j) = if i = j then (1 : B.X) else 0 := by
  change η[B.X].hom (contractLeft ℚ (Fin n → ℚ) (coordTmul i j)) = _
  rw [coordTmul, contractLeft_apply, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  split_ifs with h h' h'
  · rfl
  · exact absurd h.symm h'
  · exact absurd h'.symm h
  · exact map_zero _

/-- A morphism out of `(ℚⁿ)* ⊗ ℚⁿ` is determined by its values at the `eⁱ ⊗ eⱼ`. -/
theorem hom_ext_space {n : ℕ} {M : ModuleCat.{0} ℚ}
    {f g : vecι.obj ((space n)ᘁ ⊗ space n) ⟶ M}
    (h : ∀ i j, f.hom (coordTmul i j) = g.hom (coordTmul i j)) : f = g :=
  ModuleCat.hom_ext (((Pi.basisFun ℚ (Fin n)).dualBasis.tensorProduct (Pi.basisFun ℚ (Fin n))).ext
    fun p => by
      rw [Basis.tensorProduct_apply, Basis.coe_dualBasis]
      exact h p.1 p.2)

/-- The matrix of values at the `eⁱ ⊗ eⱼ` of a morphism out of `(ℚⁿ)* ⊗ ℚⁿ`. -/
def toMatrix {n : ℕ} {M : ModuleCat.{0} ℚ} (x : vecι.obj ((space n)ᘁ ⊗ space n) ⟶ M) :
    Matrix (Fin n) (Fin n) M :=
  fun i j => x.hom (coordTmul i j)

/-- The morphism from `(ℚⁿ)* ⊗ ℚⁿ` to a rational vector space with a given matrix of values at
the `eⁱ ⊗ eⱼ`. -/
def ofMatrix {n : ℕ} {M : ModuleCat.{0} ℚ} (X : Matrix (Fin n) (Fin n) M) :
    vecι.obj ((space n)ᘁ ⊗ space n) ⟶ M :=
  ModuleCat.ofHom
    (((Pi.basisFun ℚ (Fin n)).dualBasis.tensorProduct (Pi.basisFun ℚ (Fin n))).constr ℚ
      fun p => X p.1 p.2)

theorem toMatrix_ofMatrix {n : ℕ} {M : ModuleCat.{0} ℚ} (X : Matrix (Fin n) (Fin n) M) :
    toMatrix (ofMatrix X) = X := by
  funext i j
  have h := ((Pi.basisFun ℚ (Fin n)).dualBasis.tensorProduct (Pi.basisFun ℚ (Fin n))).constr_basis
    ℚ (fun p => X p.1 p.2) (i, j)
  rw [Basis.tensorProduct_apply, Basis.coe_dualBasis] at h
  exact h

theorem ofMatrix_toMatrix {n : ℕ} {M : ModuleCat.{0} ℚ}
    (x : vecι.obj ((space n)ᘁ ⊗ space n) ⟶ M) : ofMatrix (toMatrix x) = x :=
  hom_ext_space fun i j => congrFun (congrFun (toMatrix_ofMatrix (toMatrix x)) i) j

/-- The quotient of a commutative rational algebra `A` by the ideal generated by a set `s`, as a
commutative algebra of the category of rational vector spaces: a morphism of commutative
algebras out of `A` that vanishes on `s` factors uniquely through the quotient map. -/
theorem existsUnique_quotient_lift {A : Type} [CommRing A] [Algebra ℚ A] (s : Set A)
    (R : CommMon (ModuleCat.{0} ℚ)) (φ : ofAlgebra A ⟶ R)
    (h : ∀ a ∈ s, φ.hom.hom.hom a = 0) :
    ∃! ψ : ofAlgebra (A ⧸ Ideal.span s) ⟶ R,
      mapOfAlgHom (Ideal.Quotient.mkₐ ℚ (Ideal.span s)) ≫ ψ = φ := by
  have hker : ∀ a ∈ Ideal.span s, algHomOfHom R φ a = 0 := fun a ha =>
    (RingHom.mem_ker (f := (algHomOfHom R φ).toRingHom)).1
      ((Ideal.span_le (I := RingHom.ker (algHomOfHom R φ).toRingHom)).2
        (fun a ha => (RingHom.mem_ker (f := (algHomOfHom R φ).toRingHom)).2 (h a ha)) ha)
  refine ⟨homOfAlgHom R (Ideal.Quotient.liftₐ (Ideal.span s) (algHomOfHom R φ) hker),
    hom_ext_of_algHomOfHom (AlgHom.ext fun a => rfl), fun ψ hψ => ?_⟩
  refine hom_ext_of_algHomOfHom (Ideal.Quotient.algHom_ext _ (AlgHom.ext fun a => ?_))
  exact congrArg (fun f => f.hom.hom.hom a) hψ

theorem ofMatrix_apply {n : ℕ} {M : ModuleCat.{0} ℚ} (X : Matrix (Fin n) (Fin n) M)
    (i j : Fin n) : (ofMatrix X).hom (coordTmul i j) = X i j :=
  congrFun (congrFun (toMatrix_ofMatrix X) i) j

/-- The polynomial algebra in the entries `Xᵢⱼ`, `Yᵢⱼ` of two `n × n` matrices. -/
abbrev Poly (n : ℕ) : Type := MvPolynomial (Fin n × Fin n ⊕ Fin n × Fin n) ℚ

/-- The matrix of the variables `Xᵢⱼ`. -/
def matX (n : ℕ) : Matrix (Fin n) (Fin n) (Poly n) := fun i j => MvPolynomial.X (Sum.inl (i, j))

/-- The matrix of the variables `Yᵢⱼ`. -/
def matY (n : ℕ) : Matrix (Fin n) (Fin n) (Poly n) := fun i j => MvPolynomial.X (Sum.inr (i, j))

/-- The entries of `X * Y - 1` and of `Y * X - 1`. -/
def relSet (n : ℕ) : Set (Poly n) :=
  {a | ∃ i j, a = (matX n * matY n - 1) i j ∨ a = (matY n * matX n - 1) i j}

/-- The homomorphism of algebras from the polynomials in the `Xᵢⱼ`, `Yᵢⱼ` to a commutative
algebra that sends the two matrices of variables to two given matrices. -/
def spaceLift {n : ℕ} (B : CommMon (ModuleCat.{0} ℚ)) (M N : Matrix (Fin n) (Fin n) B.X) :
    Poly n →ₐ[ℚ] B.X :=
  letI := commRingOfCommMon B
  MvPolynomial.aeval (Sum.elim (fun p => M p.1 p.2) (fun p => N p.1 p.2))

theorem spaceLift_matX {n : ℕ} (B : CommMon (ModuleCat.{0} ℚ))
    (M N : Matrix (Fin n) (Fin n) B.X) (i j : Fin n) : spaceLift B M N (matX n i j) = M i j := by
  let _ := commRingOfCommMon B
  exact (MvPolynomial.aeval_X _ _).trans rfl

theorem spaceLift_matY {n : ℕ} (B : CommMon (ModuleCat.{0} ℚ))
    (M N : Matrix (Fin n) (Fin n) B.X) (i j : Fin n) : spaceLift B M N (matY n i j) = N i j := by
  let _ := commRingOfCommMon B
  exact (MvPolynomial.aeval_X _ _).trans rfl

/-- A homomorphism of algebras out of the polynomials in the `Xᵢⱼ`, `Yᵢⱼ` is determined by its
values at the entries of the two matrices of variables. -/
theorem poly_algHom_ext {n : ℕ} {S : Type} [Semiring S] [Algebra ℚ S] {f g : Poly n →ₐ[ℚ] S}
    (hX : ∀ i j, f (matX n i j) = g (matX n i j)) (hY : ∀ i j, f (matY n i j) = g (matY n i j)) :
    f = g :=
  MvPolynomial.algHom_ext fun v => by
    rcases v with ⟨i, j⟩ | ⟨i, j⟩
    · exact hX i j
    · exact hY i j

/-- The image of the matrix `M * N - 1` under a homomorphism of rings. -/
theorem map_mul_sub_one {n : ℕ} {S T : Type} [Ring S] [Ring T] (f : S →+* T)
    (M N : Matrix (Fin n) (Fin n) S) : (M * N - 1).map f = M.map f * N.map f - 1 := by
  rw [Matrix.map_sub f (fun a b => map_sub f a b), Matrix.map_mul,
    Matrix.map_one f (map_zero f) (map_one f)]

theorem mem_relSet_left {n : ℕ} (i j : Fin n) : (matX n * matY n - 1) i j ∈ relSet n :=
  ⟨i, j, Or.inl rfl⟩

theorem mem_relSet_right {n : ℕ} (i j : Fin n) : (matY n * matX n - 1) i j ∈ relSet n :=
  ⟨i, j, Or.inr rfl⟩

/-- In the quotient by the ideal of the entries of `X * Y - 1` and `Y * X - 1`, the images of
the two matrices of variables are inverse to each other. -/
theorem mk_matX_mul_matY (n : ℕ) :
    (matX n).map (Ideal.Quotient.mk (Ideal.span (relSet n))) *
      (matY n).map (Ideal.Quotient.mk (Ideal.span (relSet n))) = 1 := by
  rw [← sub_eq_zero, ← map_mul_sub_one]
  funext i j
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (mem_relSet_left i j))

theorem mk_matY_mul_matX (n : ℕ) :
    (matY n).map (Ideal.Quotient.mk (Ideal.span (relSet n))) *
      (matX n).map (Ideal.Quotient.mk (Ideal.span (relSet n))) = 1 := by
  rw [← sub_eq_zero, ← map_mul_sub_one]
  funext i j
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (mem_relSet_right i j))

end CategoryTheory.GeneralLinearCoordinate

end
