/-
Tests for the Lie algebra of an affine group scheme.
-/
import Canon.AffineGroup.LieAlgebra
import Canon.Gauge.Connection
import Canon.LinearAlgebraicGroup.LieAlgebra
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.RingTheory.Bialgebra.Convolution
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Tests for the Lie algebra of an affine group scheme

The Lie algebra `AffineGroup.lieAlgebra k A` is compared with the description of the source.

* The underlying set: the points of the kernel of `G(k[t]/t²) → G(k)` are the maps
  `a ↦ ε a + t * D a` for `D` in the Lie algebra, one for each `D`
  (`mem_mker_pointsMap_iff`, `existsUnique_point_of_mem_lieAlgebra`).
* The bracket: a homomorphism from `G` to the `n × n` matrices carries it to the commutator
  `X * Y - Y * X`, and a closed embedding gives an injective map
  (`map_lie_eq_commutator`, `eq_of_map_eq_of_adjoin_eq_top`); a homomorphism of bialgebras gives a
  homomorphism of Lie algebras (`exists_lieHom_of_bialgHom`); a commutative group has bracket zero
  (`lie_eq_zero_of_isCocomm`), and the trivial group has Lie algebra zero
  (`lieAlgebra_self_eq_bot`).
* Groups of real matrices: when the coordinates `g i j` embed the group in the `n × n` matrices
  over `ℝ`, the matrices `(D (g i j))` are the Lie algebra `Gauge.lieAlgebra` of the group of its
  real points, the matrices `X` with `exp (t X)` in the group for all `t`
  (`mem_gauge_lieAlgebra_iff`); an example is the torus of the matrices `diag (x, x⁻¹)`
  (`mem_gauge_lieAlgebra_torus_iff`).
* Examples: for the monoid scheme of `n × n` matrices the Lie algebra is the Lie algebra of all
  matrices (`existsUnique_mem_lieAlgebra_matrix`, `lie_apply_X_matrix`), which is the Lie algebra
  of the group `GL n ℂ` of `LinearAlgebraicGroup.lieAlgebra` (`mem_lieAlgebra_top_iff`), and is not
  abelian for `n = 2` (`exists_lie_ne_zero`); for the multiplicative group `GL₁`, with coordinate
  ring the Laurent polynomials, it is `k` (`existsUnique_mem_lieAlgebra_laurentPolynomial`,
  `apply_T_of_mem_lieAlgebra`). The unit section is not in the Lie algebra
  (`one_notMem_lieAlgebra`).
-/

namespace AffineGroup

open Coalgebra WithConv
open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

section General

variable {k A : Type*} [CommRing k] [CommRing A] [Bialgebra k A]

/-- Membership in the Lie algebra is the rule for the value on a product. -/
theorem mem_lieAlgebra_iff (D : WithConv (A →ₗ[k] k)) :
    D ∈ lieAlgebra k A ↔ ∀ a b : A, D (a * b) = counit a * D b + D a * counit b :=
  Iff.rfl

/-- An element of the Lie algebra vanishes at `1`. -/
theorem apply_one_eq_zero_of_mem_lieAlgebra {D : WithConv (A →ₗ[k] k)}
    (hD : D ∈ lieAlgebra k A) : D 1 = 0 := by
  have h := hD 1 1
  rw [mul_one, Bialgebra.counit_one, one_mul, mul_one] at h
  exact left_eq_add.mp h

/-- An element of the Lie algebra vanishes on the constants. -/
theorem apply_algebraMap_eq_zero_of_mem_lieAlgebra {D : WithConv (A →ₗ[k] k)}
    (hD : D ∈ lieAlgebra k A) (c : k) : D (algebraMap k A c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, apply_one_eq_zero_of_mem_lieAlgebra hD, smul_zero]

/-- **The trivial group.** The Lie algebra of the trivial group, with coordinate ring `k`, is
zero. -/
theorem lieAlgebra_self_eq_bot : lieAlgebra k k = ⊥ := by
  rw [eq_bot_iff]
  intro D hD
  rw [LieSubalgebra.mem_bot]
  apply WithConv.ofConv_injective
  refine LinearMap.ext fun a => ?_
  have h := apply_algebraMap_eq_zero_of_mem_lieAlgebra hD a
  rwa [Algebra.algebraMap_self_apply] at h

/-- **Not in the Lie algebra.** The unit section `ε`, the identity of the algebra of linear forms
under convolution, is not an element of the Lie algebra. -/
theorem one_notMem_lieAlgebra [Nontrivial k] : (1 : WithConv (A →ₗ[k] k)) ∉ lieAlgebra k A := by
  intro h
  have h1 := apply_one_eq_zero_of_mem_lieAlgebra h
  rw [LinearMap.convOne_apply, Bialgebra.counit_one] at h1
  exact one_ne_zero h1

/-- **The bracket.** If `Δ a = ∑ i, x i ⊗ y i`, then
`⁅D, D'⁆ a = ∑ i, (D (x i) * D' (y i) - D' (x i) * D (y i))`. -/
theorem lie_apply_of_comul_eq (D D' : lieAlgebra k A) {ι : Type*} (s : Finset ι) (x y : ι → A)
    {a : A} (h : comul (R := k) a = ∑ i ∈ s, x i ⊗ₜ[k] y i) :
    (⁅D, D'⁆ : lieAlgebra k A).1 a =
      ∑ i ∈ s, (D.1 (x i) * D'.1 (y i) - D'.1 (x i) * D.1 (y i)) := by
  rw [LieSubalgebra.coe_bracket, Ring.lie_def, Finset.sum_sub_distrib]
  show (D.1 * D'.1) a - (D'.1 * D.1) a = _
  rw [LinearMap.convMul_apply, LinearMap.convMul_apply, h, map_sum, map_sum, map_sum, map_sum]
  rfl

/-- **A commutative group has an abelian Lie algebra.** When `A` is cocommutative, the bracket
of the Lie algebra is zero. -/
theorem lie_eq_zero_of_isCocomm [IsCocomm k A] (D D' : lieAlgebra k A) : ⁅D, D'⁆ = 0 := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, Ring.lie_def, mul_comm, sub_self]
  rfl

variable (k A) in
/-- The homomorphism `G(k[t]/t²) → G(k)` of the monoids of points of the affine monoid scheme
with coordinate ring `A`, induced by the map `k[t]/t² → k` that sends `t` to `0`. -/
def pointsMap : WithConv (A →ₐ[k] DualNumber k) →* WithConv (A →ₐ[k] k) where
  toFun φ := toConv ((TrivSqZeroExt.fstHom k k k).comp φ.ofConv)
  map_one' := by
    ext a
    simp [AlgHom.convOne_apply]
  map_mul' φ ψ := by
    apply WithConv.ofConv_injective
    exact AlgHom.comp_convMul_distrib _ φ ψ

/-- The image of a point over `k[t]/t²` is its part without `t`. -/
theorem pointsMap_apply (φ : WithConv (A →ₐ[k] DualNumber k)) (a : A) :
    pointsMap k A φ a = (φ a).fst :=
  rfl

/-- **The kernel of `G(k[t]/t²) → G(k)`.** A point `φ` of `G` over `k[t]/t²` lies in the kernel
exactly when `φ a = ε a + t * D a` for an element `D` of the Lie algebra. -/
theorem mem_mker_pointsMap_iff (φ : WithConv (A →ₐ[k] DualNumber k)) :
    φ ∈ MonoidHom.mker (pointsMap k A) ↔
      ∃ D ∈ lieAlgebra k A, ∀ a : A,
        φ a = TrivSqZeroExt.inl (counit a) + TrivSqZeroExt.inr (D a) := by
  rw [MonoidHom.mem_mker]
  constructor
  · intro h
    have hfst : ∀ a : A, (φ a).fst = counit a := fun a => by
      rw [← pointsMap_apply, h, AlgHom.convOne_apply]
      rfl
    refine ⟨toConv ((TrivSqZeroExt.sndHom k k).comp φ.ofConv.toLinearMap), fun a b => ?_,
      fun a => ?_⟩
    · show (φ (a * b)).snd = counit a * (φ b).snd + (φ a).snd * counit b
      rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst]
      simp [mul_comm]
    · show φ a = TrivSqZeroExt.inl (counit a) + TrivSqZeroExt.inr (φ a).snd
      rw [← hfst, TrivSqZeroExt.inl_fst_add_inr_snd_eq]
  · rintro ⟨D, -, h⟩
    ext a
    rw [pointsMap_apply, h, AlgHom.convOne_apply]
    simp

/-- **Each element of the Lie algebra is one point of the kernel.** For `D` in the Lie algebra
there is exactly one point `φ` of `G` over `k[t]/t²` with `φ a = ε a + t * D a`. -/
theorem existsUnique_point_of_mem_lieAlgebra {D : WithConv (A →ₗ[k] k)}
    (hD : D ∈ lieAlgebra k A) :
    ∃! φ : WithConv (A →ₐ[k] DualNumber k), ∀ a : A,
      φ a = TrivSqZeroExt.inl (counit a) + TrivSqZeroExt.inr (D a) := by
  refine ⟨toConv (AlgHom.ofLinearMap
    ((TrivSqZeroExt.inlAlgHom k k k).toLinearMap ∘ₗ counit +
      TrivSqZeroExt.inrHom k k ∘ₗ D.ofConv) ?_ ?_), fun a => rfl, fun ψ hψ => ?_⟩
  · show TrivSqZeroExt.inl (counit (1 : A)) + TrivSqZeroExt.inr (D 1) = (1 : DualNumber k)
    rw [apply_one_eq_zero_of_mem_lieAlgebra hD, Bialgebra.counit_one]
    simp
  · intro a b
    show TrivSqZeroExt.inl (counit (a * b)) + TrivSqZeroExt.inr (D (a * b)) =
      (TrivSqZeroExt.inl (counit a) + TrivSqZeroExt.inr (D a)) *
        (TrivSqZeroExt.inl (counit b) + TrivSqZeroExt.inr (D b) : DualNumber k)
    rw [hD a b, Bialgebra.counit_mul]
    ext <;> simp [mul_comm]
  · apply WithConv.ofConv_injective
    ext a : 1
    exact hψ a

/-- **A representation carries the bracket to the commutator.** Let `g` be a matrix with
entries in `A` with `Δ (g i j) = ∑ l, g i l ⊗ g l j`, a homomorphism from `G` to the `n × n`
matrices. Then `D ↦ (D (g i j))` carries the bracket of the Lie algebra to `X * Y - Y * X`. -/
theorem map_lie_eq_commutator {n : Type*} [Fintype n] (g : Matrix n n A)
    (hg : ∀ i j, comul (R := k) (g i j) = ∑ l, g i l ⊗ₜ[k] g l j) (D D' : lieAlgebra k A) :
    g.map (⁅D, D'⁆ : lieAlgebra k A).1 =
      g.map D.1 * g.map D'.1 - g.map D'.1 * g.map D.1 := by
  ext i j
  rw [Matrix.map_apply, lie_apply_of_comul_eq D D' Finset.univ (fun l => g i l) (fun l => g l j)
    (hg i j), Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_sub_distrib]
  rfl

/-- **A faithful representation embeds the Lie algebra.** When the entries of the matrix `g`
generate the algebra `A`, so that `G` is a closed submonoid of the `n × n` matrices, an element
`D` of the Lie algebra is determined by the matrix `(D (g i j))`. -/
theorem eq_of_map_eq_of_adjoin_eq_top {n : Type*} (g : Matrix n n A)
    (hg : Algebra.adjoin k (Set.range fun p : n × n => g p.1 p.2) = ⊤)
    {D D' : WithConv (A →ₗ[k] k)} (hD : D ∈ lieAlgebra k A) (hD' : D' ∈ lieAlgebra k A)
    (h : g.map D = g.map D') : D = D' := by
  have hE : D - D' ∈ lieAlgebra k A := sub_mem hD hD'
  have h0 : ∀ a : A, (D - D') a = 0 := by
    intro a
    have ha : a ∈ Algebra.adjoin k (Set.range fun p : n × n => g p.1 p.2) := hg ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨p, rfl⟩ := hx
      show D (g p.1 p.2) - D' (g p.1 p.2) = 0
      have := congrFun (congrFun h p.1) p.2
      rw [Matrix.map_apply, Matrix.map_apply] at this
      rw [this, sub_self]
    | algebraMap r => exact apply_algebraMap_eq_zero_of_mem_lieAlgebra hE r
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | mul x y _ _ hx hy => rw [hE x y, hx, hy, mul_zero, zero_mul, add_zero]
  apply WithConv.ofConv_injective
  ext a
  exact sub_eq_zero.mp (h0 a)

/-- **The Lie algebra is a functor.** A homomorphism of bialgebras `f : A → B`, that is a
homomorphism from the group with coordinate ring `B` to the group with coordinate ring `A`,
gives the homomorphism of Lie algebras `D ↦ D ∘ f`. -/
theorem exists_lieHom_of_bialgHom {B : Type*} [CommRing B] [Bialgebra k B] (f : A →ₐc[k] B) :
    ∃ F : lieAlgebra k B →ₗ⁅k⁆ lieAlgebra k A, ∀ (D : lieAlgebra k B) (a : A),
      (F D).1 a = D.1 (f a) := by
  have hmem : ∀ D : lieAlgebra k B,
      toConv (D.1.ofConv ∘ₗ (f : A →ₗc[k] B).toLinearMap) ∈ lieAlgebra k A := by
    intro D a b
    show D.1 (f (a * b)) = counit a * D.1 (f b) + D.1 (f a) * counit b
    rw [map_mul, D.2 (f a) (f b), CoalgHomClass.counit_comp_apply, CoalgHomClass.counit_comp_apply]
  refine ⟨{ toFun := fun D => ⟨_, hmem D⟩
            map_add' := fun D D' => rfl
            map_smul' := fun c D => rfl
            map_lie' := ?_ }, fun D a => rfl⟩
  intro D D'
  apply Subtype.ext
  apply WithConv.ofConv_injective
  show (⁅D.1, D'.1⁆).ofConv ∘ₗ (f : A →ₗc[k] B).toLinearMap = _
  rw [Ring.lie_def]
  show (D.1 * D'.1).ofConv ∘ₗ (f : A →ₗc[k] B).toLinearMap -
    (D'.1 * D.1).ofConv ∘ₗ (f : A →ₗc[k] B).toLinearMap = _
  rw [LinearMap.convMul_comp_coalgHom_distrib, LinearMap.convMul_comp_coalgHom_distrib]
  rfl

end General

section Matrices

variable (n : Type*) [Fintype n] [DecidableEq n] (k : Type*) [CommRing k]

/-- The comultiplication of matrix multiplication on the polynomials in the coordinates
`x i j` of the `n × n` matrices: `x i j ↦ ∑ l, x i l ⊗ x l j`. -/
noncomputable def matrixComul :
    MvPolynomial (n × n) k →ₐ[k] MvPolynomial (n × n) k ⊗[k] MvPolynomial (n × n) k :=
  MvPolynomial.aeval fun p => ∑ l, MvPolynomial.X (p.1, l) ⊗ₜ[k] MvPolynomial.X (l, p.2)

/-- The value of a polynomial in the coordinates of the matrices at the identity matrix. -/
noncomputable def matrixCounit : MvPolynomial (n × n) k →ₐ[k] k :=
  MvPolynomial.aeval fun p => if p.1 = p.2 then 1 else 0

omit [DecidableEq n] in
theorem matrixComul_coassoc :
    (Algebra.TensorProduct.assoc k k k _ _ _).toAlgHom.comp
        ((Algebra.TensorProduct.map (matrixComul n k) (.id k _)).comp (matrixComul n k)) =
      (Algebra.TensorProduct.map (.id k _) (matrixComul n k)).comp (matrixComul n k) := by
  ext p
  simp only [matrixComul, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X, map_sum,
    Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, TensorProduct.sum_tmul,
    TensorProduct.tmul_sum]
  exact Finset.sum_comm

theorem matrixCounit_rTensor :
    (Algebra.TensorProduct.map (matrixCounit n k) (.id k _)).comp (matrixComul n k) =
      ((Algebra.TensorProduct.lid k (MvPolynomial (n × n) k)).symm : _ →ₐ[k] _) := by
  ext p
  simp only [matrixComul, matrixCounit, AlgHom.coe_comp, Function.comp_apply,
    MvPolynomial.aeval_X, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq]
  rw [Finset.sum_eq_single p.1]
  · simp
  · intro l _ hl
    simp [Ne.symm hl]
  · simp

theorem matrixCounit_lTensor :
    (Algebra.TensorProduct.map (.id k _) (matrixCounit n k)).comp (matrixComul n k) =
      ((Algebra.TensorProduct.rid k k (MvPolynomial (n × n) k)).symm : _ →ₐ[k] _) := by
  ext p
  simp only [matrixComul, matrixCounit, AlgHom.coe_comp, Function.comp_apply,
    MvPolynomial.aeval_X, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq]
  rw [Finset.sum_eq_single p.2]
  · simp
  · intro l _ hl
    simp [hl]
  · simp

/-- The coordinate ring `k[x i j]` of the monoid scheme of `n × n` matrices: the ring of
polynomials in the coordinates `x i j`, under a name of its own, since its comultiplication is
that of the multiplication of matrices and not that of a monoid algebra. -/
def MatrixCoordinateRing (n k : Type*) [CommRing k] : Type _ :=
  MvPolynomial (n × n) k

/-- The ring structure of the ring of polynomials in the coordinates of the matrices. -/
@[reducible]
noncomputable def matrixCommRing : CommRing (MatrixCoordinateRing n k) :=
  inferInstanceAs (CommRing (MvPolynomial (n × n) k))

attribute [local instance] matrixCommRing

/-- The coordinate ring `k[x i j]` of the monoid scheme of `n × n` matrices as a bialgebra, with
`Δ (x i j) = ∑ l, x i l ⊗ x l j`, the multiplication of matrices, and `ε (x i j) = 1` for `i = j`
and `0` otherwise, the identity matrix. -/
@[reducible]
noncomputable def matrixBialgebra : Bialgebra k (MatrixCoordinateRing n k) :=
  letI : Algebra k (MatrixCoordinateRing n k) :=
    inferInstanceAs (Algebra k (MvPolynomial (n × n) k))
  Bialgebra.ofAlgHom (A := MatrixCoordinateRing n k) (matrixComul n k) (matrixCounit n k)
    (matrixComul_coassoc n k) (matrixCounit_rTensor n k) (matrixCounit_lTensor n k)

attribute [local instance] matrixBialgebra

variable {n k}

/-- The coordinate `x i j` of the monoid scheme of `n × n` matrices. -/
noncomputable def coord (i j : n) : MatrixCoordinateRing n k :=
  (MvPolynomial.X (i, j) : MvPolynomial (n × n) k)

/-- The comultiplication of a coordinate of the matrices. -/
theorem comul_coord (i j : n) :
    comul (R := k) (coord i j : MatrixCoordinateRing n k) = ∑ l, coord i l ⊗ₜ[k] coord l j :=
  MvPolynomial.aeval_X _ _

/-- The counit of a coordinate of the matrices. -/
theorem counit_coord (i j : n) :
    counit (R := k) (coord i j : MatrixCoordinateRing n k) = if i = j then 1 else 0 :=
  MvPolynomial.aeval_X _ _

/-- The coordinates generate the coordinate ring of the matrices. -/
theorem adjoin_range_coord :
    Algebra.adjoin k (Set.range fun p : n × n => (coord p.1 p.2 : MatrixCoordinateRing n k)) =
      ⊤ :=
  MvPolynomial.adjoin_range_X

/-- The derivative with respect to the coordinate `x i j` at the identity matrix, a linear form
on the coordinate ring of the matrices. -/
noncomputable def coordDerivation (p : n × n) : WithConv (MatrixCoordinateRing n k →ₗ[k] k) :=
  toConv ((matrixCounit n k).toLinearMap ∘ₗ
    (MvPolynomial.pderiv p : Derivation k (MvPolynomial (n × n) k) _).toLinearMap)

omit [Fintype n] in
/-- The value at the identity matrix of a derivative of a product. -/
theorem matrixCounit_pderiv_mul (p : n × n) (a b : MvPolynomial (n × n) k) :
    matrixCounit n k (MvPolynomial.pderiv p (a * b)) =
      matrixCounit n k a * matrixCounit n k (MvPolynomial.pderiv p b) +
        matrixCounit n k (MvPolynomial.pderiv p a) * matrixCounit n k b := by
  rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
  ring

omit [Fintype n] in
/-- The value at the identity matrix of a derivative of a coordinate. -/
theorem matrixCounit_pderiv_X (p q : n × n) :
    matrixCounit n k (MvPolynomial.pderiv p (MvPolynomial.X q)) = if p = q then 1 else 0 := by
  rw [MvPolynomial.pderiv_X]
  by_cases h : p = q
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- The derivative with respect to a coordinate at the identity matrix lies in the Lie algebra
of the matrices. -/
theorem coordDerivation_mem_lieAlgebra (p : n × n) :
    coordDerivation p ∈ lieAlgebra k (MatrixCoordinateRing n k) :=
  fun a b => matrixCounit_pderiv_mul p a b

/-- The derivative with respect to a coordinate at the identity matrix, on the coordinates. -/
theorem coordDerivation_coord (p : n × n) (i j : n) :
    coordDerivation (k := k) p (coord i j) = if p = (i, j) then 1 else 0 :=
  matrixCounit_pderiv_X p (i, j)

/-- The value on a coordinate of the combination of the derivatives at the identity matrix with
the entries of a matrix as coefficients. -/
theorem sum_smul_coordDerivation_coord (M : Matrix n n k) (i j : n) :
    (∑ p : n × n, M p.1 p.2 • coordDerivation p) (coord i j) = M i j := by
  show (∑ p : n × n, M p.1 p.2 • coordDerivation p).ofConv (coord i j) = M i j
  rw [WithConv.ofConv_sum, LinearMap.sum_apply, Finset.sum_eq_single (i, j)]
  · show M i j * coordDerivation (i, j) (coord i j) = M i j
    rw [coordDerivation_coord, if_pos rfl, mul_one]
  · intro p _ hp
    show M p.1 p.2 * coordDerivation p (coord i j) = 0
    rw [coordDerivation_coord, if_neg hp, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The Lie algebra of the matrices: the underlying set.** For the monoid scheme of `n × n`
matrices, each matrix `M` over `k` is the matrix `(D (x i j))` of exactly one element `D` of the
Lie algebra. -/
theorem existsUnique_mem_lieAlgebra_matrix (M : Matrix n n k) :
    ∃! D : WithConv (MatrixCoordinateRing n k →ₗ[k] k),
      D ∈ lieAlgebra k (MatrixCoordinateRing n k) ∧ ∀ i j, D (coord i j) = M i j := by
  have hmem : ∑ p : n × n, M p.1 p.2 • coordDerivation p ∈
      lieAlgebra k (MatrixCoordinateRing n k) :=
    sum_mem fun p _ => (lieAlgebra k _).smul_mem _ (coordDerivation_mem_lieAlgebra p)
  refine ⟨_, ⟨hmem, sum_smul_coordDerivation_coord M⟩, fun D' hD' => ?_⟩
  refine eq_of_map_eq_of_adjoin_eq_top (Matrix.of fun i j => coord i j) adjoin_range_coord
    hD'.1 hmem ?_
  ext i j
  rw [Matrix.map_apply, Matrix.map_apply, Matrix.of_apply, hD'.2,
    sum_smul_coordDerivation_coord]

/-- **The Lie algebra of the matrices: the bracket.** For the monoid scheme of `n × n` matrices,
the matrix `(⁅D, D'⁆ (x i j))` is the commutator of the matrices `(D (x i j))` and
`(D' (x i j))`. -/
theorem lie_apply_coord (D D' : lieAlgebra k (MatrixCoordinateRing n k)) (i j : n) :
    (⁅D, D'⁆ : lieAlgebra k (MatrixCoordinateRing n k)).1 (coord i j) =
      ∑ l, (D.1 (coord i l) * D'.1 (coord l j) - D'.1 (coord i l) * D.1 (coord l j)) :=
  lie_apply_of_comul_eq D D' Finset.univ (fun l => coord i l) (fun l => coord l j)
    (comul_coord i j)

/-- **The Lie algebra of the matrices is not abelian.** For the monoid scheme of `2 × 2`
matrices over a nonzero ring, there are two elements of the Lie algebra with nonzero bracket. -/
theorem exists_lie_ne_zero (k : Type*) [CommRing k] [Nontrivial k] :
    ∃ D D' : lieAlgebra k (MatrixCoordinateRing (Fin 2) k), ⁅D, D'⁆ ≠ 0 := by
  refine ⟨⟨_, coordDerivation_mem_lieAlgebra (0, 1)⟩, ⟨_, coordDerivation_mem_lieAlgebra (1, 0)⟩,
    fun h => ?_⟩
  have h1 := lie_apply_coord (k := k) ⟨_, coordDerivation_mem_lieAlgebra (0, 1)⟩
    ⟨_, coordDerivation_mem_lieAlgebra (1, 0)⟩ (0 : Fin 2) 0
  rw [h] at h1
  simp only [coordDerivation_coord, Fin.sum_univ_two] at h1
  simp at h1

end Matrices

section MatrixGroup

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

attribute [local instance] matrixCommRing matrixBialgebra

/-- **The Lie algebra of the group of the invertible complex matrices.** The Lie algebra of the
matrix group `GL n ℂ`, in the sense of `LinearAlgebraicGroup.lieAlgebra`, consists of the
matrices `(D (x i j))` for `D` in the Lie algebra of the monoid scheme of `n × n` matrices over
`ℂ`, in which `GL n` is open; by `lie_apply_coord` the brackets agree. -/
theorem mem_lieAlgebra_top_iff (M : Matrix n n ℂ) :
    M ∈ LinearAlgebraicGroup.lieAlgebra (⊤ : Subgroup (GL n ℂ)) ↔
      ∃ D ∈ lieAlgebra ℂ (MatrixCoordinateRing n ℂ), ∀ i j, D (coord i j) = M i j := by
  constructor
  · intro _
    obtain ⟨D, hD, -⟩ := existsUnique_mem_lieAlgebra_matrix M
    exact ⟨D, hD.1, hD.2⟩
  · intro _
    refine LieSubalgebra.subset_lieSpan fun t => ?_
    obtain ⟨g, hg⟩ := Matrix.isUnit_exp (t • M)
    exact ⟨g, Subgroup.mem_top g, hg⟩

end MatrixGroup

section RealPoints

open scoped Matrix.Norms.L2Operator

variable {A : Type*} [CommRing A] [Bialgebra ℝ A]

/-- The derivation `a ↦ ∑ a₁ * D a₂` of the coordinate ring that an element `D` of the Lie algebra
gives, an invariant vector field. -/
noncomputable def invariantField (D : A →ₗ[ℝ] ℝ) : A →ₗ[ℝ] A :=
  (TensorProduct.rid ℝ A).toLinearMap ∘ₗ LinearMap.lTensor A D ∘ₗ comul

/-- The value of an invariant vector field at the unit. -/
theorem counit_invariantField (D : A →ₗ[ℝ] ℝ) (a : A) :
    counit (R := ℝ) (invariantField D a) = D a := by
  have h : ∀ x : A ⊗[ℝ] A, counit (R := ℝ) (TensorProduct.rid ℝ A (LinearMap.lTensor A D x)) =
      D (TensorProduct.lid ℝ A (LinearMap.rTensor A (counit (R := ℝ)) x)) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [mul_comm]
    | add x y hx hy => simp only [map_add, hx, hy]
  refine (h (comul a)).trans ?_
  rw [rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]

/-- An element of the Lie algebra gives a derivation. -/
theorem invariantField_mul {D : WithConv (A →ₗ[ℝ] ℝ)} (hD : D ∈ lieAlgebra ℝ A) (a b : A) :
    invariantField D.ofConv (a * b) =
      a * invariantField D.ofConv b + invariantField D.ofConv a * b := by
  have hD' : ∀ a b : A, D.ofConv (a * b) = counit a * D.ofConv b + D.ofConv a * counit b := hD
  have h : ∀ x y : A ⊗[ℝ] A, TensorProduct.rid ℝ A (LinearMap.lTensor A D.ofConv (x * y)) =
      TensorProduct.rid ℝ A (LinearMap.lTensor A (counit (R := ℝ)) x) *
          TensorProduct.rid ℝ A (LinearMap.lTensor A D.ofConv y) +
        TensorProduct.rid ℝ A (LinearMap.lTensor A D.ofConv x) *
          TensorProduct.rid ℝ A (LinearMap.lTensor A (counit (R := ℝ)) y) := fun x y => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]; ring
    | tmul a₁ a₂ =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y₁ y₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]; ring
      | tmul b₁ b₂ =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul,
          TensorProduct.rid_tmul, hD', add_smul, smul_mul_smul_comm]
  have h1 : ∀ a : A, TensorProduct.rid ℝ A (LinearMap.lTensor A (counit (R := ℝ)) (comul a)) = a :=
    fun a => by rw [lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]
  have h2 := h (comul a) (comul b)
  rw [← Bialgebra.comul_mul, h1, h1] at h2
  exact h2

variable {n : Type*} [Fintype n] [DecidableEq n]

open MvPolynomial in
/-- **The Lie algebra of a group of real matrices.**  Let `A` be the coordinate ring of a closed
submonoid scheme of the `n × n` matrices over `ℝ`, with coordinates `g i j`, and let `G` be its
monoid of real points. The matrices `X` with `exp (t X)` in `G` for all real `t`, the Lie algebra
`Gauge.lieAlgebra G` of the matrix group, are the matrices `(D (g i j))` for `D` in the Lie algebra
of the scheme. -/
theorem mem_gauge_lieAlgebra_iff (g : Matrix n n A)
    (hg : ∀ i j, comul (R := ℝ) (g i j) = ∑ l, g i l ⊗ₜ[ℝ] g l j)
    (hε : g.map (counit (R := ℝ)) = 1)
    (hA : Algebra.adjoin ℝ (Set.range fun p : n × n => g p.1 p.2) = ⊤)
    (G : Submonoid (Matrix n n ℝ)) (hG : ∀ M, M ∈ G ↔ ∃ φ : A →ₐ[ℝ] ℝ, g.map φ = M)
    (X : Matrix n n ℝ) :
    X ∈ Gauge.lieAlgebra G ↔ ∃ D ∈ lieAlgebra ℝ A, g.map D = X := by
  constructor
  · intro hX
    choose φ hφ using fun t : ℝ => (hG _).1 (hX t)
    have hφ' : ∀ t i j, φ t (g i j) = NormedSpace.exp (t • X) i j := fun t i j =>
      congrFun (congrFun (hφ t) i) j
    have h0 : ∀ a, φ 0 a = counit a := fun a =>
      DFunLike.congr_fun (AlgHom.ext_of_adjoin_eq_top hA
        (φ₂ := Bialgebra.counitAlgHom ℝ A) fun x ⟨p, hp⟩ => by
          subst hp
          refine (hφ' 0 p.1 p.2).trans ?_
          rw [zero_smul, NormedSpace.exp_zero]
          exact (congrFun (congrFun hε p.1) p.2).symm) a
    have hX' : ∀ i j, HasDerivAt (fun t => φ t (g i j)) (X i j) 0 := fun i j => by
      have h := hasDerivAt_exp_smul_const X (0 : ℝ)
      rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
      simp only [hφ']
      exact (LinearMap.toContinuousLinearMap
        (Matrix.entryLinearMap ℝ ℝ i j)).hasFDerivAt.comp_hasDerivAt _ h
    have hd : ∀ a, DifferentiableAt ℝ (fun t => φ t a) 0 := fun a => by
      have ha : a ∈ Algebra.adjoin ℝ (Set.range fun p : n × n => g p.1 p.2) := hA ▸ Algebra.mem_top
      induction ha using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨p, rfl⟩ := hx
        exact (hX' p.1 p.2).differentiableAt
      | algebraMap r => simp only [AlgHom.commutes]; exact differentiableAt_const _
      | add x y _ _ hx hy => simp only [map_add]; exact hx.add hy
      | mul x y _ _ hx hy => simp only [map_mul]; exact hx.mul hy
    refine ⟨toConv
      { toFun := fun a => deriv (fun t => φ t a) 0
        map_add' := fun a b => by simp only [map_add]; exact deriv_add (hd a) (hd b)
        map_smul' := fun c a => by
          simp only [map_smul, RingHom.id_apply]; exact deriv_const_smul c (hd a) }, ?_, ?_⟩
    · intro a b
      show deriv (fun t => φ t (a * b)) 0 =
        counit a * deriv (fun t => φ t b) 0 + deriv (fun t => φ t a) 0 * counit b
      simp only [map_mul]
      rw [deriv_fun_mul (hd a) (hd b), h0, h0, add_comm]
    · ext i j
      exact (hX' i j).deriv
  · rintro ⟨D, hD, rfl⟩ t
    let π : MvPolynomial (n × n) ℝ →ₐ[ℝ] A := aeval fun p => g p.1 p.2
    let E : ℝ → MvPolynomial (n × n) ℝ →ₐ[ℝ] ℝ := fun s =>
      aeval fun p => NormedSpace.exp (s • g.map D) p.1 p.2
    have hπ : Function.Surjective π := by
      rw [← AlgHom.range_eq_top, ← hA]
      exact (Algebra.adjoin_range_eq_range_aeval ℝ _).symm
    have hE0 : ∀ p, E 0 p = counit (π p) := fun p => by
      refine DFunLike.congr_fun (f := E 0) (g := (Bialgebra.counitAlgHom ℝ A).comp π)
        (MvPolynomial.algHom_ext fun i => ?_) p
      simp only [E, π, aeval_X, zero_smul, NormedSpace.exp_zero, AlgHom.comp_apply]
      exact (congrFun (congrFun hε i.1) i.2).symm
    have hL : ∀ p, ∃ q, π q = invariantField D.ofConv (π p) ∧
        ∀ s, HasDerivAt (fun s => E s p) (E s q) s := fun p => by
      induction p using MvPolynomial.induction_on with
      | C c =>
        refine ⟨0, ?_, fun s => ?_⟩
        · have h := invariantField_mul hD 1 1
          rw [mul_one, one_mul, mul_one] at h
          rw [map_zero, show π (C c) = c • (1 : A) from (aeval_C _ c).trans
            (Algebra.algebraMap_eq_smul_one c), map_smul, left_eq_add.1 h, smul_zero]
        · rw [map_zero, show (fun s => E s (C c)) = fun _ => algebraMap ℝ ℝ c from
            funext fun s => aeval_C _ c]
          exact hasDerivAt_const s _
      | add p q hp hq =>
        obtain ⟨p', hp1, hp2⟩ := hp
        obtain ⟨q', hq1, hq2⟩ := hq
        refine ⟨p' + q', by simp only [map_add, hp1, hq1], fun s => ?_⟩
        simp only [map_add]
        exact (hp2 s).add (hq2 s)
      | mul_X p i hp =>
        obtain ⟨p', hp1, hp2⟩ := hp
        refine ⟨p' * X i + p * ∑ l, X (i.1, l) * C (D (g l i.2)), ?_, fun s => ?_⟩
        · have hi : invariantField D.ofConv (g i.1 i.2) =
              ∑ l, g i.1 l * algebraMap ℝ A (D (g l i.2)) := by
            rw [invariantField, LinearMap.comp_apply, LinearMap.comp_apply, hg, map_sum, map_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul,
              Algebra.smul_def, mul_comm]
          simp only [map_add, map_mul, map_sum, hp1]
          simp only [π, aeval_X, aeval_C]
          rw [invariantField_mul hD, hi, add_comm]
        · have hs : HasDerivAt (fun s => E s (X i))
              (E s (∑ l, X (i.1, l) * C (D (g l i.2)))) s := by
            have h := (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i.1 i.2)
              ).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const (g.map D) s)
            simp only [E, aeval_X, map_sum, map_mul, aeval_C]
            exact h
          simp only [map_add, map_mul]
          exact (hp2 s).mul hs
    choose L hL1 hL2 using hL
    have hker : ∀ p, π p = 0 → E t p = 0 := fun p hp => by
      have han : AnalyticOnNhd ℝ (fun s => E s p) Set.univ :=
        AnalyticOnNhd.aeval_mvPolynomial (fun i s _ => by
          have h1 : AnalyticAt ℝ (fun s : ℝ => NormedSpace.exp (s • g.map D)) s :=
            AnalyticAt.fun_comp (f := fun s : ℝ => s • g.map D)
              (NormedSpace.exp_analytic (𝕂 := ℝ) (s • g.map D))
              (analyticAt_id.smul analyticAt_const)
          exact ((LinearMap.toContinuousLinearMap
            (Matrix.entryLinearMap ℝ ℝ i.1 i.2)).analyticAt _).comp h1) p
      have hit : ∀ k, iteratedDeriv k (fun s => E s p) = fun s => E s (L^[k] p) := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
          exact funext fun s => (hL2 _ s).deriv
      have hLk : ∀ k, π (L^[k] p) = 0 := fun k => by
        induction k with
        | zero => exact hp
        | succ k ih => rw [Function.iterate_succ_apply', hL1, ih, map_zero]
      have h0 : (fun s => E s p) =ᶠ[nhds 0] 0 := by
        have h := (han 0 (Set.mem_univ 0)).hasFPowerSeriesAt
        have hz : (fun k => iteratedDeriv k (fun s => E s p) 0 / (k.factorial : ℝ)) = 0 :=
          funext fun k => by
            rw [hit]
            dsimp only
            rw [hE0, hLk, map_zero, zero_div]
            rfl
        have hz' : FormalMultilinearSeries.ofScalars ℝ (0 : ℕ → ℝ) = 0 :=
          (FormalMultilinearSeries.ofScalars_series_eq_zero ℝ).2 rfl
        rw [hz, hz'] at h
        exact h.eventually_eq_zero
      exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ 0) h0 (Set.mem_univ t)
    refine (hG _).2 ⟨(Ideal.Quotient.liftₐ (RingHom.ker π) (E t) hker).comp
      (Ideal.quotientKerAlgEquivOfSurjective hπ).symm.toAlgHom, ?_⟩
    ext i j
    have hij : (Ideal.quotientKerAlgEquivOfSurjective hπ).symm (g i j) =
        Ideal.Quotient.mk (RingHom.ker π) (X (i, j)) := by
      rw [AlgEquiv.symm_apply_eq]
      exact (aeval_X (fun p : n × n => g p.1 p.2) (i, j)).symm
    show Ideal.Quotient.liftₐ (RingHom.ker π) (E t) hker
      ((Ideal.quotientKerAlgEquivOfSurjective hπ).symm (g i j)) = _
    rw [hij]
    exact aeval_X _ (i, j)

end RealPoints

section Multiplicative

open LaurentPolynomial

variable {k : Type*} [CommRing k]

/-- **The differential of a character of the multiplicative group.** For the multiplicative
group `GL₁`, with coordinate ring the Laurent polynomials `k[T, T⁻¹]`, an element `D` of the Lie
algebra takes the value `n * D T` at the character `T ^ n`. -/
theorem apply_T_of_mem_lieAlgebra {D : WithConv (k[T;T⁻¹] →ₗ[k] k)}
    (hD : D ∈ lieAlgebra k k[T;T⁻¹]) (n : ℤ) : D (T n) = n * D (T 1) := by
  have hadd : ∀ a b : ℤ, D (T (a + b)) = D (T a) + D (T b) := by
    intro a b
    rw [T_add, hD, counit_T, counit_T, one_mul, mul_one, add_comm]
  have h := map_zsmul (AddMonoidHom.mk' (fun n : ℤ => D (T n)) hadd) n 1
  simpa using h

/-- The linear form `f ↦ c * f'(1)` on the Laurent polynomials. -/
noncomputable def laurentDerivation (c : k) : WithConv (k[T;T⁻¹] →ₗ[k] k) :=
  toConv (Finsupp.linearCombination k (fun n : ℤ => (n : k) * c) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap)

/-- The linear form `f ↦ c * f'(1)` on a monomial. -/
theorem laurentDerivation_C_mul_T (c a : k) (n : ℤ) :
    laurentDerivation c (C a * T n) = a * (n * c) := by
  rw [← single_eq_C_mul_T]
  show Finsupp.linearCombination k (fun n : ℤ => (n : k) * c) (Finsupp.single n a) = _
  rw [Finsupp.linearCombination_single, smul_eq_mul]

/-- The counit of the Laurent polynomials on a monomial. -/
theorem counit_C_mul_T (a : k) (n : ℤ) : counit (R := k) (C a * T n : k[T;T⁻¹]) = a := by
  rw [← smul_eq_C_mul, map_smul, counit_T, smul_eq_mul, mul_one]

/-- The linear form `f ↦ c * f'(1)` lies in the Lie algebra of the multiplicative group. -/
theorem laurentDerivation_mem_lieAlgebra (c : k) :
    laurentDerivation c ∈ lieAlgebra k k[T;T⁻¹] := by
  intro f g
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_mul, map_add, hp, hq, map_add, map_add]; ring
  | C_mul_T m a =>
    induction g using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add, map_add]; ring
    | C_mul_T n b =>
      have h : C a * T m * (C b * T n) = C (a * b) * T (m + n) := by
        rw [T_add, map_mul]
        ring
      rw [h, laurentDerivation_C_mul_T, laurentDerivation_C_mul_T, laurentDerivation_C_mul_T,
        counit_C_mul_T, counit_C_mul_T]
      push_cast
      ring

/-- **The Lie algebra of the multiplicative group.** For the multiplicative group `GL₁`, with
coordinate ring the Laurent polynomials `k[T, T⁻¹]`, each `c` in `k` is the value `D T` of
exactly one element `D` of the Lie algebra: the kernel of `GL₁(k[t]/t²) → GL₁(k)` consists of
the `1 + t * c`. -/
theorem existsUnique_mem_lieAlgebra_laurentPolynomial (c : k) :
    ∃! D : WithConv (k[T;T⁻¹] →ₗ[k] k), D ∈ lieAlgebra k k[T;T⁻¹] ∧ D (T 1) = c := by
  refine ⟨laurentDerivation c, ⟨laurentDerivation_mem_lieAlgebra c, ?_⟩, fun D hD => ?_⟩
  · have h := laurentDerivation_C_mul_T c 1 1
    rwa [map_one, one_mul, one_mul, Int.cast_one, one_mul] at h
  · apply WithConv.ofConv_injective
    refine LinearMap.ext fun f => ?_
    induction f using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | C_mul_T n a =>
      show D (C a * T n) = laurentDerivation c (C a * T n)
      rw [laurentDerivation_C_mul_T, ← smul_eq_C_mul, map_smul, apply_T_of_mem_lieAlgebra hD.1,
        hD.2, smul_eq_mul]

open scoped Matrix.Norms.L2Operator in
/-- **A torus of real matrices.** The matrices `diag (x, x⁻¹)` are the real points of the
multiplicative group with the coordinates `T` and `T⁻¹`, and both descriptions of its Lie algebra
give the matrices `diag (c, -c)`. -/
theorem mem_gauge_lieAlgebra_torus_iff (G : Submonoid (Matrix (Fin 2) (Fin 2) ℝ))
    (hG : ∀ M, M ∈ G ↔ ∃ x : ℝˣ, !![(x : ℝ), 0; 0, (x⁻¹ : ℝˣ)] = M)
    (X : Matrix (Fin 2) (Fin 2) ℝ) :
    X ∈ Gauge.lieAlgebra G ↔ ∃ c : ℝ, !![c, 0; 0, -c] = X := by
  have hT : ∀ φ : ℝ[T;T⁻¹] →ₐ[ℝ] ℝ, φ (T 1) * φ (T (-1)) = 1 := fun φ => by
    rw [← map_mul, ← T_add, add_neg_cancel, T_zero, map_one]
  rw [mem_gauge_lieAlgebra_iff (A := ℝ[T;T⁻¹]) !![T 1, 0; 0, T (-1)] ?_ ?_ ?_ G ?_]
  · constructor
    · rintro ⟨D, hD, rfl⟩
      refine ⟨D (T 1), ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [apply_T_of_mem_lieAlgebra hD (-1)]
    · rintro ⟨c, rfl⟩
      obtain ⟨D, ⟨hD, rfl⟩, -⟩ := existsUnique_mem_lieAlgebra_laurentPolynomial c
      refine ⟨D, hD, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [apply_T_of_mem_lieAlgebra hD (-1)]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [eq_top_iff]
    intro f _
    have hm : ∀ m : ℤ, (T m : ℝ[T;T⁻¹]) ∈ Algebra.adjoin ℝ (Set.range fun p : Fin 2 × Fin 2 =>
        (!![T 1, 0; 0, T (-1)] : Matrix (Fin 2) (Fin 2) ℝ[T;T⁻¹]) p.1 p.2) := fun m => by
      induction m using Int.induction_on with
      | zero => exact one_mem _
      | succ m ih => rw [T_add]; exact mul_mem ih (Algebra.subset_adjoin ⟨(0, 0), rfl⟩)
      | pred m ih =>
        rw [sub_eq_add_neg, T_add]
        exact mul_mem ih (Algebra.subset_adjoin ⟨(1, 1), rfl⟩)
    induction f using LaurentPolynomial.induction_on' with
    | add p q hp hq => exact add_mem (hp trivial) (hq trivial)
    | C_mul_T m a => rw [← smul_eq_C_mul]; exact Subalgebra.smul_mem _ (hm m) a
  · intro M
    rw [hG]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨φ, hφ⟩ : ∃ φ : ℝ[T;T⁻¹] →ₐ[ℝ] ℝ, ∀ m : ℤ, φ (T m) = (x ^ m : ℝˣ) :=
        ⟨AlgHom.mk (eval₂ (RingHom.id ℝ) x) fun r => eval₂_C _ x r, eval₂_T _ x⟩
      refine ⟨φ, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hφ]
    · rintro ⟨φ, rfl⟩
      refine ⟨⟨φ (T 1), φ (T (-1)), hT φ, by rw [mul_comm, hT]⟩, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp

end Multiplicative

end AffineGroup
