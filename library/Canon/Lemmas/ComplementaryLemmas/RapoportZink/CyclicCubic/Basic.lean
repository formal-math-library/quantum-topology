import Mathlib.Algebra.Module.TransferInstance
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta

/-!
# An order in a cyclic algebra of degree three

For a commutative ring `O` let `O[θ]` be the ring of integers of the cyclic cubic field inside the
`7`-th cyclotomic field, with coefficients in `O`, and `σ` its automorphism `θ ↦ θ² - 2` of order
`3`. The order `O[θ] ⊕ O[θ] Π ⊕ O[θ] Π²` has the relations `Π³ = 2` and `Π x = σ(x) Π`. For
`O = ℤ_2` it is the maximal order of a division algebra.
-/

open Polynomial

noncomputable section

namespace ComplementaryLemmas.CyclicCubic

variable (O : Type*) [CommRing O]

/-- The polynomial `X³ + X² - 2X - 1`, whose complex roots are `2 cos (2πj/7)`. -/
def cubic : O[X] := X ^ 3 + X ^ 2 - 2 * X - 1

/-- The cubic ring `O[θ]` with `θ³ + θ² - 2θ - 1 = 0`. -/
abbrev CubicRing := AdjoinRoot (cubic O)

/-- The generator `θ` of `O[θ]`. -/
abbrev theta : CubicRing O := AdjoinRoot.root (cubic O)

variable {O}

theorem monic_cubic : (cubic O).Monic := by
  unfold cubic
  monicity!

theorem natDegree_cubic [Nontrivial O] : (cubic O).natDegree = 3 := by
  unfold cubic
  compute_degree!

instance : Module.Free O (CubicRing O) := monic_cubic.free_adjoinRoot
instance : Module.Finite O (CubicRing O) := monic_cubic.finite_adjoinRoot

/-- Every element of `O[θ]` is `p θ² + q θ + r`. -/
theorem exists_eq_quadratic [Nontrivial O] (z : CubicRing O) : ∃ p q r : O,
    z = algebraMap O _ p * theta O ^ 2 + algebraMap O _ q * theta O + algebraMap O _ r := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective z
  have h := AdjoinRoot.mk_leftInverse monic_cubic (AdjoinRoot.mk (cubic O) f)
  have hd : (f %ₘ cubic O).degree ≤ 2 := Order.lt_succ_iff.1
    ((degree_modByMonic_lt f monic_cubic).trans_eq (by
      rw [degree_eq_natDegree monic_cubic.ne_zero, natDegree_cubic]
      rfl))
  rw [AdjoinRoot.modByMonicHom_mk, eq_quadratic_of_degree_le_two hd] at h
  rw [map_add, map_add, map_mul, map_mul, map_pow] at h
  exact ⟨_, _, _, h.symm⟩

theorem theta_eq : theta O ^ 3 + theta O ^ 2 - 2 * theta O - 1 = 0 := by
  have h := AdjoinRoot.eval₂_root (cubic O)
  rwa [cubic, eval₂_sub, eval₂_sub, eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_X_pow, eval₂_X,
    eval₂_ofNat, eval₂_one] at h

/-- An element `t` of an `O`-algebra with `t³ + t² - 2t - 1 = 0` gives a homomorphism from
`O[θ]`. -/
def evalAt {A : Type*} [CommRing A] [Algebra O A] (t : A) (ht : t ^ 3 + t ^ 2 - 2 * t - 1 = 0) :
    CubicRing O →ₐ[O] A :=
  AdjoinRoot.liftAlgHom (cubic O) (Algebra.ofId O A) t (by
    rwa [cubic, eval₂_sub, eval₂_sub, eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_X_pow, eval₂_X,
      eval₂_ofNat, eval₂_one])

@[simp]
theorem evalAt_theta {A : Type*} [CommRing A] [Algebra O A] (t : A)
    (ht : t ^ 3 + t ^ 2 - 2 * t - 1 = 0) : evalAt t ht (theta O) = t :=
  AdjoinRoot.liftAlgHom_root ..

/-- The automorphism `θ ↦ θ² - 2` of `O[θ]`. -/
def rotate : CubicRing O →ₐ[O] CubicRing O :=
  evalAt (theta O ^ 2 - 2) (by
    linear_combination (theta O ^ 3 - theta O ^ 2 - 2 * theta O + 1) * theta_eq (O := O))

theorem rotate_theta : rotate (theta O) = theta O ^ 2 - 2 := evalAt_theta ..

theorem rotate_rotate_rotate (x : CubicRing O) : rotate (rotate (rotate x)) = x := by
  have h : (rotate.comp (rotate.comp rotate) : CubicRing O →ₐ[O] CubicRing O) = AlgHom.id O _ := by
    refine AdjoinRoot.algHom_ext ?_
    simp only [AlgHom.comp_apply, rotate_theta, map_sub, map_pow, map_ofNat, AlgHom.id_apply]
    linear_combination (theta O ^ 5 - theta O ^ 4 - 5 * theta O ^ 3 + 4 * theta O ^ 2 +
      5 * theta O - 2) * theta_eq (O := O)
  exact DFunLike.congr_fun h x

variable (O) in
/-- The algebra `O[θ] ⊕ O[θ] Π ⊕ O[θ] Π²` with `Π³ = 2` and `Π x = σ(x) Π`, where `σ` is the
automorphism `rotate`. -/
@[ext]
structure CyclicOrder where
  /-- The coefficient of `1`. -/
  a : CubicRing O
  /-- The coefficient of `Π`. -/
  b : CubicRing O
  /-- The coefficient of `Π²`. -/
  c : CubicRing O

namespace CyclicOrder

variable (O) in
/-- The three coefficients of an element. -/
def coeffs : CyclicOrder O ≃ CubicRing O × CubicRing O × CubicRing O where
  toFun x := (x.a, x.b, x.c)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩

instance : AddCommGroup (CyclicOrder O) := (coeffs O).addCommGroup

instance : Module O (CyclicOrder O) := (coeffs O).module O

instance : Module.Free O (CyclicOrder O) :=
  Module.Free.of_equiv ((coeffs O).linearEquiv O).symm

instance : Module.Finite O (CyclicOrder O) :=
  Module.Finite.equiv ((coeffs O).linearEquiv O).symm

instance : Mul (CyclicOrder O) where
  mul x y := ⟨x.a * y.a + 2 * (x.b * rotate y.c + x.c * rotate (rotate y.b)),
    x.a * y.b + x.b * rotate y.a + 2 * (x.c * rotate (rotate y.c)),
    x.a * y.c + x.b * rotate y.b + x.c * rotate (rotate y.a)⟩

instance : One (CyclicOrder O) := ⟨⟨1, 0, 0⟩⟩

@[simp] theorem add_a (x y : CyclicOrder O) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : CyclicOrder O) : (x + y).b = x.b + y.b := rfl
@[simp] theorem add_c (x y : CyclicOrder O) : (x + y).c = x.c + y.c := rfl
@[simp] theorem zero_a : (0 : CyclicOrder O).a = 0 := rfl
@[simp] theorem zero_b : (0 : CyclicOrder O).b = 0 := rfl
@[simp] theorem zero_c : (0 : CyclicOrder O).c = 0 := rfl
@[simp] theorem one_a : (1 : CyclicOrder O).a = 1 := rfl
@[simp] theorem one_b : (1 : CyclicOrder O).b = 0 := rfl
@[simp] theorem one_c : (1 : CyclicOrder O).c = 0 := rfl
@[simp] theorem smul_a (r : O) (x : CyclicOrder O) : (r • x).a = r • x.a := rfl
@[simp] theorem smul_b (r : O) (x : CyclicOrder O) : (r • x).b = r • x.b := rfl
@[simp] theorem smul_c (r : O) (x : CyclicOrder O) : (r • x).c = r • x.c := rfl
@[simp] theorem mul_a (x y : CyclicOrder O) : (x * y).a =
    x.a * y.a + 2 * (x.b * rotate y.c + x.c * rotate (rotate y.b)) := rfl
@[simp] theorem mul_b (x y : CyclicOrder O) : (x * y).b =
    x.a * y.b + x.b * rotate y.a + 2 * (x.c * rotate (rotate y.c)) := rfl
@[simp] theorem mul_c (x y : CyclicOrder O) : (x * y).c =
    x.a * y.c + x.b * rotate y.b + x.c * rotate (rotate y.a) := rfl

instance : Ring (CyclicOrder O) :=
  { (inferInstance : AddCommGroup (CyclicOrder O)) with
    left_distrib := fun x y z => CyclicOrder.ext
      (by simp only [mul_a, add_a, add_b, add_c, map_add]; ring)
      (by simp only [mul_b, add_a, add_b, add_c, map_add]; ring)
      (by simp only [mul_c, add_a, add_b, add_c, map_add]; ring)
    right_distrib := fun x y z => CyclicOrder.ext
      (by simp only [mul_a, add_a, add_b, add_c]; ring)
      (by simp only [mul_b, add_a, add_b, add_c]; ring)
      (by simp only [mul_c, add_a, add_b, add_c]; ring)
    zero_mul := fun x => CyclicOrder.ext
      (by simp only [mul_a, zero_a, zero_b, zero_c]; ring)
      (by simp only [mul_b, zero_a, zero_b, zero_c]; ring)
      (by simp only [mul_c, zero_a, zero_b, zero_c]; ring)
    mul_zero := fun x => CyclicOrder.ext
      (by simp only [mul_a, zero_a, zero_b, zero_c, map_zero]; ring)
      (by simp only [mul_b, zero_a, zero_b, zero_c, map_zero]; ring)
      (by simp only [mul_c, zero_a, zero_b, zero_c, map_zero]; ring)
    one_mul := fun x => CyclicOrder.ext
      (by simp only [mul_a, one_a, one_b, one_c]; ring)
      (by simp only [mul_b, one_a, one_b, one_c]; ring)
      (by simp only [mul_c, one_a, one_b, one_c]; ring)
    mul_one := fun x => CyclicOrder.ext
      (by simp only [mul_a, one_a, one_b, one_c, map_zero]; ring)
      (by simp only [mul_b, one_a, one_b, one_c, map_zero, map_one]; ring)
      (by simp only [mul_c, one_a, one_b, one_c, map_zero, map_one]; ring)
    mul_assoc := fun x y z => CyclicOrder.ext
      (by simp only [mul_a, mul_b, mul_c, map_add, map_mul, map_ofNat,
            rotate_rotate_rotate]; ring)
      (by simp only [mul_a, mul_b, mul_c, map_add, map_mul, map_ofNat,
            rotate_rotate_rotate]; ring)
      (by simp only [mul_a, mul_b, mul_c, map_add, map_mul, map_ofNat,
            rotate_rotate_rotate]; ring) }

instance : Algebra O (CyclicOrder O) :=
  Algebra.ofModule
    (fun r x y => CyclicOrder.ext
      (by simp only [mul_a, smul_a, smul_b, smul_c, Algebra.smul_def]; ring)
      (by simp only [mul_b, smul_a, smul_b, smul_c, Algebra.smul_def]; ring)
      (by simp only [mul_c, smul_a, smul_b, smul_c, Algebra.smul_def]; ring))
    (fun r x y => CyclicOrder.ext
      (by simp only [mul_a, smul_a, smul_b, smul_c, Algebra.smul_def, map_mul,
            AlgHom.commutes]; ring)
      (by simp only [mul_b, smul_a, smul_b, smul_c, Algebra.smul_def, map_mul,
            AlgHom.commutes]; ring)
      (by simp only [mul_c, smul_a, smul_b, smul_c, Algebra.smul_def, map_mul,
            AlgHom.commutes]; ring))

end CyclicOrder

namespace CyclicOrder

variable (O) in
/-- The element `Π`. -/
def uniformizer : CyclicOrder O := ⟨0, 1, 0⟩

@[simp] theorem uniformizer_a : (uniformizer O).a = 0 := rfl
@[simp] theorem uniformizer_b : (uniformizer O).b = 1 := rfl
@[simp] theorem uniformizer_c : (uniformizer O).c = 0 := rfl

/-- The inclusion of `O[θ]`. -/
def ofCubic : CubicRing O →ₐ[O] CyclicOrder O :=
  AlgHom.ofLinearMap
    { toFun := fun x => ⟨x, 0, 0⟩
      map_add' := fun x y => CyclicOrder.ext rfl (add_zero 0).symm (add_zero 0).symm
      map_smul' := fun r x => CyclicOrder.ext rfl (smul_zero r).symm (smul_zero r).symm }
    rfl fun x y => CyclicOrder.ext
    (by change x * y = x * y + 2 * (0 * rotate 0 + 0 * rotate (rotate 0)); ring)
    (by change 0 = x * 0 + 0 * rotate y + 2 * (0 * rotate (rotate 0)); ring)
    (by change 0 = x * 0 + 0 * rotate 0 + 0 * rotate (rotate y); ring)

@[simp] theorem ofCubic_a (x : CubicRing O) : (ofCubic x).a = x := rfl
@[simp] theorem ofCubic_b (x : CubicRing O) : (ofCubic x).b = 0 := rfl
@[simp] theorem ofCubic_c (x : CubicRing O) : (ofCubic x).c = 0 := rfl

/-- `Π x = σ(x) Π`. -/
theorem uniformizer_mul_ofCubic (x : CubicRing O) :
    uniformizer O * ofCubic x = ofCubic (rotate x) * uniformizer O := by
  refine CyclicOrder.ext ?_ ?_ ?_ <;>
    simp only [mul_a, mul_b, mul_c, uniformizer_a, uniformizer_b,
      uniformizer_c, ofCubic_a, ofCubic_b, ofCubic_c, map_zero, map_one] <;> ring

/-- `Π³ = 2`. -/
theorem uniformizer_pow_three : uniformizer O ^ 3 = 2 := by
  rw [pow_three, ← one_add_one_eq_two]
  refine CyclicOrder.ext ?_ ?_ ?_ <;>
    simp only [mul_a, mul_b, mul_c, uniformizer_a, uniformizer_b,
      uniformizer_c, map_zero, map_one, map_add, map_mul, map_ofNat, add_a, add_b,
      add_c, one_a, one_b, one_c] <;> ring

/-- Every element is `a + b Π + c Π²`. -/
theorem eq_add (x : CyclicOrder O) : x = ofCubic x.a + ofCubic x.b * uniformizer O +
    ofCubic x.c * uniformizer O ^ 2 := by
  rw [pow_two]
  refine CyclicOrder.ext ?_ ?_ ?_ <;>
    simp only [mul_a, mul_b, mul_c, uniformizer_a, uniformizer_b,
      uniformizer_c, ofCubic_a, ofCubic_b, ofCubic_c, map_zero, map_one, add_a,
      add_b, add_c, map_add, map_mul, map_ofNat] <;> ring

/-- Two matrices with three rows and columns are equal if their entries are. -/
theorem matrix_congr {A : Type*} {a b c d e f g h i a' b' c' d' e' f' g' h' i' : A} (ha : a = a')
    (hb : b = b') (hc : c = c') (hd : d = d') (he : e = e') (hf : f = f') (hg : g = g')
    (hh : h = h') (hi : i = i') :
    !![a, b, c; d, e, f; g, h, i] = !![a', b', c'; d', e', f'; g', h', i'] := by
  subst ha hb hc hd he hf hg hh hi
  rfl

variable {A : Type*} [CommRing A] [Algebra O A] (ι : CubicRing O →ₐ[O] A)

/-- For a homomorphism `ι` of `O[θ]` to a commutative algebra `A`, the matrix of `x`: the elements
of `O[θ]` act as the diagonal matrix of `ι x`, `ι (σ x)`, `ι (σ² x)`, and `Π` permutes the basis up
to a factor `2`. -/
def matrixOf (x : CyclicOrder O) : Matrix (Fin 3) (Fin 3) A :=
  !![ι x.a, ι x.b, ι x.c;
    2 * ι (rotate x.c), ι (rotate x.a), ι (rotate x.b);
    2 * ι (rotate (rotate x.b)), 2 * ι (rotate (rotate x.c)), ι (rotate (rotate x.a))]

theorem matrixOf_mul (x y : CyclicOrder O) :
    matrixOf ι (x * y) = matrixOf ι x * matrixOf ι y := by
  rw [matrixOf, matrixOf, matrixOf, Matrix.mul_fin_three]
  simp only [mul_a, mul_b, mul_c, map_add, map_mul, map_ofNat, rotate_rotate_rotate]
  refine matrix_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> ring

theorem matrixOf_one : matrixOf ι 1 = 1 := by
  rw [matrixOf, Matrix.one_fin_three]
  simp only [one_a, one_b, one_c, map_one, map_zero, mul_zero]

theorem matrixOf_add (x y : CyclicOrder O) : matrixOf ι (x + y) = matrixOf ι x + matrixOf ι y := by
  simp only [matrixOf, add_a, add_b, add_c, map_add, mul_add, Matrix.of_add_of,
    Matrix.cons_add_cons, Matrix.empty_add_empty]

theorem matrixOf_smul (r : O) (x : CyclicOrder O) : matrixOf ι (r • x) = r • matrixOf ι x := by
  simp only [matrixOf, smul_a, smul_b, smul_c, map_smul, mul_smul_comm,
    Matrix.smul_of, Matrix.smul_cons, Matrix.smul_empty]

/-- The representation of the order by matrices, as a homomorphism of algebras. -/
def toMatrix : CyclicOrder O →ₐ[O] Matrix (Fin 3) (Fin 3) A :=
  AlgHom.ofLinearMap
    { toFun := matrixOf ι, map_add' := matrixOf_add ι, map_smul' := matrixOf_smul ι }
    (matrixOf_one ι) (matrixOf_mul ι)

theorem toMatrix_apply (x : CyclicOrder O) : toMatrix ι x = matrixOf ι x := rfl

end CyclicOrder

end ComplementaryLemmas.CyclicCubic
