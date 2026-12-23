import Canon.AlgebraicGeometry.Group.Linear.JordanElement
import Canon.AlgebraicGeometry.Group.Linear.Reductive
import Canon.AlgebraicGeometry.Group.Affine.Basic.Sanity
import Mathlib

/-!
# Tests for semisimple and unipotent elements

Matrices: diagonal matrices are semisimple, a conjugate of a semisimple matrix is semisimple, a
matrix that is semisimple and nilpotent is zero, one that is semisimple and unipotent is the
identity; the quarter turn is semisimple but not diagonalisable over the rational numbers; a
semisimple matrix is a root of a squarefree polynomial, so it acts by a semisimple endomorphism
in Mathlib's sense.

Points: in `GL_2` the quarter turn is a semisimple point and the Jordan block a unipotent point;
in characteristic `p` a point of order `p`, such as the Jordan block, is not semisimple, and when
`2 ≠ 0` a point of order two, such as `-1` in `GL_1`, is not unipotent; a group without faithful
representation has no such points, and neither has a group functor that is not corepresentable,
even if it has a faithful representation, as the functor `R ↦ {1, -1} ⊆ Rˣ` when `2 ≠ 0`.

Subgroups of `GL_2`: every point of the additive group, represented by the matrices with rows
`(1, a)` and `(0, 1)`, is unipotent, and in characteristic `p` only `0` is semisimple; every point
of the multiplicative group, represented by the diagonal matrices with entries `u` and `1`, is
semisimple, and when `2 ≠ 0` its point `-1` is not unipotent.

The last section compares the notions with `IsUnipotentElement` and `IsSemisimpleElement`, where
faithful representations are closed embeddings into the general linear group of a module.
-/

namespace JordanElementSanity

universe u

open CategoryTheory Matrix AlgebraicGroup TensorProduct

section MatrixTests

variable {k : Type*} [Field k] {Ω : Type*} [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω]
  {K : IntermediateField k Ω} {n : Type*} [Fintype n] [DecidableEq n]

/-- A matrix is semisimple exactly when it has a basis of eigenvectors over the algebraic closure:
`x g = g d` for an invertible `g` (its columns are the eigenvectors) and a diagonal `d` (the
eigenvalues). -/
theorem isSemisimple_iff_exists_mul_eq (x : Matrix n n K) :
    x.IsSemisimple ↔ ∃ g : GL n Ω, ∃ d : n → Ω,
      (algebraMap K Ω).mapMatrix x * g = g * diagonal d := by
  constructor
  · rintro ⟨g, hg⟩
    set y := ((g⁻¹ : GL n Ω) * x.map (algebraMap K Ω) * g : Matrix n n Ω) with hy
    refine ⟨g, y.diag, ?_⟩
    have h1 : (g : Matrix n n Ω) * y = x.map (algebraMap K Ω) * g := by
      rw [hy, ← mul_assoc, ← mul_assoc, ← GeneralLinearGroup.coe_mul, mul_inv_cancel,
        GeneralLinearGroup.coe_one, one_mul]
    rw [(isDiag_iff_diagonal_diag y).1 hg, h1]
    rfl
  · rintro ⟨g, d, h⟩
    refine ⟨g, ?_⟩
    have h' : x.map (algebraMap K Ω) * (g : Matrix n n Ω) = g * diagonal d := h
    rw [mul_assoc, h', ← mul_assoc, ← GeneralLinearGroup.coe_mul, inv_mul_cancel,
      GeneralLinearGroup.coe_one, one_mul]
    exact isDiag_diagonal d

/-- A diagonal matrix is semisimple. -/
theorem isSemisimple_diagonal (d : n → K) : (diagonal d : Matrix n n K).IsSemisimple := by
  rw [isSemisimple_iff_exists_mul_eq]
  refine ⟨1, fun i => algebraMap K Ω (d i), ?_⟩
  rw [GeneralLinearGroup.coe_one, mul_one, one_mul, RingHom.mapMatrix_apply,
    diagonal_map (map_zero _)]

/-- The zero matrix and the identity matrix are semisimple. -/
theorem isSemisimple_zero_one :
    (0 : Matrix n n K).IsSemisimple ∧ (1 : Matrix n n K).IsSemisimple := by
  constructor
  · simpa using isSemisimple_diagonal (K := K) (n := n) 0
  · simpa using isSemisimple_diagonal (K := K) (n := n) 1

/-- A conjugate, over `K`, of a semisimple matrix is semisimple. -/
theorem isSemisimple_conj (p : GL n K) {x : Matrix n n K} (hx : x.IsSemisimple) :
    ((p : Matrix n n K) * x * (p⁻¹ : GL n K)).IsSemisimple := by
  rw [isSemisimple_iff_exists_mul_eq] at hx ⊢
  obtain ⟨g, d, h⟩ := hx
  refine ⟨GeneralLinearGroup.map (algebraMap K Ω) p * g, d, ?_⟩
  set f := (algebraMap K Ω).mapMatrix (m := n)
  have hp : f ((p⁻¹ : GL n K) : Matrix n n K) * f (p : Matrix n n K) = 1 := by
    rw [← map_mul, ← GeneralLinearGroup.coe_mul, inv_mul_cancel, GeneralLinearGroup.coe_one,
      map_one]
  have hg : ((GeneralLinearGroup.map (algebraMap K Ω) p * g : GL n Ω) : Matrix n n Ω) =
      f (p : Matrix n n K) * g := rfl
  rw [hg, map_mul, map_mul]
  calc f p * f x * f ((p⁻¹ : GL n K) : Matrix n n K) * (f p * g)
      = f p * f x * (f ((p⁻¹ : GL n K) : Matrix n n K) * f p) * g := by
        simp only [mul_assoc]
    _ = f p * (f x * g) := by rw [hp, mul_one, mul_assoc]
    _ = f p * g * diagonal d := by rw [h, mul_assoc]

/-- A matrix that is both semisimple and nilpotent is zero. -/
theorem eq_zero_of_isSemisimple_of_isNilpotent {x : Matrix n n K} (hx : x.IsSemisimple)
    (hn : IsNilpotent x) : x = 0 := by
  rw [isSemisimple_iff_exists_mul_eq] at hx
  obtain ⟨g, d, h⟩ := hx
  obtain ⟨m, hm⟩ := hn
  set f := (algebraMap K Ω).mapMatrix (m := n)
  have h1 : SemiconjBy (g : Matrix n n Ω) (diagonal d) (f x) := h.symm
  have h2 := h1.pow_right m
  rw [← map_pow, hm, map_zero] at h2
  have h3 : diagonal d ^ m = 0 := by
    have : (g : Matrix n n Ω) * diagonal d ^ m = 0 := by rw [h2.eq, zero_mul]
    exact (Units.mul_right_eq_zero g).1 this
  rw [diagonal_pow] at h3
  have h4 : d = 0 := by
    funext i
    have := congrFun (congrFun h3 i) i
    rw [diagonal_apply_eq, Pi.pow_apply, Matrix.zero_apply] at this
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [pow_zero] at this
      exact one_ne_zero this
    exact (pow_eq_zero_iff hm0).1 this
  have h5 : f x = 0 := by
    have : f x * (g : Matrix n n Ω) = 0 := by
      rw [h, h4, show (diagonal (0 : n → Ω) : Matrix n n Ω) = 0 from diagonal_zero, mul_zero]
    exact (Units.mul_left_eq_zero g).1 this
  exact Matrix.map_injective (algebraMap K Ω).injective (h5.trans (map_zero f).symm)

/-- If `x` is semisimple, so is `x - 1`. -/
theorem isSemisimple_sub_one {x : Matrix n n K} (hx : x.IsSemisimple) :
    (x - 1).IsSemisimple := by
  rw [isSemisimple_iff_exists_mul_eq] at hx ⊢
  obtain ⟨g, d, h⟩ := hx
  refine ⟨g, fun i => d i - 1, ?_⟩
  rw [map_sub, map_one, sub_mul, h, one_mul]
  have : (diagonal fun i => d i - 1 : Matrix n n Ω) = diagonal d - 1 := by
    rw [← diagonal_one, ← diagonal_sub]
  rw [this, mul_sub, mul_one]

/-- A matrix that is both semisimple and unipotent is the identity matrix. -/
theorem eq_one_of_isSemisimple_of_isNilpotent_sub_one {x : Matrix n n K} (hx : x.IsSemisimple)
    (hn : IsNilpotent (x - 1)) : x = 1 :=
  sub_eq_zero.1 (eq_zero_of_isSemisimple_of_isNilpotent (isSemisimple_sub_one hx) hn)

/-- The quarter turn of the plane is semisimple when `2 ≠ 0`: over the algebraic closure it has
the eigenvectors `(1, -i)` and `(1, i)`, with eigenvalues `i` and `-i`, where `i ^ 2 = -1`. -/
theorem isSemisimple_quarterTurn (h2 : (2 : k) ≠ 0) :
    (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) K).IsSemisimple := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed k
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Ω) (n := 2) (by norm_num)
  have h2' : (2 : Ω) ≠ 0 := fun h =>
    h2 ((algebraMap k Ω).injective (by rw [map_ofNat, map_zero]; exact h))
  have hi0 : i ≠ 0 := by
    rintro rfl
    simp at hi
  rw [isSemisimple_iff_exists_mul_eq]
  refine ⟨GeneralLinearGroup.mkOfDetNeZero !![1, 1; -i, i] ?_, ![i, -i], ?_⟩
  · rw [det_fin_two_of]
    have : (1 : Ω) * i - 1 * -i = 2 * i := by ring
    rw [this]
    exact mul_ne_zero h2' hi0
  · have hii : i * i = -1 := by rw [← sq, hi]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two, hii]

/-- Over the rational numbers the quarter turn has no eigenvector: it is not diagonalisable by an
invertible rational matrix, although it is semisimple. -/
theorem not_isDiag_conj_quarterTurn_rat :
    ¬ ∃ g : GL (Fin 2) ℚ,
      (((g⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) * !![0, -1; 1, 0] *
        (g : Matrix (Fin 2) (Fin 2) ℚ)).IsDiag := by
  rintro ⟨g, hg⟩
  set y := ((g⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) * !![0, -1; 1, 0] *
    (g : Matrix (Fin 2) (Fin 2) ℚ) with hy
  have h1 : (g : Matrix (Fin 2) (Fin 2) ℚ) * y =
      !![0, -1; 1, 0] * (g : Matrix (Fin 2) (Fin 2) ℚ) := by
    rw [hy, ← mul_assoc, ← mul_assoc, ← GeneralLinearGroup.coe_mul, mul_inv_cancel,
      GeneralLinearGroup.coe_one, one_mul]
  rw [← (isDiag_iff_diagonal_diag y).1 hg] at h1
  have e00 := congrFun (congrFun h1 0) 0
  have e10 := congrFun (congrFun h1 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e10
  have hdet : (g : Matrix (Fin 2) (Fin 2) ℚ).det ≠ 0 := (GeneralLinearGroup.det_ne_zero g)
  rw [det_fin_two] at hdet
  have key : (g : Matrix (Fin 2) (Fin 2) ℚ) 1 0 * (y 0 0 ^ 2 + 1) = 0 := by
    rw [← e10] at e00
    linear_combination e00
  have h10 : (g : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 := by
    rcases mul_eq_zero.1 key with h | h
    · exact h
    · nlinarith [sq_nonneg (y 0 0)]
  have h00 : (g : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = 0 := by rw [← e10, h10, zero_mul]
  rw [h00, h10] at hdet
  simp at hdet

/-- A nonzero nilpotent matrix is not semisimple. -/
theorem not_isSemisimple_single :
    ¬ (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) K).IsSemisimple := fun h => by
  have h0 := eq_zero_of_isSemisimple_of_isNilpotent h ⟨2, by
    ext a b; fin_cases a <;> fin_cases b <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]⟩
  have := congrFun (congrFun h0 0) 1
  simp at this

/-- A Jordan block of size two is not semisimple: it is unipotent and not the identity. -/
theorem not_isSemisimple_jordanBlock :
    ¬ (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) K).IsSemisimple := fun h => by
  have h1 := eq_one_of_isSemisimple_of_isNilpotent_sub_one h ⟨2, by
    ext a b; fin_cases a <;> fin_cases b <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]⟩
  have := congrFun (congrFun h1 0) 1
  simp at this

/-- Over the field with three elements the quarter turn is semisimple, although it has no
eigenvalue in that field: `-1` is not a square there. -/
theorem isSemisimple_quarterTurn_zmod_three :
    (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2)
      (⊥ : IntermediateField (ZMod 3) (AlgebraicClosure (ZMod 3)))).IsSemisimple :=
  isSemisimple_quarterTurn (by decide)

/-- Over the field with three elements the Jordan block of size two is not semisimple. -/
theorem not_isSemisimple_jordanBlock_zmod_three :
    ¬ (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2)
      (⊥ : IntermediateField (ZMod 3) (AlgebraicClosure (ZMod 3)))).IsSemisimple :=
  not_isSemisimple_jordanBlock

/-- If `a c = c b` then `p(a) c = c p(b)` for every polynomial `p`. -/
theorem aeval_mul_eq_mul_aeval {F A : Type*} [Field F] [Ring A] [Algebra F A] {a b c : A}
    (h : a * c = c * b) (q : Polynomial F) :
    Polynomial.aeval a q * c = c * Polynomial.aeval b q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, add_mul, mul_add, hp, hq]
  | monomial m r =>
    have hpow : a ^ m * c = c * b ^ m :=
      ((show SemiconjBy c b a from h.symm).pow_right m).eq.symm
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, mul_assoc, hpow, ← mul_assoc,
      ← mul_assoc, Algebra.commutes r c]

/-- A semisimple matrix is a root of a squarefree polynomial with coefficients in `K`: the product
of the distinct minimal polynomials over `K` of its eigenvalues. -/
theorem exists_squarefree_aeval_eq_zero {x : Matrix n n K} (hx : x.IsSemisimple) :
    ∃ p : Polynomial K, Squarefree p ∧ Polynomial.aeval x p = 0 := by
  classical
  rw [isSemisimple_iff_exists_mul_eq] at hx
  obtain ⟨g, d, h⟩ := hx
  have : Algebra.IsAlgebraic k Ω := IsAlgClosure.isAlgebraic
  have : Algebra.IsAlgebraic K Ω := Algebra.IsAlgebraic.tower_top (K := k) K
  have hint : ∀ a : Ω, IsIntegral K a := fun a => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  set P : Finset (Polynomial K) := Finset.univ.image fun i => minpoly K (d i) with hP
  refine ⟨∏ r ∈ P, r, ?_, ?_⟩
  · refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ ?_
    · intro r hr s hs hrs
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hr
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hs
      refine IsCoprime.isRelPrime ?_
      rw [(minpoly.irreducible (hint (d i))).coprime_iff_not_dvd]
      intro hdvd
      exact hrs (Polynomial.eq_of_monic_of_associated (minpoly.monic (hint _))
        (minpoly.monic (hint _))
        ((minpoly.irreducible (hint (d i))).associated_of_dvd
          (minpoly.irreducible (hint (d j))) hdvd))
    · intro r hr
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hr
      exact (minpoly.irreducible (hint (d i))).squarefree
  · set p := ∏ r ∈ P, r with hp
    have hd : Polynomial.aeval (diagonal d : Matrix n n Ω) p = 0 := by
      have h1 : Polynomial.aeval d p = 0 := by
        funext i
        have h2 := Polynomial.aeval_algHom_apply (Pi.evalAlgHom K (fun _ : n => Ω) i) d p
        have h3 : Polynomial.aeval (d i) p = 0 :=
          Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero
            (Finset.dvd_prod_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
            (minpoly.aeval K (d i))
        exact h2.symm.trans h3
      have h4 := Polynomial.aeval_algHom_apply (Matrix.diagonalAlgHom (n := n) K) d p
      rw [h1, map_zero] at h4
      exact h4
    have h5 : Polynomial.aeval ((algebraMap K Ω).mapMatrix x) p = 0 := by
      have h6 := aeval_mul_eq_mul_aeval h p
      rw [hd, mul_zero] at h6
      exact (Units.mul_left_eq_zero g).1 h6
    have h7 := Polynomial.aeval_algHom_apply ((Algebra.ofId K Ω).mapMatrix (m := n)) x p
    have h8 : ((Algebra.ofId K Ω).mapMatrix (m := n)) x = (algebraMap K Ω).mapMatrix x := rfl
    rw [h8, h5] at h7
    exact Matrix.map_injective (algebraMap K Ω).injective (h7.symm.trans (Matrix.map_zero _ (map_zero _)).symm)

/-- A semisimple matrix acts on column vectors by a semisimple endomorphism, in the sense of
Mathlib's `Module.End.IsSemisimple`: every invariant subspace has an invariant complement. -/
theorem isSemisimple_toLin' {x : Matrix n n K} (hx : x.IsSemisimple) :
    Module.End.IsSemisimple (Matrix.toLinAlgEquiv' x) := by
  obtain ⟨p, hp, h0⟩ := exists_squarefree_aeval_eq_zero hx
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp ?_
  rw [Polynomial.aeval_algHom_apply, h0, map_zero]

end MatrixTests

section GroupTests

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω]
  (K : IntermediateField k Ω)

/-- `GL_n` sends a `k`-algebra `R` to the group of invertible matrices of size `n` over `R`. -/
theorem functor_obj (n : ℕ) (R : CommAlgCat.{u} k) :
    ((GeneralLinearGroup.functor k n).obj R : Type u) = GL (Fin n) R :=
  rfl

/-- `GL_n` sends a homomorphism of `k`-algebras to its action on the entries of a matrix. -/
theorem functor_map_apply (n : ℕ) {R S : CommAlgCat.{u} k} (f : R ⟶ S) (g : GL (Fin n) R)
    (i j : Fin n) :
    Units.val (α := Matrix (Fin n) (Fin n) S) (((GeneralLinearGroup.functor k n).map f).hom g) i j =
      f.hom ((g : Matrix (Fin n) (Fin n) R) i j) :=
  rfl

/-- `GL_n` is an affine group scheme. -/
theorem isCorepresentable_functor (n : ℕ) :
    (GeneralLinearGroup.functor k n ⋙ forget GrpCat).IsCorepresentable :=
  (AlgebraicGeometry.AffineGroupScheme.GeneralLinearExample.matrixGLCorep k n).isCorepresentable

/-- A point of `GL_n` whose matrix is semisimple is a semisimple point: the identity of `GL_n` is
a faithful representation. -/
theorem isSemisimplePoint_of_isSemisimple {n : ℕ} (g : GL (Fin (n + 1)) K)
    (hg : (g : Matrix (Fin (n + 1)) (Fin (n + 1)) K).IsSemisimple) :
    IsSemisimplePoint (GeneralLinearGroup.functor k (n + 1)) K g :=
  ⟨isCorepresentable_functor (n + 1), n, 𝟙 _, fun _ _ _ h => h, hg⟩

/-- A point of `GL_n` whose matrix is unipotent is a unipotent point. -/
theorem isUnipotentPoint_of_isNilpotent_sub_one {n : ℕ} (g : GL (Fin (n + 1)) K)
    (hg : IsNilpotent ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) K) - 1)) :
    IsUnipotentPoint (GeneralLinearGroup.functor k (n + 1)) K g :=
  ⟨isCorepresentable_functor (n + 1), n, 𝟙 _, fun _ _ _ h => h, hg⟩

/-- The quarter turn, a point of `GL_2`. -/
def quarterTurn : GL (Fin 2) K :=
  GeneralLinearGroup.mkOfDetNeZero !![0, -1; 1, 0] (by simp [det_fin_two_of])

/-- The Jordan block of size two with eigenvalue `1`, a point of `GL_2`. -/
def jordanBlock : GL (Fin 2) K :=
  GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by simp [det_fin_two_of])

/-- The quarter turn is a semisimple point of `GL_2` when `2 ≠ 0`. -/
theorem isSemisimplePoint_quarterTurn (h2 : (2 : k) ≠ 0) :
    IsSemisimplePoint (GeneralLinearGroup.functor k 2) K (quarterTurn K) :=
  isSemisimplePoint_of_isSemisimple K (n := 1) (quarterTurn K) (isSemisimple_quarterTurn h2)

/-- The Jordan block is a unipotent point of `GL_2`, over every field. -/
theorem isUnipotentPoint_jordanBlock :
    IsUnipotentPoint (GeneralLinearGroup.functor k 2) K (jordanBlock K) :=
  isUnipotentPoint_of_isNilpotent_sub_one K (n := 1) (jordanBlock K) ⟨2, by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [jordanBlock, GeneralLinearGroup.mkOfDetNeZero, sq, Matrix.mul_apply,
        Fin.sum_univ_two]⟩

/-- In characteristic `p` a point of order `p` is not semisimple: a faithful representation sends
it to a matrix `x ≠ 1` with `x ^ p = 1`, and then `(x - 1) ^ p = x ^ p - 1 = 0`. -/
theorem not_isSemisimplePoint_of_pow_char_eq_one (p : ℕ) [Fact p.Prime] [CharP k p]
    {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {g : G.obj (CommAlgCat.of k K)} (hg : g ^ p = 1)
    (hne : g ≠ 1) : ¬ IsSemisimplePoint G K g := by
  rintro ⟨-, n, φ, hφ, hs⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have h0 : (φ.app (CommAlgCat.of k K)).hom g ^ p = 1 := by
    rw [← map_pow, hg, map_one]
  have hx : Units.val (α := Matrix (Fin (n + 1)) (Fin (n + 1)) K)
      ((φ.app (CommAlgCat.of k K)).hom g) ^ p = 1 :=
    congrArg (Units.val (α := Matrix (Fin (n + 1)) (Fin (n + 1)) K)) h0
  have hnil : IsNilpotent (Units.val (α := Matrix (Fin (n + 1)) (Fin (n + 1)) K)
      ((φ.app (CommAlgCat.of k K)).hom g) - 1) :=
    ⟨p, by rw [sub_pow_char_of_commute p (Commute.one_right _), hx, one_pow, sub_self]⟩
  have h1 := eq_one_of_isSemisimple_of_isNilpotent_sub_one hs hnil
  exact hne (hφ _ ((Units.ext h1).trans (map_one _).symm))

/-- The matrix with rows `(1, a)` and `(0, 1)`, an invertible matrix of size two. -/
def shear {R : Type*} [CommRing R] (a : R) : GL (Fin 2) R where
  val := !![1, a; 0, 1]
  inv := !![1, -a; 0, 1]
  val_inv := by simp [Matrix.one_fin_two]
  inv_val := by simp [Matrix.one_fin_two]

theorem shear_zero {R : Type*} [CommRing R] : shear (0 : R) = 1 :=
  Units.ext (by simp [shear, Matrix.one_fin_two])

theorem shear_add {R : Type*} [CommRing R] (a b : R) : shear (a + b) = shear a * shear b :=
  Units.ext (by simp [shear, add_comm])

theorem map_shear {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : R) :
    GeneralLinearGroup.map f (shear a) = shear (f a) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shear, GeneralLinearGroup.map]

/-- In characteristic `p` the Jordan block is not a semisimple point of `GL_2`: its `p`-th power
is the identity. -/
theorem not_isSemisimplePoint_jordanBlock (p : ℕ) [Fact p.Prime] [CharP k p] :
    ¬ IsSemisimplePoint (GeneralLinearGroup.functor k 2) K (jordanBlock K) := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have h1 : jordanBlock K = shear (1 : K) := Units.ext rfl
  have hpow : ∀ m : ℕ, shear (1 : K) ^ m = shear (m : K) := by
    intro m
    induction m with
    | zero => rw [pow_zero, Nat.cast_zero, shear_zero]
    | succ m ih => rw [pow_succ, ih, Nat.cast_succ, shear_add]
  refine not_isSemisimplePoint_of_pow_char_eq_one K p ?_ ?_
  · change jordanBlock K ^ p = 1
    rw [h1, hpow, CharP.cast_eq_zero, shear_zero]
  · intro h
    have h4 : jordanBlock K = (1 : GL (Fin 2) K) := h
    have h5 := congrArg (fun g : GL (Fin 2) K => (g : Matrix (Fin 2) (Fin 2) K) 0 1) h4
    simp [jordanBlock, GeneralLinearGroup.mkOfDetNeZero] at h5

/-- When `2 ≠ 0` a point of order two is not unipotent: a faithful representation sends it to an
involution other than the identity, and an involution `a` with `a - 1` nilpotent is the
identity. -/
theorem not_isUnipotentPoint_of_mul_self_eq_one (h2 : (2 : k) ≠ 0)
    {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {g : G.obj (CommAlgCat.of k K)} (hg : g * g = 1)
    (hne : g ≠ 1) : ¬ IsUnipotentPoint G K g := by
  have h2K : (2 : K) ≠ 0 := fun h =>
    h2 ((algebraMap k K).injective (by rw [map_ofNat, map_zero]; exact h))
  rintro ⟨-, n, φ, hφ, hn⟩
  set a := Units.val (α := Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    ((φ.app (CommAlgCat.of k K)).hom g) with ha
  have h1 : (φ.app (CommAlgCat.of k K)).hom g * (φ.app (CommAlgCat.of k K)).hom g = 1 :=
    (map_mul (φ.app (CommAlgCat.of k K)).hom _ _).symm.trans
      ((congrArg _ hg).trans (map_one _))
  have haa : a * a = 1 :=
    congrArg (Units.val (α := Matrix (Fin (n + 1)) (Fin (n + 1)) K)) h1
  have hu : IsUnit ((2⁻¹ : K) • (a - 1) + 1) := (hn.smul (2⁻¹ : K)).isUnit_add_one
  have key : (a - 1) * ((2⁻¹ : K) • (a - 1) + 1) = 0 := by
    have hsq : (a - 1) * (a - 1) = (-2 : K) • (a - 1) := by
      rw [show (a - 1) * (a - 1) = a * a - a - a + 1 by noncomm_ring, haa]
      module
    rw [mul_add, mul_smul_comm, hsq, smul_smul, mul_one]
    rw [show (2⁻¹ : K) * -2 = -1 by field_simp]
    module
  have h0 : a - 1 = 0 := (hu.mul_left_eq_zero).1 key
  exact hne (hφ _ ((Units.ext (sub_eq_zero.1 h0)).trans (map_one _).symm))

/-- When `2 ≠ 0`, the point `-1` of `GL_1` is not unipotent: it has order two. It is
semisimple. -/
theorem not_isUnipotentPoint_neg_one (h2 : (2 : k) ≠ 0) :
    ¬ IsUnipotentPoint (GeneralLinearGroup.functor k 1) K (-1 : GL (Fin 1) K) ∧
      IsSemisimplePoint (GeneralLinearGroup.functor k 1) K (-1 : GL (Fin 1) K) := by
  have h2K : (2 : K) ≠ 0 := fun h =>
    h2 ((algebraMap k K).injective (by rw [map_ofNat, map_zero]; exact h))
  refine ⟨?_, isSemisimplePoint_of_isSemisimple K (n := 0) _ ?_⟩
  · have hsq : (-1 : GL (Fin 1) K) * -1 = 1 := by simp
    have hne : (-1 : GL (Fin 1) K) ≠ 1 := fun h4 => by
      have h5 := congrArg (fun g : GL (Fin 1) K => (g : Matrix (Fin 1) (Fin 1) K) 0 0) h4
      simp only [Units.val_neg, Units.val_one, Matrix.neg_apply, Matrix.one_apply_eq] at h5
      exact h2K (by linear_combination -h5)
    exact not_isUnipotentPoint_of_mul_self_eq_one (G := GeneralLinearGroup.functor k 1) K h2
      hsq hne
  · have h : ((-1 : GL (Fin 1) K) : Matrix (Fin 1) (Fin 1) K) = diagonal fun _ => -1 := by
      ext i j
      fin_cases i; fin_cases j
      simp
    rw [h]
    exact isSemisimple_diagonal _

/-- The representation of degree one on which every point acts trivially. -/
def trivialRep (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) : G ⟶ GeneralLinearGroup.functor k 1 where
  app R := GrpCat.ofHom 1
  naturality R S f := by
    ext g
    exact (map_one ((GeneralLinearGroup.functor k 1).map f).hom).symm

/-- The identity point of an affine group scheme with a faithful representation is semisimple and
unipotent. -/
theorem isSemisimplePoint_one_and_isUnipotentPoint_one {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    (hG : (G ⋙ forget GrpCat).IsCorepresentable) {n : ℕ} (φ : G ⟶ GeneralLinearGroup.functor k (n + 1))
    (hφ : ∀ R, Function.Injective (φ.app R).hom) :
    IsSemisimplePoint G K 1 ∧ IsUnipotentPoint G K 1 := by
  have h1 : Units.val (α := Matrix (Fin (n + 1)) (Fin (n + 1)) K)
      ((φ.app (CommAlgCat.of k K)).hom 1) = 1 :=
    congrArg (Units.val (α := Matrix (Fin (n + 1)) (Fin (n + 1)) K))
      (map_one (φ.app (CommAlgCat.of k K)).hom)
  refine ⟨⟨hG, n, φ, hφ, ?_⟩, ⟨hG, n, φ, hφ, ?_⟩⟩
  · rw [h1]
    exact isSemisimple_zero_one.2
  · rw [h1, sub_self]
    exact IsNilpotent.zero

/-- The constant group with two elements: every `k`-algebra has the same two points. -/
def constGroup (k : Type u) [Field k] : CommAlgCat.{u} k ⥤ GrpCat.{u} :=
  (Functor.const _).obj (GrpCat.of (ULift.{u} (Multiplicative (ZMod 2))))

/-- The constant group with two elements has no faithful representation, since the zero algebra
has a single matrix of each size; so none of its points is semisimple or unipotent. -/
theorem not_isSemisimplePoint_constGroup (g : (constGroup k).obj (CommAlgCat.of k K)) :
    ¬ IsSemisimplePoint (constGroup k) K g ∧ ¬ IsUnipotentPoint (constGroup k) K g := by
  have key : ∀ (n : ℕ) (φ : constGroup k ⟶ GeneralLinearGroup.functor k (n + 1)),
      ¬ ∀ R, Function.Injective (φ.app R).hom := by
    intro n φ hφ
    have h := hφ (CommAlgCat.of k PUnit.{u + 1})
      (a₁ := ULift.up (Multiplicative.ofAdd (1 : ZMod 2))) (a₂ := 1)
      (Units.ext (Matrix.ext fun i j => Subsingleton.elim (α := PUnit.{u + 1}) _ _))
    exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg (fun x : ULift.{u} (Multiplicative (ZMod 2)) =>
      Multiplicative.toAdd x.down) h)
  exact ⟨fun ⟨_, n, φ, hφ, _⟩ => key n φ hφ, fun ⟨_, n, φ, hφ, _⟩ => key n φ hφ⟩

end GroupTests

section SubgroupTests

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω]
  (K : IntermediateField k Ω)

/-- The additive group `G_a`, through its points: a `k`-algebra goes to its additive group. -/
def additiveGroup (k : Type u) [Field k] : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (Multiplicative R)
  map f := GrpCat.ofHom (AddMonoidHom.toMultiplicative f.hom.toRingHom.toAddMonoidHom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `G_a` is an affine group scheme, with coordinate ring `k[X]`. -/
theorem isCorepresentable_additiveGroup :
    (additiveGroup k ⋙ forget GrpCat).IsCorepresentable :=
  (AlgebraicGeometry.AffineGroupScheme.Example.additiveGroupCorep k).isCorepresentable

/-- The faithful representation of `G_a` of degree two: a point `a` goes to the matrix with rows
`(1, a)` and `(0, 1)`. Its image is a proper subgroup of `GL_2`. -/
def additiveGroupRep (k : Type u) [Field k] :
    additiveGroup k ⟶ GeneralLinearGroup.functor k 2 where
  app R := GrpCat.ofHom
    { toFun := fun a => shear (Multiplicative.toAdd a)
      map_one' := shear_zero
      map_mul' := fun a b => shear_add _ _ }
  naturality R S f := by
    ext a
    exact (map_shear f.hom.toRingHom (Multiplicative.toAdd a)).symm

/-- The representation of `G_a` is faithful: the point is read off the upper right entry. -/
theorem injective_additiveGroupRep (R : CommAlgCat.{u} k) :
    Function.Injective ((additiveGroupRep k).app R).hom := fun _ _ h =>
  Multiplicative.toAdd.injective
    (congrArg (fun g : GL (Fin 2) R => (g : Matrix (Fin 2) (Fin 2) R) 0 1) h)

/-- Every point of the additive group is unipotent. -/
theorem isUnipotentPoint_additiveGroup (a : Multiplicative K) :
    IsUnipotentPoint (additiveGroup k) K a :=
  ⟨isCorepresentable_additiveGroup, 1, additiveGroupRep k, injective_additiveGroupRep, 2, by
    change ((shear (Multiplicative.toAdd a) : Matrix (Fin 2) (Fin 2) K) - 1) ^ 2 = 0
    ext i j
    fin_cases i <;> fin_cases j <;> simp [shear, sq, Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- In characteristic `p` no point of the additive group other than `0` is semisimple. -/
theorem not_isSemisimplePoint_additiveGroup (p : ℕ) [Fact p.Prime] [CharP k p]
    {a : Multiplicative K} (ha : a ≠ 1) : ¬ IsSemisimplePoint (additiveGroup k) K a := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hp : a ^ p = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  exact not_isSemisimplePoint_of_pow_char_eq_one (G := additiveGroup k) K p hp ha

/-- The diagonal matrix with entries `u` and `1`, an invertible matrix of size two. -/
def torusElement {R : Type*} [CommRing R] (u : Rˣ) : GL (Fin 2) R where
  val := !![(u : R), 0; 0, 1]
  inv := !![((u⁻¹ : Rˣ) : R), 0; 0, 1]
  val_inv := by simp [Matrix.one_fin_two]
  inv_val := by simp [Matrix.one_fin_two]

theorem torusElement_one {R : Type*} [CommRing R] : torusElement (1 : Rˣ) = 1 :=
  Units.ext (by simp [torusElement, Matrix.one_fin_two])

theorem torusElement_mul {R : Type*} [CommRing R] (u v : Rˣ) :
    torusElement (u * v) = torusElement u * torusElement v :=
  Units.ext (by simp [torusElement])

theorem map_torusElement {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (u : Rˣ) :
    GeneralLinearGroup.map f (torusElement u) = torusElement (Units.map f.toMonoidHom u) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [torusElement, GeneralLinearGroup.map]

theorem torusElement_eq_diagonal {R : Type*} [CommRing R] (u : Rˣ) :
    (torusElement u : Matrix (Fin 2) (Fin 2) R) = diagonal ![(u : R), 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [torusElement]

/-- The multiplicative group `G_m`, through its points: a `k`-algebra goes to its group of
units. -/
def multiplicativeGroup (k : Type u) [Field k] : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of Rˣ
  map f := GrpCat.ofHom (Units.map f.hom.toRingHom.toMonoidHom)
  map_id _ := by
    ext a
    rfl
  map_comp _ _ := by
    ext a
    rfl

/-- `G_m` is an affine group scheme, with coordinate ring `k[T, T⁻¹]`. -/
theorem isCorepresentable_multiplicativeGroup :
    (multiplicativeGroup k ⋙ forget GrpCat).IsCorepresentable :=
  (AlgebraicGeometry.AffineGroupScheme.PointsExample.unitsGroupCorep k).isCorepresentable

/-- The faithful representation of `G_m` of degree two: a unit `u` goes to the diagonal matrix
with entries `u` and `1`. Its image is a proper subgroup of `GL_2`, a torus of rank one. -/
def multiplicativeGroupRep (k : Type u) [Field k] :
    multiplicativeGroup k ⟶ GeneralLinearGroup.functor k 2 where
  app R := GrpCat.ofHom
    { toFun := torusElement
      map_one' := torusElement_one
      map_mul' := torusElement_mul }
  naturality R S f := by
    ext a
    exact (map_torusElement f.hom.toRingHom a).symm

/-- The representation of `G_m` is faithful: the unit is the upper left entry. -/
theorem injective_multiplicativeGroupRep (R : CommAlgCat.{u} k) :
    Function.Injective ((multiplicativeGroupRep k).app R).hom := fun _ _ h =>
  Units.ext (congrArg (fun g : GL (Fin 2) R => (g : Matrix (Fin 2) (Fin 2) R) 0 0) h)

/-- Every point of the multiplicative group is semisimple. -/
theorem isSemisimplePoint_multiplicativeGroup (u : Kˣ) :
    IsSemisimplePoint (multiplicativeGroup k) K u :=
  ⟨isCorepresentable_multiplicativeGroup, 1, multiplicativeGroupRep k, injective_multiplicativeGroupRep, by
    change (torusElement u : Matrix (Fin 2) (Fin 2) K).IsSemisimple
    rw [torusElement_eq_diagonal]
    exact isSemisimple_diagonal _⟩

/-- When `2 ≠ 0` the point `-1` of the multiplicative group is not unipotent. -/
theorem not_isUnipotentPoint_multiplicativeGroup_neg_one (h2 : (2 : k) ≠ 0) :
    ¬ IsUnipotentPoint (multiplicativeGroup k) K (-1 : Kˣ) := by
  have h2K : (2 : K) ≠ 0 := fun h =>
    h2 ((algebraMap k K).injective (by rw [map_ofNat, map_zero]; exact h))
  have hsq : (-1 : Kˣ) * -1 = 1 := by simp
  have hne : (-1 : Kˣ) ≠ 1 := fun h => by
    have h5 : (-1 : K) = 1 := congrArg (Units.val (α := K)) h
    exact h2K (by linear_combination -h5)
  exact not_isUnipotentPoint_of_mul_self_eq_one (G := multiplicativeGroup k) K h2 hsq hne

/-- The subgroup `{1, -1}` of the units of a ring. -/
def signSubgroup (R : Type u) [CommRing R] : Subgroup Rˣ where
  carrier := {u | u = 1 ∨ u = -1}
  one_mem' := Or.inl rfl
  mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  inv_mem' := by rintro a (rfl | rfl) <;> simp

/-- The functor `R ↦ {1, -1} ⊆ Rˣ`. -/
def signGroup (k : Type u) [Field k] : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (signSubgroup R)
  map f := GrpCat.ofHom
    (((Units.map f.hom.toRingHom.toMonoidHom).comp (signSubgroup _).subtype).codRestrict _ fun u =>
      u.2.elim (fun h => Or.inl (by simp [h])) fun h => Or.inr (Units.ext (by simp [h])))
  map_id _ := by
    ext a
    rfl
  map_comp _ _ := by
    ext a
    rfl

/-- The functor `R ↦ {1, -1}` has a faithful representation of degree one, by scalars. -/
theorem exists_injective_signGroup :
    ∃ φ : signGroup k ⟶ GeneralLinearGroup.functor k 1,
      ∀ R, Function.Injective (φ.app R).hom := by
  refine ⟨{
    app R := GrpCat.ofHom
      ((GeneralLinearGroup.scalar (R := R) (Fin 1)).comp (signSubgroup R).subtype)
    naturality R S f := ?_ }, fun R a b h => ?_⟩
  · ext a
    apply Units.ext
    ext i j
    fin_cases i; fin_cases j
    rfl
  · exact Subtype.ext (Units.ext
      (congrArg (fun g : GL (Fin 1) R => (g : Matrix (Fin 1) (Fin 1) R) 0 0) h))

/-- When `2 ≠ 0` the functor `R ↦ {1, -1}` is not an affine group scheme: corepresentable functors
respect products, and `(1, -1)` is no sign in `k × k`. -/
theorem not_isCorepresentable_signGroup (h2 : (2 : k) ≠ 0) :
    ¬ (signGroup k ⋙ forget GrpCat).IsCorepresentable := by
  intro h
  obtain ⟨A, ⟨e⟩⟩ := h.has_corepresentation
  set a : signSubgroup k := ⟨1, Or.inl rfl⟩
  set b : signSubgroup k := ⟨-1, Or.inr rfl⟩
  set f : A ⟶ CommAlgCat.of k k := e.homEquiv.symm a
  set g : A ⟶ CommAlgCat.of k k := e.homEquiv.symm b
  set c : A ⟶ CommAlgCat.of k (k × k) := CommAlgCat.ofHom (f.hom.prod g.hom)
  set p : CommAlgCat.of k (k × k) ⟶ CommAlgCat.of k k := CommAlgCat.ofHom (AlgHom.fst k k k)
  set q : CommAlgCat.of k (k × k) ⟶ CommAlgCat.of k k := CommAlgCat.ofHom (AlgHom.snd k k k)
  have hp : ((signGroup k ⋙ forget GrpCat).map p) (e.homEquiv c) = a := by
    rw [← e.homEquiv_comp, show c ≫ p = f from rfl]
    exact Equiv.apply_symm_apply _ _
  have hq : ((signGroup k ⋙ forget GrpCat).map q) (e.homEquiv c) = b := by
    rw [← e.homEquiv_comp, show c ≫ q = g from rfl]
    exact Equiv.apply_symm_apply _ _
  obtain ⟨d, hd⟩ : ∃ d : signSubgroup (k × k), d = e.homEquiv c := ⟨_, rfl⟩
  rw [← hd] at hp hq
  have hp' : ((d : (k × k)ˣ) : k × k).1 = 1 :=
    congrArg (fun x : signSubgroup k => ((x : kˣ) : k)) hp
  have hq' : ((d : (k × k)ˣ) : k × k).2 = -1 :=
    congrArg (fun x : signSubgroup k => ((x : kˣ) : k)) hq
  rcases d.2 with hd' | hd' <;> rw [hd'] at hp' hq' <;> simp at hp' hq'
  · exact h2 (by linear_combination hq')
  · exact h2 (by linear_combination -hp')

end SubgroupTests

section FiniteFieldTests

/-- Over the field with three elements the quarter turn is a semisimple point of `GL_2`. -/
theorem isSemisimplePoint_quarterTurn_zmod_three :
    IsSemisimplePoint (GeneralLinearGroup.functor (ZMod 3) 2)
      (⊥ : IntermediateField (ZMod 3) (AlgebraicClosure (ZMod 3))) (quarterTurn ⊥) :=
  isSemisimplePoint_quarterTurn ⊥ (by decide)

/-- Over the field with three elements the Jordan block is a unipotent point of `GL_2`. -/
theorem isUnipotentPoint_jordanBlock_zmod_three :
    IsUnipotentPoint (GeneralLinearGroup.functor (ZMod 3) 2)
      (⊥ : IntermediateField (ZMod 3) (AlgebraicClosure (ZMod 3))) (jordanBlock ⊥) :=
  isUnipotentPoint_jordanBlock ⊥

/-- Over the field with three elements the point `-1` of the affine group scheme `GL_1` is not
unipotent. -/
theorem not_isUnipotentPoint_neg_one_zmod_three :
    (GeneralLinearGroup.functor (ZMod 3) 1 ⋙ forget GrpCat).IsCorepresentable ∧
    ¬ IsUnipotentPoint (GeneralLinearGroup.functor (ZMod 3) 1)
      (⊥ : IntermediateField (ZMod 3) (AlgebraicClosure (ZMod 3)))
      (-1 : GL (Fin 1) (⊥ : IntermediateField (ZMod 3) (AlgebraicClosure (ZMod 3)))) :=
  ⟨isCorepresentable_functor 1, (not_isUnipotentPoint_neg_one ⊥ (by decide)).1⟩

/-- Over the field with two elements the Jordan block is not a semisimple point of the affine group
scheme `GL_2`. -/
theorem not_isSemisimplePoint_jordanBlock_zmod_two :
    (GeneralLinearGroup.functor (ZMod 2) 2 ⋙ forget GrpCat).IsCorepresentable ∧
    ¬ IsSemisimplePoint (GeneralLinearGroup.functor (ZMod 2) 2)
      (⊥ : IntermediateField (ZMod 2) (AlgebraicClosure (ZMod 2))) (jordanBlock ⊥) :=
  ⟨isCorepresentable_functor 2, not_isSemisimplePoint_jordanBlock ⊥ 2⟩

/-- Over the field with three elements the point `1` of the additive group is unipotent and not
semisimple. -/
theorem isUnipotentPoint_additiveGroup_zmod_three :
    IsUnipotentPoint (additiveGroup (ZMod 3))
        (⊥ : IntermediateField (ZMod 3) (AlgebraicClosure (ZMod 3)))
        (Multiplicative.ofAdd (1 : (⊥ : IntermediateField (ZMod 3) (AlgebraicClosure (ZMod 3))))) ∧
      ¬ IsSemisimplePoint (additiveGroup (ZMod 3))
        (⊥ : IntermediateField (ZMod 3) (AlgebraicClosure (ZMod 3)))
        (Multiplicative.ofAdd (1 : (⊥ : IntermediateField (ZMod 3) (AlgebraicClosure (ZMod 3))))) :=
  ⟨isUnipotentPoint_additiveGroup ⊥ _, not_isSemisimplePoint_additiveGroup ⊥ 3 fun h =>
    one_ne_zero (α := (⊥ : IntermediateField (ZMod 3) (AlgebraicClosure (ZMod 3))))
      (Multiplicative.ofAdd.injective h)⟩

/-- Over the field with three elements the point `-1` of the multiplicative group is semisimple
and not unipotent. -/
theorem isSemisimplePoint_multiplicativeGroup_zmod_three :
    IsSemisimplePoint (multiplicativeGroup (ZMod 3))
        (⊥ : IntermediateField (ZMod 3) (AlgebraicClosure (ZMod 3)))
        (-1 : (⊥ : IntermediateField (ZMod 3) (AlgebraicClosure (ZMod 3)))ˣ) ∧
      ¬ IsUnipotentPoint (multiplicativeGroup (ZMod 3))
        (⊥ : IntermediateField (ZMod 3) (AlgebraicClosure (ZMod 3)))
        (-1 : (⊥ : IntermediateField (ZMod 3) (AlgebraicClosure (ZMod 3)))ˣ) :=
  ⟨isSemisimplePoint_multiplicativeGroup ⊥ _,
    not_isUnipotentPoint_multiplicativeGroup_neg_one ⊥ (by decide)⟩

/-- Over the field with three elements the functor `R ↦ {1, -1}` is no affine group scheme, so
even its identity point is neither semisimple nor unipotent, although it has a faithful
representation. -/
theorem not_isSemisimplePoint_signGroup_zmod_three :
    ¬ IsSemisimplePoint (signGroup (ZMod 3))
        (⊥ : IntermediateField (ZMod 3) (AlgebraicClosure (ZMod 3))) 1 ∧
      ¬ IsUnipotentPoint (signGroup (ZMod 3))
        (⊥ : IntermediateField (ZMod 3) (AlgebraicClosure (ZMod 3))) 1 :=
  ⟨fun h => not_isCorepresentable_signGroup (by decide) h.1,
    fun h => not_isCorepresentable_signGroup (by decide) h.1⟩

end FiniteFieldTests

section LinkTests

open AlgebraicGeometry.AffineGroupScheme

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω]
  (K : IntermediateField k Ω)

/-- The functor `GL_n` of this file is the functor of invertible matrices against which the
general linear group of a module is tested. -/
theorem functor_eq_matrixGL (n : ℕ) :
    GeneralLinearGroup.functor k n = GeneralLinearExample.matrixGL k n :=
  rfl


end LinkTests

end JordanElementSanity
