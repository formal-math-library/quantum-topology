/-
`PGL₂` as a split reductive group.
-/
import Canon.Lemmas.AlgebraicGroup.SLTwoSplit
import Canon.Lemmas.ComplementaryLemmas.PGLTwo.Hopf

/-!
# `PGL₂` as a split reductive group

* `ComplementaryLemmas.PGLTwo.square g d`: the matrix `d (g ⊗ g)`, a point of `PGL₂` if `d = 1 / det g`.
* `ComplementaryLemmas.PGLTwo.splitReductiveGroup k`: the splitting of `PGL₂` over a domain, with the
  diagonal torus; its roots are `1` and `-1` and its coroots `2` and `-2`.
-/

noncomputable section

namespace ComplementaryLemmas.PGLTwo

open Matrix HopfAlgebra WithConv

section Square

variable {R : Type} [CommRing R]

/-- The matrix `d (g ⊗ g)`. -/
def square (g : Matrix (Fin 2) (Fin 2) R) (d : R) : Matrix Pair Pair R :=
  Matrix.of fun p q => g p.1 q.1 * g p.2 q.2 * d

/-- The entries of `d (g ⊗ g)`. -/
theorem square_apply (g : Matrix (Fin 2) (Fin 2) R) (d : R) (i k j l : Fin 2) :
    square g d (i, k) (j, l) = g i j * g k l * d := rfl

/-- If `d` is the inverse of `det g` then `d (g ⊗ g)` satisfies the equations of `PGL₂`. -/
theorem isSquare_square {g : Matrix (Fin 2) (Fin 2) R} {d : R} (h : g.det * d = 1) :
    IsSquare (square g d) where
  swap i j k l := by rw [square_apply, square_apply, mul_comm (g i j)]
  exchange i j k l i' j' k' l' := by simp only [square_apply]; ring
  det := by rw [Matrix.det_fin_two] at h; rw [square_apply, square_apply, ← h]; ring

/-- The product of two such matrices. -/
theorem square_mul (g h : Matrix (Fin 2) (Fin 2) R) (d e : R) :
    square g d * square h e = square (g * h) (d * e) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, square_apply, Fin.sum_univ_two]
  ring

/-- Scalars can be moved from `g` to `d`. -/
theorem square_smul (c : R) (g : Matrix (Fin 2) (Fin 2) R) (d : R) :
    square (c • g) d = square g (c * c * d) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [square_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Proportional matrices give the same point. -/
theorem square_eq (c : R) {a b a' b' p q p' q' d e : R} (h : c * c * e = d) (h₁ : c * a = a')
    (h₂ : c * b = b') (h₃ : c * p = p') (h₄ : c * q = q') :
    square !![a, b; p, q] d = square !![a', b'; p', q'] e := by
  rw [← h, ← square_smul, ← h₁, ← h₂, ← h₃, ← h₄]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The image of `d (g ⊗ g)` under a ring map. -/
theorem square_map {S : Type} [CommRing S] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (φ : F) (a b c d e : R) :
    (square !![a, b; c, d] e).map φ = square !![φ a, φ b; φ c, φ d] (φ e) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [square_apply, Matrix.map_apply, map_mul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> rfl

/-- A matrix that satisfies the equations and has an invertible entry at `(i, i)`, `(j, j)` is
`(g ⊗ g) / det g` for the block `g` of that entry, whose determinant is the entry. -/
theorem IsSquare.eq_square {N : Matrix Pair Pair R} (hN : IsSquare N) (i j : Fin 2) {d : R}
    (h : N (i, i) (j, j) * d = 1) : N = square (Matrix.of fun k l => N (i, k) (j, l)) d := by
  ext ⟨a, b⟩ ⟨c, e⟩
  rw [square_apply, Matrix.of_apply, Matrix.of_apply]
  have h' := hN.exchange i j a c i j b e
  linear_combination -(N (a, b) (c, e)) * h - d * h'

/-- The determinant of that block. -/
theorem IsSquare.det_block {N : Matrix Pair Pair R} (hN : IsSquare N) (i j : Fin 2) :
    (Matrix.of fun k l => N (i, k) (j, l)).det = N (i, i) (j, j) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  have h₀ := hN.exchange i j 0 0 i j 1 1
  have h₁ := hN.exchange i j 0 1 i j 1 0
  linear_combination h₀ - h₁ + N (i, i) (j, j) * hN.det

/-- A matrix that satisfies the equations, as a product of a lower triangular, a diagonal and an
upper triangular one, when an entry is invertible. -/
theorem IsSquare.eq_cell {N : Matrix Pair Pair R} (hN : IsSquare N) {d : R}
    (h : N (0, 0) (0, 0) * d = 1) :
    square !![N (0, 0) (0, 0), N (0, 0) (0, 0) * (N (0, 0) (0, 1) * d);
      N (0, 1) (0, 0) * d * N (0, 0) (0, 0),
      N (0, 1) (0, 0) * d * N (0, 0) (0, 0) * (N (0, 0) (0, 1) * d) + 1] d = N := by
  refine Eq.trans (congrArg₂ square ?_ rfl) (hN.eq_square 0 0 h).symm
  have h' := hN.det_block 0 0
  rw [Matrix.det_fin_two] at h'
  simp only [Matrix.of_apply] at h'
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination N (0, 0) (0, 1) * h
  · linear_combination N (0, 1) (0, 0) * h
  · linear_combination (N (0, 1) (0, 0) * N (0, 0) (0, 1) * d + N (0, 1) (0, 1) - 1) * h - d * h'

end Square

section Subgroups

variable (k : Type) [CommRing k]

/-- The diagonal torus: `diag(T, 1)`. -/
def torusAlg : Coord k →ₐ[k] AddMonoidAlgebra k ℤ :=
  lift
    (square !![(LaurentPolynomial.T 1 : LaurentPolynomial k), 0; 0, 1] (LaurentPolynomial.T (-1)))
    (isSquare_square (by
      rw [Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero, ← LaurentPolynomial.T_add]
      simp))

/-- The upper root homomorphism. -/
def upperAlg : Coord k →ₐ[k] Polynomial k :=
  lift (square !![1, Polynomial.X; 0, 1] 1) (isSquare_square (by simp [Matrix.det_fin_two_of]))

/-- The lower root homomorphism. -/
def lowerAlg : Coord k →ₐ[k] Polynomial k :=
  lift (square !![1, 0; Polynomial.X, 1] 1) (isSquare_square (by simp [Matrix.det_fin_two_of]))

variable {k} {R : Type} [CommRing R] [Algebra k R]

/-- The point that a matrix over another algebra defines. -/
theorem ptMat_comp_lift {A : Type} [CommRing A] [Algebra k A] (φ : A →ₐ[k] R)
    (N : Matrix Pair Pair A) (hN : IsSquare N) :
    ptMat R (Points.ofAlgHom k (Coord k) (φ.comp (lift N hN))) = N.map φ := by
  ext p q
  exact congrArg φ (lift_gen N hN p q)

/-- The values of the upper root homomorphism. -/
theorem ptMat_upper (x : R) : ptMat R (rootPoint (upperAlg k) x) = square !![1, x; 0, 1] 1 := by
  rw [rootPoint, upperAlg, ptMat_comp_lift, square_map, map_one, map_zero, Polynomial.aeval_X]

/-- The values of the lower root homomorphism. -/
theorem ptMat_lower (x : R) : ptMat R (rootPoint (lowerAlg k) x) = square !![1, 0; x, 1] 1 := by
  rw [rootPoint, lowerAlg, ptMat_comp_lift, square_map, map_one, map_zero, Polynomial.aeval_X]

/-- The points of the torus. -/
theorem ptMat_torus (t : Multiplicative ℤ →* R) : ptMat R (torusPoint (torusAlg k) t) =
    square !![t (Multiplicative.ofAdd 1), 0; 0, 1] (t (Multiplicative.ofAdd (-1))) := by
  rw [torusPoint, torusAlg, ptMat_comp_lift, square_map, map_one, map_zero, SLTwo.lift_T,
    SLTwo.lift_T]

/-- The upper root homomorphism is additive. -/
theorem upper_add (x y : R) :
    rootPoint (upperAlg k) (x + y) = rootPoint (upperAlg k) x * rootPoint (upperAlg k) y := by
  apply ptMat_injective
  simp only [map_mul, ptMat_upper, square_mul, Matrix.mul_fin_two, mul_one]
  congr 1
  refine SLTwo.mat_ext ?_ ?_ ?_ ?_ <;> ring

/-- The lower root homomorphism is additive. -/
theorem lower_add (x y : R) :
    rootPoint (lowerAlg k) (x + y) = rootPoint (lowerAlg k) x * rootPoint (lowerAlg k) y := by
  apply ptMat_injective
  simp only [map_mul, ptMat_lower, square_mul, Matrix.mul_fin_two, mul_one]
  congr 1
  refine SLTwo.mat_ext ?_ ?_ ?_ ?_ <;> ring

/-- The torus acts on the upper root group by the root `1`. -/
theorem torus_upper (t : Multiplicative ℤ →* R) (x : R) :
    torusPoint (torusAlg k) t * rootPoint (upperAlg k) x =
      rootPoint (upperAlg k) (t (Multiplicative.ofAdd 1) * x) * torusPoint (torusAlg k) t := by
  apply ptMat_injective
  simp only [map_mul, ptMat_upper, ptMat_torus, square_mul, Matrix.mul_fin_two, mul_one, one_mul]
  congr 1
  refine SLTwo.mat_ext ?_ ?_ ?_ ?_ <;> ring

/-- The torus acts on the lower root group by the root `-1`. -/
theorem torus_lower (t : Multiplicative ℤ →* R) (x : R) :
    torusPoint (torusAlg k) t * rootPoint (lowerAlg k) x =
      rootPoint (lowerAlg k) (t (Multiplicative.ofAdd (-1)) * x) * torusPoint (torusAlg k) t := by
  have h : t (Multiplicative.ofAdd (-1)) * t (Multiplicative.ofAdd 1) = 1 := by
    rw [← map_mul, ← ofAdd_add]; simp
  apply ptMat_injective
  simp only [map_mul, ptMat_lower, ptMat_torus, square_mul, Matrix.mul_fin_two, mul_one, one_mul]
  congr 1
  refine SLTwo.mat_ext ?_ ?_ ?_ ?_
  · ring
  · ring
  · linear_combination (-x) * h
  · ring

/-- The element of the normaliser at a unit of the upper root group. -/
theorem weyl_upper (x : Rˣ) (t : Multiplicative ℤ →* R)
    (h₁ : t (Multiplicative.ofAdd 1) = (x ^ 2 : Rˣ))
    (h₂ : t (Multiplicative.ofAdd (-1)) = ((x ^ 2)⁻¹ : Rˣ)) :
    rootPoint (upperAlg k) (x : R) * rootPoint (lowerAlg k) (-(↑x⁻¹ : R)) *
        rootPoint (upperAlg k) (x : R) =
      torusPoint (torusAlg k) t * (rootPoint (upperAlg k) 1 * rootPoint (lowerAlg k) (-1) *
        rootPoint (upperAlg k) 1) := by
  have h : (x : R) * (↑x⁻¹ : R) = 1 := Units.mul_inv x
  apply ptMat_injective
  simp only [map_mul, ptMat_upper, ptMat_lower, ptMat_torus, square_mul, Matrix.mul_fin_two, h₁,
    h₂, mul_one, one_mul, ← inv_pow, Units.val_pow_eq_pow_val]
  generalize (x : R) = a at *
  generalize (↑x⁻¹ : R) = b at *
  refine square_eq a ?_ ?_ ?_ ?_ ?_
  · linear_combination (a * b + 1) * h
  · linear_combination (-a) * h
  · linear_combination (-a ^ 2) * h
  · linear_combination (-1 : R) * h
  · linear_combination (-a) * h

/-- The element of the normaliser at a unit of the lower root group. -/
theorem weyl_lower (x : Rˣ) (t : Multiplicative ℤ →* R)
    (h₁ : t (Multiplicative.ofAdd 1) = ((x ^ 2)⁻¹ : Rˣ))
    (h₂ : t (Multiplicative.ofAdd (-1)) = (x ^ 2 : Rˣ)) :
    rootPoint (lowerAlg k) (x : R) * rootPoint (upperAlg k) (-(↑x⁻¹ : R)) *
        rootPoint (lowerAlg k) (x : R) =
      torusPoint (torusAlg k) t * (rootPoint (lowerAlg k) 1 * rootPoint (upperAlg k) (-1) *
        rootPoint (lowerAlg k) 1) := by
  have h : (x : R) * (↑x⁻¹ : R) = 1 := Units.mul_inv x
  apply ptMat_injective
  simp only [map_mul, ptMat_upper, ptMat_lower, ptMat_torus, square_mul, Matrix.mul_fin_two, h₁,
    h₂, mul_one, one_mul, ← inv_pow, Units.val_pow_eq_pow_val]
  generalize (x : R) = a at *
  generalize (↑x⁻¹ : R) = b at *
  refine square_eq b ?_ ?_ ?_ ?_ ?_
  · linear_combination (a * b + 1) * h
  · linear_combination (-b) * h
  · ring
  · linear_combination (1 - a * b) * h
  · linear_combination (-b) * h


variable (k)

/-- The torus on the entries: a diagonal matrix of monomials. -/
theorem torusAlg_gen (p q : Pair) : torusAlg k (gen k p q) =
    if p = q then (LaurentPolynomial.T (1 - p.1 - p.2) : LaurentPolynomial k) else 0 := by
  obtain ⟨i, l⟩ := p
  obtain ⟨j, m⟩ := q
  rw [torusAlg, lift_gen, square_apply]
  fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;>
    simp [-LaurentPolynomial.T_mul, ← LaurentPolynomial.T_add]

/-- The diagonal torus, as a homomorphism of groups. -/
def torus : Coord k →ₐc[k] AddMonoidAlgebra k ℤ :=
  BialgHom.ofAlgHom (torusAlg k)
    (algHom_ext fun p q => by
      simp only [AlgHom.comp_apply, Bialgebra.counitAlgHom_apply, counit_gen, torusAlg_gen]
      split_ifs <;> simp)
    (algHom_ext fun p q => by
      simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_gen, torusAlg_gen, map_sum,
        Algebra.TensorProduct.map_tmul]
      by_cases h : p = q <;> simp [h, TensorProduct.ite_tmul])

/-- The diagonal torus is a closed subgroup. -/
theorem torusAlg_surjective : Function.Surjective (torusAlg k) := by
  intro x
  induction x using AddMonoidAlgebra.induction_on with
  | of m =>
    have h : AddMonoidAlgebra.of k ℤ (Multiplicative.ofAdd m) = LaurentPolynomial.T m := rfl
    rw [h]
    obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
    · refine ⟨gen k (0, 0) (0, 0) ^ n, ?_⟩
      rw [map_pow, torusAlg_gen]
      simp
    · refine ⟨gen k (1, 1) (1, 1) ^ n, ?_⟩
      rw [map_pow, torusAlg_gen]
      simp
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | smul r x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨r • a, map_smul _ _ _⟩

/-- The upper unitriangular group is a closed subgroup. -/
theorem upperAlg_surjective : Function.Surjective (upperAlg k) := fun p =>
  ⟨Polynomial.aeval (gen k (0, 0) (0, 1)) p, by
    rw [← Polynomial.aeval_algHom_apply, upperAlg, lift_gen, square_apply]
    simp⟩

/-- The lower unitriangular group is a closed subgroup. -/
theorem lowerAlg_surjective : Function.Surjective (lowerAlg k) := fun p =>
  ⟨Polynomial.aeval (gen k (0, 1) (0, 0)) p, by
    rw [← Polynomial.aeval_algHom_apply, lowerAlg, lift_gen, square_apply]
    simp⟩

end Subgroups

section RootDatum

/-- The root datum of `PGL₂`, dual to that of `SL₂`. -/
def rootDatum : RootDatum (Fin 2) ℤ ℤ := SLTwo.rootDatum.flip

/-- The roots are `1` and `-1`. -/
theorem rootDatum_root (i : Fin 2) : rootDatum.root i = ![1, -1] i := rfl

/-- The coroots are `2` and `-2`. -/
theorem rootDatum_coroot (i : Fin 2) : rootDatum.coroot i = ![2, -2] i := rfl

/-- The base of the root `1`. -/
def base : rootDatum.Base := SLTwo.base.flip

/-- The only positive root is `1`. -/
theorem base_isPos_iff (i : Fin 2) : base.IsPos i ↔ i = 0 := by
  have h₀ : base.IsPos 0 := RootPairing.Base.isPos_of_mem_support (by simp [base, SLTwo.base])
  have h₁ : ¬ base.IsPos 1 := (RootPairing.Base.IsPos.neg_iff_not base 1).1 h₀
  fin_cases i <;> simp [h₀, h₁]

end RootDatum

section Cell

variable (k : Type) [CommRing k]

/-- The root homomorphisms. -/
def rootHom : Fin 2 → (Coord k →ₐ[k] Polynomial k) := ![upperAlg k, lowerAlg k]

/-- The functions on the big cell. -/
abbrev Cell : Type := MvPolynomial (Fin 2) (AddMonoidAlgebra k ℤ)

/-- The map from the big cell to `PGL₂`, on functions. -/
def cellMap : Coord k →ₐ[k] Cell k := bigCellMap (torusAlg k) (rootHom k) [1] [0]

/-- The monomial `T ^ n` on the big cell. -/
def mono (n : ℤ) : Cell k := MvPolynomial.C (LaurentPolynomial.T n : LaurentPolynomial k)

/-- The monomials multiply by adding exponents. -/
theorem mono_add (m n : ℤ) : mono k (m + n) = mono k m * mono k n := by
  rw [mono, LaurentPolynomial.T_add, map_mul]; rfl

/-- The monomial of exponent zero. -/
theorem mono_zero : mono k 0 = 1 := by rw [mono, LaurentPolynomial.T_zero, map_one]

/-- The monomials of exponents one and minus one. -/
theorem mono_mul_mono : mono k 1 * mono k (-1) = 1 := by
  rw [← mono_add, add_neg_cancel, mono_zero]

/-- The matrix of the big cell. -/
theorem cellMap_gen (p q : Pair) : cellMap k (gen k p q) =
    square !![mono k 1, mono k 1 * MvPolynomial.X 0; MvPolynomial.X 1 * mono k 1,
      MvPolynomial.X 1 * mono k 1 * MvPolynomial.X 0 + 1] (mono k (-1)) p q := by
  have h : cellMap k (gen k p q) = ptMat _ (rootPoint (lowerAlg k) (MvPolynomial.X 1) *
      torusPoint (torusAlg k) ((MvPolynomial.C : AddMonoidAlgebra k ℤ →+* _).toMonoidHom.comp
        (AddMonoidAlgebra.of k ℤ)) * rootPoint (upperAlg k) (MvPolynomial.X 0)) p q := by
    simp [cellMap, bigCellMap, ptMat, toMat, rootHom]
  have e (n : ℤ) : (MvPolynomial.C : AddMonoidAlgebra k ℤ →+* Cell k).toMonoidHom.comp
      (AddMonoidAlgebra.of k ℤ) (Multiplicative.ofAdd n) = mono k n := rfl
  rw [h, map_mul, map_mul, ptMat_lower, ptMat_torus, ptMat_upper, square_mul, square_mul, e, e]
  refine congrFun (congrFun (congrArg₂ square ?_ (by ring)) p) q
  simp only [Matrix.mul_fin_two]
  refine SLTwo.mat_ext ?_ ?_ ?_ ?_ <;> ring

/-- The function that is a unit on the big cell. -/
theorem cellMap_unit : cellMap k (gen k (0, 0) (0, 0)) = mono k 1 := by
  rw [cellMap_gen, square_apply]
  simp only [Matrix.of_apply, Matrix.cons_val]
  linear_combination mono k 1 * mono_mul_mono k

/-- The coordinate of the upper root group. -/
theorem cellMap_upper :
    cellMap k (gen k (0, 0) (0, 1)) = MvPolynomial.X 0 * cellMap k (gen k (0, 0) (0, 0)) := by
  rw [cellMap_unit, cellMap_gen, square_apply]
  simp only [Matrix.of_apply, Matrix.cons_val]
  linear_combination mono k 1 * MvPolynomial.X 0 * mono_mul_mono k

/-- The coordinate of the lower root group. -/
theorem cellMap_lower :
    cellMap k (gen k (0, 1) (0, 0)) = MvPolynomial.X 1 * cellMap k (gen k (0, 0) (0, 0)) := by
  rw [cellMap_unit, cellMap_gen, square_apply]
  simp only [Matrix.of_apply, Matrix.cons_val]
  linear_combination mono k 1 * MvPolynomial.X 1 * mono_mul_mono k

/-- The functions on the big cell that a power of the unit takes to a function on `PGL₂`. -/
def extendable : Subalgebra k (Cell k) where
  carrier := {a | ∃ (h : Coord k) (n : ℕ), a * cellMap k (gen k (0, 0) (0, 0)) ^ n = cellMap k h}
  mul_mem' := by
    rintro a b ⟨h, m, hm⟩ ⟨h', n, hn⟩
    refine ⟨h * h', m + n, ?_⟩
    rw [map_mul, ← hm, ← hn]
    ring
  add_mem' := by
    rintro a b ⟨h, m, hm⟩ ⟨h', n, hn⟩
    refine ⟨h * gen k (0, 0) (0, 0) ^ n + h' * gen k (0, 0) (0, 0) ^ m, m + n, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hm, ← hn]
    ring
  algebraMap_mem' r := ⟨algebraMap k _ r, 0, by rw [pow_zero, mul_one, AlgHom.commutes]⟩

/-- Every function on the big cell is one. -/
theorem mem_extendable (a : Cell k) : a ∈ extendable k := by
  have hu : mono k 1 ∈ extendable k := ⟨gen k (0, 0) (0, 0), 0, by
    rw [pow_zero, mul_one, cellMap_unit]⟩
  have hv : mono k (-1) ∈ extendable k := ⟨1, 1, by
    rw [pow_one, cellMap_unit, map_one, mul_comm, mono_mul_mono]⟩
  have hT (n : ℤ) : mono k n ∈ extendable k := by
    induction n using Int.induction_on with
    | zero => rw [mono_zero]; exact one_mem _
    | succ i hi => rw [mono_add]; exact mul_mem hi hu
    | pred i hi => rw [sub_eq_add_neg, mono_add]; exact mul_mem hi hv
  induction a using MvPolynomial.induction_on with
  | C a =>
    induction a using AddMonoidAlgebra.induction_on with
    | of m => exact hT m
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x hx =>
      rw [Algebra.smul_def, map_mul]
      exact mul_mem (Subalgebra.algebraMap_mem _ r) hx
  | add p q hp hq => exact add_mem hp hq
  | mul_X p i hp =>
    refine mul_mem hp ?_
    fin_cases i
    · exact ⟨gen k (0, 0) (0, 1), 1, by rw [pow_one, cellMap_upper]; rfl⟩
    · exact ⟨gen k (0, 1) (0, 0), 1, by rw [pow_one, cellMap_lower]; rfl⟩

/-- `PGL₂` where the unit of the big cell is invertible. -/
abbrev Loc : Type := Localization.Away (gen k (0, 0) (0, 0))

/-- The unit. -/
def locUnit : (Loc k)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := Loc k) (gen k (0, 0) (0, 0))).unit

/-- The inverse of the map from the big cell. -/
def locMap : Cell k →ₐ[k] Loc k :=
  MvPolynomial.aevalTower
    (AddMonoidAlgebra.lift k (Loc k) ℤ
      ((Units.coeHom (Loc k)).comp (zpowersHom (Loc k)ˣ (locUnit k))))
    ![algebraMap (Coord k) (Loc k) (gen k (0, 0) (0, 1)) * ↑(locUnit k)⁻¹,
      algebraMap (Coord k) (Loc k) (gen k (0, 1) (0, 0)) * ↑(locUnit k)⁻¹]

/-- It is an inverse. -/
theorem locMap_comp :
    (locMap k).comp (cellMap k) = IsScalarTower.toAlgHom k (Coord k) (Loc k) := by
  have hu : (locUnit k : Loc k) * (↑(locUnit k)⁻¹ : Loc k) = 1 := Units.mul_inv _
  have e (n : ℤ) : locMap k (mono k n) = ((locUnit k ^ n : (Loc k)ˣ) : Loc k) := by
    simp [locMap, mono, SLTwo.lift_T]
  have e₀ : locMap k (MvPolynomial.X 0) =
      algebraMap (Coord k) (Loc k) (gen k (0, 0) (0, 1)) * ↑(locUnit k)⁻¹ := by
    simp [locMap]
  have e₁ : locMap k (MvPolynomial.X 1) =
      algebraMap (Coord k) (Loc k) (gen k (0, 1) (0, 0)) * ↑(locUnit k)⁻¹ := by
    simp [locMap]
  refine algHom_ext fun p q => (congrArg (locMap k) (cellMap_gen k p q)).trans ?_
  have h := square_map (locMap k) (mono k 1) (mono k 1 * MvPolynomial.X 0)
    (MvPolynomial.X 1 * mono k 1) (MvPolynomial.X 1 * mono k 1 * MvPolynomial.X 0 + 1) (mono k (-1))
  simp only [map_add, map_mul, map_one, e, e₀, e₁, zpow_one, _root_.zpow_neg_one] at h
  exact (congrFun (congrFun h p) q).trans
    (congrFun (congrFun (((isSquare_gen k).map (algebraMap (Coord k) (Loc k))).eq_cell hu) p) q)

/-- A function that vanishes on the big cell is killed by a power of its unit. -/
theorem exists_mul_pow_eq_zero {h : Coord k} (h₀ : cellMap k h = 0) :
    ∃ n : ℕ, gen k (0, 0) (0, 0) ^ n * h = 0 := by
  have h₁ : algebraMap (Coord k) (Loc k) h = 0 := by
    have e := congrArg (fun f => f h) (locMap_comp k)
    simp only [AlgHom.comp_apply, h₀, map_zero] at e
    exact e.symm
  obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers (gen k (0, 0) (0, 0))) (Loc k) h).1 h₁
  exact ⟨n, hn⟩

/-- Multiplication by the nontrivial element of the Weyl group. -/
def weylMap : Coord k →ₐ[k] Coord k :=
  lift (gen k * square !![0, -1; 1, 0] 1)
    ((isSquare_gen k).mul (isSquare_square (by simp [Matrix.det_fin_two_of])))

/-- It takes the unit of the big cell to the square of another entry. -/
theorem weylMap_unit : weylMap k (gen k (0, 0) (0, 0)) = gen k (0, 0) (1, 1) := by
  rw [weylMap, lift_gen, Matrix.mul_apply, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, square_apply]

/-- It takes that square to the unit of the big cell. -/
theorem weylMap_other : weylMap k (gen k (0, 0) (1, 1)) = gen k (0, 0) (0, 0) := by
  rw [weylMap, lift_gen, Matrix.mul_apply, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, square_apply]

/-- It is an involution. -/
theorem weylMap_weylMap (h : Coord k) : weylMap k (weylMap k h) = h := by
  set W : Matrix Pair Pair (Coord k) := square !![0, -1; 1, 0] 1 with hW
  have e₁ : (gen k).map (weylMap k) = gen k * W := by
    ext p q
    rw [Matrix.map_apply, weylMap, lift_gen]
  have e₂ : W.map (weylMap k) = W := by
    rw [hW, square_map, map_zero, map_neg, map_one]
  have e₃ : W * W = 1 := by
    rw [hW, square_mul]
    ext ⟨i, k⟩ ⟨j, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [square_apply]
  have e : (weylMap k).comp (weylMap k) = AlgHom.id k (Coord k) := algHom_ext fun p q => by
    have e₄ : ((gen k).map (weylMap k)).map (weylMap k) = gen k := by
      rw [e₁, Matrix.map_mul, e₁, e₂, Matrix.mul_assoc, e₃, Matrix.mul_one]
    exact congrFun (congrFun e₄ p) q
  exact congrArg (fun f => f h) e

/-- The functions on `PGL₂` are determined by their values on the big cell. -/
theorem cellMap_injective [IsDomain k] : Function.Injective (cellMap k) := by
  rw [injective_iff_map_eq_zero]
  intro h h₀
  obtain ⟨m, hm⟩ := exists_mul_pow_eq_zero k h₀
  have h₁ : cellMap k (weylMap k h) = 0 := by
    have e := congrArg (fun f => cellMap k (weylMap k f)) hm
    simp only [map_mul, map_pow, weylMap_unit, map_zero] at e
    refine (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ ?_)
    have hu : mono k 1 * mono k (-1) ≠ 0 := by rw [mono_mul_mono]; exact one_ne_zero
    have hX : (MvPolynomial.X 0 : Cell k) ≠ 0 := MvPolynomial.X_ne_zero 0
    rw [cellMap_gen, square_apply]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul hu) hX)
      (mul_ne_zero (left_ne_zero_of_mul hu) hX)) (right_ne_zero_of_mul hu)
  obtain ⟨n, hn⟩ := exists_mul_pow_eq_zero k h₁
  have hn' : gen k (0, 0) (1, 1) ^ n * h = 0 := by
    have e := congrArg (weylMap k) hn
    rwa [map_mul, map_pow, weylMap_unit, weylMap_weylMap, map_zero] at e
  have hs := isSquare_gen k
  have hc : IsCoprime (gen k (0, 1) (0, 1)) (gen k (0, 1) (1, 0)) :=
    ⟨1, -1, by linear_combination hs.det⟩
  obtain ⟨a, b, hab⟩ := (hc.pow (m := 2) (n := 2)).pow (m := m) (n := n)
  have e₁ : (gen k (0, 1) (0, 1) ^ 2) ^ m * h = 0 := by
    rw [pow_two, hs.exchange, mul_pow, mul_right_comm, hm, zero_mul]
  have e₂ : (gen k (0, 1) (1, 0) ^ 2) ^ n * h = 0 := by
    rw [pow_two, hs.exchange, mul_pow, mul_right_comm, hn', zero_mul]
  linear_combination a * e₁ + b * e₂ - h * hab

/-- The big cell is a dense principal open subset of `PGL₂`. -/
theorem isDenseBasicOpenImmersion_cellMap [IsDomain k] : IsDenseBasicOpenImmersion (cellMap k) :=
  ⟨cellMap_injective k, gen k (0, 0) (0, 0),
    IsUnit.of_mul_eq_one _ (by rw [cellMap_unit]; exact mono_mul_mono k), mem_extendable k⟩

/-- The upper root homomorphism belongs to the root `1`. -/
theorem isRootHom_upper : IsRootHom (torusAlg k) (1 : ℤ) (upperAlg k) :=
  ⟨upperAlg_surjective k, upper_add _ _, mul_inv_eq_iff_eq_mul.2 (torus_upper _ _)⟩

/-- The lower root homomorphism belongs to the root `-1`. -/
theorem isRootHom_lower : IsRootHom (torusAlg k) (-1 : ℤ) (lowerAlg k) :=
  ⟨lowerAlg_surjective k, lower_add _ _, mul_inv_eq_iff_eq_mul.2 (torus_lower _ _)⟩

/-- `PGL₂` as a split reductive group over a domain, with the diagonal torus. -/
def splitReductiveGroup [IsDomain k] : SplitReductiveGroup k (Coord k) (Fin 2) ℤ ℤ where
  rootDatum := rootDatum
  torus := torus k
  torus_surjective := torusAlg_surjective k
  exists_rootHom := by
    refine ⟨rootHom k, ?_, ?_, base, [1], [0], by simp, by simp, ?_, ?_,
      isDenseBasicOpenImmersion_cellMap k⟩
    · intro i
      fin_cases i
      · exact isRootHom_upper k
      · exact isRootHom_lower k
    · intro i
      rw [mul_inv_eq_iff_eq_mul]
      fin_cases i
      · exact weyl_upper _ _ rfl rfl
      · exact weyl_lower _ _ rfl rfl
    · intro i
      rw [base_isPos_iff]
      fin_cases i <;> simp
    · intro i
      rw [base_isPos_iff]
      simp

end Cell

end ComplementaryLemmas.PGLTwo
