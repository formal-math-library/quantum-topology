/-
`SL₂` as a split reductive group, by its Hopf algebra.
-/
import Canon.AlgebraicGeometry.Group.Reductive.Pinning
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# `SL₂` as a split reductive group

Over a commutative ring `k` the coordinate ring `HopfAlgebra.SLTwo.Coord k` of `2 × 2` matrices of
determinant one is a Hopf algebra, whose points are those matrices (`ptMat`, `toHom`). Over a
domain it is the split reductive group `G k` with the diagonal torus `torusAlg k` and the root
homomorphisms `upperAlg k` and `lowerAlg k` onto the two unitriangular subgroups.
-/

noncomputable section

namespace HopfAlgebra.SLTwo


open MvPolynomial Matrix TensorProduct

noncomputable section

variable (k : Type) [CommRing k]

/-- The defining relation `det - 1`. -/
def rel : MvPolynomial (Fin 2 × Fin 2) k :=
  (Matrix.of fun i j : Fin 2 => (X (i, j) : MvPolynomial (Fin 2 × Fin 2) k)).det - 1

/-- The defining ideal. -/
def I : Ideal (MvPolynomial (Fin 2 × Fin 2) k) := Ideal.span {rel k}

/-- The coordinate ring of `SL₂`. -/
def Coord : Type := MvPolynomial (Fin 2 × Fin 2) k ⧸ I k

/-- The ring structure of the coordinate ring. -/
instance : CommRing (Coord k) :=
  inferInstanceAs (CommRing (MvPolynomial (Fin 2 × Fin 2) k ⧸ I k))

/-- The algebra structure of the coordinate ring. -/
instance : Algebra k (Coord k) :=
  inferInstanceAs (Algebra k (MvPolynomial (Fin 2 × Fin 2) k ⧸ I k))

/-- the quotient map -/
def mk : MvPolynomial (Fin 2 × Fin 2) k →ₐ[k] Coord k := Ideal.Quotient.mkₐ k (I k)

/-- Every element of the coordinate ring is the class of a polynomial in the entries. -/
lemma mk_surjective : Function.Surjective (mk k) := Ideal.Quotient.mkₐ_surjective k (I k)

/-- The kernel of the quotient map is the defining ideal. -/
lemma mk_eq_zero_iff (p : MvPolynomial (Fin 2 × Fin 2) k) : mk k p = 0 ↔ p ∈ I k :=
  Ideal.Quotient.eq_zero_iff_mem

/-- The generators. -/
def gen (i j : Fin 2) : Coord k := mk k (X (i, j))

/-- The generic matrix. -/
def M : Matrix (Fin 2) (Fin 2) (Coord k) := Matrix.of (gen k)

/-- The entries of the generic matrix are the generators. -/
@[simp] lemma M_apply (i j : Fin 2) : M k i j = gen k i j := rfl

/-- The generic matrix has determinant one. -/
lemma det_M : (M k).det = 1 := by
  have h : mk k (rel k) = 0 := (mk_eq_zero_iff k _).2 (Ideal.subset_span rfl)
  rw [rel, map_sub, map_one, sub_eq_zero, AlgHom.map_det] at h
  rw [← h]
  congr 1

/-- The determinant relation between the four generators. -/
lemma gen_rel : gen k 0 0 * gen k 1 1 - gen k 0 1 * gen k 1 0 = 1 := by
  have := det_M k
  rwa [Matrix.det_fin_two] at this

variable {k}
variable {R : Type} [CommRing R] [Algebra k R]

/-- The universal property: a matrix of determinant one gives an algebra map. -/
def lift (N : Matrix (Fin 2) (Fin 2) R) (hN : N.det = 1) : Coord k →ₐ[k] R :=
  Ideal.Quotient.liftₐ (I k) (aeval fun p : Fin 2 × Fin 2 => N p.1 p.2) (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, rel, map_sub, map_one, AlgHom.map_det]
    have : (aeval fun p : Fin 2 × Fin 2 => N p.1 p.2).mapMatrix
        (Matrix.of fun i j : Fin 2 => (X (i, j) : MvPolynomial (Fin 2 × Fin 2) k)) = N := by
      ext i j
      simp
    rw [this, hN, sub_self, mul_zero])

/-- The map of a matrix sends each generator to that entry. -/
@[simp] lemma lift_gen (N : Matrix (Fin 2) (Fin 2) R) (hN : N.det = 1) (i j : Fin 2) :
    lift (k := k) N hN (gen k i j) = N i j := by
  have h : (lift (k := k) N hN).comp (mk k) = aeval fun p : Fin 2 × Fin 2 => N p.1 p.2 :=
    Ideal.Quotient.liftₐ_comp ..
  have h2 := congrArg (fun f => f (X (i, j))) h
  simpa [gen] using h2

/-- Algebra maps out of the coordinate ring agree when they agree on the generators. -/
lemma algHom_ext {f g : Coord k →ₐ[k] R} (h : ∀ i j, f (gen k i j) = g (gen k i j)) : f = g := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  rintro ⟨i, j⟩
  exact h i j

variable (k) in
/-- The matrix entries generate the coordinate ring. -/
lemma adjoin_gen : Algebra.adjoin k (Set.range fun p : Fin 2 × Fin 2 => gen k p.1 p.2) = ⊤ := by
  have h := congrArg (Subalgebra.map (mk k))
    (MvPolynomial.adjoin_range_X (R := k) (σ := Fin 2 × Fin 2))
  rw [Algebra.map_top, AlgHom.map_adjoin, ← Set.range_comp,
    (AlgHom.range_eq_top _).2 (mk_surjective k)] at h
  exact h

end



open MvPolynomial Matrix TensorProduct

noncomputable section

variable (k : Type) [CommRing k]

/-- Comultiplication as an algebra map. -/
def comulAlg : Coord k →ₐ[k] Coord k ⊗[k] Coord k :=
  lift ((Algebra.TensorProduct.includeLeft : Coord k →ₐ[k] Coord k ⊗[k] Coord k).mapMatrix (M k) *
        (Algebra.TensorProduct.includeRight : Coord k →ₐ[k] Coord k ⊗[k] Coord k).mapMatrix (M k))
    (by
    rw [det_mul, ← AlgHom.map_det, ← AlgHom.map_det, det_M, map_one, map_one, mul_one])

/-- Comultiplication is the product of matrices. -/
lemma comulAlg_gen (i j : Fin 2) :
    comulAlg k (gen k i j) = gen k i 0 ⊗ₜ[k] gen k 0 j + gen k i 1 ⊗ₜ[k] gen k 1 j := by
  simp [comulAlg, Matrix.mul_apply, Fin.sum_univ_two]

/-- Counit as an algebra map. -/
def counitAlg : Coord k →ₐ[k] k := lift (1 : Matrix (Fin 2) (Fin 2) k) det_one

/-- The counit is the identity matrix. -/
lemma counitAlg_gen (i j : Fin 2) :
    counitAlg k (gen k i j) = if i = j then 1 else 0 := by
  simp [counitAlg, Matrix.one_apply]

/-- Antipode as an algebra map. -/
def antipodeAlg : Coord k →ₐ[k] Coord k :=
  lift (adjugate (M k)) (by rw [det_adjugate, det_M, one_pow])

/-- The antipode is the adjugate matrix. -/
lemma antipodeAlg_gen (i j : Fin 2) :
    antipodeAlg k (gen k i j) = adjugate (M k) i j := by
  simp [antipodeAlg]

/-- Comultiplication is coassociative. -/
lemma coassoc_aux : (Algebra.TensorProduct.assoc k k k (Coord k) (Coord k) (Coord k)).toAlgHom.comp
      ((Algebra.TensorProduct.map (comulAlg k) (.id k (Coord k))).comp (comulAlg k))
      = (Algebra.TensorProduct.map (.id k (Coord k)) (comulAlg k)).comp (comulAlg k) := by
  apply algHom_ext
  intro i j
  simp only [AlgHom.comp_apply, comulAlg_gen, map_add, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, TensorProduct.add_tmul, TensorProduct.tmul_add]
  simp
  abel

/-- The counit is a left unit for comultiplication. -/
lemma rTensor_aux : (Algebra.TensorProduct.map (counitAlg k) (.id k (Coord k))).comp (comulAlg k)
      = (Algebra.TensorProduct.lid k (Coord k)).symm := by
  apply algHom_ext
  rw [Fin.forall_fin_two]
  constructor <;> intro j <;>
  simp [AlgHom.comp_apply, comulAlg_gen, map_add, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, counitAlg_gen]

/-- The counit is a right unit for comultiplication. -/
lemma lTensor_aux : (Algebra.TensorProduct.map (.id k (Coord k)) (counitAlg k)).comp (comulAlg k)
      = (Algebra.TensorProduct.rid k k (Coord k)).symm := by
  apply algHom_ext
  intro i
  rw [Fin.forall_fin_two]
  constructor <;>
  simp [AlgHom.comp_apply, comulAlg_gen, map_add, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, counitAlg_gen]

/-- The coordinate ring is a bialgebra. -/
instance instBialgebra : Bialgebra k (Coord k) :=
  Bialgebra.ofAlgHom (comulAlg k) (counitAlg k) (coassoc_aux k) (rTensor_aux k) (lTensor_aux k)

/-- The comultiplication of a generator. -/
lemma comul_gen (i j : Fin 2) :
    Coalgebra.comul (R := k) (gen k i j) = gen k i 0 ⊗ₜ[k] gen k 0 j + gen k i 1 ⊗ₜ[k] gen k 1 j :=
  comulAlg_gen k i j

/-- The counit of a generator. -/
lemma counit_gen (i j : Fin 2) :
    Coalgebra.counit (R := k) (gen k i j) = if i = j then 1 else 0 :=
  counitAlg_gen k i j

/-- Adjugate times generic matrix is the identity, entrywise. -/
lemma adj_mul (i j : Fin 2) : adjugate (M k) i 0 * gen k 0 j + adjugate (M k) i 1 * gen k 1 j =
    if i = j then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.adjugate_mul (M k)) i) j
  rw [det_M, one_smul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h
  exact h

/-- Generic matrix times adjugate is the identity, entrywise. -/
lemma mul_adj (i j : Fin 2) : gen k i 0 * adjugate (M k) 0 j + gen k i 1 * adjugate (M k) 1 j =
    if i = j then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mul_adjugate (M k)) i) j
  rw [det_M, one_smul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h
  exact h

/-- The antipode is a left inverse for convolution. -/
lemma antipode_aux1 : (Algebra.TensorProduct.lift (antipodeAlg k) (.id k (Coord k))
      fun _ _ => Commute.all _ _).comp (Bialgebra.comulAlgHom k (Coord k)) =
      (Algebra.ofId k (Coord k)).comp (Bialgebra.counitAlgHom k (Coord k)) := by
  apply algHom_ext
  intro i j
  simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, Bialgebra.counitAlgHom_apply,
    comul_gen, counit_gen, map_add, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply,
    antipodeAlg_gen, adj_mul]
  split_ifs <;> simp

/-- The antipode is a right inverse for convolution. -/
lemma antipode_aux2 : (Algebra.TensorProduct.lift (.id k (Coord k)) (antipodeAlg k)
      fun _ _ => Commute.all _ _).comp (Bialgebra.comulAlgHom k (Coord k)) =
      (Algebra.ofId k (Coord k)).comp (Bialgebra.counitAlgHom k (Coord k)) := by
  apply algHom_ext
  intro i j
  simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, Bialgebra.counitAlgHom_apply,
    comul_gen, counit_gen, map_add, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply,
    antipodeAlg_gen, mul_adj]
  split_ifs <;> simp

/-- The coordinate ring is a Hopf algebra. -/
instance instHopfAlgebra : HopfAlgebra k (Coord k) :=
  HopfAlgebra.ofAlgHom (antipodeAlg k) (antipode_aux1 k) (antipode_aux2 k)

end



open Matrix TensorProduct HopfAlgebra WithConv

noncomputable section

variable {k : Type} [CommRing k]
variable (R : Type) [CommRing R] [Algebra k R]

/-- The matrix of an algebra map out of the coordinate ring, as a monoid hom for convolution. -/
def toMat : WithConv (Coord k →ₐ[k] R) →* Matrix (Fin 2) (Fin 2) R where
  toFun f := Matrix.of fun i j => f.ofConv (gen k i j)
  map_one' := by
    ext i j
    simp [AlgHom.convOne_apply, counit_gen, Matrix.one_apply]
  map_mul' f g := by
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_two, AlgHom.convMul_apply, comul_gen]

/-- The entries of the matrix of an algebra map. -/
lemma toMat_apply (f : WithConv (Coord k →ₐ[k] R)) (i j : Fin 2) :
    toMat R f i j = f.ofConv (gen k i j) := rfl

/-- An algebra map is determined by its matrix. -/
lemma toMat_injective : Function.Injective (toMat (k := k) R) := by
  intro f g h
  apply WithConv.ofConv_injective
  apply algHom_ext
  intro i j
  exact congrFun (congrFun h i) j

/-- The matrix of a point. -/
def ptMat : Points k (Coord k) R →* Matrix (Fin 2) (Fin 2) R := (toMat R).comp (Units.coeHom _)

/-- A point is determined by its matrix. -/
lemma ptMat_injective : Function.Injective (ptMat (k := k) R) :=
  (toMat_injective R).comp Units.val_injective

/-- The matrix of the point of an algebra map. -/
lemma ptMat_ofAlgHom (f : Coord k →ₐ[k] R) :
    ptMat R (Points.ofAlgHom k (Coord k) f) = Matrix.of fun i j => f (gen k i j) := rfl

/-- The matrix of a value of a one-parameter subgroup. -/
lemma ptMat_rootPoint (u : Coord k →ₐ[k] Polynomial k) (x : R) :
    ptMat R (rootPoint u x) = Matrix.of fun i j => Polynomial.aeval x (u (gen k i j)) := rfl

/-- The matrix of a point of a torus. -/
lemma ptMat_torusPoint {X : Type} [AddCommGroup X] (torus : Coord k →ₐ[k] AddMonoidAlgebra k X)
    (t : Multiplicative X →* R) :
    ptMat R (torusPoint torus t) =
      Matrix.of fun i j => AddMonoidAlgebra.lift k R X t (torus (gen k i j)) := rfl

/-- The matrix of a point transported along an algebra map. -/
lemma ptMat_pointsMap {S : Type} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
    (p : Points k (Coord k) R) :
    ptMat S (pointsMap k (Coord k) φ p) = (ptMat R p).map φ := rfl

end



open Matrix HopfAlgebra WithConv

noncomputable section

variable (k : Type) [CommRing k]

/-- The torus, as an algebra map. -/
def torusAlg : Coord k →ₐ[k] AddMonoidAlgebra k ℤ :=
  lift !![(LaurentPolynomial.T 1 : LaurentPolynomial k), 0; 0, LaurentPolynomial.T (-1)] (by
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero, ← LaurentPolynomial.T_add]
    simp)

/-- The torus on the generators is the diagonal matrix. -/
lemma torusAlg_gen (i j : Fin 2) : torusAlg k (gen k i j) =
    (!![(LaurentPolynomial.T 1 : LaurentPolynomial k), 0; 0, LaurentPolynomial.T (-1)]) i j :=
  lift_gen _ _ i j

/-- The upper root homomorphism. -/
def upperAlg : Coord k →ₐ[k] Polynomial k :=
  lift !![1, Polynomial.X; 0, 1] (by simp [Matrix.det_fin_two_of])

/-- The lower root homomorphism. -/
def lowerAlg : Coord k →ₐ[k] Polynomial k :=
  lift !![1, 0; Polynomial.X, 1] (by simp [Matrix.det_fin_two_of])

/-- The upper root homomorphism on the generators. -/
lemma upperAlg_gen (i j : Fin 2) : upperAlg k (gen k i j) =
    (!![1, Polynomial.X; 0, 1] : Matrix (Fin 2) (Fin 2) (Polynomial k)) i j :=
  lift_gen _ _ i j

/-- The lower root homomorphism on the generators. -/
lemma lowerAlg_gen (i j : Fin 2) : lowerAlg k (gen k i j) =
    (!![1, 0; Polynomial.X, 1] : Matrix (Fin 2) (Fin 2) (Polynomial k)) i j :=
  lift_gen _ _ i j

variable {k}
variable {R : Type} [CommRing R] [Algebra k R]

/-- The values of the upper root homomorphism are upper unitriangular. -/
lemma ptMat_upper (x : R) : ptMat R (rootPoint (upperAlg k) x) = !![1, x; 0, 1] := by
  rw [ptMat_rootPoint]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperAlg_gen]

/-- The values of the lower root homomorphism are lower unitriangular. -/
lemma ptMat_lower (x : R) : ptMat R (rootPoint (lowerAlg k) x) = !![1, 0; x, 1] := by
  rw [ptMat_rootPoint]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerAlg_gen]

/-- A character evaluates a Laurent monomial at its exponent. -/
lemma lift_T (t : Multiplicative ℤ →* R) (n : ℤ) :
    AddMonoidAlgebra.lift k R ℤ t (LaurentPolynomial.T n : LaurentPolynomial k) =
      t (Multiplicative.ofAdd n) := by
  rw [LaurentPolynomial.T, AddMonoidAlgebra.lift_single, one_smul]

/-- The points of the torus are diagonal matrices. -/
lemma ptMat_torus (t : Multiplicative ℤ →* R) : ptMat R (torusPoint (torusAlg k) t) =
    !![t (Multiplicative.ofAdd 1), 0; 0, t (Multiplicative.ofAdd (-1))] := by
  rw [ptMat_torusPoint]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [torusAlg_gen, lift_T]

end



open Matrix HopfAlgebra WithConv TensorProduct

noncomputable section

variable (k : Type) [CommRing k]

/-- The torus, as a bialgebra map. -/
def torus : Coord k →ₐc[k] AddMonoidAlgebra k ℤ :=
  BialgHom.ofAlgHom (torusAlg k)
    (algHom_ext fun i j => by
      simp only [AlgHom.comp_apply, Bialgebra.counitAlgHom_apply, counit_gen, torusAlg_gen]
      fin_cases i <;> fin_cases j <;> simp)
    (algHom_ext fun i j => by
      simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_gen, torusAlg_gen, map_add,
        Algebra.TensorProduct.map_tmul]
      fin_cases i <;> fin_cases j <;> simp)

/-- The torus as an algebra map. -/
lemma torus_coe :
    ((torus k : Coord k →ₐc[k] AddMonoidAlgebra k ℤ) : Coord k →ₐ[k] AddMonoidAlgebra k ℤ)
    = torusAlg k := rfl

/-- The diagonal torus is a closed subgroup. -/
lemma torusAlg_surjective : Function.Surjective (torusAlg k) := by
  intro x
  induction x using AddMonoidAlgebra.induction_on with
  | of m =>
    have h : AddMonoidAlgebra.of k ℤ (Multiplicative.ofAdd m) = LaurentPolynomial.T m := rfl
    rw [h]
    obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
    · refine ⟨gen k 0 0 ^ n, ?_⟩
      rw [map_pow, torusAlg_gen]
      simp
    · refine ⟨gen k 1 1 ^ n, ?_⟩
      rw [map_pow, torusAlg_gen]
      simp
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | smul r x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨r • a, map_smul _ _ _⟩

/-- The bialgebra map of the torus is surjective. -/
lemma torus_surjective : Function.Surjective (torus k) := torusAlg_surjective k

/-- The upper unitriangular group is a closed subgroup. -/
lemma upperAlg_surjective : Function.Surjective (upperAlg k) := by
  intro p
  refine ⟨Polynomial.aeval (gen k 0 1) p, ?_⟩
  rw [← Polynomial.aeval_algHom_apply, upperAlg_gen]
  simp

/-- The lower unitriangular group is a closed subgroup. -/
lemma lowerAlg_surjective : Function.Surjective (lowerAlg k) := by
  intro p
  refine ⟨Polynomial.aeval (gen k 1 0) p, ?_⟩
  rw [← Polynomial.aeval_algHom_apply, lowerAlg_gen]
  simp

end



open Matrix HopfAlgebra WithConv

noncomputable section

/-- Two matrices with equal entries are equal. -/
lemma mat_ext {R : Type} {a b c d a' b' c' d' : R} (h1 : a = a') (h2 : b = b') (h3 : c = c')
    (h4 : d = d') : !![a, b; c, d] = !![a', b'; c', d'] := by
  subst h1 h2 h3 h4; rfl

variable {k : Type} [CommRing k] {R : Type} [CommRing R] [Algebra k R]

/-- The upper root homomorphism is additive. -/
lemma upper_add (x y : R) :
    rootPoint (upperAlg k) (x + y) = rootPoint (upperAlg k) x * rootPoint (upperAlg k) y := by
  apply ptMat_injective
  simp only [map_mul, ptMat_upper, Matrix.mul_fin_two]
  refine mat_ext ?_ ?_ ?_ ?_ <;> ring

/-- The lower root homomorphism is additive. -/
lemma lower_add (x y : R) :
    rootPoint (lowerAlg k) (x + y) = rootPoint (lowerAlg k) x * rootPoint (lowerAlg k) y := by
  apply ptMat_injective
  simp only [map_mul, ptMat_lower, Matrix.mul_fin_two]
  refine mat_ext ?_ ?_ ?_ ?_ <;> ring

/-- The torus acts on the upper root group by the positive root. -/
lemma torus_upper (t : Multiplicative ℤ →* R) (x : R) :
    torusPoint (torusAlg k) t * rootPoint (upperAlg k) x =
      rootPoint (upperAlg k) (t (Multiplicative.ofAdd 2) * x) * torusPoint (torusAlg k) t := by
  have h : t (Multiplicative.ofAdd 2) * t (Multiplicative.ofAdd (-1)) =
      t (Multiplicative.ofAdd 1) := by
    rw [← map_mul, ← ofAdd_add]; norm_num
  apply ptMat_injective
  simp only [map_mul, ptMat_upper, ptMat_torus, Matrix.mul_fin_two]
  refine mat_ext ?_ ?_ ?_ ?_
  · ring
  · linear_combination (-x) * h
  · ring
  · ring

/-- The torus acts on the lower root group by the negative root. -/
lemma torus_lower (t : Multiplicative ℤ →* R) (x : R) :
    torusPoint (torusAlg k) t * rootPoint (lowerAlg k) x =
      rootPoint (lowerAlg k) (t (Multiplicative.ofAdd (-2)) * x) * torusPoint (torusAlg k) t := by
  have h : t (Multiplicative.ofAdd (-2)) * t (Multiplicative.ofAdd 1) =
      t (Multiplicative.ofAdd (-1)) := by
    rw [← map_mul, ← ofAdd_add]; norm_num
  apply ptMat_injective
  simp only [map_mul, ptMat_lower, ptMat_torus, Matrix.mul_fin_two]
  refine mat_ext ?_ ?_ ?_ ?_
  · ring
  · ring
  · linear_combination (-x) * h
  · ring

/-- The rank one Weyl element at a unit is the torus point times the one at `1` (upper). -/
lemma weyl_upper (x : Rˣ) (t : Multiplicative ℤ →* R) (h1 : t (Multiplicative.ofAdd 1) = x)
    (h2 : t (Multiplicative.ofAdd (-1)) = ↑x⁻¹) :
    rootPoint (upperAlg k) (x : R) * rootPoint (lowerAlg k) (-(↑x⁻¹ : R)) *
        rootPoint (upperAlg k) (x : R) =
      torusPoint (torusAlg k) t * (rootPoint (upperAlg k) 1 * rootPoint (lowerAlg k) (-1) *
        rootPoint (upperAlg k) 1) := by
  have h : (x : R) * (↑x⁻¹ : R) = 1 := Units.mul_inv x
  apply ptMat_injective
  simp only [map_mul, ptMat_upper, ptMat_lower, ptMat_torus, Matrix.mul_fin_two, h1, h2]
  generalize (x : R) = a at *
  generalize (↑x⁻¹ : R) = b at *
  refine mat_ext ?_ ?_ ?_ ?_
  · linear_combination (-1 : R) * h
  · linear_combination (-a) * h
  · ring
  · linear_combination (-1 : R) * h

/-- The rank one Weyl element at a unit is the torus point times the one at `1` (lower). -/
lemma weyl_lower (x : Rˣ) (t : Multiplicative ℤ →* R) (h1 : t (Multiplicative.ofAdd 1) = ↑x⁻¹)
    (h2 : t (Multiplicative.ofAdd (-1)) = x) :
    rootPoint (lowerAlg k) (x : R) * rootPoint (upperAlg k) (-(↑x⁻¹ : R)) *
        rootPoint (lowerAlg k) (x : R) =
      torusPoint (torusAlg k) t * (rootPoint (lowerAlg k) 1 * rootPoint (upperAlg k) (-1) *
        rootPoint (lowerAlg k) 1) := by
  have h : (x : R) * (↑x⁻¹ : R) = 1 := Units.mul_inv x
  apply ptMat_injective
  simp only [map_mul, ptMat_upper, ptMat_lower, ptMat_torus, Matrix.mul_fin_two, h1, h2]
  generalize (x : R) = a at *
  generalize (↑x⁻¹ : R) = b at *
  refine mat_ext ?_ ?_ ?_ ?_
  · linear_combination (-1 : R) * h
  · ring
  · linear_combination (-a) * h
  · linear_combination (-1 : R) * h

end



open Matrix HopfAlgebra WithConv

noncomputable section

/-- Multiplication is a perfect pairing of `ℤ` with itself. -/
lemma mul_isPerfPair : (LinearMap.mul ℤ ℤ).IsPerfPair where
  bijective_left := by
    constructor
    · intro a b h
      have := congrArg (fun f => f 1) h
      simpa using this
    · intro f
      refine ⟨f 1, ?_⟩
      ext
      simp
  bijective_right := by
    constructor
    · intro a b h
      have := congrArg (fun f => f 1) h
      simpa using this
    · intro f
      refine ⟨f 1, ?_⟩
      ext
      simp

/-- The root datum of `SL₂`. -/
def rootDatum : RootDatum (Fin 2) ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  isPerfPair_toLinearMap := mul_isPerfPair
  root := ⟨![2, -2], by decide⟩
  coroot := ⟨![1, -1], by decide⟩
  root_coroot_two := by decide
  reflectionPerm := fun _ => Equiv.swap 0 1
  reflectionPerm_root := by decide
  reflectionPerm_coroot := by decide

/-- The roots are `2` and `-2`. -/
lemma rootDatum_root (i : Fin 2) : (rootDatum).root i = ![2, -2] i := rfl
/-- The coroots are `1` and `-1`. -/
lemma rootDatum_coroot (i : Fin 2) : (rootDatum).coroot i = ![1, -1] i := rfl
/-- Each reflection exchanges the two roots. -/
lemma rootDatum_reflectionPerm (i : Fin 2) : (rootDatum).reflectionPerm i = Equiv.swap 0 1 := rfl
/-- The pairing is multiplication. -/
lemma rootDatum_toLinearMap : (rootDatum).toLinearMap = LinearMap.mul ℤ ℤ := rfl

/-- The base of the root datum. -/
def base : (rootDatum).Base where
  support := {0}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]
    exact LinearIndepOn.singleton (by rw [rootDatum_root]; decide)
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]
    exact LinearIndepOn.singleton (by rw [rootDatum_coroot]; decide)
  root_mem_or_neg_mem := by
    intro i
    rw [Finset.coe_singleton, Set.image_singleton]
    fin_cases i
    · left
      exact AddSubmonoid.subset_closure rfl
    · right
      exact AddSubmonoid.subset_closure (by rw [Set.mem_singleton_iff]; decide)
  coroot_mem_or_neg_mem := by
    intro i
    rw [Finset.coe_singleton, Set.image_singleton]
    fin_cases i
    · left
      exact AddSubmonoid.subset_closure rfl
    · right
      exact AddSubmonoid.subset_closure (by rw [Set.mem_singleton_iff]; decide)

/-- The root `2` is positive. -/
lemma base_isPos_zero : (base).IsPos 0 :=
  RootPairing.Base.isPos_of_mem_support (by simp [base])

/-- The root `-2` is not positive. -/
lemma base_not_isPos_one : ¬ (base).IsPos 1 := by
  have h := RootPairing.Base.IsPos.neg_iff_not base 1
  exact h.mp base_isPos_zero

/-- The only positive root is `2`. -/
lemma base_isPos_iff (i : Fin 2) : (base).IsPos i ↔ i = 0 := by
  fin_cases i
  · simp [base_isPos_zero]
  · simp [base_not_isPos_one]

end



open MvPolynomial Matrix

noncomputable section

variable (k : Type) [CommRing k]

/-- Evaluation at `X (0,0) = 0`. -/
def ev0 : MvPolynomial (Fin 2 × Fin 2) k →ₐ[k] MvPolynomial (Fin 2 × Fin 2) k :=
  aeval fun p : Fin 2 × Fin 2 => if p = (0, 0) then 0 else X p

/-- The substitution kills the top left entry. -/
lemma ev0_X00 : ev0 k (X (0, 0)) = 0 := by simp [ev0]

/-- The relation survives setting the top left entry to zero. -/
lemma ev0_rel_ne_zero [Nontrivial k] : ev0 k (rel k) ≠ 0 := by
  intro h
  have h2 := congrArg (constantCoeff (R := k)) h
  simp [rel, ev0, Matrix.det_fin_two] at h2

/-- A polynomial killed by that substitution is divisible by the top left entry. -/
lemma dvd_of_ev0_eq_zero (Q : MvPolynomial (Fin 2 × Fin 2) k) (h : ev0 k Q = 0) :
    ∃ Q', Q = Q' * X (0, 0) := by
  set J : Ideal (MvPolynomial (Fin 2 × Fin 2) k) := Ideal.span {X (0, 0)} with hJ
  have key : (Ideal.Quotient.mkₐ k J).comp (ev0 k) = Ideal.Quotient.mkₐ k J := by
    apply MvPolynomial.algHom_ext
    intro p
    by_cases hp : p = (0, 0)
    · subst hp
      rw [AlgHom.comp_apply, ev0_X00, map_zero]
      symm
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
    · simp [ev0, hp]
  have h2 := congrArg (fun f => f Q) key
  simp only [AlgHom.comp_apply, h, map_zero] at h2
  have h3 : Q ∈ J := Ideal.Quotient.eq_zero_iff_mem.1 h2.symm
  obtain ⟨Q', hQ'⟩ := Ideal.mem_span_singleton'.1 h3
  exact ⟨Q', hQ'.symm⟩

/-- The top left entry is not a zero divisor. -/
lemma gen00_mul_eq_zero [IsDomain k] (x : Coord k) (hx : x * gen k 0 0 = 0) : x = 0 := by
  obtain ⟨P, rfl⟩ := mk_surjective k x
  rw [gen, ← map_mul, mk_eq_zero_iff] at hx
  obtain ⟨Q, hQ⟩ := Ideal.mem_span_singleton'.1 hx
  have h1 : ev0 k Q * ev0 k (rel k) = 0 := by
    rw [← map_mul, hQ, map_mul, ev0_X00, mul_zero]
  have h2 : ev0 k Q = 0 := (mul_eq_zero.1 h1).resolve_right (ev0_rel_ne_zero k)
  obtain ⟨Q', rfl⟩ := dvd_of_ev0_eq_zero k Q h2
  have h3 : Q' * rel k = P := by
    have hX : (X (0, 0) : MvPolynomial (Fin 2 × Fin 2) k) ≠ 0 := MvPolynomial.X_ne_zero _
    apply mul_right_cancel₀ hX
    rw [← hQ]
    ring
  rw [mk_eq_zero_iff, ← h3]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

/-- The top left entry is regular. -/
lemma gen00_mem_nonZeroDivisors [IsDomain k] : gen k 0 0 ∈ nonZeroDivisors (Coord k) := by
  rw [mem_nonZeroDivisors_iff_right]
  exact gen00_mul_eq_zero k

end



open Matrix HopfAlgebra WithConv

noncomputable section

variable (k : Type) [CommRing k]

/-- The root homomorphisms. -/
def u : Fin 2 → (Coord k →ₐ[k] Polynomial k) := ![upperAlg k, lowerAlg k]

/-- The root homomorphism of the positive root. -/
@[simp] lemma u_zero : u k 0 = upperAlg k := rfl
/-- The root homomorphism of the negative root. -/
@[simp] lemma u_one : u k 1 = lowerAlg k := rfl

/-- The big cell map. -/
def cellMap : Coord k →ₐ[k] MvPolynomial (Fin 2) (AddMonoidAlgebra k ℤ) :=
  bigCellMap (torusAlg k) (u k) [1] [0]

/-- The torus coordinate in the big cell. -/
def tt (n : ℤ) : MvPolynomial (Fin 2) (AddMonoidAlgebra k ℤ) :=
  MvPolynomial.C (LaurentPolynomial.T n : LaurentPolynomial k)

/-- The big cell map on the generators. -/
lemma cellMap_gen (i j : Fin 2) : cellMap k (gen k i j) =
    (!![1, 0; MvPolynomial.X 1, 1] * !![tt k 1, 0; 0, tt k (-1)] *
      !![1, MvPolynomial.X 0; 0, 1] : Matrix (Fin 2) (Fin 2) _) i j := by
  have h : cellMap k (gen k i j) = ptMat _ (rootPoint (lowerAlg k) (MvPolynomial.X 1) *
      torusPoint (torusAlg k) ((MvPolynomial.C : AddMonoidAlgebra k ℤ →+* _).toMonoidHom.comp
        (AddMonoidAlgebra.of k ℤ)) * rootPoint (upperAlg k) (MvPolynomial.X 0)) i j := by
    simp [cellMap, bigCellMap, ptMat, toMat_apply]
  rw [h, map_mul, map_mul, ptMat_lower, ptMat_torus, ptMat_upper]
  rfl

/-- The top left entry on the big cell. -/
lemma cellMap_00 : cellMap k (gen k 0 0) = tt k 1 := by
  rw [cellMap_gen]; simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The top right entry on the big cell. -/
lemma cellMap_01 : cellMap k (gen k 0 1) = tt k 1 * MvPolynomial.X 0 := by
  rw [cellMap_gen]; simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The bottom left entry on the big cell. -/
lemma cellMap_10 : cellMap k (gen k 1 0) = MvPolynomial.X 1 * tt k 1 := by
  rw [cellMap_gen]; simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The bottom right entry on the big cell. -/
lemma cellMap_11 : cellMap k (gen k 1 1) =
    MvPolynomial.X 1 * tt k 1 * MvPolynomial.X 0 + tt k (-1) := by
  rw [cellMap_gen]; simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The monomials of the torus multiply by adding exponents. -/
lemma tt_add (m n : ℤ) : tt k (m + n) = tt k m * tt k n := by
  rw [tt, LaurentPolynomial.T_add, map_mul]; rfl

/-- The monomial of exponent zero is one. -/
lemma tt_zero : tt k 0 = 1 := by rw [tt, LaurentPolynomial.T_zero, map_one]

/-- Powers of the monomial of exponent one. -/
lemma tt_pow (n : ℕ) : tt k 1 ^ n = tt k n := by
  rw [tt, ← map_pow, LaurentPolynomial.T_pow, mul_one]; rfl

/-- The top left entry is a unit on the big cell. -/
lemma cellMap_isUnit : IsUnit (cellMap k (gen k 0 0)) := by
  rw [cellMap_00]
  exact (LaurentPolynomial.isUnit_T 1).map MvPolynomial.C

/-- The elements that land in the image after multiplying by a power of the unit. -/
def InCell (p : MvPolynomial (Fin 2) (AddMonoidAlgebra k ℤ)) : Prop :=
  ∃ (h : Coord k) (n : ℕ), p * cellMap k (gen k 0 0) ^ n = cellMap k h

/-- Images lie in the cell algebra. -/
lemma inCell_range (h : Coord k) : InCell k (cellMap k h) := ⟨h, 0, by simp⟩

variable {k} in
/-- The cell algebra is closed under sums. -/
lemma inCell_add {p q : MvPolynomial (Fin 2) (AddMonoidAlgebra k ℤ)} (hp : InCell k p)
    (hq : InCell k q) : InCell k (p + q) := by
  obtain ⟨h, n, hh⟩ := hp
  obtain ⟨h', n', hh'⟩ := hq
  refine ⟨h * gen k 0 0 ^ n' + h' * gen k 0 0 ^ n, n + n', ?_⟩
  rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hh, ← hh']
  ring

variable {k} in
/-- The cell algebra is closed under products. -/
lemma inCell_mul {p q : MvPolynomial (Fin 2) (AddMonoidAlgebra k ℤ)} (hp : InCell k p)
    (hq : InCell k q) : InCell k (p * q) := by
  obtain ⟨h, n, hh⟩ := hp
  obtain ⟨h', n', hh'⟩ := hq
  refine ⟨h * h', n + n', ?_⟩
  rw [map_mul, ← hh, ← hh']
  ring

/-- The torus monomials lie in the cell algebra. -/
lemma inCell_tt (n : ℤ) : InCell k (tt k n) := by
  obtain ⟨j, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [← tt_pow, ← cellMap_00, ← map_pow]
    exact inCell_range k _
  · refine ⟨1, j, ?_⟩
    rw [cellMap_00, tt_pow, ← tt_add, map_one, neg_add_cancel, tt_zero]

/-- The upper coordinate lies in the cell algebra. -/
lemma inCell_X0 : InCell k (MvPolynomial.X 0) :=
  ⟨gen k 0 1, 1, by rw [cellMap_00, cellMap_01, pow_one]; exact mul_comm _ _⟩

/-- The lower coordinate lies in the cell algebra. -/
lemma inCell_X1 : InCell k (MvPolynomial.X 1) :=
  ⟨gen k 1 0, 1, by rw [cellMap_00, cellMap_10, pow_one]⟩

/-- Both coordinates lie in the cell algebra. -/
lemma inCell_X (i : Fin 2) : InCell k (MvPolynomial.X i) := by
  fin_cases i
  · exact inCell_X0 k
  · exact inCell_X1 k

/-- The cell algebra is everything. -/
lemma inCell_all (p : MvPolynomial (Fin 2) (AddMonoidAlgebra k ℤ)) : InCell k p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    induction a using AddMonoidAlgebra.induction_on with
    | of m => exact inCell_tt k m
    | add x y hx hy =>
      rw [map_add]
      exact inCell_add hx hy
    | smul r x hx =>
      rw [Algebra.smul_def, map_mul]
      refine inCell_mul ?_ hx
      have : MvPolynomial.C (algebraMap k (AddMonoidAlgebra k ℤ) r) =
          cellMap k (algebraMap k (Coord k) r) := by
        rw [AlgHom.commutes, MvPolynomial.algebraMap_apply]
      rw [this]
      exact inCell_range k _
  | add p q hp hq => exact inCell_add hp hq
  | mul_X p i hp => exact inCell_mul hp (inCell_X k i)

end



open Matrix HopfAlgebra WithConv

noncomputable section

variable (k : Type) [CommRing k]

/-- The localization of the coordinate ring at `gen 0 0`. -/
abbrev Loc : Type := Localization.Away (gen k 0 0)

/-- The image of `gen 0 0` as a unit. -/
def aUnit : (Loc k)ˣ := (IsLocalization.Away.algebraMap_isUnit (S := Loc k) (gen k 0 0)).unit

/-- The unit is the top left entry. -/
lemma aUnit_val : (aUnit k : Loc k) = algebraMap (Coord k) (Loc k) (gen k 0 0) := rfl

/-- `n ↦ a ^ n`. -/
def locF : Multiplicative ℤ →* Loc k := (Units.coeHom (Loc k)).comp (zpowersHom (Loc k)ˣ (aUnit k))

/-- The map on Laurent polynomials. -/
def locPhi : AddMonoidAlgebra k ℤ →ₐ[k] Loc k := AddMonoidAlgebra.lift k (Loc k) ℤ (locF k)

/-- The inverse of the big cell map after localization. -/
def locPsi : MvPolynomial (Fin 2) (AddMonoidAlgebra k ℤ) →+* Loc k :=
  MvPolynomial.eval₂Hom (locPhi k : AddMonoidAlgebra k ℤ →+* Loc k)
    ![algebraMap (Coord k) (Loc k) (gen k 0 1) * ↑(aUnit k)⁻¹,
      algebraMap (Coord k) (Loc k) (gen k 1 0) * ↑(aUnit k)⁻¹]

/-- The inverse of the big cell map after localization, as an algebra map. -/
def locPsiAlg : MvPolynomial (Fin 2) (AddMonoidAlgebra k ℤ) →ₐ[k] Loc k :=
  { locPsi k with
    commutes' := fun r => by
      change locPsi k (algebraMap k _ r) = algebraMap k (Loc k) r
      rw [MvPolynomial.algebraMap_apply, locPsi, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
      exact AlgHom.commutes (locPhi k) r }

/-- The inverse cell map as an algebra map. -/
lemma locPsiAlg_apply (p : MvPolynomial (Fin 2) (AddMonoidAlgebra k ℤ)) :
    locPsiAlg k p = locPsi k p := rfl

/-- The inverse cell map on the monomial of exponent one. -/
lemma locPsi_tt_one : locPsi k (tt k 1) = (aUnit k : Loc k) := by
  simp [locPsi, tt, locPhi, lift_T, locF]

/-- The inverse cell map on the monomial of exponent minus one. -/
lemma locPsi_tt_neg_one : locPsi k (tt k (-1)) = (↑(aUnit k)⁻¹ : Loc k) := by
  simp [locPsi, tt, locPhi, lift_T, locF]

/-- The inverse cell map on the upper coordinate. -/
lemma locPsi_X0 : locPsi k (MvPolynomial.X 0) =
    algebraMap (Coord k) (Loc k) (gen k 0 1) * ↑(aUnit k)⁻¹ := by
  simp [locPsi]

/-- The inverse cell map on the lower coordinate. -/
lemma locPsi_X1 : locPsi k (MvPolynomial.X 1) =
    algebraMap (Coord k) (Loc k) (gen k 1 0) * ↑(aUnit k)⁻¹ := by
  simp [locPsi]

/-- The inverse cell map undoes the cell map. -/
lemma locPsi_comp :
    (locPsiAlg k).comp (cellMap k) = IsScalarTower.toAlgHom k (Coord k) (Loc k) := by
  have hu : (aUnit k : Loc k) * (↑(aUnit k)⁻¹ : Loc k) = 1 := Units.mul_inv _
  have hrel := congrArg (algebraMap (Coord k) (Loc k)) (gen_rel k)
  rw [map_sub, map_mul, map_mul, map_one, ← aUnit_val] at hrel
  apply algHom_ext
  intro i j
  rw [AlgHom.comp_apply, locPsiAlg_apply, IsScalarTower.coe_toAlgHom']
  fin_cases i <;> fin_cases j
  · change locPsi k (cellMap k (gen k 0 0)) = algebraMap (Coord k) (Loc k) (gen k 0 0)
    rw [cellMap_00, locPsi_tt_one, aUnit_val]
  · change locPsi k (cellMap k (gen k 0 1)) = algebraMap (Coord k) (Loc k) (gen k 0 1)
    rw [cellMap_01, map_mul, locPsi_tt_one, locPsi_X0]
    linear_combination (algebraMap (Coord k) (Loc k) (gen k 0 1)) * hu
  · change locPsi k (cellMap k (gen k 1 0)) = algebraMap (Coord k) (Loc k) (gen k 1 0)
    rw [cellMap_10, map_mul, locPsi_tt_one, locPsi_X1]
    linear_combination (algebraMap (Coord k) (Loc k) (gen k 1 0)) * hu
  · change locPsi k (cellMap k (gen k 1 1)) = algebraMap (Coord k) (Loc k) (gen k 1 1)
    rw [cellMap_11, map_add, map_mul, map_mul, locPsi_tt_one, locPsi_tt_neg_one, locPsi_X0,
      locPsi_X1]
    linear_combination (algebraMap (Coord k) (Loc k) (gen k 1 0) *
      algebraMap (Coord k) (Loc k) (gen k 0 1) * (↑(aUnit k)⁻¹ : Loc k) +
      algebraMap (Coord k) (Loc k) (gen k 1 1)) * hu - (↑(aUnit k)⁻¹ : Loc k) * hrel

/-- The cell map is injective. -/
lemma cellMap_injective [IsDomain k] : Function.Injective (cellMap k) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h1 : algebraMap (Coord k) (Loc k) x = 0 := by
    have := congrArg (fun f => f x) (locPsi_comp k)
    simp only [AlgHom.comp_apply, hx, map_zero] at this
    exact this.symm
  have hinj : Function.Injective (algebraMap (Coord k) (Loc k)) :=
    IsLocalization.injective (Loc k) (M := Submonoid.powers (gen k 0 0))
      (Submonoid.powers_le.2 (gen00_mem_nonZeroDivisors k))
  exact hinj (by rw [h1, map_zero])

/-- The big cell is a dense basic open immersion. -/
lemma cellMap_isDenseBasicOpenImmersion [IsDomain k] :
    IsDenseBasicOpenImmersion (cellMap k) :=
  ⟨cellMap_injective k, gen k 0 0, cellMap_isUnit k, fun p => inCell_all k p⟩

end



open Matrix HopfAlgebra WithConv

noncomputable section

variable (k : Type) [CommRing k]

/-- The upper root homomorphism belongs to the root `2`. -/
lemma isRootHom_upper : IsRootHom (torusAlg k) (2 : ℤ) (upperAlg k) := by
  refine ⟨upperAlg_surjective k, upper_add _ _, ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  exact torus_upper _ _

/-- The lower root homomorphism belongs to the root `-2`. -/
lemma isRootHom_lower : IsRootHom (torusAlg k) (-2 : ℤ) (lowerAlg k) := by
  refine ⟨lowerAlg_surjective k, lower_add _ _, ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  exact torus_lower _ _

/-- A cocharacter at a unit is a power of it. -/
lemma cochar_apply {R : Type} [CommRing R] (i : Fin 2) (x : Rˣ) (n : ℤ) :
    cocharacterPoint ((rootDatum).coroot' i) x (Multiplicative.ofAdd n) =
      ((x ^ (n * ![1, -1] i) : Rˣ) : R) := rfl

/-- The coroot relation of the positive root. -/
lemma coroot_rel_upper {R : Type} [CommRing R] [Algebra k R] (x : Rˣ) :
    (rootPoint (upperAlg k) (x : R) * rootPoint (lowerAlg k) (-(↑x⁻¹ : R)) *
        rootPoint (upperAlg k) (x : R)) *
      (rootPoint (upperAlg k) (1 : R) * rootPoint (lowerAlg k) (-1 : R) *
        rootPoint (upperAlg k) (1 : R))⁻¹ =
      torusPoint (torusAlg k) (cocharacterPoint ((rootDatum).coroot' 0) x) := by
  rw [mul_inv_eq_iff_eq_mul]
  refine weyl_upper x _ ?_ ?_
  · rw [cochar_apply]; simp
  · rw [cochar_apply]; simp

/-- The coroot relation of the negative root. -/
lemma coroot_rel_lower {R : Type} [CommRing R] [Algebra k R] (x : Rˣ) :
    (rootPoint (lowerAlg k) (x : R) * rootPoint (upperAlg k) (-(↑x⁻¹ : R)) *
        rootPoint (lowerAlg k) (x : R)) *
      (rootPoint (lowerAlg k) (1 : R) * rootPoint (upperAlg k) (-1 : R) *
        rootPoint (lowerAlg k) (1 : R))⁻¹ =
      torusPoint (torusAlg k) (cocharacterPoint ((rootDatum).coroot' 1) x) := by
  rw [mul_inv_eq_iff_eq_mul]
  refine weyl_lower x _ ?_ ?_
  · rw [cochar_apply]; simp
  · rw [cochar_apply]; simp

variable [IsDomain k]

/-- `SL₂` as a split reductive group. -/
def G : SplitReductiveGroup k (Coord k) (Fin 2) ℤ ℤ where
  rootDatum := rootDatum
  torus := torus k
  torus_surjective := torus_surjective k
  exists_rootHom := by
    refine ⟨u k, ?_, ?_, base, [1], [0], by simp, by simp, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact isRootHom_upper k
      · exact isRootHom_lower k
    · intro i
      fin_cases i
      · exact coroot_rel_upper k (universalUnit k)
      · exact coroot_rel_lower k (universalUnit k)
    · intro i
      rw [base_isPos_iff]
      fin_cases i <;> simp
    · intro i
      rw [base_isPos_iff]
      simp
    · exact cellMap_isDenseBasicOpenImmersion k

end



open Matrix HopfAlgebra WithConv MatrixGroups

noncomputable section

variable (k : Type) [CommRing k]

/-- The point attached to a matrix of determinant one. -/
def toPt (R : Type) [CommRing R] [Algebra k R] (g : SL(2, R)) : Points k (Coord k) R :=
  Points.ofAlgHom k (Coord k) (lift (k := k) g.1 g.2)

/-- The point of a matrix has that matrix. -/
lemma ptMat_toPt (R : Type) [CommRing R] [Algebra k R] (g : SL(2, R)) :
    ptMat R (toPt k R g) = g.1 := by
  rw [toPt, ptMat_ofAlgHom]
  ext i j
  simp

/-- `SL₂(R) → G(R)`. -/
def toHom (R : Type) [CommRing R] [Algebra k R] : SL(2, R) →* Points k (Coord k) R where
  toFun := toPt k R
  map_one' := ptMat_injective R (by rw [ptMat_toPt, map_one]; rfl)
  map_mul' g h := ptMat_injective R (by rw [map_mul, ptMat_toPt, ptMat_toPt, ptMat_toPt]; rfl)

/-- The homomorphism sends a matrix to the point with that matrix. -/
lemma ptMat_toHom (R : Type) [CommRing R] [Algebra k R] (g : SL(2, R)) :
    ptMat R (toHom k R g) = g.1 := ptMat_toPt k R g

end

end HopfAlgebra.SLTwo
