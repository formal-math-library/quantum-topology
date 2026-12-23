/-
The Hopf algebra of functions on `PGL₂`.
-/
import Canon.RingTheory.HopfAlgebra.Points
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The Hopf algebra of functions on `PGL₂`

An invertible `2 × 2` matrix `g` determines the `4 × 4` matrix `(g ⊗ g) / det g`, which does not
change when `g` is multiplied by a scalar. The matrices of this form are described by equations,
and `PGL₂` is the affine group that these equations define.

* `ComplementaryLemmas.PGLTwo.IsSquare N`: the equations.
* `ComplementaryLemmas.PGLTwo.Coord k`: the ring of functions on `PGL₂` over `k`, a Hopf algebra.
* `ComplementaryLemmas.PGLTwo.lift`: an algebra map out of it is a matrix that satisfies the equations.
-/

noncomputable section

namespace ComplementaryLemmas.PGLTwo

open MvPolynomial Matrix TensorProduct

universe u v w

/-- The index set of the `4 × 4` matrices. -/
abbrev Pair : Type := Fin 2 × Fin 2

section Equations

variable {R : Type v} [CommRing R]

/-- The equations of `PGL₂`: those of the matrices `(g ⊗ g) / det g`, with entry
`g i j * g k l / det g` at `(i, k)`, `(j, l)`. -/
structure IsSquare (N : Matrix Pair Pair R) : Prop where
  /-- The two factors can be exchanged. -/
  swap (i j k l : Fin 2) : N (i, k) (j, l) = N (k, i) (l, j)
  /-- A product of two entries is a product of four entries of `g`, in any grouping. -/
  exchange (i j k l i' j' k' l' : Fin 2) :
    N (i, k) (j, l) * N (i', k') (j', l') = N (i, i') (j, j') * N (k, k') (l, l')
  /-- The determinant of `g` divided by itself. -/
  det : N (0, 1) (0, 1) - N (0, 1) (1, 0) = 1

/-- The identity matrix satisfies the equations. -/
theorem isSquare_one : IsSquare (1 : Matrix Pair Pair R) where
  swap i j k l := by
    simp only [Matrix.one_apply, Prod.mk.injEq]
    exact if_congr and_comm rfl rfl
  exchange i j k l i' j' k' l' := by
    simp only [Matrix.one_apply, Prod.mk.injEq]
    by_cases h₁ : i = j <;> by_cases h₂ : k = l <;> by_cases h₃ : i' = j' <;>
      by_cases h₄ : k' = l' <;> simp [h₁, h₂, h₃, h₄]
  det := by simp

/-- Products of matrices that satisfy the equations satisfy them. -/
theorem IsSquare.mul {M N : Matrix Pair Pair R} (hM : IsSquare M) (hN : IsSquare N) :
    IsSquare (M * N) where
  swap i j k l := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [hM.swap i b k a, hN.swap b j a l]
  exchange i j k l i' j' k' l' := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
    simp only [Fin.sum_univ_two]
    have e (a b c d : Fin 2) : M (i, k) (a, b) * N (a, b) (j, l) *
        (M (i', k') (c, d) * N (c, d) (j', l')) =
        M (i, i') (a, c) * N (a, c) (j, j') * (M (k, k') (b, d) * N (b, d) (l, l')) := by
      have h₁ := hM.exchange i a k b i' c k' d
      have h₂ := hN.exchange a j b l c j' d l'
      calc _ = (M (i, k) (a, b) * M (i', k') (c, d)) * (N (a, b) (j, l) * N (c, d) (j', l')) := by
            ring
        _ = _ := by rw [h₁, h₂]; ring
    simp only [e]
    ring
  det := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    have h₀ := hN.swap 0 0 0 1
    have h₁ := hN.swap 1 0 1 1
    have h₂ := hN.swap 1 0 0 1
    have h₃ := hN.swap 0 0 1 1
    linear_combination M (0, 1) (0, 0) * h₀ + M (0, 1) (1, 1) * h₁ + M (0, 1) (1, 0) * h₂ +
      M (0, 1) (1, 0) * h₃ + (M (0, 1) (0, 1) - M (0, 1) (1, 0)) * hN.det + hM.det

/-- Images of matrices that satisfy the equations satisfy them. -/
theorem IsSquare.map {S : Type w} [CommRing S] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (φ : F) {N : Matrix Pair Pair R} (hN : IsSquare N) : IsSquare (N.map φ) where
  swap i j k l := congrArg φ (hN.swap i j k l)
  exchange i j k l i' j' k' l' := by
    simpa only [map_mul, Matrix.map_apply] using congrArg φ (hN.exchange i j k l i' j' k' l')
  det := by simpa only [map_sub, map_one, Matrix.map_apply] using congrArg φ hN.det

/-- The sign at the entry `(i, j)` of the adjugate matrix. -/
def sign (R : Type v) [CommRing R] (i j : Fin 2) : R := if i = j then 1 else -1

/-- The inverse of a matrix that satisfies the equations: that of the adjugate of `g`. -/
def inverse (N : Matrix Pair Pair R) : Matrix Pair Pair R :=
  Matrix.of fun p q => sign R p.1 q.1 * sign R p.2 q.2 *
    N (q.1.rev, q.2.rev) (p.1.rev, p.2.rev)

/-- The entries of the inverse. -/
theorem inverse_apply (N : Matrix Pair Pair R) (i j k l : Fin 2) :
    inverse N (i, k) (j, l) = sign R i j * sign R k l * N (j.rev, l.rev) (i.rev, k.rev) := rfl

/-- The rows of the adjugate of `g` times the columns of `g`. -/
theorem IsSquare.adjugate_mul {N : Matrix Pair Pair R} (hN : IsSquare N) (i j : Fin 2) :
    ∑ m : Fin 2, sign R i m * N (m.rev, m) (i.rev, j) = if i = j then 1 else 0 := by
  have h₀ := hN.swap 0 0 1 1
  have h₁ := hN.swap 0 1 1 0
  have h₂ := hN.swap 0 0 1 0
  have h₃ := hN.swap 0 1 1 1
  have h := hN.det
  fin_cases i <;> fin_cases j <;> simp [sign, Fin.sum_univ_two, Fin.rev]
  · linear_combination h - h₀
  · linear_combination -h₃
  · linear_combination h₂
  · linear_combination h + h₁

/-- The inverse is an inverse. -/
theorem IsSquare.inverse_mul {N : Matrix Pair Pair R} (hN : IsSquare N) : inverse N * N = 1 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  have e (m n : Fin 2) : inverse N (i, k) (m, n) * N (m, n) (j, l) =
      sign R i m * N (m.rev, m) (i.rev, j) * (sign R k n * N (n.rev, n) (k.rev, l)) := by
    rw [inverse_apply, mul_assoc, hN.exchange m.rev i.rev n.rev k.rev m j n l]
    ring
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, e, ← Finset.sum_mul_sum, hN.adjugate_mul]
  simp only [Matrix.one_apply, Prod.mk.injEq]
  by_cases h₁ : i = j <;> by_cases h₂ : k = l <;> simp [h₁, h₂]

/-- The inverse is an inverse on the other side. -/
theorem IsSquare.mul_inverse {N : Matrix Pair Pair R} (hN : IsSquare N) : N * inverse N = 1 :=
  mul_eq_one_comm.1 hN.inverse_mul

/-- The inverse satisfies the equations. -/
theorem IsSquare.inverse {N : Matrix Pair Pair R} (hN : IsSquare N) :
    IsSquare (PGLTwo.inverse N) where
  swap i j k l := by
    rw [inverse_apply, inverse_apply, hN.swap]
    ring
  exchange i j k l i' j' k' l' := by
    have h := hN.exchange j.rev i.rev l.rev k.rev j'.rev i'.rev l'.rev k'.rev
    simp only [inverse_apply]
    linear_combination (sign R i j * sign R k l * sign R i' j' * sign R k' l') * h
  det := by
    have h := hN.swap 0 0 1 1
    simp [inverse_apply, sign, Fin.rev]
    linear_combination hN.det - h

end Equations

section Coordinates

variable (k : Type u) [CommRing k]

/-- The matrix of variables. -/
def entries : Matrix Pair Pair (MvPolynomial (Pair × Pair) k) := Matrix.of fun p q => X (p, q)

/-- The ideal generated by the equations. -/
def ideal : Ideal (MvPolynomial (Pair × Pair) k) :=
  Ideal.span ({f | ∃ i j k' l, f = entries k (i, k') (j, l) - entries k (k', i) (l, j)} ∪
    {f | ∃ i j k' l i' j' k'' l', f =
      entries k (i, k') (j, l) * entries k (i', k'') (j', l') -
        entries k (i, i') (j, j') * entries k (k', k'') (l, l')} ∪
    {entries k (0, 1) (0, 1) - entries k (0, 1) (1, 0) - 1})

/-- The ring of functions on `PGL₂` over `k`. -/
def Coord : Type u := MvPolynomial (Pair × Pair) k ⧸ ideal k

/-- The ring structure. -/
instance : CommRing (Coord k) :=
  inferInstanceAs (CommRing (MvPolynomial (Pair × Pair) k ⧸ ideal k))

/-- The algebra structure. -/
instance : Algebra k (Coord k) :=
  inferInstanceAs (Algebra k (MvPolynomial (Pair × Pair) k ⧸ ideal k))

/-- The function that a polynomial in the entries defines. -/
def mk : MvPolynomial (Pair × Pair) k →ₐ[k] Coord k := Ideal.Quotient.mkₐ k (ideal k)

/-- The universal matrix. -/
def gen : Matrix Pair Pair (Coord k) := (entries k).map (mk k)

/-- The universal matrix satisfies the equations. -/
theorem isSquare_gen : IsSquare (gen k) := by
  have h0 (f : MvPolynomial (Pair × Pair) k) (hf : f ∈ ideal k) : mk k f = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 hf
  refine ⟨fun i j k' l => ?_, fun i j k' l i' j' k'' l' => ?_, ?_⟩
  · have h := h0 _ (Ideal.subset_span (Or.inl (Or.inl ⟨i, j, k', l, rfl⟩)))
    rwa [map_sub, sub_eq_zero] at h
  · have h := h0 _ (Ideal.subset_span (Or.inl (Or.inr ⟨i, j, k', l, i', j', k'', l', rfl⟩)))
    rwa [map_sub, sub_eq_zero, map_mul, map_mul] at h
  · have h := h0 _ (Ideal.subset_span (Or.inr rfl))
    rwa [map_sub, map_sub, map_one, sub_eq_zero] at h

variable {k} {R : Type v} [CommRing R] [Algebra k R]

/-- The algebra map of a matrix that satisfies the equations. -/
def lift (N : Matrix Pair Pair R) (hN : IsSquare N) : Coord k →ₐ[k] R :=
  Ideal.Quotient.liftₐ (ideal k) (aeval fun p : Pair × Pair => N p.1 p.2) (by
    have hv (p q : Pair) : (aeval fun p : Pair × Pair => N p.1 p.2) (entries k p q) = N p q :=
      aeval_X _ _
    change ∀ a, a ∈ ideal k → a ∈ RingHom.ker (aeval fun p : Pair × Pair => N p.1 p.2)
    refine fun a ha => Ideal.span_le.2 ?_ ha
    rintro _ ((⟨i, j, k', l, rfl⟩ | ⟨i, j, k', l, i', j', k'', l', rfl⟩) | rfl)
    · simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, hv, sub_eq_zero]
      exact hN.swap i j k' l
    · simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, hv, sub_eq_zero]
      exact hN.exchange i j k' l i' j' k'' l'
    · simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, hv, sub_eq_zero]
      exact hN.det)

/-- The algebra map of a matrix sends the universal matrix to it. -/
@[simp] theorem lift_gen (N : Matrix Pair Pair R) (hN : IsSquare N) (p q : Pair) :
    lift (k := k) N hN (gen k p q) = N p q :=
  aeval_X _ _

/-- Algebra maps agree when they agree on the universal matrix. -/
theorem algHom_ext {f g : Coord k →ₐ[k] R} (h : ∀ p q, f (gen k p q) = g (gen k p q)) : f = g :=
  Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun p => h p.1 p.2)

end Coordinates

section HopfAlgebra

variable (k : Type u) [CommRing k]

/-- Comultiplication: the product of matrices. -/
def comulAlg : Coord k →ₐ[k] Coord k ⊗[k] Coord k :=
  lift ((gen k).map (Algebra.TensorProduct.includeLeft : Coord k →ₐ[k] Coord k ⊗[k] Coord k) *
      (gen k).map (Algebra.TensorProduct.includeRight : Coord k →ₐ[k] Coord k ⊗[k] Coord k))
    (((isSquare_gen k).map _).mul ((isSquare_gen k).map _))

/-- Comultiplication on the entries. -/
theorem comulAlg_gen (p q : Pair) :
    comulAlg k (gen k p q) = ∑ r, gen k p r ⊗ₜ[k] gen k r q := by
  rw [comulAlg, lift_gen, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun r _ => by
    simp only [Matrix.map_apply, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul]

/-- The counit: the identity matrix. -/
def counitAlg : Coord k →ₐ[k] k := lift 1 isSquare_one

/-- The counit on the entries. -/
theorem counitAlg_gen (p q : Pair) : counitAlg k (gen k p q) = if p = q then 1 else 0 := by
  rw [counitAlg, lift_gen, Matrix.one_apply]

/-- The antipode: the inverse matrix. -/
def antipodeAlg : Coord k →ₐ[k] Coord k := lift (inverse (gen k)) (isSquare_gen k).inverse

/-- The ring of functions on `PGL₂` is a bialgebra. -/
instance : Bialgebra k (Coord k) :=
  Bialgebra.ofAlgHom (comulAlg k) (counitAlg k)
    (algHom_ext fun p q => by
      simp only [AlgHom.comp_apply, comulAlg_gen, map_sum, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, TensorProduct.sum_tmul, TensorProduct.tmul_sum]
      rw [Finset.sum_comm]
      rfl)
    (algHom_ext fun p q => by
      simp [AlgHom.comp_apply, comulAlg_gen, counitAlg_gen, ite_tmul])
    (algHom_ext fun p q => by
      simp [AlgHom.comp_apply, comulAlg_gen, counitAlg_gen, tmul_ite])

/-- The comultiplication of an entry. -/
theorem comul_gen (p q : Pair) :
    Coalgebra.comul (R := k) (gen k p q) = ∑ r, gen k p r ⊗ₜ[k] gen k r q :=
  comulAlg_gen k p q

/-- The counit of an entry. -/
theorem counit_gen (p q : Pair) :
    Coalgebra.counit (R := k) (gen k p q) = if p = q then 1 else 0 :=
  counitAlg_gen k p q

/-- The ring of functions on `PGL₂` is a Hopf algebra. -/
instance : HopfAlgebra k (Coord k) :=
  HopfAlgebra.ofAlgHom (antipodeAlg k)
    (algHom_ext fun p q => by
      have h := congrFun (congrFun (isSquare_gen k).inverse_mul p) q
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, Bialgebra.counitAlgHom_apply,
        comul_gen, counit_gen, map_sum, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply,
        antipodeAlg, lift_gen, h]
      split_ifs <;> simp)
    (algHom_ext fun p q => by
      have h := congrFun (congrFun (isSquare_gen k).mul_inverse p) q
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, Bialgebra.counitAlgHom_apply,
        comul_gen, counit_gen, map_sum, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply,
        antipodeAlg, lift_gen, h]
      split_ifs <;> simp)

end HopfAlgebra

section Points

open HopfAlgebra WithConv

variable {k : Type u} [CommRing k] (R : Type v) [CommRing R] [Algebra k R]

/-- The matrix of an algebra map, as a homomorphism for convolution. -/
def toMat : WithConv (Coord k →ₐ[k] R) →* Matrix Pair Pair R where
  toFun f := (gen k).map f.ofConv
  map_one' := by
    ext p q
    simp [AlgHom.convOne_apply, counit_gen, Matrix.one_apply]
  map_mul' f g := by
    ext p q
    simp [Matrix.mul_apply, AlgHom.convMul_apply, comul_gen]

/-- The matrix of a point of `PGL₂`. -/
def ptMat : Points k (Coord k) R →* Matrix Pair Pair R := (toMat R).comp (Units.coeHom _)

/-- The matrix of a point satisfies the equations. -/
theorem isSquare_ptMat (x : Points k (Coord k) R) : IsSquare (ptMat R x) :=
  (isSquare_gen k).map x.val.ofConv

/-- A point is determined by its matrix. -/
theorem ptMat_injective : Function.Injective (ptMat (k := k) R) := fun _ _ h =>
  Units.val_injective (WithConv.ofConv_injective (algHom_ext fun p q => congrFun (congrFun h p) q))

/-- The matrix of the point of an algebra map. -/
theorem ptMat_ofAlgHom (f : Coord k →ₐ[k] R) :
    ptMat R (Points.ofAlgHom k (Coord k) f) = (gen k).map f := rfl

/-- The matrix of the image of a point. -/
theorem ptMat_pointsMap {S : Type w} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
    (x : Points k (Coord k) R) :
    ptMat S (pointsMap k (Coord k) φ x) = (ptMat R x).map φ := rfl

variable (k) {R} in
/-- The point of a matrix that satisfies the equations. -/
def ofMat (N : Matrix Pair Pair R) (hN : IsSquare N) : Points k (Coord k) R :=
  Points.ofAlgHom k (Coord k) (lift N hN)

/-- The matrix of the point of a matrix. -/
@[simp] theorem ptMat_ofMat (N : Matrix Pair Pair R) (hN : IsSquare N) :
    ptMat R (ofMat k N hN) = N := by
  ext p q
  exact lift_gen N hN p q

end Points

end ComplementaryLemmas.PGLTwo
