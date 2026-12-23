import Canon.Algebra.Homology.BasedChainComplex
import Canon.RingTheory.KTheory.K1
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection

universe u v

open CategoryTheory Limits

noncomputable section

/-- The elementary complex `E(M,n)`: `M` in degrees `n` and `n - 1`, `∂_n = Id_M`, zero elsewhere.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 11.13.
See more: Ranicki, Algebraic and Geometric Surgery, Proposition 8.11.
Catalogue: ht-def-elementary-chain-complex. -/
def ChainComplex.elementary {V : Type*} [Category V] [HasZeroMorphisms V] [HasZeroObject V]
    (M : V) (n : ℤ) : ChainComplex V ℤ :=
  HomologicalComplex.double (𝟙 M) (show (ComplexShape.down ℤ).Rel n (n - 1) from sub_add_cancel n 1)

namespace BasedChainComplex

variable {R : Type u} [Ring R]
open BasedModule (toMatrix k1Class)
open AlgebraicKTheory (ReducedK₁)

/-- The direct sum `C ⊕ D`: `(C ⊕ D)_n = C_n × D_n`, `∂ = ∂_C × ∂_D`, basis of `C_n` then `D_n`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 11.16.
See more: Sutherland, 18.785 Number theory I, Lecture 23.
Catalogue: ht-def-whitehead-torsion. -/
def sum (C D : BasedChainComplex R) : BasedChainComplex R where
  complex :=
    { X := fun n => ModuleCat.of Rᵐᵒᵖ (C.complex.X n × D.complex.X n)
      d := fun i j => ModuleCat.ofHom ((C.complex.d i j).hom.prodMap (D.complex.d i j).hom)
      shape := fun i j h => ModuleCat.hom_ext (LinearMap.ext fun x => by
        simp only [C.complex.shape i j h, ModuleCat.hom_zero, D.complex.shape i j h,
          LinearMap.prodMap_zero, ModuleCat.ofHom_zero, LinearMap.zero_apply])
      d_comp_d' := fun i j k _ _ => ModuleCat.hom_ext (LinearMap.ext fun x => by
        have hC := congrArg (fun φ => φ.hom x.1) (C.complex.d_comp_d i j k)
        have hD := congrArg (fun φ => φ.hom x.2) (D.complex.d_comp_d i j k)
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
          LinearMap.zero_apply] at hC hD
        simp only [ModuleCat.hom_comp, ConcreteCategory.hom_ofHom, LinearMap.coe_comp,
          Function.comp_apply, LinearMap.prodMap_apply, hC, hD, ModuleCat.hom_zero,
          LinearMap.zero_apply, Prod.mk_eq_zero, and_self]) }
  rank n := C.rank n + D.rank n
  finite_support := (C.finite_support.union D.finite_support).subset fun n hn => by
    simp only [Function.mem_support, ne_eq, Set.mem_union] at hn ⊢; omega
  basis n := ((C.basis n).prod (D.basis n)).reindex finSumFinEquiv

/-- The simple complex `⊕ₙ E(R^{kₙ}, n)` (`k` finitely supported): degree `m` is
`R^{k_m} × R^{k_{m+1}}` (top of `E(R^{k_m},m)`, bottom of `E(R^{k_{m+1}},m+1)`),
`∂(x, y) = (0, x)`, standard bases.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 11.13.
See more: Ranicki, Algebraic and Geometric Surgery, Proposition 8.11.
Catalogue: ht-def-simple-chain-complex. -/
def simple (k : ℤ → ℕ) (hk : (Function.support k).Finite) : BasedChainComplex R where
  complex := ChainComplex.of
    (fun m => ModuleCat.of Rᵐᵒᵖ ((Fin (k m) → Rᵐᵒᵖ) × (Fin (k (m + 1)) → Rᵐᵒᵖ)))
    (fun m => ModuleCat.ofHom ((LinearMap.inr Rᵐᵒᵖ _ _).comp (LinearMap.fst Rᵐᵒᵖ _ _)))
    (fun m => ModuleCat.hom_ext (LinearMap.ext fun x => by
      simp only [ModuleCat.ofHom_comp, Category.assoc, ModuleCat.hom_comp,
        ConcreteCategory.hom_ofHom, LinearMap.coe_comp, LinearMap.coe_inr, LinearMap.coe_fst,
        Function.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply, Prod.mk_eq_zero, and_self]))
  rank m := k m + k (m + 1)
  finite_support := (hk.union (hk.preimage (add_left_injective 1).injOn)).subset fun m hm => by
    simp only [Function.mem_support, ne_eq, Set.mem_union, Set.mem_preimage] at hm ⊢; omega
  basis m := ((Pi.basisFun Rᵐᵒᵖ _).prod (Pi.basisFun Rᵐᵒᵖ _)).reindex finSumFinEquiv

/-- The torsion `τ(f) = Σₙ (-1)ⁿ [fₙ] ∈ K̄₁(R)` of a chain isomorphism `f : C' ≅ C` of based
complexes with equal ranks, written multiplicatively: `∏ₙ [fₙ]^{(-1)ⁿ}`, `n` increasing.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §11.3.
See more: Lück, A Basic Introduction to Surgery Theory, 2.2.
Catalogue: ht-def-whitehead-torsion-of-a-chain-isomorphism. -/
def isoTorsion {C' C : BasedChainComplex R} (f : C'.complex ≅ C.complex)
    (h : ∀ n, C'.rank n = C.rank n) : ReducedK₁ R :=
  ((C.finite_support.toFinset.sort (· ≤ ·)).map fun n =>
    (QuotientGroup.mk (k1Class ⟨C'.complex.X n, C'.rank n, C'.basis n⟩
      ⟨C.complex.X n, C.rank n, C.basis n⟩ (HomologicalComplex.Hom.isoApp f n).toLinearEquiv
        (h n)) : ReducedK₁ R) ^ (n.negOnePow : ℤ)).prod

/-- A simple stabilization of `C`: simple complexes `E`, `F` and a chain isomorphism
`f : E ≅ C ⊕ F` of equal ranks, as in Davis–Kirk's Theorem 11.14(2).
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 11.16.
See more: Sutherland, 18.785 Number theory I, Lecture 23.
Catalogue: ht-def-whitehead-torsion. -/
structure SimpleStabilization (C : BasedChainComplex R) where
  /-- The ranks of `E`. -/ k : ℤ → ℕ
  /-- `E` is finite. -/ k_finite : (Function.support k).Finite
  /-- The ranks of `F`. -/ l : ℤ → ℕ
  /-- `F` is finite. -/ l_finite : (Function.support l).Finite
  /-- The chain isomorphism `E ≅ C ⊕ F`. -/
  iso : (simple (R := R) k k_finite).complex ≅ (C.sum (simple l l_finite)).complex
  /-- `E` and `C ⊕ F` have equal ranks. -/
  rank_eq : ∀ n, (simple (R := R) k k_finite).rank n = (C.sum (simple l l_finite)).rank n

/-- The base change `C ⊗_S R` along `f : S → R`, based by `bᵢ ⊗ 1`: `R^{rank n}` in degree `n`
with `∂` the matrix of `∂_C` in the bases with `f` applied to its entries.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 11.33.
See more: Mnev, Lecture notes on torsions, arXiv:1406.3705, §5.1 and §2.
Catalogue: ht-def-reidemeister-torsion. -/
def baseChange {S : Type v} [Ring S] (f : S →+* R) (C : BasedChainComplex S) :
    BasedChainComplex R where
  complex := ChainComplex.of (fun n => ModuleCat.of Rᵐᵒᵖ (Fin (C.rank n) → Rᵐᵒᵖ))
    (fun n => ModuleCat.ofHom ((Matrix.transpose ((toMatrix (C.basis (n + 1)) (C.basis n)
      (C.complex.d (n + 1) n).hom).map f)).map MulOpposite.op).vecMulLinear)
    (fun n => by
      have h0 : toMatrix (C.basis (n + 1)) (C.basis n) (C.complex.d (n + 1) n).hom *
          toMatrix (C.basis (n + 1 + 1)) (C.basis (n + 1)) (C.complex.d (n + 1 + 1) (n + 1)).hom
          = 0 := by
        ext i j
        have hdd : (C.complex.d (n + 1) n).hom ((C.complex.d (n + 1 + 1) (n + 1)).hom
            (C.basis (n + 1 + 1) j)) = 0 := by
          rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, C.complex.d_comp_d,
            ModuleCat.hom_zero, LinearMap.zero_apply]
        have hk := congrArg (fun x => MulOpposite.unop ((C.basis n).repr
          ((C.complex.d (n + 1) n).hom x) i)) ((C.basis (n + 1)).sum_repr
            ((C.complex.d (n + 1 + 1) (n + 1)).hom (C.basis (n + 1 + 1) j)))
        simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
          smul_eq_mul, Finset.unop_sum, MulOpposite.unop_mul, hdd, map_zero, Finsupp.coe_zero,
          Pi.zero_apply, MulOpposite.unop_zero] at hk
        simpa only [Matrix.mul_apply, toMatrix, Matrix.of_apply, Matrix.zero_apply] using hk
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      have hP : (Matrix.transpose ((toMatrix (C.basis (n + 1 + 1)) (C.basis (n + 1))
          (C.complex.d (n + 1 + 1) (n + 1)).hom).map f)).map MulOpposite.op *
          (Matrix.transpose ((toMatrix (C.basis (n + 1)) (C.basis n)
            (C.complex.d (n + 1) n).hom).map f)).map MulOpposite.op = 0 := by
        ext i j
        apply MulOpposite.unop_injective
        simpa only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, Finset.unop_sum,
          MulOpposite.unop_mul, MulOpposite.unop_op, Matrix.zero_apply, MulOpposite.unop_zero,
          map_sum, map_mul, map_zero] using congrArg f (congrFun (congrFun h0 j) i)
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
        Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, hP, Matrix.vecMul_zero,
        ModuleCat.hom_zero, LinearMap.zero_apply])
  rank := C.rank
  finite_support := C.finite_support
  basis n := Pi.basisFun Rᵐᵒᵖ (Fin (C.rank n))

/-- The comparison `C_n → (C ⊗_S R)_n`, `x ↦ x ⊗ 1`, semilinear over `f` (on `Sᵐᵒᵖ → Rᵐᵒᵖ`):
the coordinates of `x` in the basis of `C_n` with `f` applied, so `bᵢ ↦ eᵢ`. With it the
identification `C ⊗_S R = baseChange f C`, `bᵢ ⊗ 1 ↦ eᵢ`, is stateable. -/
def baseChangeUnit {S : Type v} [Ring S] (f : S →+* R) (C : BasedChainComplex S) (n : ℤ) :
    C.complex.X n →ₛₗ[RingHom.op f] (C.baseChange f).complex.X n where
  toFun x := fun i => RingHom.op f ((C.basis n).repr x i)
  map_add' x y := funext fun i => by
    simp only [map_add, Finsupp.coe_add, Pi.add_apply]; rfl
  map_smul' c x := funext fun i => by
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul]; rfl

end BasedChainComplex

namespace AlgebraicKTheory
open Matrix Matrix.StableGeneralLinearGroup
open Matrix.GeneralLinearGroup (stabilizeSucc stabilize elementary)

/-- The determinant `det : K̄₁(R) → Rˣ/±1` of a commutative ring, induced by `det : GL(n,R) → Rˣ`
(stable under `A ↦ (A 0; 0 1)`, trivial on elementary matrices, `det (-1) = -1`).
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 11.33.
See more: Mnev, Lecture notes on torsions, arXiv:1406.3705, §5.1 and §2.
Catalogue: ht-def-reidemeister-torsion. -/
def ReducedK₁.det (R : Type u) [CommRing R] :
    letI G0 : Group (StableGeneralLinearGroup R) :=
      @DirectLimit.instGroup ℕ _ (fun n : ℕ => GL (Fin n) R) _ (stabilize R)
        (fun _ _ _ => MonoidHom.instFunLike) _ _ _ _ _
    letI N1 : Subgroup (StableGeneralLinearGroup R) := @Subgroup.normalClosure _ G0
      (@SetLike.coe _ _ (@Subgroup.instSetLike _ G0) (elementarySubgroup R))
    letI GK : Group (K₁ R) :=
      @QuotientGroup.Quotient.group _ G0 N1 (@Subgroup.normalClosure_normal _ G0 _)
    letI m : StableGeneralLinearGroup R := @DFunLike.coe _ _ _ (@MonoidHom.instFunLike _ _ _
      (@MulOneClass.toMulOne _ (@Monoid.toMulOneClass _ (@DivInvMonoid.toMonoid _
        (@Group.toDivInvMonoid _ G0))))) (ofUnit R) (-1)
    letI N2 : Subgroup (K₁ R) :=
      @Subgroup.normalClosure _ GK {(@QuotientGroup.mk _ G0 N1 m : K₁ R)}
    letI GR : Group (ReducedK₁ R) :=
      @QuotientGroup.Quotient.group _ GK N2 (@Subgroup.normalClosure_normal _ GK _)
    @MonoidHom (ReducedK₁ R) (Rˣ ⧸ Subgroup.zpowers (-1 : Rˣ))
      (@MulOneClass.toMulOne _ (@Monoid.toMulOneClass _ (@DivInvMonoid.toMonoid _
        (@Group.toDivInvMonoid _ GR)))) _ :=
  have succ (n : ℕ) (A : GL (Fin n) R) :
      ((stabilizeSucc R n A : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R).det =
        (A : Matrix (Fin n) (Fin n) R).det := by
    set M := ((stabilizeSucc R n A : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    have hrow (j : Fin (n + 1)) : M (Fin.last n) j = if j = Fin.last n then 1 else 0 := by
      induction j using Fin.lastCases with
      | last => simp only [stabilizeSucc, Units.coe_map, MonoidHom.coe_mk, OneHom.coe_mk, of_apply,
          Fin.lastCases_last, ↓reduceIte, M]
      | cast j => simp only [stabilizeSucc, Units.coe_map, MonoidHom.coe_mk, OneHom.coe_mk,
          of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, Fin.castSucc_ne_last, ↓reduceIte, M]
    have hsub : M.submatrix Fin.castSucc Fin.castSucc = A := by
      ext i j
      simp only [stabilizeSucc, Units.coe_map, MonoidHom.coe_mk, OneHom.coe_mk, submatrix_apply,
        of_apply, Fin.lastCases_castSucc, M]
    rw [Matrix.det_succ_row _ (Fin.last n)]
    simp only [hrow, Fin.succAbove_last, hsub, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Fin.val_last, ← two_mul, pow_mul, neg_one_sq,
      one_pow, one_mul]
  let d : StableGeneralLinearGroup R →* Rˣ :=
    { toFun := DirectLimit.lift _ (fun n A => Matrix.GeneralLinearGroup.det A) fun n m h A => by
        simp only [stabilize, MonoidHom.coe_mk, OneHom.coe_mk]
        induction m, h using Nat.le_induction with
        | base => rw [Nat.leRecOn_self]
        | succ k hk ih => rw [Nat.leRecOn_succ hk, ih]; exact Units.ext (succ k _).symm
      map_one' := by
        rw [DirectLimit.one_def (G := fun n : ℕ => GL (Fin n) R) (f := stabilize R) 0]
        exact map_one Matrix.GeneralLinearGroup.det
      map_mul' := fun x y => DirectLimit.induction₂ _ (fun i a b => by
        rw [DirectLimit.mul_def (G := fun n : ℕ => GL (Fin n) R) (f := stabilize R)]
        exact map_mul Matrix.GeneralLinearGroup.det a b) x y }
  QuotientGroup.lift _ (QuotientGroup.lift _ ((QuotientGroup.mk' _).comp d)
    (Subgroup.normalClosure_le_normal ((Subgroup.closure_le _).2 (by
      rintro _ ⟨n, i, j, hij, r, rfl⟩
      exact MonoidHom.mem_ker.2 (by
        show (QuotientGroup.mk (Matrix.GeneralLinearGroup.det (elementary i j hij r)) :
          Rˣ ⧸ Subgroup.zpowers (-1 : Rˣ)) = 1
        rw [show Matrix.GeneralLinearGroup.det (elementary i j hij r) = 1 from
          Units.ext (by classical exact Matrix.det_transvection_of_ne i j hij r)]
        rfl)))))
    (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 (MonoidHom.mem_ker.2 (by
      show (QuotientGroup.mk (d (ofUnit R (-1))) : Rˣ ⧸ Subgroup.zpowers (-1 : Rˣ)) = 1
      rw [QuotientGroup.eq_one_iff, show d (ofUnit R (-1)) = -1 from Units.ext (by
        show (Matrix.scalar (Fin 1) (-1 : R)).det = -1
        simp only [scalar_apply, det_unique, Fin.default_eq_zero, Fin.isValue,
          diagonal_apply_eq])]
      exact Subgroup.mem_zpowers _))))

end AlgebraicKTheory
