import Canon.Lemmas.RingTheory.ModuleOrder
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# A module presented by the matrix `T S - Sᵀ`

Let `A` be a module over the ring `ℤ[T;T⁻¹]` of Laurent polynomials, `H` an abelian group with a
homomorphism `κ : H → A`, and `Ip`, `Im` two homomorphisms into `H` from a free abelian group
of finite rank `r`, such that `A` is universal among the modules `M` with a homomorphism
`f : H → M` satisfying `f (Im x) = T • f (Ip x)`.  Suppose that every linear map from `A` to a
module with trivial action of `T` vanishes, and that a homomorphism `ℓ : H → ℤ^r` carries `Ip`
and `Im` to an integer matrix `S` and to its transpose, with `det (S - Sᵀ) = 1`.  Then `ℓ` is an
isomorphism, `A` is the cokernel of the square matrix `T S - Sᵀ`, and `det (T S - Sᵀ)` is an
order of `A`.

This is the algebra behind the formula for the Alexander polynomial of a knot by a Seifert
matrix: `H` is the first homology of the complement of a Seifert surface, `Ip` and `Im` are the
two push-offs of the homology of the surface, and `ℓ` is given by linking numbers.

## Main results

* `Alexander.surjective_sub_of_forall_linearMap_eq_zero`: the difference `Im - Ip` is onto `H`.
* `Alexander.bijective_of_det_sub_transpose_eq_one`: the map `ℓ` is bijective.
* `Alexander.isOrder_det_of_seifert_presentation`: `det (T S - Sᵀ)` is an order of `A`.
-/

open scoped LaurentPolynomial

open LaurentPolynomial

namespace Alexander

variable {A H HF : Type} [AddCommGroup A] [_root_.Module ℤ[T;T⁻¹] A] [AddCommGroup H]
  [AddCommGroup HF] {r : ℕ}

/-- If every linear map from `A` to a module on which `T` acts trivially vanishes, and `A` is
universal among the modules receiving `H` with `f (Im x) = T • f (Ip x)`, then the difference
`Im - Ip` is onto `H`. -/
theorem surjective_sub_of_forall_linearMap_eq_zero (κ : H →+ A) (Ip Im : HF →+ H)
    (huniv : ∀ (M : Type) [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M] (f : H →+ M),
      (∀ x, f (Im x) = (T 1 : ℤ[T;T⁻¹]) • f (Ip x)) →
        ∃! F : A →ₗ[ℤ[T;T⁻¹]] M, ∀ h, F (κ h) = f h)
    (htriv : ∀ (M : Type) [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M],
      (∀ m : M, (T 1 : ℤ[T;T⁻¹]) • m = m) → ∀ F : A →ₗ[ℤ[T;T⁻¹]] M, F = 0) :
    Function.Surjective (Im - Ip) := by
  intro y
  let : _root_.Module ℤ[T;T⁻¹] (H ⧸ (Im - Ip).range) :=
    Module.compHom (H ⧸ (Im - Ip).range) (eval₂ (RingHom.id ℤ) (1 : ℤˣ))
  have hT : ∀ q : H ⧸ (Im - Ip).range, (T 1 : ℤ[T;T⁻¹]) • q = q := by
    intro q
    show eval₂ (RingHom.id ℤ) (1 : ℤˣ) (T 1) • q = q
    rw [eval₂_T]
    simp
  have hf : ∀ x, QuotientAddGroup.mk' (Im - Ip).range (Im x) =
      (T 1 : ℤ[T;T⁻¹]) • QuotientAddGroup.mk' (Im - Ip).range (Ip x) := by
    intro x
    rw [hT, eq_comm, QuotientAddGroup.mk'_eq_mk']
    exact ⟨Im x - Ip x, ⟨x, rfl⟩, by abel⟩
  obtain ⟨F, hF, -⟩ := huniv (H ⧸ (Im - Ip).range) (QuotientAddGroup.mk' (Im - Ip).range) hf
  have h0 : QuotientAddGroup.mk' (Im - Ip).range y = 0 := by
    rw [← hF y, htriv _ hT F]
    rfl
  exact (QuotientAddGroup.eq_zero_iff y).1 h0

/-- In the coordinates of a basis `b` and of the map `ℓ`, the difference `Im - Ip` is the matrix
`Sᵀ - S`, when `ℓ ∘ Ip` has the matrix `S` and `ℓ ∘ Im` the matrix `Sᵀ`. -/
theorem apply_sub_eq_mulVec (b : Module.Basis (Fin r) ℤ HF) (Ip Im : HF →+ H)
    (ℓ : H →+ (Fin r → ℤ)) (S : Matrix (Fin r) (Fin r) ℤ)
    (hp : ∀ i j, ℓ (Ip (b j)) i = S i j) (hm : ∀ i j, ℓ (Im (b j)) i = S j i) (x : HF) :
    ℓ ((Im - Ip) x) = (S.transpose - S).mulVec (b.equivFun x) := by
  have key : (ℓ.comp (Im - Ip)).toIntLinearMap =
      (S.transpose - S).mulVecLin ∘ₗ (b.equivFun : HF →ₗ[ℤ] (Fin r → ℤ)) := by
    refine b.ext fun j => ?_
    show ℓ ((Im - Ip) (b j)) = (S.transpose - S).mulVec (b.equivFun (b j))
    have e : b.equivFun (b j) = Pi.single j 1 := by
      funext k
      rw [b.equivFun_self, Pi.single_apply]
      simp [eq_comm]
    rw [e, Matrix.mulVec_single_one, AddMonoidHom.sub_apply, map_sub]
    funext i
    simp [hp, hm]
  exact DFunLike.congr_fun key x

/-- The map `ℓ` is bijective when `Im - Ip` is onto and `ℓ ∘ Ip`, `ℓ ∘ Im` have the matrices `S`
and `Sᵀ` with `det (S - Sᵀ) = 1`. -/
theorem bijective_of_det_sub_transpose_eq_one (b : Module.Basis (Fin r) ℤ HF) (Ip Im : HF →+ H)
    (ℓ : H →+ (Fin r → ℤ)) (S : Matrix (Fin r) (Fin r) ℤ)
    (hp : ∀ i j, ℓ (Ip (b j)) i = S i j) (hm : ∀ i j, ℓ (Im (b j)) i = S j i)
    (hdet : (S - S.transpose).det = 1) (hD : Function.Surjective (Im - Ip)) :
    Function.Bijective ℓ := by
  have hN : IsUnit (S.transpose - S).det := by
    rw [← neg_sub S, Matrix.det_neg, hdet, mul_one]
    exact (isUnit_one.neg).pow _
  have hinj : Function.Injective (S.transpose - S).mulVec := by
    intro v w h
    have h' := congrArg (S.transpose - S)⁻¹.mulVec h
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hN] using h'
  have hsurj : Function.Surjective (S.transpose - S).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hN)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨x, rfl⟩ := hD y
    rw [apply_sub_eq_mulVec b Ip Im ℓ S hp hm x, ← Matrix.mulVec_zero (S.transpose - S)] at hy
    have hx : x = 0 := b.equivFun.injective (by rw [hinj hy, map_zero])
    rw [hx, map_zero]
  · intro n
    obtain ⟨m, hm'⟩ := hsurj n
    refine ⟨(Im - Ip) (b.equivFun.symm m), ?_⟩
    rw [apply_sub_eq_mulVec b Ip Im ℓ S hp hm, LinearEquiv.apply_symm_apply, hm']

/-- **The presentation matrix `T S - Sᵀ`.**  Let the module `A` over the Laurent polynomials be
universal among the modules receiving the abelian group `H` by a map `f` with
`f (Im x) = T • f (Ip x)`, and let every linear map from `A` to a module with trivial action of
`T` vanish.  If a homomorphism `ℓ` from `H` to `ℤ^r` carries `Ip` and `Im`, in a basis of their
free source, to an integer matrix `S` and to its transpose, and `det (S - Sᵀ) = 1`, then `A` is
presented by the square matrix `T S - Sᵀ`, and its determinant is an order of `A`. -/
theorem isOrder_det_of_seifert_presentation {A H HF : Type} [AddCommGroup A]
    [_root_.Module ℤ[T;T⁻¹] A] [AddCommGroup H] [AddCommGroup HF] {r : ℕ}
    (b : Module.Basis (Fin r) ℤ HF) (κ : H →+ A) (Ip Im : HF →+ H) (ℓ : H →+ (Fin r → ℤ))
    (S : Matrix (Fin r) (Fin r) ℤ)
    (hp : ∀ i j, ℓ (Ip (b j)) i = S i j) (hm : ∀ i j, ℓ (Im (b j)) i = S j i)
    (hdet : (S - S.transpose).det = 1)
    (hrel : ∀ x, κ (Im x) = (T 1 : ℤ[T;T⁻¹]) • κ (Ip x))
    (huniv : ∀ (M : Type) [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M] (f : H →+ M),
      (∀ x, f (Im x) = (T 1 : ℤ[T;T⁻¹]) • f (Ip x)) →
        ∃! F : A →ₗ[ℤ[T;T⁻¹]] M, ∀ h, F (κ h) = f h)
    (htriv : ∀ (M : Type) [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M],
      (∀ m : M, (T 1 : ℤ[T;T⁻¹]) • m = m) → ∀ F : A →ₗ[ℤ[T;T⁻¹]] M, F = 0) :
    _root_.Module.IsOrderB ℤ[T;T⁻¹] A
      ((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C).det := by
  have hℓ := bijective_of_det_sub_transpose_eq_one b Ip Im ℓ S hp hm hdet
    (surjective_sub_of_forall_linearMap_eq_zero κ Ip Im huniv htriv)
  choose g hg using fun i : Fin r => hℓ.2 (Pi.single i 1)
  -- the coordinates of an element of `H`, with Laurent polynomial coefficients
  let c : H →+ (Fin r → ℤ[T;T⁻¹]) :=
    ((C : ℤ →+* ℤ[T;T⁻¹]).toAddMonoidHom.compLeft (Fin r)).comp ℓ
  have hc : ∀ h i, c h i = C (ℓ h i) := fun _ _ => rfl
  -- the map from the free module onto `A`
  let p : (Fin r → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] A :=
    Fintype.linearCombination ℤ[T;T⁻¹] fun i => κ (g i)
  have hpκ : ∀ h : H, p (c h) = κ h := by
    intro h
    have hsum : h = ∑ i, ℓ h i • g i := by
      apply hℓ.1
      rw [map_sum]
      funext k
      simp [hg, Pi.single_apply]
    rw [Fintype.linearCombination_apply]
    conv_rhs => rw [hsum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, hc, eq_intCast C, Int.cast_smul_eq_zsmul]
  -- the columns of the matrix
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Fin r) (Fin r) ℤ[T;T⁻¹],
      P = (T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C := ⟨_, rfl⟩
  have hcol : ∀ j, P.col j = (T 1 : ℤ[T;T⁻¹]) • c (Ip (b j)) - c (Im (b j)) := by
    intro j
    funext i
    simp [hP, hc, hp, hm]
  rw [← hP]
  refine Module.isOrder_det_of_isPresentationMatrix _ ⟨p, ?_, le_antisymm ?_ ?_⟩
  · -- `p` is onto: the quotient by its range receives `H` by the zero map
    obtain ⟨F, -, huniq⟩ := huniv (A ⧸ LinearMap.range p) 0 (fun x => by simp)
    have h1 : (LinearMap.range p).mkQ = F :=
      huniq _ fun h => (Submodule.Quotient.mk_eq_zero _).2 ⟨c h, hpκ h⟩
    have h2 : (0 : A →ₗ[ℤ[T;T⁻¹]] A ⧸ LinearMap.range p) = F := huniq 0 fun h => rfl
    have h3 : LinearMap.range p = ⊤ := by
      rw [← Submodule.ker_mkQ (LinearMap.range p), h1, ← h2, LinearMap.ker_zero]
    exact LinearMap.range_eq_top.1 h3
  · -- the kernel of `p` lies in the range of the matrix: the inverse map from `A`
    have hf : ∀ x, (LinearMap.range P.mulVecLin).mkQ.toAddMonoidHom.comp c (Im x) =
        (T 1 : ℤ[T;T⁻¹]) • (LinearMap.range P.mulVecLin).mkQ.toAddMonoidHom.comp c (Ip x) := by
      have key : (((LinearMap.range P.mulVecLin).mkQ.toAddMonoidHom.comp c).comp
            Im).toIntLinearMap =
          ((DistribSMul.toAddMonoidHom _ (T 1 : ℤ[T;T⁻¹])).comp
            (((LinearMap.range P.mulVecLin).mkQ.toAddMonoidHom.comp c).comp
              Ip)).toIntLinearMap := by
        refine b.ext fun j => ?_
        show (LinearMap.range P.mulVecLin).mkQ (c (Im (b j))) =
          (T 1 : ℤ[T;T⁻¹]) • (LinearMap.range P.mulVecLin).mkQ (c (Ip (b j)))
        rw [← map_smul, eq_comm, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
          ← hcol j, ← Matrix.mulVec_single_one]
        exact ⟨Pi.single j 1, rfl⟩
      exact fun x => DFunLike.congr_fun key x
    obtain ⟨F, hF, -⟩ := huniv _ _ hf
    have hcomp : F ∘ₗ p = (LinearMap.range P.mulVecLin).mkQ := by
      refine (Pi.basisFun ℤ[T;T⁻¹] (Fin r)).ext fun i => ?_
      have hpi : p (Pi.single i 1) = κ (g i) := by
        simp [p, Fintype.linearCombination_apply_single]
      have hci : c (g i) = Pi.single i 1 := by
        funext k
        rw [hc, hg i, Pi.single_apply, Pi.single_apply]
        split_ifs <;> simp
      rw [Pi.basisFun_apply, LinearMap.comp_apply, hpi, hF]
      show (LinearMap.range P.mulVecLin).mkQ (c (g i)) = _
      rw [hci]
    intro v hv
    have h0 : (LinearMap.range P.mulVecLin).mkQ v = 0 := by
      rw [← hcomp, LinearMap.comp_apply, LinearMap.mem_ker.1 hv, map_zero]
    exact (Submodule.Quotient.mk_eq_zero _).1 h0
  · -- the columns of the matrix go to zero
    rw [Matrix.range_mulVecLin, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hcol j, map_sub, map_smul, hpκ, hpκ, hrel, sub_self]

end Alexander
