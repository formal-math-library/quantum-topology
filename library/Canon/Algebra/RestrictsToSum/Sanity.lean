import Canon.Algebra.RestrictsToSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for restriction of matrix representations to direct sums

A representation restricts along the identity to itself; the algebra `R^m` acting diagonally on
`R^m` restricts to the sum of its `m` coordinate characters; restriction to a sum adds the
dimensions and carries the kernel of `σ ∘ f` to the common kernel of the summands; the scalars in
`M₂(ℂ)` do not restrict to one character, and the diagonal action of `ℂ²` is not two copies of
the first coordinate character.

The branchings along maps other than the identity are the restriction of `M₂(ℂ)` to its diagonal
subalgebra and of the permutation representation of `S₃` to `S₂`, where the trivial character
occurs twice and the sign once.  A representation that is only an extension of two characters, a
direct summand of the sum, or a sum with other multiplicities does not count.  Restriction to a
sum is transitive and adds the traces.
-/

namespace AlgHom.RestrictsToSumSanity

open Matrix

/-- A representation restricts along the identity to itself. -/
theorem refl {R B : Type*} [CommSemiring R] [Semiring B] [Algebra R B] {p : Type*} [Fintype p]
    [DecidableEq p] (σ : B →ₐ[R] Matrix p p R) :
    (AlgHom.id R B).RestrictsToSum σ (fun _ : Unit => σ) :=
  ⟨{ toFun := fun v _ => v
     invFun := fun w => w ()
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }, fun _ _ _ => rfl⟩

/-- The coordinate character `ν` of `R^m`, as a representation by `1 × 1` matrices. -/
def coordinate (R : Type*) [CommSemiring R] (m : ℕ) (ν : Fin m) :
    (Fin m → R) →ₐ[R] Matrix (Fin 1) (Fin 1) R :=
  (Matrix.diagonalAlgHom R).comp (AlgHom.pi fun _ : Fin 1 => Pi.evalAlgHom R (fun _ => R) ν)

/-- The diagonal action of `R^m` on `R^m` is the sum of the `m` coordinate characters: each
summand once. -/
theorem diagonal (R : Type*) [CommSemiring R] (m : ℕ) :
    (AlgHom.id R (Fin m → R)).RestrictsToSum (Matrix.diagonalAlgHom R) (coordinate R m) := by
  refine ⟨{ toFun := fun v ν _ => v ν
            invFun := fun w ν => w ν 0
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl
            right_inv := fun w => funext₂ fun ν j => by rw [Fin.fin_one_eq_zero j] },
    fun x v ν => funext fun j => ?_⟩
  show (Matrix.diagonal x *ᵥ v) ν = (Matrix.diagonal (fun _ : Fin 1 => x ν) *ᵥ fun _ => v ν) j
  rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]

variable {K A B : Type*} [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B] {p : Type*}
  [Fintype p] [DecidableEq p] {ι : Type*} {n : ι → Type*} [∀ ν, Fintype (n ν)]
  [∀ ν, DecidableEq (n ν)] {f : A →ₐ[K] B} {σ : B →ₐ[K] Matrix p p K}
  {ρ : ∀ ν, A →ₐ[K] Matrix (n ν) (n ν) K}

/-- Restriction to a sum adds the dimensions. -/
theorem card_eq [Fintype ι] (h : f.RestrictsToSum σ ρ) :
    Fintype.card p = ∑ ν, Fintype.card (n ν) := by
  obtain ⟨e, -⟩ := h
  have := e.finrank_eq
  simpa [Module.finrank_pi_fintype] using this

/-- An element acts as zero in the restriction exactly when it does in every summand. -/
theorem apply_eq_zero_iff (h : f.RestrictsToSum σ ρ) (x : A) :
    σ (f x) = 0 ↔ ∀ ν, ρ ν x = 0 := by
  classical
  obtain ⟨e, he⟩ := h
  refine ⟨fun h0 ν => Matrix.ext_of_mulVec_single fun j => ?_, fun h0 => ?_⟩
  · have := he x (e.symm (Pi.single ν (Pi.single j 1))) ν
    rw [h0, Matrix.zero_mulVec, map_zero, e.apply_symm_apply, Pi.single_eq_same] at this
    rw [Matrix.zero_mulVec]
    exact this.symm
  · refine Matrix.ext_of_mulVec_single fun j => e.injective (funext fun ν => ?_)
    rw [he, h0, Matrix.zero_mulVec, Matrix.zero_mulVec, map_zero]
    rfl

/-- The scalars in `M₂(ℂ)` do not restrict to a single character: the dimensions differ. -/
theorem not_scalar : ¬ (Algebra.ofId ℂ (Matrix (Fin 2) (Fin 2) ℂ)).RestrictsToSum
    (AlgHom.id ℂ (Matrix (Fin 2) (Fin 2) ℂ))
    (fun _ : Unit => Algebra.ofId ℂ (Matrix (Fin 1) (Fin 1) ℂ)) := fun h => by
  have := card_eq h
  simp at this

/-- The diagonal action of `ℂ²` is not two copies of the first coordinate character, though the
dimensions agree. -/
theorem not_first_twice :
    ¬ (AlgHom.id ℂ (Fin 2 → ℂ)).RestrictsToSum (Matrix.diagonalAlgHom ℂ)
      (fun _ : Fin 2 => coordinate ℂ 2 0) := fun h => by
  have h0 := (apply_eq_zero_iff h ![0, 1]).2 fun _ => by
    ext i j
    simp [coordinate, Matrix.diagonal]
  have := congrFun (congrFun h0 1) 1
  simp [Matrix.diagonal] at this

/-- `M₂(ℂ)` restricted to its diagonal subalgebra is the sum of the two coordinate characters. -/
theorem diagonal_subalgebra :
    (Matrix.diagonalAlgHom ℂ).RestrictsToSum (AlgHom.id ℂ (Matrix (Fin 2) (Fin 2) ℂ))
      (coordinate ℂ 2) :=
  diagonal ℂ 2

/-- The permutation representation of `S₃` on `ℂ³`. -/
noncomputable def permutationRep :
    MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) →ₐ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
  MonoidAlgebra.lift ℂ (Matrix (Fin 3) (Fin 3) ℂ) (Equiv.Perm (Fin 3))
    { toFun := fun g => (g⁻¹).permMatrix ℂ
      map_one' := by simp
      map_mul' := fun g h => by simp [Matrix.permMatrix_mul, _root_.mul_inv_rev] }

/-- The inclusion of `S₂` in `S₃` as the permutations that fix `2`, on group algebras. -/
noncomputable def inclusionS₂ :
    MonoidAlgebra ℂ (Equiv.Perm (Fin 2)) →ₐ[ℂ] MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) :=
  MonoidAlgebra.mapDomainAlgHom ℂ ℂ
    { toFun := fun g => if g = 1 then 1 else Equiv.swap 0 1
      map_one' := by simp
      map_mul' := by decide }

/-- A character of `S₂` as a representation by `1 × 1` matrices. -/
noncomputable def characterRep (χ : Equiv.Perm (Fin 2) →* ℂ) :
    MonoidAlgebra ℂ (Equiv.Perm (Fin 2)) →ₐ[ℂ] Matrix (Fin 1) (Fin 1) ℂ :=
  MonoidAlgebra.lift ℂ (Matrix (Fin 1) (Fin 1) ℂ) (Equiv.Perm (Fin 2))
    ((Algebra.ofId ℂ (Matrix (Fin 1) (Fin 1) ℂ)).toMonoidHom.comp χ)

/-- The sign character of `S₂`. -/
noncomputable def signS₂ : Equiv.Perm (Fin 2) →* ℂ :=
  (Int.castRingHom ℂ).toMonoidHom.comp ((Units.coeHom ℤ).comp Equiv.Perm.sign)

/-- The permutation representation of `S₃` restricted to `S₂` is twice the trivial character
plus the sign, by `v ↦ (v₀ + v₁, v₀ - v₁, v₂)`. -/
theorem permutation_S₃_to_S₂ :
    inclusionS₂.RestrictsToSum permutationRep
      (fun ν : Fin 3 => characterRep (![1, signS₂, 1] ν)) := by
  refine ⟨{ toFun := fun v ν _ => ![v 0 + v 1, v 0 - v 1, v 2] ν
            invFun := fun w => ![(w 0 0 + w 1 0) / 2, (w 0 0 - w 1 0) / 2, w 2 0]
            map_add' := fun v w => funext₂ fun ν _ => ?_
            map_smul' := fun r v => funext₂ fun ν _ => ?_
            left_inv := fun v => funext fun i => ?_
            right_inv := fun w => funext₂ fun ν j => ?_ }, fun x v ν => funext fun j => ?_⟩
  · fin_cases ν <;> simp <;> ring
  · fin_cases ν <;> simp <;> ring
  · fin_cases i <;> simp
  · rw [Fin.fin_one_eq_zero j]; fin_cases ν <;> simp <;> ring
  · show ![((permutationRep (inclusionS₂ x)) *ᵥ v) 0 + ((permutationRep (inclusionS₂ x)) *ᵥ v) 1,
        ((permutationRep (inclusionS₂ x)) *ᵥ v) 0 - ((permutationRep (inclusionS₂ x)) *ᵥ v) 1,
        ((permutationRep (inclusionS₂ x)) *ᵥ v) 2] ν = _
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      have hg : g = 1 ∨ g = Equiv.swap 0 1 := by revert g; decide
      have h1 : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by decide
      rcases hg with rfl | rfl <;>
        fin_cases ν <;>
          simp [inclusionS₂, permutationRep, characterRep, signS₂, h1,
            Algebra.algebraMap_eq_smul_one, Matrix.neg_mulVec, Matrix.permMatrix_mulVec,
            Equiv.swap_apply_of_ne_of_ne, add_comm]
    | add x y hx hy =>
      simp only [map_add, Matrix.add_mulVec, Pi.add_apply] at hx hy ⊢
      rw [← hx, ← hy]
      fin_cases ν <;> simp <;> ring
    | smul r x hx =>
      simp only [map_smul, Matrix.smul_mulVec, Pi.smul_apply] at hx ⊢
      rw [← hx]
      fin_cases ν <;> simp <;> ring

/-- Restriction to a sum is transitive. -/
theorem trans {C : Type*} [Ring C] [Algebra K C] {κ : ι → Type*} {m : (ν : ι) → κ ν → Type*}
    [∀ ν μ, Fintype (m ν μ)] [∀ ν μ, DecidableEq (m ν μ)] {g : C →ₐ[K] A}
    {τ : ∀ ν μ, C →ₐ[K] Matrix (m ν μ) (m ν μ) K} (h : f.RestrictsToSum σ ρ)
    (hg : ∀ ν, g.RestrictsToSum (ρ ν) (τ ν)) :
    (f.comp g).RestrictsToSum σ (fun i : (ν : ι) × κ ν => τ i.1 i.2) := by
  obtain ⟨e, he⟩ := h
  choose e' he' using hg
  refine ⟨(e.trans (LinearEquiv.piCongrRight e')).trans
    (LinearEquiv.piCurry K (fun ν μ => m ν μ → K)).symm, fun x v i => ?_⟩
  obtain ⟨ν, μ⟩ := i
  show e' ν (e ((σ (f (g x))) *ᵥ v) ν) μ = τ ν μ x *ᵥ e' ν (e v ν) μ
  rw [he, he']

/-- Restriction to a sum adds the traces. -/
theorem trace_eq [Fintype ι] (h : f.RestrictsToSum σ ρ) (x : A) :
    (σ (f x)).trace = ∑ ν, (ρ ν x).trace := by
  classical
  obtain ⟨e, he⟩ := h
  set E : (p → K) ≃ₗ[K] ((i : (ν : ι) × n ν) → K) :=
    e.trans (LinearEquiv.piCurry K (fun ν (_ : n ν) => K)).symm with hE
  have h1 : Matrix.toLin' (Matrix.blockDiagonal' fun ν => ρ ν x) =
      E.conj (Matrix.toLin' (σ (f x))) := by
    refine LinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := E.surjective w
    rw [LinearEquiv.conj_apply_apply, E.symm_apply_apply]
    ext ⟨ν, j⟩
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
    show _ = e ((σ (f x)) *ᵥ v) ν j
    rw [he]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
    rw [Finset.sum_eq_single ν]
    · exact Finset.sum_congr rfl fun k _ => by simp [hE, Sigma.uncurry]
    · exact fun μ _ hμ => Finset.sum_eq_zero fun k _ => by
        simp [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hμ)]
    · simp
  rw [← Matrix.trace_blockDiagonal', ← Matrix.trace_toLin'_eq, ← Matrix.trace_toLin'_eq, h1,
    LinearMap.trace_conj']

/-- An extension of two trivial characters is not their sum: `ℂ[X]` acting through a non-zero
nilpotent matrix has the same composition factors as two copies of evaluation at zero. -/
theorem not_extension :
    ¬ (Polynomial.aeval (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)).RestrictsToSum
      (AlgHom.id ℂ (Matrix (Fin 2) (Fin 2) ℂ))
      (fun _ : Fin 2 => (Algebra.ofId ℂ (Matrix (Fin 1) (Fin 1) ℂ)).comp (Polynomial.aeval 0)) :=
  fun h => by
    have h0 := (apply_eq_zero_iff h Polynomial.X).2 fun _ => by simp
    have := congrFun (congrFun h0 0) 1
    simp at this

/-- A direct summand is not the sum: the trivial character of `S₂` restricted along the identity
is not trivial plus sign. -/
theorem not_summand :
    ¬ (AlgHom.id ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 2)))).RestrictsToSum (characterRep 1)
      (fun ν : Fin 2 => characterRep (![1, signS₂] ν)) := fun h => by
  have := card_eq h
  simp at this

/-- The multiplicities count: `x ↦ diag (x₀, x₀, x₁)` is not the sum of the first character once
and the second twice, though the kernels and the dimensions agree. -/
theorem not_multiplicity :
    ¬ (AlgHom.id ℂ (Fin 2 → ℂ)).RestrictsToSum
      ((Matrix.diagonalAlgHom ℂ).comp (AlgHom.pi fun i : Fin 3 =>
        Pi.evalAlgHom ℂ (fun _ => ℂ) ((![0, 0, 1] : Fin 3 → Fin 2) i)))
      (fun ν : Fin 3 => coordinate ℂ 2 ((![0, 1, 1] : Fin 3 → Fin 2) ν)) := fun h => by
  have := trace_eq h ![1, 0]
  simp [coordinate, Matrix.trace, Fin.sum_univ_three] at this

end AlgHom.RestrictsToSumSanity
