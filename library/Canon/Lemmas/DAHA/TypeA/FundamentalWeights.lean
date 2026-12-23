/-
Laurent polynomials on the weight lattice of type A in the fundamental weights.
-/
import Canon.Lemmas.DAHA.TypeA.WeightLattice
import Mathlib.Algebra.BigOperators.Fin

/-!
# The fundamental weights of `A_n`

The weight lattice `P` of `A_n` is the sum of the groups `ℤ ω_i` of the fundamental weights, and the
coefficient of `ω_i` in a weight `b` is its pairing `(b, α_i^∨)` with a simple coroot.  So the ring
`K[X_b, b ∈ P]` consists of the Laurent polynomials in the variables `X_(ω_1), …, X_(ω_n)`, and
`X_b` is the product of the powers of these variables with the exponents `(b, α_i^∨)`.

## Main results

* `DAHA.TypeA.exists_weightLaurent_algEquiv`
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ}

/-- The pairings `(a, α_i^∨) = a_i - a_(i+1)` with the simple coroots are coordinates of the
weights. -/
theorem exists_addEquiv_weightCoords (n : ℕ) : ∃ e : (Fin n → ℤ) ≃+ (Fin n → ℤ),
    ∀ a : Exponent n, e (weightCoords n a) = fun i => a i.castSucc - a i.succ := by
  have h₀ (c : Fin n → ℤ) : weightCoords n (weightLift n c) = c := funext fun j => by
    simp [weightCoords, weightLift]
  have h (a : Exponent n) (i : Fin n) : weightLift n (weightCoords n a) i.castSucc -
      weightLift n (weightCoords n a) i.succ = a i.castSucc - a i.succ := by
    obtain ⟨m, hm⟩ := weightCoords_eq_iff.1 (h₀ (weightCoords n a))
    have h₁ := congrFun hm i.castSucc
    have h₂ := congrFun hm i.succ
    rw [Pi.add_apply] at h₁ h₂
    omega
  refine ⟨⟨⟨fun c i => weightLift n c i.castSucc - weightLift n c i.succ,
    fun d => weightCoords n (-Fin.partialSum d), fun c => ?_, fun d => funext fun i =>
      (h _ i).trans ?_⟩, fun c d => funext fun i => ?_⟩, fun a => funext (h a)⟩
  · refine (congrArg (weightCoords n) (funext fun j => ?_)).trans (h₀ c)
    induction j using Fin.induction with
    | zero => simp [weightLift]
    | succ j ih =>
      rw [Pi.neg_apply] at ih ⊢
      rw [Fin.partialSum_succ, neg_add, ih, neg_sub, add_sub_cancel]
  · simp [Fin.partialSum_succ]
  · simp only [map_add, Pi.add_apply]
    ring

/-- **The ring of the weight lattice** consists of the Laurent polynomials in the variables of the
fundamental weights: the class of the monomial of `a` is the product of their powers with the
exponents `(a, α_i^∨) = a_i - a_(i+1)`. -/
theorem exists_weightLaurent_algEquiv :
    ∃ e : WeightLaurent K n ≃ₐ[K] AddMonoidAlgebra K (Fin n → ℤ), ∀ a : Exponent n,
      e (Ideal.Quotient.mk (weightIdeal K n) (mon a)) =
        AddMonoidAlgebra.single (fun i => a i.castSucc - a i.succ) 1 := by
  obtain ⟨e, he⟩ := exists_addEquiv_weightCoords n
  refine ⟨weightLaurentEquiv.trans (AddMonoidAlgebra.domCongr K K e), fun a => ?_⟩
  rw [← he]
  exact (congrArg (AddMonoidAlgebra.domCongr K K e) (weightLaurentEquiv_mon a)).trans (by simp)

end DAHA.TypeA
