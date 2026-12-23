/-
Tests of the fourteen-dimensional fundamental module of `U_q(g_2)`.
-/
import Canon.Lemmas.ComplementaryLemmas.QuantumFundamental.Uniqueness
import Canon.Lemmas.FurtherNotions.G2Fundamental.InvariantForm
import Canon.Lemmas.RootSystem.SmallRank
import Canon.FurtherNotions.G2Fundamental
import Canon.QuantumGroup.RankTwoFundamental.Sanity
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests of the long fundamental module of `U_q(g_2)`

* The dimension is `14`, so the module is not the seven-dimensional one.
* It has a highest weight vector of the long fundamental weight.
* It is irreducible and self-dual, so its strands need no orientation.
* It is the simple module of this highest weight, whatever the matrices by which it is given.
* The trace of the element of the torus by which the source's loops are evaluated is the value of
  a loop of a double strand.
-/

namespace FurtherNotions.G2Fundamental.Sanity

open Matrix QuantumGroup

noncomputable section

variable {K : Type} [Field K] (q : Kˣ) [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The dimension is `14`. -/
theorem finrank_V₂ : Module.finrank K (V₂ q).V = 14 :=
  Module.finrank_fin_fun K

/-- The two fundamental modules of `U_q(g_2)` are not isomorphic. -/
theorem isEmpty_linearEquiv : IsEmpty ((QuantumGroup.G2Fundamental.V q).V ≃ₗ[K] (V₂ q).V) :=
  ⟨fun e => by
    have h := (Module.finrank_fin_fun K (n := 7)).symm.trans (e.finrank_eq.trans (finrank_V₂ q))
    omega⟩

/-- The highest weight is the fundamental weight of the long root: a non-zero vector is killed by
both raising operators, and `K i` multiplies it by `1` for the short root and by `q ^ 3` for the
long one. -/
theorem exists_highest_weight : ∃ v : (V₂ q).V, v ≠ 0 ∧ ∀ i, (V₂ q).ρ (Uq.E K q _ i) v = 0 ∧
    (V₂ q).ρ (Uq.K K q _ (Finsupp.single i 1)) v = (![1, (q : K) ^ 3] i : K) • v := by
  refine ⟨(Pi.single 0 1 : Fin 14 → K), ?_, fun i => ⟨?_, ?_⟩⟩
  · exact fun h => one_ne_zero (α := K)
      ((Pi.single_eq_same (M := fun _ : Fin 14 => K) 0 1).symm.trans (congrFun h (0 : Fin 14)))
  · rw [E_apply]
    show _ = (0 : Fin 14 → K)
    funext a
    fin_cases i <;> fin_cases a <;> simp [e]
  · rw [K_apply]
    show _ = (_ : K) • (Pi.single 0 1 : Fin 14 → K)
    funext a
    fin_cases i <;> fin_cases a <;> simp [weightTorus, weight, CartanDatum.typeG2]

/-- The module is irreducible. -/
theorem eq_top_of_invariant (W : Submodule K (V₂ q).V) (hW : W ≠ ⊥)
    (h : ∀ a, ∀ v ∈ W, (V₂ q).ρ a v ∈ W) : W = ⊤ :=
  G2Fundamental.eq_top_of_invariant q W hW h

/-- The module is the simple module whose highest weight is the fundamental weight of the long root.
So it does not depend on the matrices by which it is given. -/
theorem nonempty_equiv_simpleModule :
    Nonempty (RepModule (V₂ q).ρ ≃ₗ[Uq K q (RootDatum.rootLattice CartanDatum.typeG2)]
      SimpleModule q (RootDatum.rootLattice CartanDatum.typeG2)
        (CartanDatum.typeG2.weight ![0, 1])) := by
  obtain ⟨v, hv, h⟩ := exists_highest_weight q
  refine ComplementaryLemmas.QuantumFundamental.nonempty_equiv_simpleModule hq.out
    CartanDatum.typeG2_isFiniteType_and_isIndecomposable.1 (V₂ q) (eq_top_of_invariant q) ![0, 1] hv
    (fun i => (h i).1) fun i => (h i).2.trans ?_
  fin_cases i <;> simp [CartanDatum.typeG2]

/-- The module is self-dual: it carries a non-degenerate invariant form. -/
theorem exists_invariant_form :
    ∃ b : (V₂ q).V →ₗ[K] (V₂ q).V →ₗ[K] K, (∀ x, x ≠ 0 → ∃ y, b x y ≠ 0) ∧
      ∀ a x y, b ((V₂ q).ρ a x) y = b x ((V₂ q).ρ (HopfAlgebra.antipode K a) y) := by
  suffices h : ∃ b : (Fin 14 → K) →ₗ[K] (Fin 14 → K) →ₗ[K] K, (∀ x, x ≠ 0 → ∃ y, b x y ≠ 0) ∧
      ∀ a x y, b (rep q a *ᵥ x) y = b x (rep q (HopfAlgebra.antipode K a) *ᵥ y) from h
  have hE (i : Fin 2) : rep q (Uq.E K q _ i) = e q i :=
    Uq.liftRootLattice_E _ _ _ _ _ _ _ _ _ _ i
  have hF (i : Fin 2) : rep q (Uq.F K q _ i) = f q i :=
    Uq.liftRootLattice_F _ _ _ _ _ _ _ _ _ _ i
  have hK (i : Fin 2) : rep q (Uq.K K q _ (Finsupp.single i 1)) =
      weightTorus CartanDatum.typeG2 q weight i :=
    Uq.liftRootLattice_K_single _ _ _ _ _ _ _ _ _ _ i
  have h := RankTwoSanity.transpose_mul_eq_of_generators q (rep q) (formMatrix q)
    (fun i => by rw [hE, hK]; exact formMatrix_E q i)
    (fun i => by rw [hF, hK]; exact formMatrix_F q i)
    (fun i => by rw [hK]; exact formMatrix_K q i)
  refine ⟨Matrix.toLinearMap₂' K (formMatrix q), fun x hx => ?_, fun a x y => ?_⟩
  · by_contra! hb
    refine hx (eq_zero_of_vecMul_formMatrix q x (funext fun j => ?_))
    have hj := hb (Pi.single j 1)
    rwa [Matrix.toLinearMap₂'_apply', Matrix.dotProduct_mulVec, dotProduct_single, mul_one] at hj
  · rw [Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_apply', Matrix.mulVec_mulVec, ← h a,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (v := x), Matrix.vecMul_transpose]

/-- The trace of `K₀ ^ 10 K₁ ^ 6`, the element of twice the half-sum of the positive roots, is the
value of a loop of a double strand in the source's relations. -/
theorem trace_eq : LinearMap.trace K (V₂ q).V
    ((V₂ q).ρ (Uq.K K q _ (Finsupp.single 0 1) ^ 10 * Uq.K K q _ (Finsupp.single 1 1) ^ 6)) =
      (q : K) ^ 18 + (q : K) ^ 12 + (q : K) ^ 10 + (q : K) ^ 8 + (q : K) ^ 6 + (q : K) ^ 2 + 2 +
        ((q : K)⁻¹) ^ 2 + ((q : K)⁻¹) ^ 6 + ((q : K)⁻¹) ^ 8 + ((q : K)⁻¹) ^ 10 +
        ((q : K)⁻¹) ^ 12 + ((q : K)⁻¹) ^ 18 := by
  have h : rep q (Uq.K K q _ (Finsupp.single 0 1) ^ 10 * Uq.K K q _ (Finsupp.single 1 1) ^ 6) =
      weightTorus CartanDatum.typeG2 q weight 0 ^ 10 *
        weightTorus CartanDatum.typeG2 q weight 1 ^ 6 := by
    rw [map_mul, map_pow, map_pow]
    exact congrArg₂ (fun a b => a ^ 10 * b ^ 6)
      (Uq.liftRootLattice_K_single _ _ _ _ _ _ _ _ _ _ 0)
      (Uq.liftRootLattice_K_single _ _ _ _ _ _ _ _ _ _ 1)
  refine (Matrix.trace_toLin'_eq _).trans ((congrArg Matrix.trace h).trans ?_)
  simp [weightTorus, Matrix.diagonal_pow, Matrix.trace, Fin.sum_univ_succ, weight,
    CartanDatum.typeG2]
  field_simp
  ring

end

end FurtherNotions.G2Fundamental.Sanity
