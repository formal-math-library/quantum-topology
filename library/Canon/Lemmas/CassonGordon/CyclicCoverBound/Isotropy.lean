/-
The pull-back of a transfer along an infinite cyclic covering with finite dimensional cohomology.
-/
import Canon.Lemmas.CassonGordon.CyclicCoverBound.Transfer
import Canon.Lemmas.Duality.Oriented.SelfPairing

/-!
# Isotropy of transfers

Let `p : E → U` be an infinite cyclic covering of an open subset of an oriented manifold and let
the cohomology of degree `q` of `E` have finite dimension.  The pairings of the translates of a
compactly supported class with a fixed one form a sequence which is finitely supported and
satisfies a linear recurrence, hence vanishes: the pull-back to `E` of a transfer is zero.

## Main results

* `CassonGordon.apply_eq_zero_of_finite_support`: such a sequence vanishes.
* `CassonGordon.exists_transfer_map_eq_zero`: the transfer, with vanishing pull-back.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set CyclicCovering Module Submodule

noncomputable section

namespace CassonGordon

/-- A functional which is nonzero only finitely often on an orbit of an injective endomorphism
of a space of finite dimension vanishes on the orbit. -/
theorem apply_eq_zero_of_finite_support {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {T : V →ₗ[K] V} (hT : Function.Injective T) {f : ℤ → V}
    (hf : ∀ j, f (j + 1) = T (f j)) (l : V →ₗ[K] K)
    (hl : (Function.support fun j => l (f j)).Finite) (j : ℤ) : l (f j) = 0 := by
  let W : ℤ → Submodule K V := fun m => span K (range fun i : ℕ => f (m + i))
  have hmap : ∀ m, (W m).map T = W (m + 1) := fun m => by
    rw [map_span, ← range_comp]
    congr 2
    funext i
    rw [Function.comp_apply, ← hf, add_right_comm]
  have hle : ∀ m, W (m + 1) ≤ W m := fun m => span_le.2 <| range_subset_iff.2 fun i =>
    subset_span ⟨i + 1, by push_cast; congr 1; ring⟩
  have hstep : ∀ m, W (m + 1) = W m := fun m => eq_of_le_of_finrank_eq (hle m) <| by
    rw [← hmap, ← (equivMapOfInjective T hT (W m)).finrank_eq]
  have hshift : ∀ (m : ℤ) (k : ℕ), W (m + k) = W m := fun m k => by
    induction k with
    | zero => simp
    | succ k ih => rw [← ih, Nat.cast_succ, ← add_assoc, hstep]
  obtain ⟨M, hM⟩ := hl.bddAbove
  have hker : W (max j (M + 1)) ≤ LinearMap.ker l := span_le.2 <| range_subset_iff.2 fun i =>
    by_contra fun h => by
      have := hM (a := max j (M + 1) + i) h
      omega
  obtain ⟨k, hk⟩ := Int.le.dest (le_max_left j (M + 1))
  rw [← hk, hshift] at hker
  exact hker (subset_span ⟨0, by simp⟩)

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] [T2Space X] [T2Space E]
  [AddAction ℤ E] {U : Set X} {p : E → ↥U} (hp : IsAddQuotientCoveringMap p ℤ) {n : ℕ}
  {O : singularChain X n → X → Prop}

/-- **The transfer, with vanishing pull-back.**  If the cohomology of degree `q` of `E` has
finite dimension, a cocycle with compact support on `E` has a transfer whose pull-back to `E` is
a coboundary. -/
theorem exists_transfer_map_eq_zero (hO : IsOrientation O) (hU : IsOpen U) {q : ℕ} (hn : n ≠ 0)
    (hqn : q ≤ n) [FiniteDimensional ℚ (singularCohomologyB ℚ E ℚ q)]
    {φ : singularCochain E ℚ q} (hφ : φ ∈ compactSupportCocycles (univ : Set E) q) :
    ∃ (Φ : singularCochain X ℚ q) (hΦ : Φ ∈ compactSupportCocycles U q),
      singularCohomologyB.map ℚ ℚ q (coverProj hp)
        (cocycleClass (show Φ ∈ singularCocyclesB ℚ X ℚ q from hΦ.2)) = 0 ∧
      ∀ (j : ℕ), j + q = n → ∀ ψ ∈ singularCocyclesB ℚ X ℚ j,
        Oriented.cupPairing (pullbackOrientation (coverProj hp) O) univ
          (singularCochainMap ℚ ℚ j (coverProj hp) ψ) φ = Oriented.cupPairing O univ ψ Φ := by
  obtain ⟨Φ, hΦ, h1, h2⟩ := exists_transfer hp hO hU hφ
  refine ⟨Φ, hΦ, ?_, h1⟩
  have hOE := hO.pullback (isLocalHomeomorph_coverProj hp hU)
  have hrn : q + (n - q) = n := by omega
  refine Oriented.cohomologyCupPairing_injective hOE hn hrn ?_
  rw [map_zero]
  refine LinearMap.ext fun y => ?_
  obtain ⟨φ', hφ', rfl⟩ := Subquotient.exists_mk y
  obtain ⟨hfin, hsum⟩ := h2 _ hrn φ' hφ'
  let f : ℤ → singularCohomologyB ℚ E ℚ q := fun j =>
    singularCohomologyB.map ℚ ℚ q (deck hp j)
      (cocycleClass (show φ ∈ singularCocyclesB ℚ E ℚ q from hφ.2))
  have hdeck : ∀ i j, (deck hp i).comp (deck hp j) = deck hp (i + j) := fun i j =>
    ContinuousMap.ext fun e => (add_vadd i j e).symm
  have hT : Function.Injective (singularCohomologyB.map ℚ ℚ q (deck hp 1)) :=
    Function.LeftInverse.injective (g := singularCohomologyB.map ℚ ℚ q (deck hp (-1))) fun x => by
      rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, hdeck,
        show deck hp (1 + -1) = ContinuousMap.id E from
          ContinuousMap.ext fun e => (by simp : ((1 : ℤ) + -1) +ᵥ e = e),
        singularCohomologyB.map_id, LinearMap.id_apply]
  have hf : ∀ j, f (j + 1) = singularCohomologyB.map ℚ ℚ q (deck hp 1) (f j) := fun j => by
    simp only [f]
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, hdeck]
  have h0 := apply_eq_zero_of_finite_support hT hf
    ((Oriented.cohomologyCupPairing hOE hrn).flip (Subquotient.mk hφ')) hfin
  exact hsum.trans (finsum_eq_zero_of_forall_eq_zero h0)

end CassonGordon
