/-
Upper cluster algebras with principal coefficients and frozen variables.
-/
import Canon.Cluster.UpperAlgebras.Sanity
import Canon.GarsideBaxter.FrozenUpperAlgebras

/-!
# Principal coefficients with frozen indices

The regular functions on `A_prin` form the upper cluster algebra of Fomin and Zelevinsky with
principal coefficients: goncharov-shen-donaldson-thomas-trasnsformations p. 4.  For a quiver without
frozen vertices this is `Cluster.UpperAlgebrasSanity.aPrinUpperAlgebra_eq_fominZelevinsky`; here
some vertices are frozen.

## Main result

* `Checks.FrozenUpperAlgebras.frozenAPrinUpperAlgebra_eq_fominZelevinsky`
-/

noncomputable section

open MvPolynomial Cluster Cluster.UpperAlgebraExamples Cluster.UpperAlgebrasSanity

namespace Checks.FrozenUpperAlgebras

variable {K F I : Type*} [Field K] [Field F] [Algebra K F]

/-- The functions `a i` and their inverses lie in `S`. -/
theorem adjoin_range_le_iff {S : Subalgebra K F} {a : I → F} :
    Algebra.adjoin K (Set.range a ∪ Set.range fun i => (a i)⁻¹) ≤ S ↔
      ∀ i, a i ∈ S ∧ (a i)⁻¹ ∈ S := by
  simp only [Algebra.adjoin_le_iff, Set.union_subset_iff, Set.range_subset_iff, SetLike.mem_coe,
    forall_and]

/-- For a quiver with the exchangeable vertices `ex` the algebra is the upper cluster algebra of
Fomin and Zelevinsky with principal coefficients: the rational functions that are Laurent
polynomials in the initial coefficients `T` and in the variables `x ks` of each seed, cluster and
frozen. -/
theorem frozenAPrinUpperAlgebra_eq_fominZelevinsky {I : Type} [Fintype I] [DecidableEq I]
    {K : Type} [Field K] (ε : Matrix I I ℤ) (hε : ∀ i j, ε i j = -ε j i) (ex : Finset I)
    {T : I → FractionRing (MvPolynomial (I ⊕ I) K)} (hT : ∀ i, T i = coord K (Sum.inr i))
    {x : List ex → I → FractionRing (MvPolynomial (I ⊕ I) K)}
    (hx : ∀ ks, x ks = fzRun T ε (ks.map Subtype.val) (fun i => Pi.single i 1) fun i =>
      coord K (Sum.inl i)) :
    GarsideBaxter.frozenAPrinUpperAlgebra ε ex K = ⨅ ks : List ex,
      Algebra.adjoin K (Set.range (x ks) ∪ Set.range (x ks)⁻¹ ∪
        (Set.range T ∪ Set.range T⁻¹)) := by
  obtain rfl : T = fun i => coord K (Sum.inr i) := funext hT
  obtain rfl := funext hx
  refine iInf_congr fun ks => eq_of_forall_ge_iff fun S => adjoin_range_le_iff.trans ?_
  clear hT hx
  set T := fun i => coord K (Sum.inr i : I ⊕ I)
  have hT : ∀ l, T l ≠ 0 := fun l => coord_ne_zero _
  obtain ⟨m, e, hA, ht⟩ := principalARun_eq_fzRun hT (ks.map Subtype.val) ε
    (fun i => Pi.single i 1) 0 (fun i => coord K (Sum.inl i : I ⊕ I)) (coord K) hε
    (fun i => by simp [coeffMonomial_zero])
    (fun i => by
      simp only [Pi.zero_apply, smul_zero, Finset.sum_const_zero, sub_zero, coeffMonomial]
      rw [Finset.prod_eq_single i (fun j _ h => by simp [h]) (by simp)]
      simp [T])
  set x := fzRun T ε (ks.map Subtype.val) (fun i => Pi.single i 1) fun i =>
    coord K (Sum.inl i : I ⊕ I)
  set y := principalARun ε (ks.map Subtype.val) (coord K)
  have mono (h : ∀ i, T i ∈ S ∧ (T i)⁻¹ ∈ S) (f : I → ℤ) : coeffMonomial T f ∈ S :=
    prod_mem fun l _ => zpow_mem_of_inv_mem (h l).1 (h l).2 _
  rw [Algebra.adjoin_union, sup_le_iff]
  refine Iff.trans ?_ (and_congr adjoin_range_le_iff adjoin_range_le_iff).symm
  constructor
  · intro h
    have hc : ∀ i, T i ∈ S ∧ (T i)⁻¹ ∈ S := fun i =>
      (coeff_mem_adjoin_run (K := K) (ks.map Subtype.val) ε (coord K)
        (fun i => coord_ne_zero _) i).imp (adjoin_range_le_iff.2 h ·) (adjoin_range_le_iff.2 h ·)
    refine ⟨fun i => ?_, hc⟩
    have hx : x i = y (.inl i) * coeffMonomial T (-m i) := by
      rw [hA, mul_assoc, ← coeffMonomial_add hT, add_neg_cancel, coeffMonomial_zero, mul_one]
    change x i ∈ S ∧ (x i)⁻¹ ∈ S
    rw [hx, mul_inv, ← coeffMonomial_neg]
    exact ⟨mul_mem (h _).1 (mono hc _), mul_mem (h _).2 (mono hc _)⟩
  · rintro ⟨hx, hc⟩ (i | i)
    · change y (.inl i) ∈ S ∧ (y (.inl i))⁻¹ ∈ S
      rw [hA, mul_inv, ← coeffMonomial_neg]
      exact ⟨mul_mem (hx i).1 (mono hc _), mul_mem (hx i).2 (mono hc _)⟩
    · change y (.inr i) ∈ S ∧ (y (.inr i))⁻¹ ∈ S
      rw [ht, ← coeffMonomial_neg]
      exact ⟨mono hc _, mono hc _⟩

end Checks.FrozenUpperAlgebras

end
