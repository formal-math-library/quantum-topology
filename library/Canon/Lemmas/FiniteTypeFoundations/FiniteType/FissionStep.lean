/-
A surgery that splits into k Y-graphs moves a class in the k-th step of the Y-filtration.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.YFiltration

/-!
# One step of the Y-filtration from a split surgery

When `k` disjoint Y-graphs in `M` give `N` together and every proper subfamily of them gives `M`
back, their alternating sum is the difference of the classes of `N` and `M`, up to a sign.

## Main results

* `FiniteTypeFoundations.sum_neg_one_pow_eq_of_proper`.
* `FiniteTypeFoundations.single_sub_single_mem_yFiltration_of_pieces`.
-/

open scoped Manifold

noncomputable section

namespace FiniteTypeFoundations

variable {g f k : ℕ}

/-- An alternating sum that is constant on the proper subsets is the difference of its two
values, up to a sign. -/
theorem sum_neg_one_pow_eq_of_proper {V : Type*} [AddCommGroup V] [Module ℚ V] (hk : 1 ≤ k)
    (W : Finset (Fin k) → V) {a b : V} (hproper : ∀ p, p ≠ Finset.univ → W p = a)
    (hall : W Finset.univ = b) :
    ∑ p : Finset (Fin k), ((-1 : ℚ) ^ p.card) • W p = ((-1 : ℚ) ^ k) • (b - a) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hzero : ∑ p : Finset (Fin (n + 1)), ((-1 : ℚ) ^ p.card) = 0 := by
    have := Finset.sum_powerset_neg_one_pow_card_of_nonempty
      (Finset.univ_nonempty (α := Fin (n + 1)))
    rw [Finset.powerset_univ] at this
    exact_mod_cast this
  have e : ∀ p, W p = a + if p = Finset.univ then b - a else 0 := fun p => by
    by_cases hp : p = Finset.univ
    · simp [hp, hall]
    · simp [hp, hproper p hp]
  simp only [e, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hzero, zero_smul, zero_add,
    smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.card_univ,
    Fintype.card_fin, Nat.succ_eq_add_one]

/-- **Split surgeries move a class in step `k`**: if `k` disjoint Y-graphs give `N` from `M` and
each proper subfamily gives `M` back, the classes of `M` and `N` differ in the `k`-th step. -/
theorem single_sub_single_mem_yFiltration_of_pieces {M₀ : LagrangianClass g f}
    {a b : yGraphClass M₀} {M N : Cobordism g f} (hM : Quot.mk _ M = a.1.1)
    (hN : Quot.mk _ N = b.1.1) (P : Cobordism.InteriorPiece M)
    (G : Fin k → Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier))
    (U : Fin k → Set P.space.carrier)
    (κ : ∀ i, Fin (G i).numEdges × Bool → ℝ × ℂ → P.space.carrier)
    (hG : ∀ i, (G i).IsYGraph ∧ (G i).IsSurgeryTube (U i) (κ i))
    (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (hall : M.IsSurgeryAlong P
      (fun x : (Σ i : (Finset.univ : Finset (Fin k)), Fin (G i).numEdges × Bool) => κ x.1 x.2) N)
    (hproper : ∀ p : Finset (Fin k), p ≠ Finset.univ →
      M.IsSurgeryAlong P (fun x : (Σ i : p, Fin (G i).numEdges × Bool) => κ x.1 x.2) M) :
    Finsupp.single b 1 - Finsupp.single a 1 ∈ yFiltration M₀ k := by
  rcases k with _ | n
  · exact Submodule.mem_top
  let W : Finset (Fin (n + 1)) → yGraphClass M₀ := fun p => if p = Finset.univ then b else a
  have hmem : (∑ p, ((-1 : ℚ) ^ p.card) • Finsupp.single (W p) 1) ∈ surgeryBrackets M₀ (n + 1) := by
    refine ⟨a, M, hM, P, G, U, κ, fun p => if p = Finset.univ then N else M, W, hG, hd,
      fun p => ?_, rfl⟩
    by_cases hp : p = Finset.univ
    · subst hp
      simpa [W] using And.intro hN hall
    · simpa [W, hp] using And.intro hM (hproper p hp)
  have hsum : (∑ p, ((-1 : ℚ) ^ p.card) • Finsupp.single (W p) (1 : ℚ)) =
      ((-1 : ℚ) ^ (n + 1)) • (Finsupp.single b 1 - Finsupp.single a 1) :=
    sum_neg_one_pow_eq_of_proper (Nat.succ_pos n) _ (fun p hp => by simp [W, hp]) (by simp [W])
  have h := Submodule.smul_mem (yFiltration M₀ (n + 1)) ((-1 : ℚ) ^ (n + 1))⁻¹
    (Submodule.subset_span (hsum ▸ hmem))
  rwa [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)), one_smul] at h

end FiniteTypeFoundations

end
