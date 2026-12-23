/-
On the Deligne–Mumford spaces the cut sums of Givental's action are the whole sums.
-/
import Canon.AlgebraicGeometry.Moduli.GiventalAction
import Canon.Lemmas.StableMappingClass.Moduli.Maps.StableGraph
import Canon.Lemmas.StableMappingClass.Recon.Givental.PsiIntegral

/-!
# The cut sums are the whole sums

Over Deligne–Mumford data a class of degree above the dimension vanishes.  So a power of a
cotangent class above the dimension vanishes, a larger bound on the exponents changes neither the
translation terms nor the terms of the graphs, and the translation by a series without terms
below degree two has no term with more forgotten points than the dimension.

## Main results

* `StableGraph.three_mul_genus_add_valence_le`: a vertex is no larger than the graph.
* `ModuliIntersectionData.IsDeligneMumford.psiClass_pow_eq_zero`: nilpotence.
* `ModuliIntersectionData.IsDeligneMumford.translationTerm_eq_zero`: the bound on `m`.
* `ModuliIntersectionData.IsDeligneMumford.translationTerm_eq_sum_of_le`,
  `ModuliIntersectionData.IsDeligneMumford.graphTerm_eq_sum_of_le`: larger bounds on exponents.
-/

open Finset AlgebraicTopology StableMappingClass.Moduli

noncomputable section

/-- The dimension of the space at a vertex is at most that of the graph. -/
theorem StableGraph.three_mul_genus_add_valence_le {g n : ℕ} (Γ : StableGraph g n)
    (w : Fin Γ.numVertices) : 3 * Γ.genus w + Γ.valence w ≤ 3 * g + n := by
  have h1 : ∑ v, (3 * Γ.genus v + Γ.valence v - 3) + 3 * Γ.numVertices =
      3 * ∑ v, Γ.genus v + (n + 2 * Γ.numEdges) := by
    rw [← Γ.sum_valence, Finset.mul_sum, ← Finset.sum_add_distrib,
      show 3 * Γ.numVertices = ∑ _v : Fin Γ.numVertices, 3 by simp [mul_comm],
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (by have := Γ.two_lt_valence v; omega)
  have h2 := Finset.single_le_sum (f := fun v => 3 * Γ.genus v + Γ.valence v - 3)
    (fun v _ => Nat.zero_le _) (Finset.mem_univ w)
  have := Γ.genus_eq
  have := Γ.two_lt_valence w
  have := Γ.numVertices_pos
  omega

namespace ModuliIntersectionData.IsDeligneMumford

/-- A sum over exponents that vanishes at exponents past a bound may be taken with a larger one. -/
theorem sum_exponents_of_le {ι A : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid A]
    {B K : ℕ} (h : B ≤ K) (f : (ι → ℕ) → A) (hf : ∀ k : ι → ℕ, (∃ s, B ≤ k s) → f k = 0) :
    ∑ k : ι → Fin K, f (fun s => k s) = ∑ k : ι → Fin B, f fun s => k s := by
  classical
  refine (Finset.sum_of_injOn (fun k : ι → Fin B => fun s => Fin.castLE h (k s))
    (fun k _ k' _ e => funext fun s => Fin.castLE_injective h (congrFun e s))
    (fun k _ => Finset.mem_univ _) (fun k _ hk => hf _ ?_) fun k _ => rfl).symm
  by_contra! hlt
  exact hk ⟨fun s => ⟨k s, hlt s⟩, Finset.mem_univ _, funext fun s => Fin.ext rfl⟩

variable {M : ModuliIntersectionData.{1}}

/-- **The cotangent classes are nilpotent**: a power above the dimension vanishes. -/
theorem psiClass_pow_eq_zero (hM : M.IsDeligneMumford) {g n : ℕ} (h : 2 < 2 * g + n) (i : Fin n)
    {j : ℕ} (hj : 3 * g + n - 2 ≤ j) : M.psiClass (g := g) i ^ j = 0 :=
  StableMappingClass.Recon.eq_zero_of_isPureDegree_gt hM h
    (IsPureDegree.pow (⟨M.psi i, rfl⟩ : IsPureDegree 2 (M.psiClass (g := g) i)) j) (by omega)

variable {V : Type*} [AddCommGroup V]

/-- **No more forgotten points than the dimension**: for a series without terms below degree two,
and a family which vanishes where an argument is `0`, the terms of the translation with
`m > 3g - 3 + n` vanish. -/
theorem translationTerm_eq_zero (hM : M.IsDeligneMumford) (T : ℕ → V) (hT : ∀ k < 2, T k = 0)
    (Θ : M.ClassFamily V) {g n m : ℕ} (h : 2 < 2 * g + n)
    (hΘ : ∀ x : Fin (n + m) → V, (∃ i, x i = 0) → Θ g (n + m) x = 0)
    (hm : 3 * g + n - 2 ≤ m) (v : Fin n → V) : M.translationTerm T Θ g n m v = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : ∃ j, (k j : ℕ) < 2
  · obtain ⟨j, hj⟩ := hk
    rw [hΘ _ ⟨Fin.natAdd n j, by rw [Fin.append_right]; exact hT _ hj⟩, zero_mul]
  · push Not at hk
    have hsum : ∑ _j : Fin m, 2 * 2 ≤ ∑ j, (k j : ℕ) * 2 :=
      Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right 2 (hk j)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    rw [StableMappingClass.Recon.eq_zero_of_isPureDegree_gt hM (by omega)
      (isPureDegree_prod _ (fun j => (k j : ℕ) * 2) fun j =>
        IsPureDegree.pow (⟨M.psi (Fin.natAdd n j), rfl⟩ : IsPureDegree 2 (M.psiClass _)) _)
      (by omega), mul_zero]

omit [AddCommGroup V] in
/-- **A larger bound on the exponents** gives the same translation term. -/
theorem translationTerm_eq_sum_of_le (hM : M.IsDeligneMumford) (T : ℕ → V) (Θ : M.ClassFamily V)
    {g n m K : ℕ} (h : 2 < 2 * g + n) (hK : 3 * g + n + m - 2 ≤ K) (v : Fin n → V) :
    M.translationTerm T Θ g n m v = ∑ k : Fin m → Fin K,
      Θ g (n + m) (Fin.append v fun j => T (k j)) *
        (List.ofFn fun j => M.psiClass (Fin.natAdd n j) ^ (k j : ℕ)).prod := by
  refine (sum_exponents_of_le hK (fun k => Θ g (n + m) (Fin.append v fun j => T (k j)) *
    (List.ofFn fun j => M.psiClass (Fin.natAdd n j) ^ k j).prod) fun k ⟨j, hj⟩ => ?_).symm
  rw [List.prod_eq_zero, mul_zero]
  exact List.mem_ofFn.2 ⟨j, psiClass_pow_eq_zero hM (by omega) _ (by omega)⟩

/-- **A larger bound on the exponents** gives the same term of a graph. -/
theorem graphTerm_eq_sum_of_le [Module ℂ V] [FiniteDimensional ℂ V] (hM : M.IsDeligneMumford)
    {η : LinearMap.BilinForm ℂ V} (hη : η.Nondegenerate) (R : RMatrix η) {r : ℕ}
    (b : Module.Basis (Fin r) ℂ V) (Θ : M.ClassFamily V) {g n K : ℕ} (Γ : StableGraph g n)
    (hK : 3 * g + n - 2 ≤ K) (v : Fin n → V) :
    M.graphTerm hη R b Θ Γ v = ∑ k : Γ.Slot → Fin K, ∑ i : Fin Γ.numEdges × Bool → Fin r,
      (∏ e, (b.tensorProduct b).repr
          (R.edgeCoeff hη (k (.inr (e, false))) (k (.inr (e, true))))
          (i (e, false), i (e, true))) •
        (List.ofFn fun w => ComplexCohomology.pullback
          ⟨fun x : ∀ w, M.space (Γ.genus w) (Γ.valence w) => x w, continuous_apply w⟩
          (Θ (Γ.genus w) (Γ.valence w)
              (fun a => Sum.elim (fun l => R.invCoeff (k (.inl l)) (v l)) (fun h => b (i h))
                (Γ.slot w a)) *
            (List.ofFn fun a : Fin (Γ.valence w) =>
              M.psiClass a ^ (k (Γ.slot w a) : ℕ)).prod)).prod := by
  refine (sum_exponents_of_le hK (fun k : Γ.Slot → ℕ => ∑ i : Fin Γ.numEdges × Bool → Fin r,
    (∏ e, (b.tensorProduct b).repr
        (R.edgeCoeff hη (k (.inr (e, false))) (k (.inr (e, true))))
        (i (e, false), i (e, true))) •
      (List.ofFn fun w => ComplexCohomology.pullback
        ⟨fun x : ∀ w, M.space (Γ.genus w) (Γ.valence w) => x w, continuous_apply w⟩
        (Θ (Γ.genus w) (Γ.valence w)
            (fun a => Sum.elim (fun l => R.invCoeff (k (.inl l)) (v l)) (fun h => b (i h))
              (Γ.slot w a)) *
          (List.ofFn fun a : Fin (Γ.valence w) =>
            M.psiClass a ^ k (Γ.slot w a)).prod)).prod) fun k ⟨s, hs⟩ => ?_).symm
  obtain ⟨⟨w, a⟩, rfl⟩ := (bijective_slot Γ).2 s
  have := Γ.three_mul_genus_add_valence_le w
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [List.prod_eq_zero, smul_zero]
  refine List.mem_ofFn.2 ⟨w, ?_⟩
  rw [List.prod_eq_zero (List.mem_ofFn.2 ⟨a, psiClass_pow_eq_zero hM (Γ.two_lt_valence w) a
    (le_trans (by omega) hs)⟩), mul_zero, map_zero]

end ModuliIntersectionData.IsDeligneMumford

end
