import Canon.Lemmas.ComplementaryLemmas.SlTwoMultiplicity.Cosets
import Canon.Lemmas.ComplementaryLemmas.SlTwoMultiplicity.Rank

/-!
# The larger multiplicity module

The module `L̄(m, n, i, λ)` is spanned by the elements `T_w ⊗ m_μ X^ρ T_{w'}` for all permutations
`w` of `m` letters and `w'` of `n` letters. So the nil Hecke algebras of ranks `m` and `n` act on
it. As the elements are linearly independent, the module is free; its rank is `m! n! (-r).choose i`
for `r = m - n + λ ≤ 0`.
-/

noncomputable section

open Equiv MvPolynomial QuiverHecke TwoKacMoody

namespace ComplementaryLemmas.SlTwoMultiplicity

universe u

variable (k : Type u) [CommRing k]

/-- The nil Hecke algebra of fewer strands lies in the one of all strands. -/
theorem finiteNilHecke_le {m d : ℕ} (h : d ≤ m) : finiteNilHecke k m d ≤ finiteNilHecke k m m :=
  Algebra.adjoin_mono (Set.image_mono (Set.Iio_subset_Iio (by omega)))

variable {m n i : ℕ} (hm : i ≤ m) (hn : i ≤ n) (l : ℤ)

/-- The nil Hecke algebra of the first `n - i` strands commutes with the polynomials in the dots of
the last `i` strands. -/
theorem finiteNilHecke_commute_shiftedMonomial {b : NilAffineHecke k n}
    (hb : b ∈ finiteNilHecke k n (n - i)) (μ : Σ d, Nat.Partition d) :
    Commute b (NilAffineHecke.poly k n (shiftedMonomial k n i hn μ)) := by
  rw [shiftedMonomial, NilAffineHecke.poly_eq_ev]
  generalize msymm (Fin i) k μ.2 * ∏ a : Fin i, X a ^ (i - 1 - (a : ℕ)) = f
  induction f using MvPolynomial.induction_on with
  | C r =>
    rw [rename_C, MvPolynomial.algHom_C]
    exact (Algebra.commutes r b).symm
  | add f g hf hg => rw [map_add, map_add]; exact hf.add_right hg
  | mul_X f a hf =>
    have h := finiteNilHecke_commute_X k hb ⟨a + (n - i), by omega⟩ (by simp)
    rw [NilAffineHecke.poly_eq_ev] at h
    rw [map_mul, map_mul, rename_X]
    exact hf.mul_right h

/-- A submodule that contains the elements of a partition and of all pairs of permutations contains
the products of its polynomial with the nil Hecke algebras of ranks `m` and `n`. -/
theorem tmul_mem_of_element_mem {μ : Σ d, Nat.Partition d}
    {N : Submodule k (BalancedTensor k _ _ (shiftPairs k m n i hm hn))}
    (h : ∀ w w', element k hm hn w w' μ ∈ N) {a : NilAffineHecke k m}
    (ha : a ∈ finiteNilHecke k m m) {b : NilAffineHecke k n} (hb : b ∈ finiteNilHecke k n n) :
    BalancedTensor.tmul k _ a (NilAffineHecke.poly k n (shiftedMonomial k n i hn μ) * b) ∈ N := by
  let f := ((TensorProduct.mk k (NilAffineHecke k m) (NilAffineHecke k n)).compl₂
    (LinearMap.mulLeft k (NilAffineHecke.poly k n (shiftedMonomial k n i hn μ)))).compr₂
      (balancedRel k _ _ (shiftPairs k m n i hm hn)).mkQ
  have key : Submodule.map₂ f (finiteNilHecke k m m).toSubmodule
      (finiteNilHecke k n n).toSubmodule ≤ N := by
    rw [toSubmodule_finiteNilHecke, toSubmodule_finiteNilHecke, Submodule.map₂_span_span,
      Submodule.span_le]
    rintro _ ⟨_, ⟨w, rfl⟩, _, ⟨w', rfl⟩, rfl⟩
    exact h w w'
  exact key (Submodule.apply_mem_map₂ f ha hb)

/-- The elements of all pairs of permutations lie in `L̄(m, n, i, λ)`. -/
theorem element_mem_bimoduleLBar (v : Perm (Fin m)) (v' : Perm (Fin n)) {μ : Σ d, Nat.Partition d}
    (hμ : μ ∈ boxPartitions i (-((m : ℤ) - n + l) - i)) :
    element k hm hn v v' μ ∈ bimoduleLBar k m n i l hm hn := by
  obtain ⟨w, hw, a, ha, e⟩ := exists_permT_eq_mul k (m - i) v
  obtain ⟨w', hw', b, hb, e'⟩ := exists_permT_eq_mul_right k (n - i) v'
  refine Submodule.subset_span ⟨w, hw, w', hw', μ, hμ, a, ha, b, hb, ?_⟩
  rw [element, e, e', ← mul_assoc, ← mul_assoc,
    (finiteNilHecke_commute_shiftedMonomial k hn hb μ).eq]

/-- The module `L̄(m, n, i, λ)` is spanned by the products of the polynomials of the partitions with
the nil Hecke algebras of ranks `m` and `n`. -/
theorem bimoduleLBar_eq_span_tmul : bimoduleLBar k m n i l hm hn = Submodule.span k
    {x | ∃ μ ∈ boxPartitions i (-((m : ℤ) - n + l) - i), ∃ a ∈ finiteNilHecke k m m,
      ∃ b ∈ finiteNilHecke k n n, x = BalancedTensor.tmul k _ a
        (NilAffineHecke.poly k n (shiftedMonomial k n i hn μ) * b)} := by
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨w, -, w', -, μ, hμ, a, ha, b, hb, rfl⟩
    refine ⟨μ, hμ, permT k m w * a, mul_mem ?_ (finiteNilHecke_le k (Nat.sub_le m i) ha),
      b * permT k n w', mul_mem (finiteNilHecke_le k (Nat.sub_le n i) hb) ?_, ?_⟩
    · exact (toSubmodule_finiteNilHecke k m).ge (Submodule.subset_span ⟨w, rfl⟩)
    · exact (toSubmodule_finiteNilHecke k n).ge (Submodule.subset_span ⟨w', rfl⟩)
    · rw [← mul_assoc, (finiteNilHecke_commute_shiftedMonomial k hn hb μ).eq, mul_assoc]
  · rintro _ ⟨μ, hμ, a, ha, b, hb, rfl⟩
    exact tmul_mem_of_element_mem k hm hn
      (fun w w' => element_mem_bimoduleLBar k hm hn l w w' hμ) ha hb

/-- The nil Hecke algebra of rank `m` acts on `L̄(m, n, i, λ)` from the left. -/
theorem lmul_mem_bimoduleLBar {c : NilAffineHecke k m} (hc : c ∈ finiteNilHecke k m m)
    {x : BalancedTensor k _ _ (shiftPairs k m n i hm hn)}
    (hx : x ∈ bimoduleLBar k m n i l hm hn) :
    BalancedTensor.lmul k _ c x ∈ bimoduleLBar k m n i l hm hn := by
  rw [bimoduleLBar_eq_span_tmul] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨μ, hμ, a, ha, b, hb, rfl⟩ := hx
    exact Submodule.subset_span ⟨μ, hμ, c * a, mul_mem hc ha, b, hb, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- The nil Hecke algebra of rank `n` acts on `L̄(m, n, i, λ)` from the right. -/
theorem rmul_mem_bimoduleLBar {c : NilAffineHecke k n} (hc : c ∈ finiteNilHecke k n n)
    {x : BalancedTensor k _ _ (shiftPairs k m n i hm hn)}
    (hx : x ∈ bimoduleLBar k m n i l hm hn) :
    BalancedTensor.rmul k _ c x ∈ bimoduleLBar k m n i l hm hn := by
  rw [bimoduleLBar_eq_span_tmul] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨μ, hμ, a, ha, b, hb, rfl⟩ := hx
    exact Submodule.subset_span ⟨μ, hμ, a, ha, b * c, mul_mem hb hc, by rw [← mul_assoc]; rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- The elements of all pairs of permutations and of the partitions in the box. -/
def barElement (x : Perm (Fin m) × Perm (Fin n) × boxPartitions i (-((m : ℤ) - n + l) - i)) :
    BalancedTensor k (NilAffineHecke k m) (NilAffineHecke k n) (shiftPairs k m n i hm hn) :=
  element k hm hn x.1 x.2.1 x.2.2.1

/-- These elements are linearly independent. -/
theorem linearIndependent_barElement : LinearIndependent k (barElement k hm hn l) := by
  refine (linearIndependent_element k hm hn).comp
    (fun x : Perm (Fin m) × Perm (Fin n) × boxPartitions i (-((m : ℤ) - n + l) - i) =>
      ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.2.1⟩) fun x y h => ?_
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 (Subtype.ext h.2.2))

/-- These elements span `L̄(m, n, i, λ)`. -/
theorem span_barElement :
    Submodule.span k (Set.range (barElement k hm hn l)) = bimoduleLBar k m n i l hm hn := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨⟨w, w', μ⟩, rfl⟩
    exact element_mem_bimoduleLBar k hm hn l w w' μ.2
  · rw [bimoduleLBar_eq_span_tmul, Submodule.span_le]
    rintro _ ⟨μ, hμ, a, ha, b, hb, rfl⟩
    refine tmul_mem_of_element_mem k hm hn (fun w w' => ?_) ha hb
    exact Submodule.subset_span ⟨⟨w, w', μ, hμ⟩, rfl⟩

/-- The basis of `L̄(m, n, i, λ)`. -/
def barBasis : Module.Basis (Perm (Fin m) × Perm (Fin n) ×
    boxPartitions i (-((m : ℤ) - n + l) - i)) k (bimoduleLBar k m n i l hm hn) :=
  (Module.Basis.span (linearIndependent_barElement k hm hn l)).map
    (LinearEquiv.ofEq _ _ (span_barElement k hm hn l))

/-- The module `L̄(m, n, i, λ)` is free. -/
instance free_bimoduleLBar : Module.Free k (bimoduleLBar k m n i l hm hn) :=
  Module.Free.of_basis (barBasis k hm hn l)

/-- The rank of the module `L̄(m, n, i, λ)`. -/
theorem finrank_bimoduleLBar [Nontrivial k] (h : (m : ℤ) - n + l ≤ 0) :
    Module.finrank k (bimoduleLBar k m n i l hm hn) =
      m.factorial * n.factorial * (-((m : ℤ) - n + l)).toNat.choose i := by
  rw [Module.finrank_eq_nat_card_basis (barBasis k hm hn l), Nat.card_prod, Nat.card_prod,
    card_boxPartitions_int h, Nat.card_eq_fintype_card (α := Perm (Fin m)),
    Nat.card_eq_fintype_card (α := Perm (Fin n)), Fintype.card_perm, Fintype.card_perm,
    Fintype.card_fin, Fintype.card_fin, mul_assoc]

end ComplementaryLemmas.SlTwoMultiplicity
