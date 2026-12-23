import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.WeightedDescent

/-!
# Finiteness in bounded degrees
-/

noncomputable section

open Module MvPolynomial

/-- A finite module over an algebra is generated over the constants by finitely many elements, up to
the multiples by an ideal with a finite quotient. -/
theorem Module.exists_family_sub_mem_smul_top {A S M : Type*} [CommRing A] [CommRing S]
    [Algebra A S] [AddCommGroup M] [Module S M] [Module.Finite S M] (I : Ideal S)
    [Module.Finite A (S ⧸ I)] :
    ∃ (l : ℕ × ℕ) (g : Fin l.1 × Fin l.2 → M), ∀ y, ∃ a : Fin l.1 × Fin l.2 → A,
      y - ∑ i, algebraMap A S (a i) • g i ∈ I • (⊤ : Submodule S M) := by
  obtain ⟨k, q, hq⟩ := Module.Finite.exists_fin (R := A) (M := S ⧸ I)
  obtain ⟨l, g, hg⟩ := Module.Finite.exists_fin (R := S) (M := M)
  choose p hp using fun i => Ideal.Quotient.mk_surjective (q i)
  refine ⟨(k, l), fun i => p i.1 • g i.2, fun y => ?_⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
    (hg ▸ Submodule.mem_top : y ∈ Submodule.span _ (Set.range g))
  choose a ha using fun j => (Submodule.mem_span_range_iff_exists_fun _).1
    (hq ▸ Submodule.mem_top : Ideal.Quotient.mk I (c j) ∈ Submodule.span A (Set.range q))
  refine ⟨fun i => a i.2 i.1, ?_⟩
  rw [Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
  refine sum_mem fun j _ => ?_
  have h1 : c j - ∑ i, algebraMap A S (a j i) * p i ∈ I := by
    rw [← Ideal.Quotient.eq, ← ha j, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hp, Algebra.smul_def]
    rfl
  have h2 := Submodule.smul_mem_smul h1 (Submodule.mem_top (x := g j))
  rw [sub_smul, Finset.sum_smul] at h2
  simpa only [mul_smul] using h2

namespace DifferentialFrame.WeightedCoordinates

variable {A R D : Type*} [CommRing A] [CommRing R] [Ring D] [Algebra A R] [Algebra A D] {n : ℕ}
  {Φ : DifferentialFrame R D n} (W : Φ.WeightedCoordinates A)

/-- Modulo an ideal with the symbols of the operators and powers of those of their partners, the
ring of symbols is finite. -/
theorem finite_quotient_ideal {I : Ideal (MvPolynomial (Fin n) R)} (hI : ∀ i, W.symbol i ∈ I)
    (hI' : ∀ i, W.partnerSymbol i ∈ I.radical) :
    Module.Finite A (MvPolynomial (Fin n) R ⧸ I) := by
  have h1 : Algebra.adjoin A (Set.range fun i => Ideal.Quotient.mk I (W.partnerSymbol i)) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction s using W.symbol_induction with
    | const a => exact Subalgebra.algebraMap_mem _ a
    | partner i => exact Algebra.subset_adjoin ⟨i, rfl⟩
    | op i hi =>
      have h1 := hI i
      rw [symbol, if_pos hi, ← Ideal.Quotient.eq] at h1
      rw [h1]
      exact Subalgebra.algebraMap_mem _ (W.value i)
    | coord i hi s =>
      have h1 := hI i
      rw [symbol, if_neg hi] at h1
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (I.mul_mem_right s h1)]
      exact zero_mem _
    | add s t hs ht => rw [map_add]; exact add_mem (hs trivial) (ht trivial)
    | mul s t hs ht => rw [map_mul]; exact mul_mem (hs trivial) (ht trivial)
  refine ⟨?_⟩
  rw [← Algebra.top_toSubmodule, ← h1]
  refine fg_adjoin_of_finite (Set.finite_range _) ?_
  rintro _ ⟨i, rfl⟩
  obtain ⟨k, hk⟩ := hI' i
  refine IsIntegral.of_pow (n := k + 1) k.succ_pos ?_
  rw [pow_succ, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.2 hk, zero_mul]
  exact isIntegral_zero

namespace IsWeightProjection

variable {W} {M : Type*} [AddCommGroup M] [Module D M] {G : Φ.Filtration M} {π : Set ℤ → M →+ M}
  (h : W.IsWeightProjection G π)

/-- The multiples of the graded module by the symbols of the operators. -/
abbrev _root_.DifferentialFrame.WeightedCoordinates.symbolSpan (W : Φ.WeightedCoordinates A)
    (G : Φ.Filtration M) : Submodule (MvPolynomial (Fin n) R) G.Gr :=
  Ideal.span (Set.range W.symbol) • ⊤

/-- The graded module is generated over the constants by finitely many elements, modulo the
multiples by the symbols of the operators. -/
theorem exists_family_sub_mem (hG : G.IsGood) (hW : ∀ i, W.partnerSymbol i ∈
      (Ideal.span (Set.range W.symbol) ⊔ Module.annihilator _ G.Gr).radical) :
    ∃ (l : ℕ × ℕ) (g : Fin l.1 × Fin l.2 → G.Gr), ∀ y, ∃ a : Fin l.1 × Fin l.2 → A,
      y - ∑ i, algebraMap A (MvPolynomial (Fin n) R) (a i) • g i ∈ W.symbolSpan G := by
  have : Module.Finite (MvPolynomial (Fin n) R) G.Gr := hG
  let I := Ideal.span (Set.range W.symbol) ⊔ Module.annihilator _ G.Gr
  have := W.finite_quotient_ideal (I := I)
    (fun i => Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)) hW
  have h1 : I • ⊤ = W.symbolSpan G := by
    rw [Submodule.sup_smul, ← Submodule.annihilator_top, Submodule.annihilator_smul, sup_bot_eq]
  exact h1 ▸ Module.exists_family_sub_mem_smul_top I

section Bound

include h

theorem gr_symbol (i : Fin n) (S : Set ℤ) (y : G.Gr) :
    h.gr S (W.symbol i • y) = W.symbol i • h.gr {m | m - W.drop i ∈ S} y := by
  by_cases hi : 0 < W.weight i
  · by_cases hc : W.weight i = 1
    · have h1 : {m | m - (W.drop i : ℤ) ∈ S} = S := by
        ext m
        simp [W.drop_of_pos hi, hc]
      have h2 : {m | m + 1 - W.weight i ∈ S} = S := by
        ext m
        simp [hc]
      rw [h1, symbol, if_pos hi, sub_smul, sub_smul, map_sub, h.gr_X, h2, h.gr_algebraMap]
    · simp only [symbol, if_pos hi, W.value_eq_zero i hc, map_zero, sub_zero, W.drop_of_pos hi,
        h.gr_X, sub_sub_eq_add_sub]
  · simp only [symbol, if_neg hi, W.drop_of_nonpos hi, h.gr_coord, sub_neg_eq_add]

theorem gr_mem_symbolSpan (S : Set ℤ) {y : G.Gr} (hy : y ∈ W.symbolSpan G) :
    h.gr S y ∈ W.symbolSpan G := by
  induction hy using Submodule.smul_induction_on' with
  | smul r hr y _ =>
    induction hr using Submodule.span_induction generalizing y with
    | mem r hr =>
      obtain ⟨i, rfl⟩ := hr
      rw [gr_symbol]
      exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_range_self i)) Submodule.mem_top
    | zero => rw [zero_smul, map_zero]; exact zero_mem _
    | add r s _ _ hr hs =>
      rw [add_smul, map_add]
      exact add_mem (hr y trivial) (hs y trivial)
    | smul t r _ hr =>
      rw [smul_eq_mul, mul_comm, mul_smul]
      exact hr (t • y) trivial
  | add y _ z _ hy hz => rw [map_add]; exact add_mem hy hz

/-- In high degrees the symbols of the operators generate the graded module. -/
theorem exists_forall_mem_symbolSpan (hG : G.IsGood) (hW : ∀ i, W.partnerSymbol i ∈
      (Ideal.span (Set.range W.symbol) ⊔ Module.annihilator _ G.Gr).radical) :
    ∃ b : ℤ, ∀ m > b, ∀ y ∈ h.piece m, y ∈ W.symbolSpan G := by
  obtain ⟨l, g, hg⟩ := exists_family_sub_mem hG hW
  choose b hb using fun i => h.exists_gr_eq (g i)
  refine ⟨(∑ i, b i : ℕ), fun m hm y hy => ?_⟩
  obtain ⟨a, ha⟩ := hg y
  have h1 := h.gr_mem_symbolSpan {m} ha
  have h2 : h.gr {m} (∑ i, algebraMap A (MvPolynomial (Fin n) R) (a i) • g i) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    refine (h.gr_algebraMap _ _ _).trans ?_
    rw [← hb i _ subset_rfl, gr_inter, Set.singleton_inter_eq_empty.2, h.gr_empty, smul_zero]
    have h3 : b i ≤ ∑ i, b i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [Set.mem_Icc]
    omega
  rwa [map_sub, h2, sub_zero, h.mem_piece.1 hy] at h1

end Bound

end IsWeightProjection

end DifferentialFrame.WeightedCoordinates

end
