/-
Finiteness over some of the partners of the operators of weighted coordinates.
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.WeightedPartner

/-!
# Finiteness over some of the partners

The partners of the operators of weighted coordinates have positive degrees. So the graded module,
modulo the multiples by the symbols of the operators, is finitely generated over the symbols of some
partners if the others vanish where these do.

## Main result

* `WeightedCoordinates.IsWeightProjection.finite_adjoin`
-/

noncomputable section

open MvPolynomial

namespace DifferentialFrame.WeightedCoordinates.IsWeightProjection

variable {A R D : Type*} [CommRing A] [CommRing R] [Ring D] [Algebra A R] [Algebra A D] {n : ℕ}
  {Φ : DifferentialFrame R D n} {W : Φ.WeightedCoordinates A} {M : Type*} [AddCommGroup M]
  [Module D M] {G : Φ.Filtration M} {π : Set ℤ → M →+ M} (h : W.IsWeightProjection G π)
include h

theorem gr_partnerSymbol_singleton (i : Fin n) (m : ℤ) (y : G.Gr) :
    h.gr {m} (W.partnerSymbol i • y) = W.partnerSymbol i • h.gr {m - W.drop i - 1} y := by
  have h1 : {l : ℤ | l + W.drop i + 1 ∈ ({m} : Set ℤ)} = {m - W.drop i - 1} := by
    ext l
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    omega
  rw [h.gr_partnerSymbol, h1]

/-- In low degrees the symbols of the operators generate the graded module. -/
theorem exists_forall_gr_mem_symbolSpan (hG : G.IsGood) :
    ∃ c : ℤ, ∀ m < c, ∀ y, h.gr {m} y ∈ W.symbolSpan G := by
  have : Module.Finite (MvPolynomial (Fin n) R) G.Gr := hG
  obtain ⟨l, g, hg⟩ := Module.Finite.exists_fin (R := MvPolynomial (Fin n) R) (M := G.Gr)
  choose b hb using fun i => h.exists_gr_eq (g i)
  let c : ℤ := -(∑ i, b i : ℕ)
  have h1 (s : MvPolynomial (Fin n) R) : ∀ y : G.Gr, (∀ m < c, h.gr {m} y ∈ W.symbolSpan G) →
      ∀ m < c, h.gr {m} (s • y) ∈ W.symbolSpan G := by
    have h2 (i : Fin n) (y : G.Gr) (m : ℤ) : h.gr {m} (W.symbol i • y) ∈ W.symbolSpan G :=
      h.gr_mem_symbolSpan _ (Submodule.smul_mem_smul (Ideal.subset_span ⟨i, rfl⟩) trivial)
    induction s using W.symbol_induction with
    | const a =>
      intro y hy m hm
      rw [MvPolynomial.algebraMap_apply, h.gr_algebraMap]
      exact Submodule.smul_mem _ _ (hy m hm)
    | partner i =>
      intro y hy m hm
      rw [h.gr_partnerSymbol_singleton]
      exact Submodule.smul_mem _ _ (hy _ (by omega))
    | op i hi =>
      intro y hy m hm
      have h3 : (X i : MvPolynomial (Fin n) R) = W.symbol i + C (algebraMap A R (W.value i)) := by
        rw [symbol, if_pos hi, sub_add_cancel]
      rw [h3, add_smul, map_add, h.gr_algebraMap]
      exact add_mem (h2 i y m) (Submodule.smul_mem _ _ (hy m hm))
    | coord i hi s =>
      intro y _ m _
      have h3 := h2 i (s • y) m
      rwa [symbol, if_neg hi, ← mul_smul] at h3
    | add s t hs ht =>
      intro y hy m hm
      rw [add_smul, map_add]
      exact add_mem (hs y hy m hm) (ht y hy m hm)
    | mul s t hs ht =>
      intro y hy
      rw [mul_smul]
      exact hs _ (ht y hy)
  refine ⟨c, fun m hm y => ?_⟩
  obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
    (hg ▸ Submodule.mem_top : y ∈ Submodule.span _ (Set.range g))
  rw [map_sum]
  refine sum_mem fun i _ => h1 (s i) (g i) (fun m hm => ?_) m hm
  rw [← hb i _ subset_rfl, gr_inter, Set.singleton_inter_eq_empty.2, h.gr_empty]
  · exact zero_mem _
  · have h3 : b i ≤ ∑ i, b i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [Set.mem_Icc]
    omega

/-- **Finiteness over some of the partners**, if the others vanish where these do. -/
theorem finite_adjoin (hG : G.IsGood) {H : Finset (Fin n)} (hW : ∀ i, W.partnerSymbol i ∈
      (Ideal.span (Set.range W.symbol) ⊔ Ideal.span (W.signedPartnerSymbol '' H) ⊔
        Module.annihilator _ G.Gr).radical) :
    Module.Finite (Algebra.adjoin A (W.signedPartnerSymbol '' H)) (G.Gr ⧸ W.symbolSpan G) := by
  have : Module.Finite (MvPolynomial (Fin n) R) G.Gr := hG
  let I := Ideal.span (Set.range W.symbol) ⊔ Ideal.span (W.signedPartnerSymbol '' H) ⊔
    Module.annihilator _ G.Gr
  have := W.finite_quotient_ideal (I := I) (fun i =>
    Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))) hW
  obtain ⟨l, g, hg⟩ := Module.exists_family_sub_mem_smul_top (A := A) (M := G.Gr) I
  choose b hb using fun i => h.exists_gr_eq (g i)
  let B := Algebra.adjoin A (W.signedPartnerSymbol '' H)
  let T := ⋃ i, (fun m : ℤ => h.gr {m} (g i)) '' Set.Icc (-b i : ℤ) (b i)
  have hT : T.Finite := Set.finite_iUnion fun i => (Set.finite_Icc _ _).image _
  let U : Submodule B G.Gr := Submodule.span B T ⊔ (W.symbolSpan G).restrictScalars B
  have hUW {y : G.Gr} (hy : y ∈ W.symbolSpan G) : y ∈ U := Submodule.mem_sup_right hy
  obtain ⟨c, hc⟩ := h.exists_forall_gr_mem_symbolSpan hG
  have h1 (k : ℕ) : ∀ m < c + k, ∀ y, h.gr {m} y ∈ U := by
    induction k with
    | zero => exact fun m hm y => hUW (hc m (by omega) y)
    | succ k ih =>
      intro m hm y
      have h2 : ∀ r ∈ Ideal.span (W.signedPartnerSymbol '' H), ∀ y, h.gr {m} (r • y) ∈ U := by
        intro r hr
        induction hr using Submodule.span_induction with
        | mem r hr =>
          intro y
          obtain ⟨i, hi, rfl⟩ := hr
          have h3 : h.gr {m} (W.signedPartnerSymbol i • y) =
              (⟨_, Algebra.subset_adjoin ⟨i, hi, rfl⟩⟩ : B) • h.gr {m - W.drop i - 1} y := by
            change _ = W.signedPartnerSymbol i • h.gr {m - W.drop i - 1} y
            rw [signedPartnerSymbol]
            split_ifs
            · exact h.gr_partnerSymbol_singleton i m y
            · rw [neg_smul, neg_smul, map_neg, h.gr_partnerSymbol_singleton]
          rw [h3]
          exact U.smul_mem _ (ih _ (by omega) y)
        | zero => intro y; rw [zero_smul, map_zero]; exact zero_mem _
        | add r s _ _ hr hs => intro y; rw [add_smul, map_add]; exact add_mem (hr y) (hs y)
        | smul t r _ hr => intro y; rw [smul_eq_mul, mul_comm, mul_smul]; exact hr _
      have h3 : ∀ z ∈ I • (⊤ : Submodule (MvPolynomial (Fin n) R) G.Gr), h.gr {m} z ∈ U := by
        refine fun z hz => Submodule.smul_induction_on hz (fun q hq y _ => ?_)
          fun y z hy hz => by rw [map_add]; exact add_mem hy hz
        obtain ⟨p, hp, t, ht, rfl⟩ := Submodule.mem_sup.1 hq
        obtain ⟨r, hr, s, hs, rfl⟩ := Submodule.mem_sup.1 hp
        rw [add_smul, Module.mem_annihilator.1 ht, add_zero, add_smul, map_add]
        exact add_mem (hUW (h.gr_mem_symbolSpan _ (Submodule.smul_mem_smul hr trivial))) (h2 s hs y)
      obtain ⟨a, ha⟩ := hg y
      rw [← sub_add_cancel y (∑ i, algebraMap A (MvPolynomial (Fin n) R) (a i) • g i), map_add,
        map_sum]
      refine add_mem (h3 _ ha) (sum_mem fun i _ => ?_)
      rw [MvPolynomial.algebraMap_apply, h.gr_algebraMap]
      refine U.smul_mem (algebraMap A B (a i)) ?_
      by_cases hm : m ∈ Set.Icc (-b i : ℤ) (b i)
      · exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_iUnion.2 ⟨i, m, hm, rfl⟩))
      · rw [← hb i _ subset_rfl, gr_inter, Set.singleton_inter_eq_empty.2 hm, h.gr_empty]
        exact zero_mem _
  have h2 (y : G.Gr) : y ∈ U := by
    obtain ⟨b, hb⟩ := h.exists_gr_eq y
    rw [← hb _ subset_rfl, ← Finset.coe_Icc, gr_finset]
    exact sum_mem fun m _ => h1 (m - c + 1).toNat m (by omega) y
  let f := (W.symbolSpan G).mkQ.restrictScalars B
  refine ⟨?_⟩
  rw [← show (Submodule.span B T).map f = ⊤ from eq_top_iff.2 fun z _ => ?_]
  · exact (Submodule.fg_span hT).map f
  · obtain ⟨y, rfl⟩ := (W.symbolSpan G).mkQ_surjective z
    obtain ⟨t, ht, s, hs, rfl⟩ := Submodule.mem_sup.1 (h2 y)
    exact ⟨t, ht, (Submodule.Quotient.eq _).2 (by rw [sub_add_cancel_left]; exact neg_mem hs)⟩

end DifferentialFrame.WeightedCoordinates.IsWeightProjection

end
