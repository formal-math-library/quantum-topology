import Canon.Lemmas.ClassicalLanglands.Koszul.Slope.Basic
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Data.Matrix.Mul
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The Artin-Rees lemma for powers of operators

Commuting operators lower a filtration, and the graded group is finitely generated over a Noetherian
ring. If a sum of products of `r` operators has a lower degree than its terms, then it is such a sum
of products of `r - c` operators, of this lower degree.

## Main results

* `Koszul.IsSymbol.antitone_powers`: products of more operators are products of fewer.
* `Koszul.IsSymbol.exists_forall_mem_powers`: the Artin-Rees lemma.

## See more

* [Matsumura, *Commutative ring theory*], Theorem 8.5
-/

open Finset Matrix MvPolynomial

namespace Koszul

variable {n : ℕ} {P S M G : Type*} [CommRing P] [CommRing S] [AddCommGroup M] [AddCommGroup G]
  [Module P M] [Module S G] {x : Fin n → P} {κ : Fin n → ℕ} {η : Fin n → S} {K : ℤ → AddSubgroup M}
  {𝒢 : ℤ → AddSubgroup G} {σ : ℤ → M → G}

theorem exists_add_single_eq {b : Fin n → ℕ} {r : ℕ} (hb : ∑ i, b i = r + 1) :
    ∃ (b' : Fin n → ℕ) (i : Fin n), ∑ i, b' i = r ∧ b' + Pi.single i 1 = b := by
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (hb.trans_ne r.succ_ne_zero)
  have h1 : b - Pi.single i 1 + Pi.single i 1 = b := by
    ext j
    obtain rfl | hj := eq_or_ne j i
    · simp; lia
    · simp [hj]
  refine ⟨b - Pi.single i 1, i, ?_, h1⟩
  rw [← h1] at hb
  simpa [sum_add_distrib] using hb

theorem prod_pow_add_single {R : Type*} [CommRing R] (y : Fin n → R) (b : Fin n → ℕ) (i : Fin n) :
    ∏ j, y j ^ (b + Pi.single i 1 : Fin n → ℕ) j = (∏ j, y j ^ b j) * y i := by
  simp only [Pi.add_apply, pow_add, prod_mul_distrib]
  simp [Pi.single_apply]

theorem exists_sum_eq_of_mem_powers {r : ℕ} {p : ℤ} {z : M} (hz : z ∈ powers x κ K r p) :
    ∃ y : (Fin n →₀ ℕ) → M, (∀ b : Fin n →₀ ℕ, y b ∈ K (p + (b ⬝ᵥ κ : ℕ))) ∧
      ∑ b ∈ univ.finsuppAntidiag r, (∏ i, x i ^ b i) • y b = z := by
  classical
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨b, hb, y, hy, rfl⟩ := hz
    obtain ⟨b, rfl⟩ := Finsupp.equivFunOnFinite.surjective b
    refine ⟨Pi.single b y, fun b' => ?_, ?_⟩
    · obtain rfl | hb' := eq_or_ne b' b
      · rw [Pi.single_eq_same]
        exact hy
      · simp [hb', zero_mem]
    · rw [sum_eq_single b (fun b' _ hb' => by simp [hb']) (by simpa using fun h => (h hb).elim)]
      simp
  | zero => exact ⟨0, fun b => zero_mem _, by simp⟩
  | add z z' _ _ hz hz' =>
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨y', hy', rfl⟩ := hz'
    exact ⟨y + y', fun b => add_mem (hy b) (hy' b), by simp [smul_add, sum_add_distrib]⟩
  | neg z _ hz =>
    obtain ⟨y, hy, rfl⟩ := hz
    exact ⟨-y, fun b => neg_mem (hy b), by simp⟩

namespace IsSymbol

variable (h : IsSymbol (fun i a => x i • a) κ η K 𝒢 σ)
include h

theorem antitone_powers (p : ℤ) : Antitone fun r => powers x κ K r p := by
  refine antitone_nat_of_succ_le fun r => (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨_, hr, y, hy, rfl⟩
  obtain ⟨b, i, hb, rfl⟩ := exists_add_single_eq hr
  change y ∈ K (p + ((b + Pi.single i 1) ⬝ᵥ κ : ℕ)) at hy
  rw [add_dotProduct, single_one_dotProduct, Nat.cast_add, ← add_assoc] at hy
  exact AddSubgroup.subset_closure
    ⟨b, hb, x i • y, h.apply_mem hy, by rw [prod_pow_add_single, mul_smul]⟩

theorem symbol_sum_eq {ι : Type*} {s : Finset ι} {m : ℤ} {f : ι → M} (hf : ∀ i ∈ s, f i ∈ K m) :
    σ m (∑ i ∈ s, f i) = ∑ i ∈ s, σ m (f i) := by
  simpa using h.symbol_sum s (fun _ => 1) hf

/-- The symbols of the values of products of the operators. -/
theorem prod_pow_smul {c : ℤ → G →+ G} (hc : ∀ j i g, c j (η i • g) = η i • c (j + κ i) g)
    (b : Fin n → ℕ) (p : ℤ) : (∀ a ∈ K (p + (b ⬝ᵥ κ : ℕ)), (∏ i, x i ^ b i) • a ∈ K p ∧
      σ p ((∏ i, x i ^ b i) • a) = (∏ i, η i ^ b i) • σ (p + (b ⬝ᵥ κ : ℕ)) a) ∧
    ∀ g, c p ((∏ i, η i ^ b i) • g) = (∏ i, η i ^ b i) • c (p + (b ⬝ᵥ κ : ℕ)) g := by
  obtain ⟨r, hr⟩ : ∃ r, ∑ i, b i = r := ⟨_, rfl⟩
  induction r generalizing b p with
  | zero =>
    obtain rfl : b = 0 := by simpa [funext_iff] using hr
    simp
  | succ r ih =>
    obtain ⟨b, i, hb, rfl⟩ := exists_add_single_eq hr
    rw [add_dotProduct, single_one_dotProduct, Nat.cast_add, ← add_assoc]
    simp only [prod_pow_add_single, mul_smul]
    refine ⟨fun a ha => ?_, fun g => by rw [(ih b p hb).2, hc]⟩
    have h1 := (ih b p hb).1 _ (h.apply_mem ha)
    exact ⟨h1.1, h1.2.trans (by rw [h.symbol_apply ha])⟩

theorem sum_mem_powers {r r' : ℕ} (hr : r' ≤ r) {p : ℤ} {s : Finset (Fin n →₀ ℕ)}
    (hs : ∀ b ∈ s, ∑ i, b i = r) {y : (Fin n →₀ ℕ) → M}
    (hy : ∀ b ∈ s, y b ∈ K (p + (b ⬝ᵥ κ : ℕ)) ∧ σ (p + (b ⬝ᵥ κ : ℕ)) (y b) = 0) :
    ∑ b ∈ s, (∏ i, x i ^ b i) • y b ∈ powers x κ K r' (p - 1) := by
  refine h.antitone_powers _ hr (sum_mem fun b hb => ?_)
  have h1 := (h.symbol_eq_zero_iff (hy b hb).1).1 (hy b hb).2
  rw [add_sub_right_comm] at h1
  exact AddSubgroup.subset_closure ⟨b, hs b hb, y b, h1, rfl⟩

/-- If the symbols are a multiple of a relation of degree `d` between the symbols of the operators,
then `r - d` of the operators remain. -/
theorem sum_mem_powers_of_relation {c : ℤ → G →+ G}
    (hc : ∀ j i g, c j (η i • g) = η i • c (j + κ i) g) {ρ : (Fin n →₀ ℕ) → G} {d : ℕ}
    (hd : ∀ b ∉ univ.finsuppAntidiag d, ρ b = 0)
    (hρ : ∑ b ∈ univ.finsuppAntidiag d, (∏ i, η i ^ b i) • ρ b = 0) (s : S) (b' : Fin n →₀ ℕ)
    {r : ℕ} {p : ℤ} {y : (Fin n →₀ ℕ) → M}
    (hy : ∀ b ∈ univ.finsuppAntidiag r, y b ∈ K (p + (b ⬝ᵥ κ : ℕ)) ∧
      σ (p + (b ⬝ᵥ κ : ℕ)) (y b) =
        c (p + (b ⬝ᵥ κ : ℕ)) (if b' ≤ b then s • ρ (b - b') else 0)) :
    ∑ b ∈ univ.finsuppAntidiag r, (∏ i, x i ^ b i) • y b ∈ powers x κ K (r - d) (p - 1) := by
  have h1 (b) (hb : b ∉ (univ.finsuppAntidiag d).map (addLeftEmbedding b')) :
      (if b' ≤ b then s • ρ (b - b') else 0) = 0 := by
    split_ifs with hb'
    · rw [hd _ fun h1 => hb (mem_map.2 ⟨_, h1, add_tsub_cancel_of_le hb'⟩), smul_zero]
    · rfl
  by_cases hr : ∑ i, b' i + d = r
  · subst hr
    have h2 : (univ.finsuppAntidiag d).map (addLeftEmbedding b') ⊆
        univ.finsuppAntidiag (∑ i, b' i + d) := by
      intro b hb
      obtain ⟨b, hb, rfl⟩ := mem_map.1 hb
      simpa [sum_add_distrib] using hb
    rw [← sum_sdiff h2]
    refine add_mem (h.sum_mem_powers (Nat.sub_le _ _) (fun b hb => ?_) fun b hb => ?_) ?_
    · simpa using (mem_sdiff.1 hb).1
    · obtain ⟨hb, hb'⟩ := mem_sdiff.1 hb
      exact ⟨(hy b hb).1, by rw [(hy b hb).2, h1 b hb', map_zero]⟩
    have h3 (b : Fin n →₀ ℕ) (hb : b ∈ univ.finsuppAntidiag d) :
        (∏ i, x i ^ b i) • y (b' + b) ∈ K (p + (b' ⬝ᵥ κ : ℕ)) ∧
          σ (p + (b' ⬝ᵥ κ : ℕ)) ((∏ i, x i ^ b i) • y (b' + b)) =
            c (p + (b' ⬝ᵥ κ : ℕ)) (s • (∏ i, η i ^ b i) • ρ b) := by
      have h3 := hy (b' + b) (h2 (mem_map_of_mem _ hb))
      rw [Finsupp.coe_add, add_dotProduct, Nat.cast_add, ← add_assoc] at h3
      obtain ⟨h4, h5⟩ := h.prod_pow_smul hc b (p + (b' ⬝ᵥ κ : ℕ))
      refine ⟨(h4 _ h3.1).1, ?_⟩
      rw [(h4 _ h3.1).2, h3.2, if_pos le_self_add, add_tsub_cancel_left, ← h5, smul_comm]
    have h4 : ∑ b ∈ univ.finsuppAntidiag d, (∏ i, x i ^ b i) • y (b' + b) ∈
        K (p - 1 + (b' ⬝ᵥ κ : ℕ)) := by
      rw [← add_sub_right_comm, ← h.symbol_eq_zero_iff (sum_mem fun b hb => (h3 b hb).1),
        h.symbol_sum_eq fun b hb => (h3 b hb).1, sum_congr rfl fun b hb => (h3 b hb).2, ← map_sum,
        ← smul_sum, hρ, smul_zero, map_zero]
    rw [add_tsub_cancel_right]
    refine AddSubgroup.subset_closure ⟨b', rfl, _, h4, ?_⟩
    simp [smul_sum, smul_smul, pow_add, prod_mul_distrib]
  · refine h.sum_mem_powers (r.sub_le _) (fun b hb => by simpa using hb) fun b hb =>
      ⟨(hy b hb).1, ?_⟩
    rw [(hy b hb).2, h1, map_zero]
    intro hb'
    obtain ⟨b, hb', rfl⟩ := mem_map.1 hb'
    have h2 : ∑ i, b i = d := by simpa using hb'
    exact hr (by simpa [sum_add_distrib, h2] using hb)

/-- The Artin-Rees lemma for products of operators. -/
theorem exists_forall_mem_powers [IsNoetherianRing S] [Module.Finite S G] :
    ∃ c, ∀ r p z, z ∈ powers x κ K r p → z ∈ K (p - 1) → z ∈ powers x κ K (r - c) (p - 1) := by
  obtain ⟨k, g, hg⟩ := Module.Finite.exists_fin (R := S) (M := G)
  obtain ⟨c, hcm, hcs, hcη⟩ := h.exists_component
  let L (b : Fin n →₀ ℕ) (F : Fin k → MvPolynomial (Fin n) S) : G := ∑ l, coeff b (F l) • g l
  have h1 (b b') (s : S) (F) :
      L b (monomial b' s • F) = if b' ≤ b then s • L (b - b') F else 0 := by
    simp only [L, Pi.smul_apply, smul_eq_mul, coeff_monomial_mul']
    split_ifs <;> simp [mul_smul, smul_sum]
  -- finitely many homogeneous relations between the symbols
  obtain ⟨Q, hQ, hQ'⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1
    (IsNoetherian.noetherian (Submodule.span (MvPolynomial (Fin n) S)
      {F : Fin k → MvPolynomial (Fin n) S | ∃ d, (∀ b ∉ univ.finsuppAntidiag d, L b F = 0) ∧
        ∑ b ∈ univ.finsuppAntidiag d, (∏ i, η i ^ b i) • L b F = 0}))
  choose! d hd hd' using fun F (hF : F ∈ Q) => hQ hF
  let T : AddSubmonoid (Fin k → MvPolynomial (Fin n) S) :=
    { carrier := {F | ∀ r p, ∀ y : (Fin n →₀ ℕ) → M, (∀ b ∈ univ.finsuppAntidiag r,
        y b ∈ K (p + (b ⬝ᵥ κ : ℕ)) ∧
          σ (p + (b ⬝ᵥ κ : ℕ)) (y b) = c (p + (b ⬝ᵥ κ : ℕ)) (L b F)) →
        ∑ b ∈ univ.finsuppAntidiag r, (∏ i, x i ^ b i) • y b ∈
          powers x κ K (r - Q.sup d) (p - 1)}
      zero_mem' := fun r p y hy => h.sum_mem_powers (r.sub_le _) (fun b hb => by simpa using hb)
        fun b hb => ⟨(hy b hb).1, by simpa [L] using (hy b hb).2⟩
      add_mem' := by
        intro F F' hF hF' r p y hy
        choose y' hy' hσ using fun b : Fin n →₀ ℕ =>
          h.exists_symbol_eq (hcm (p + (b ⬝ᵥ κ : ℕ)) (L b F))
        have h2 (b) (hb : b ∈ univ.finsuppAntidiag r) : σ (p + (b ⬝ᵥ κ : ℕ)) (y b - y' b) =
            c (p + (b ⬝ᵥ κ : ℕ)) (L b F') := by
          have h3 := h.symbol_add (sub_mem (hy b hb).1 (hy' b)) (hy' b)
          rw [sub_add_cancel, (hy b hb).2, hσ, ← sub_eq_iff_eq_add] at h3
          rw [← h3, ← map_sub]
          simp [L, add_smul, sum_add_distrib]
        have h3 := add_mem (hF r p y' fun b _ => ⟨hy' b, hσ b⟩)
          (hF' r p (fun b => y b - y' b) fun b hb => ⟨sub_mem (hy b hb).1 (hy' b), h2 b hb⟩)
        simpa [← sum_add_distrib, ← smul_add] using h3 }
  have h2 (F) (hF : F ∈ Submodule.span (MvPolynomial (Fin n) S) (Q : Set _)) : F ∈ T := by
    refine Submodule.closure_induction (zero_mem T) (fun _ _ _ _ => add_mem) (fun f F hF => ?_) hF
    rw [f.as_sum, sum_smul]
    refine sum_mem fun b _ r p y hy => ?_
    simp only [h1] at hy
    exact h.antitone_powers _ (Nat.sub_le_sub_left (le_sup hF) r)
      (h.sum_mem_powers_of_relation hcη (hd F hF) (hd' F hF) _ _ hy)
  refine ⟨Q.sup d, fun r p z hz hzp => ?_⟩
  obtain ⟨y, hy, rfl⟩ := exists_sum_eq_of_mem_powers hz
  choose f hf using fun b : Fin n →₀ ℕ => (Submodule.mem_span_range_iff_exists_fun S).1
    (hg ▸ Submodule.mem_top : σ (p + (b ⬝ᵥ κ : ℕ)) (y b) ∈ Submodule.span S (Set.range g))
  have h3 (b) : L b (fun l => ∑ b ∈ univ.finsuppAntidiag r, monomial b (f b l)) =
      if b ∈ univ.finsuppAntidiag r then σ (p + (b ⬝ᵥ κ : ℕ)) (y b) else 0 := by
    simp only [L, coeff_sum, coeff_monomial, sum_ite_eq']
    split_ifs
    · exact hf b
    · simp
  refine h2 (fun l => ∑ b ∈ univ.finsuppAntidiag r, monomial b (f b l)) ?_ r p y fun b hb =>
    ⟨hy b, by rw [h3, if_pos hb, hcs _ _ (h.symbol_mem (hy b))]⟩
  rw [← hQ']
  refine Submodule.subset_span ⟨r, fun b hb => by rw [h3, if_neg hb], ?_⟩
  have h4 (b : Fin n →₀ ℕ) := (h.prod_pow_smul hcη b p).1 _ (hy b)
  rw [← (h.symbol_eq_zero_iff (sum_mem fun b _ => (h4 b).1)).2 hzp,
    h.symbol_sum_eq fun b _ => (h4 b).1]
  exact sum_congr rfl fun b hb => by rw [h3, if_pos hb, (h4 b).2]

end IsSymbol

end Koszul
