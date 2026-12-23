/-
Artin's function of a quotient.
-/
import Canon.Lemmas.ComplementaryLemmas.UpperNumbering.Truncation
import Mathlib.RingTheory.Invariant.Basic

/-!
# Artin's function of a quotient

Let `A ⊆ C ⊆ B` be rings, `B = A[x]` and `C = A[y]` discrete valuation rings, and let a group `G`
act on `B` over `A` such that `C` is stable and consists of the invariants of the kernel `H` of the
action on `C`. Then `σ y - y` and the product of the `σ τ x - x`, `τ ∈ H`, are associated. So
Artin's function of `σ` on `C` is the mean value of Artin's function on the coset `σ H`.
-/

open Polynomial

namespace ComplementaryLemmas.UpperNumbering

section Product

variable {A B C G G' : Type*} [CommRing A] [CommRing B] [IsDomain B] [CommRing C] [Algebra A B]
  [Algebra A C] [Algebra C B] [Group G] [Group G'] [MulSemiringAction G B]
  [MulSemiringAction G' C] [SMulCommClass G A B] [SMulCommClass G' A C] (f : G →* G')

/-- An automorphism moves every element of `A[y]` by a multiple of what it moves `y` by. -/
theorem smul_sub_dvd {y : C} (hy : Algebra.adjoin A {y} = ⊤) (s : G') (c : C) :
    s • y - y ∣ s • c - c := by
  have hc : c ∈ Algebra.adjoin A {y} := hy ▸ Algebra.mem_top
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hc
  obtain ⟨g, rfl⟩ := hc
  change s • y - y ∣ s • aeval y g - aeval y g
  rw [← aeval_smul, aeval_def, aeval_def, ← eval_map, ← eval_map]
  exact sub_dvd_eval_sub _ _ _

omit [IsDomain B] in
/-- An automorphism of `A[x]` is known from the image of `x`. -/
theorem eq_of_smul_eq [FaithfulSMul G B] {x : B} (hx : Algebra.adjoin A {x} = ⊤) {σ τ : G}
    (h : σ • x = τ • x) : σ = τ := by
  have h1 : (τ⁻¹ * σ) • x - x = 0 := by rw [mul_smul, h, inv_smul_smul, sub_self]
  refine (inv_mul_eq_one.1 (eq_of_smul_eq_smul fun b : B => ?_)).symm
  have h2 := smul_sub_dvd hx (τ⁻¹ * σ) b
  rw [h1, zero_dvd_iff, sub_eq_zero] at h2
  rw [h2, one_smul]

/-- **The elements that move the generators.** -/
theorem associated_prod [Fintype f.ker] [FaithfulSMul G B] [Algebra.IsInvariant C B f.ker]
    (hf : ∀ (σ : G) (c : C), σ • algebraMap C B c = algebraMap C B (f σ • c)) {x : B} {y : C}
    (hx : Algebra.adjoin A {x} = ⊤) (hy : Algebra.adjoin A {y} = ⊤) (σ : G) :
    Associated (algebraMap C B (f σ • y - y)) (∏ τ : f.ker, (x - (σ * τ) • x)) := by
  set Q := MulSemiringAction.charpoly f.ker x with hQ
  have hσQ : eval x (σ • Q) = ∏ τ : f.ker, (x - (σ * τ) • x) := by
    rw [hQ, MulSemiringAction.charpoly_eq, Finset.smul_prod', eval_prod]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [smul_sub, smul_X, smul_C, eval_sub, eval_X, eval_C, mul_smul]
    rfl
  rw [← hσQ]
  refine associated_of_dvd_dvd ?_ ?_
  · obtain ⟨q, hq⟩ := (mem_lifts _).1 (Algebra.IsInvariant.charpoly_mem_lifts C B f.ker x)
    rw [← sub_zero (eval x (σ • Q)), ← MulSemiringAction.eval_charpoly f.ker x, ← eval_sub]
    suffices h : Polynomial.C (algebraMap C B (f σ • y - y)) ∣ σ • Q - Q by
      simpa only [eval_C] using eval_dvd (x := x) h
    rw [C_dvd_iff_dvd_coeff]
    intro n
    rw [coeff_sub, coeff_smul, hQ, ← hq, coeff_map, hf, ← map_sub]
    exact map_dvd _ (smul_sub_dvd hy _ _)
  · have hx' : algebraMap C B y ∈ Algebra.adjoin A {x} := hx ▸ Algebra.mem_top
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
    obtain ⟨g, hg⟩ := hx'
    change aeval x g = _ at hg
    have hF (s : G) : s • (g.map (algebraMap A B) - Polynomial.C (algebraMap C B y)) =
        g.map (algebraMap A B) - Polynomial.C (algebraMap C B (f s • y)) := by
      rw [smul_sub, smul_C, hf]
      congr 1
      ext n
      rw [coeff_smul, coeff_map, smul_algebraMap]
    have hQF : Q ∣ g.map (algebraMap A B) - Polynomial.C (algebraMap C B y) := by
      rcases eq_or_ne (g.map (algebraMap A B) - Polynomial.C (algebraMap C B y)) 0 with h0 | h0
      · rw [h0]
        exact dvd_zero _
      · have hinj : Function.Injective fun τ : f.ker => τ • x := fun τ τ' h =>
          Subtype.ext (eq_of_smul_eq hx h)
        have h1 : Q = (Multiset.map (fun a => X - Polynomial.C a)
            (Finset.univ.val.map fun τ : f.ker => τ • x)).prod := by
          rw [hQ, MulSemiringAction.charpoly_eq, Multiset.map_map]
          rfl
        rw [h1, Multiset.prod_X_sub_C_dvd_iff_le_roots h0,
          Multiset.le_iff_subset (Finset.univ.nodup.map hinj)]
        intro b hb
        obtain ⟨τ, -, rfl⟩ := Multiset.mem_map.1 hb
        rw [mem_roots h0, IsRoot, eval_sub, eval_map, ← aeval_def, eval_C, sub_eq_zero]
        change aeval ((τ : G) • x) g = _
        rw [aeval_smul, hg, hf, show f τ = 1 from τ.2, one_smul]
    obtain ⟨h, hh⟩ := hQF
    have h1 := congrArg (fun F => eval x (σ • F)) hh
    simp only [hF, smul_mul', eval_mul, eval_sub, eval_C, eval_map, ← aeval_def, hg] at h1
    rw [map_sub, ← neg_sub, h1]
    exact (dvd_mul_right _ _).neg_right

end Product

open IsDiscreteValuationRing IsLocalRing Ideal

section Values

variable {B G : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Group G]
  [MulSemiringAction G B]

/-- The valuation of a product. -/
theorem addVal_prod {ι : Type*} (s : Finset ι) (b : ι → B) :
    addVal B (∏ i ∈ s, b i) = ∑ i ∈ s, addVal B (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, addVal_one]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, addVal_mul, ih]

theorem artinFun_one : artinFun B (1 : G) = ⊤ := by
  simp only [artinFun, one_smul, sub_self, addVal_zero, iInf_const]

theorem min_artinFun_le (σ τ : G) :
    min (artinFun B σ) (artinFun B τ) ≤ artinFun B (σ * τ) := by
  refine le_iInf fun b => ?_
  have h : (σ * τ) • b - b = σ • (τ • b) - τ • b + (τ • b - b) := by
    rw [mul_smul, sub_add_sub_cancel]
  rw [h]
  exact (min_le_min (iInf_le _ _) (iInf_le _ _)).trans addVal_add

theorem artinFun_inv (σ : G) : artinFun B σ⁻¹ = artinFun B σ := by
  have h (τ : G) : artinFun B τ ≤ artinFun B τ⁻¹ := by
    refine le_iInf fun b => ?_
    rw [AddValuation.map_sub_swap]
    calc artinFun B τ ≤ addVal B (τ • τ⁻¹ • b - τ⁻¹ • b) := iInf_le _ _
      _ = _ := by rw [smul_inv_smul]
  exact le_antisymm ((h σ⁻¹).trans_eq (by rw [inv_inv])) (h σ)

/-- Artin's function on a coset, from an element where it is greatest. -/
theorem artinFun_mul_eq_min {σ τ : G} (h : artinFun B (σ * τ) ≤ artinFun B σ) :
    artinFun B (σ * τ) = min (artinFun B τ) (artinFun B σ) := by
  refine le_antisymm (le_min ?_ h) ((min_comm _ _).trans_le (min_artinFun_le σ τ))
  calc artinFun B (σ * τ) = min (artinFun B σ⁻¹) (artinFun B (σ * τ)) := by
        rw [artinFun_inv, min_eq_right h]
    _ ≤ artinFun B (σ⁻¹ * (σ * τ)) := min_artinFun_le _ _
    _ = artinFun B τ := by rw [inv_mul_cancel_left]

/-- On `A[x]` Artin's function is the valuation of `σ x - x`. -/
theorem artinFun_eq_addVal {A : Type*} [CommRing A] [Algebra A B] [SMulCommClass G A B] {x : B}
    (hx : Algebra.adjoin A {x} = ⊤) (σ : G) : artinFun B σ = addVal B (σ • x - x) :=
  le_antisymm (iInf_le _ _) (le_iInf fun b => addVal_le_iff_dvd.2 (smul_sub_dvd hx σ b))

end Values

variable {A B C G G' : Type*} [CommRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [CommRing C] [IsDomain C] [IsDiscreteValuationRing C] [Algebra A B] [Algebra A C] [Algebra C B]
  [Group G] [Group G'] [MulSemiringAction G B] [MulSemiringAction G' C] [SMulCommClass G A B]
  [SMulCommClass G' A C] (f : G →* G') [Fintype f.ker] [FaithfulSMul G B]
  [Algebra.IsInvariant C B f.ker]

/-- **Artin's function of a quotient is a mean value.** -/
theorem mul_artinFun_eq_sum
    (hf : ∀ (σ : G) (c : C), σ • algebraMap C B c = algebraMap C B (f σ • c)) {x : B} {y : C}
    (hx : Algebra.adjoin A {x} = ⊤) (hy : Algebra.adjoin A {y} = ⊤) {e : ℕ}
    (he : ∀ c : C, addVal B (algebraMap C B c) = e * addVal C c) (σ : G) :
    e * artinFun C (f σ) = ∑ τ : f.ker, artinFun B (σ * τ) := by
  rw [artinFun_eq_addVal hy, ← he,
    (addVal_eq_iff_associated _ _).2 (associated_prod f hf hx hy σ), addVal_prod]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [artinFun_eq_addVal hx, AddValuation.map_sub_swap]

end ComplementaryLemmas.UpperNumbering
