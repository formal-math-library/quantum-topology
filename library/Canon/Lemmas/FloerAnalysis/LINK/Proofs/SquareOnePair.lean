/-
The square of the minus differential of a valid diagram with one pair vanishes.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.ScalarConstant
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.DualMaps
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.ParityZero

/-!
# The square vanishes with one pair of basepoints

On a valid diagram with one pair the gradings leave only the variable on the diagonal of the
square at a good path.  Of the pairs of discs that it counts at a generator those that cover the
surface once are counted by the degeneration parity, which vanishes, and over every other class
they are even in number, also when the diagram has periodic domains.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsGood.differential_comp_self_of_one`: the square vanishes.
-/

open Set Function HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Link.LinkPointed

open Degeneration (IsFull)

variable {r : ℕ} {comp : Fin 1 → Fin r} {P : LinkPointed 1}

/-- **The square vanishes with one pair** at every good path of a valid diagram, given the
analysis that makes the degeneration parities vanish. -/
theorem IsGood.differential_comp_self_of_one (I : MinusParity.SystemInputs)
    (hP : P.IsValid comp) {A : AnalyticData P.D} {J : P.Path} (hJ : IsGood P A J) :
    P.differential J ∘ₗ P.differential J = 0 := by
  classical
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have := P.D.finite_generator
  have hS := hJ.squareFacts hP
  obtain ⟨M, hM⟩ := hP.exists_isMaslovRule
  obtain ⟨F, ⟨hfin, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨l, u, -, hu⟩ := hfin.fin_param
  have hA := A.squareInputs (p := 3) (by norm_num) ENNReal.ofNat_ne_top hJ.1 hJ.2 P.k_eq hu
  refine MinusDual.ext_entries fun x y => ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.zero_apply,
    hS.sq_single P.w_mem_offCurves x]
  obtain rfl | hxy := eq_or_ne x y
  swap
  · exact Finsupp.single_eq_of_ne' hxy
  rw [Finsupp.single_eq_same]
  refine MvPolynomial.ext _ _ fun k => ?_
  rw [MvPolynomial.coeff_zero]
  by_contra h0
  obtain ⟨φ, hφ2, hφk⟩ :=
    hS.exists_class P.w_mem_offCurves x (MvPolynomial.mem_support_iff.2 h0)
  have hone : ∀ i, k i = 1 := fun i => by
    have h := hM x x φ 2 (fun _ => (k 0 : ℤ)) hφ2 fun m => by
      obtain ⟨j, hj⟩ : P.D.w m ∈ range P.w := P.range_w ▸ mem_range_self m
      rw [← hj, Subsingleton.elim j 0]
      exact hφk 0
    have hk1 : P.D.k = 1 := P.k_eq
    simp only [maslovDifference, sub_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      hk1, one_smul] at h
    rw [Subsingleton.elim i 0]
    omega
  refine h0 (MinusDifferential.coeff_comp_self_eq_zero_of_sum P.w_mem_offCurves hS.finite
    (fun a b ψ hne i n hn => hS.nonneg a b ψ hne _ (P.w_mem_offCurves i) n hn) x x k ?_)
  set T := Σ ψ : {ψ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper))
    x.1 x.1 //
      IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) ψ 2 ∧
        ∀ i, IsClassMultiplicity (range ∘ P.D.lower) (range ∘ P.D.upper) (P.w i) ψ (k i)},
      MinusDifferential.BrokenPair P.D J ψ.1
  have hT : Finite T := by
    have : ∀ a b : P.D.Generator, Finite (Degeneration.Disc P.D.lower P.D.upper J a b) :=
      hS.finite
    refine Finite.of_injective (β := Σ y : P.D.Generator,
      Degeneration.Disc P.D.lower P.D.upper J x y × Degeneration.Disc P.D.lower P.D.upper J y x)
      (fun t => ⟨t.2.1, ⟨t.2.2.1, t.2.2.2.2.1⟩,
        ⟨⟨t.2.2.2.1.1, t.2.2.2.1.2.1⟩, t.2.2.2.2.2⟩⟩) ?_
    rintro ⟨⟨ψ, hψ⟩, y, φ₁, ⟨φ₂, h₂, hj⟩, O₁, O₂⟩
      ⟨⟨ψ', hψ'⟩, y', φ₁', ⟨φ₂', h₂', hj'⟩, O₁', O₂'⟩ h
    obtain rfl : juxtapose φ₁.1 φ₂ = ψ := hj
    obtain rfl : juxtapose φ₁'.1 φ₂' = ψ' := hj'
    cases h
    rfl
  have hnot : (Nat.card {t : T // ¬ IsFull P.D.lower P.D.upper t.1.1} : ZMod 2) = 0 := by
    refine BrokenCount.natCard_eq_zero_of_fibers (fun t => t.1.1.1) fun χ => ?_
    obtain he | ⟨⟨⟨t, htf⟩, htχ⟩⟩ := isEmpty_or_nonempty
      {t : {t : T // ¬ IsFull P.D.lower P.D.upper t.1.1} // t.1.1.1 = χ}
    · simp
    subst htχ
    rw [← hA.even x x t.1.1 t.1.2.1 fun h => htf h.2]
    refine congrArg Nat.cast (Nat.card_congr (Equiv.ofBijective
      (fun s => Eq.rec (motive := fun χ _ => MinusDifferential.BrokenPair P.D J χ) s.1.1.2 s.2)
      ⟨?_, fun b => ⟨⟨⟨⟨t.1, b⟩, htf⟩, rfl⟩, rfl⟩⟩))
    rintro ⟨⟨⟨⟨χ₁, h₁⟩, b⟩, hf⟩, e₁⟩ ⟨⟨⟨⟨χ₂, h₂⟩, b'⟩, hf'⟩, e₂⟩ h
    cases e₁
    cases e₂
    cases h
    rfl
  have hfull : (Nat.card {t : T // IsFull P.D.lower P.D.upper t.1.1} : ZMod 2) = 0 := by
    rw [← MinusParity.parity_eq_zero I P.D P.k_eq A hJ.1 hJ.2 x]
    refine congrArg Nat.cast (Nat.card_congr
      { toFun := fun t => ⟨⟨t.1.1.1, t.2⟩, t.1.2⟩
        invFun := fun s => ⟨⟨⟨s.1.1, s.2.2.2.1.2.2 ▸ (isMaslovIndex_juxtapose
            P.D.isCurveFamily_lower P.D.isCurveFamily_upper P.D.crosses x.2 s.2.1.2 x.2 s.2.2.1.2
            s.2.2.2.1.2.1 2).2 rfl,
          fun i => by rw [hone]; exact s.1.2 _ (P.w_mem_offCurves i)⟩, s.2⟩, s.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
  rw [← Nat.card_congr (Equiv.sumCompl fun t : T => IsFull P.D.lower P.D.upper t.1.1),
    Nat.card_sum, Nat.cast_add, hfull, hnot, add_zero]

end FloerAnalysis.Link.LinkPointed

end
