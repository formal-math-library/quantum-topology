/-
The degree equations of opposite slopes with corresponding cones.
-/
import Canon.Lemmas.FloerApplications.Cosmetic.ClassEquation
import Canon.Lemmas.FloerApplications.Cosmetic.ClassWeights
import Canon.Lemmas.FloerApplications.Cosmetic.ConeCount
import Canon.Lemmas.KnotFloer.HatCone.HatRank
import Canon.Lemmas.KnotFloer.HatCone.ZeroLabel

/-!
# The equations of the reduced degrees

Let the cones of the classes of `P / q` and `-P / q` correspond, with the moments of the unknot.
Then there are multisets `R s` of degrees, one less in number than the dimension of the hook `s`,
such that for every class `i` the degrees `R (N / q)` raised by the shift of `N`, over the labels
`N` of `i`, are those raised by `1 - 2 ⌊N / q⌋` less the shift over the labels of `π i`.  This is
what Hanselman reads from the immersed curves of the knot.

## Main results

* `FarFloer.Cosmetic.finrank_redKer_add_one`: the reduced part of a hook.
* `FarFloer.Cosmetic.exists_classEquations`: the equations.
-/

noncomputable section

open Finsupp HeegaardFloer KnotFloer Module
open scoped Polynomial

namespace FarFloer.Cosmetic

open KnotFloer.SurgeryFormula KnotFloer.PlusCone KnotFloer.HatCone

variable {G : Type*} {C : KnotComplex G}

/-- The common kernel of the two functionals is a hyperplane in every hook. -/
theorem finrank_redKer_add_one (hcol : HasSphereColumn C) (hC : HasFlipEquivalence C)
    (hv : ∀ t, vHat hcol t = 0 ↔ t < 0) (hh : ∀ t, hHat hcol hC t = 0 ↔ 0 < t)
    (h0 : vHat hcol 0 = hHat hcol hC 0) (t : ℤ) :
    finrank (ZMod 2) ↥(LinearMap.ker (vHat hcol t) ⊓ LinearMap.ker (hHat hcol hC t)) + 1 =
      finrank (ZMod 2) (hatSpace C t) := by
  have key : ∀ φ : hatSpace C t →ₗ[ZMod 2] ZMod 2, φ ≠ 0 →
      finrank (ZMod 2) (LinearMap.ker φ) + 1 = finrank (ZMod 2) (hatSpace C t) := fun φ hφ =>
    Module.Dual.finrank_ker_add_one_of_ne_zero hφ
  rcases lt_trichotomy t 0 with h | rfl | h
  · rw [(hv t).2 h, LinearMap.ker_zero, top_inf_eq]
    exact key _ fun e => by linarith [(hh t).1 e]
  · rw [← h0, inf_idem]
    exact key _ fun e => lt_irrefl _ ((hv 0).1 e)
  · rw [(hh t).2 h, LinearMap.ker_zero, inf_top_eq]
    exact key _ fun e => by linarith [(hv t).1 e]

/-- **The degree equations of opposite slopes.** -/
theorem exists_classEquations (hC : HasFlipEquivalence C) (hcol : HasSphereColumn C)
    (h0e : eulerMoment C 0 = 1) (h1e : eulerMoment C 1 = 0) (h2e : eulerMoment C 2 = 0) {P q : ℕ}
    (hP : 1 ≤ P) (hq : 1 ≤ q) (π : Fin P ≃ Fin P)
    (hequiv : ∀ i : Fin P, HasRelativelyGradedEquiv (R := ZMod 2)
      (coneHomologyDegree C hC (fun n => ((i : ℤ) + P * n) / q) 1)
      (coneHomologyDegree C hC (fun n => ((π i : ℤ) + -(P : ℤ) * n) / q) 1)) :
    ∃ (R : ℤ → Multiset ℤ) (B : ℤ), (∀ s, B ≤ |s| → R s = 0) ∧
      (∀ s, Multiset.card (R s) + 1 = finrank (ZMod 2) (hatSpace C s)) ∧
      (∀ N, N ∉ Finset.Ico (-((q : ℤ) * B)) (q * B) → R (N / q) = 0) ∧
      ∀ i : Fin P,
        (∑ N ∈ Finset.Ico (-((q : ℤ) * B)) (q * B) with N % (P : ℤ) = i,
            (R (N / q)).map (· + labelShift P q N)) =
          ∑ N ∈ Finset.Ico (-((q : ℤ) * B)) (q * B) with N % (P : ℤ) = π i,
            (R (N / q)).map (· + (1 - 2 * (N / q) - labelShift P q N)) := by
  classical
  obtain ⟨hV, hbot⟩ :=
    vee_eq_zero_and_bottom_eq_of_equiv hC hcol h0e h1e h2e hP hq hq π hequiv
  have h0 := vHat_zero_eq_hHat_zero hcol hC (p := -(P : ℤ)) (by omega) (by omega) hbot.1
  have hv := vHat_eq_zero_iff hcol hC hV h0
  have hh := hHat_eq_zero_iff hcol hC hV h0
  have hbottom := isLeast_bottoms_of_equiv hC hcol h0e h1e h2e hP hq hq π hequiv
  choose K hK hKsum using fun t => exists_finset_sum_redDim hcol hC t
  obtain ⟨B, hB⟩ := exists_finrank_eq_one hcol hC
  let R : ℤ → Multiset ℤ := fun t => degreeMultiset (redDim hcol hC t) (K t)
  have hcard : ∀ t, Multiset.card (R t) + 1 = finrank (ZMod 2) (hatSpace C t) := fun t => by
    rw [← finrank_redKer_add_one hcol hC hv hh h0 t, ← hKsum t]
    simp [R, degreeMultiset]
  have hR : ∀ t, B ≤ |t| → R t = 0 := fun t ht => Multiset.card_eq_zero.1 (by
    have := hcard t
    have := hB t ht
    omega)
  have hRB : ∀ t, t ∉ Finset.Ico (-B) B → R t = 0 := fun t ht => hR t (by
    rw [Finset.mem_Ico] at ht
    rcases abs_cases t with h | h <;> omega)
  have hdim : ∀ t, t ∉ Finset.Ico (-B) B → ∀ k, redDim hcol hC t k = 0 := fun t ht k => by
    rw [← count_degreeMultiset (hK t) k]
    show (R t).count k = 0
    rw [hRB t ht, Multiset.count_zero]
  have hqZ : (0 : ℤ) < q := by omega
  have hPZ : (0 : ℤ) < P := by omega
  set W := Finset.Ico (-((q : ℤ) * B)) (q * B)
  have hout : ∀ (i : Fin P) (n : ℤ), n ∉ W → ((i : ℤ) + P * n) / q ∉ Finset.Ico (-B) B := by
    intro i n hn hmem
    simp only [W, Finset.mem_Ico] at hn hmem
    have h1 := (Int.le_ediv_iff_mul_le hqZ).1 hmem.1
    have h2 := (Int.ediv_lt_iff_lt_mul hqZ).1 hmem.2
    have : ((i : ℕ) : ℤ) < P := by exact_mod_cast i.isLt
    rcases le_or_gt (-((q : ℤ) * B)) n with h | h
    · have : (q : ℤ) * B ≤ n := not_lt.1 fun h' => hn ⟨h, h'⟩
      nlinarith
    · nlinarith
  refine ⟨R, B, hR, hcard, fun N hN => hRB _ fun hmem => hN ?_, fun i => ?_⟩
  · rw [Finset.mem_Ico] at hmem
    simp only [Finset.mem_Ico]
    constructor
    · linarith [(Int.le_ediv_iff_mul_le hqZ).1 hmem.1]
    · linarith [(Int.ediv_lt_iff_lt_mul hqZ).1 hmem.2]
  have h := degrees_eq_of_counts (hequiv i) (P := P) (q := q) (i := (i : ℤ)) (j := (π i : ℤ))
    (r := redDim hcol hC) (D := K) (I := W) (J := W) hK (hbottom i).1 (hbottom (π i)).2
    (fun x => ?_) fun x => ?_
  · have hi : ((i : ℕ) : ℤ) < P := by exact_mod_cast i.isLt
    have hj : ((π i : ℕ) : ℤ) < P := by exact_mod_cast (π i).isLt
    rw [← sum_labels (by omega) hqZ (Int.natCast_nonneg _) hi
        (fun N => (R (N / q)).map (· + labelShift P q N)) fun N hN => by simp [hRB _ hN],
      ← sum_labels (by omega) hqZ (Int.natCast_nonneg _) hj
        (fun N => (R (N / q)).map (· + (1 - 2 * (N / q) - labelShift P q N)))
        fun N hN => by simp [hRB _ hN]]
    simp only [labelShift_class hPZ (Int.natCast_nonneg _) hi,
      labelShift_class hPZ (Int.natCast_nonneg _) hj]
    exact h
  · exact killedCount_increasing hcol hv hh h0 (s := fun n => ((i : ℤ) + P * n) / q)
      (label_neg_iff hq i)
      (fun a b hab => Int.ediv_le_ediv hqZ
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hab hPZ.le)))
      ⟨q, (Int.le_ediv_iff_mul_le hqZ).2 (by nlinarith)⟩ W
      fun n hn k => hdim _ (hout i n hn) k
  · have hneg : ∀ n, ((π i : ℤ) + -(P : ℤ) * n) / q < 0 ↔ 1 ≤ n := fun n => by
      rw [neg_mul_comm, label_neg_iff hq (π i)]
      omega
    rw [killedCount_decreasing hcol hv hh h0 (s := fun n => ((π i : ℤ) + -(P : ℤ) * n) / q) hneg
      (fun a b hab => Int.ediv_le_ediv hqZ (add_le_add le_rfl
        (mul_le_mul_of_nonpos_left hab (neg_nonpos.2 hPZ.le))))
      (W.map (Equiv.neg ℤ).toEmbedding)
      fun n hn k => hdim _ (by
        rw [neg_mul_comm]
        exact hout (π i) (-n) fun h => hn (Finset.mem_map.2 ⟨-n, h, neg_neg n⟩)) k,
      Finset.sum_map]
    have hsucc : coneShift (fun n => ((π i : ℤ) + -(P : ℤ) * n) / q) 1 1 =
        2 * ((π i : ℤ) / q) := by
      have := coneShift_succ (s := fun n => ((π i : ℤ) + -(P : ℤ) * n) / q) (n := 0)
      simpa [coneShift] using this
    simp only [hsucc, Equiv.coe_toEmbedding, Equiv.neg_apply]

end FarFloer.Cosmetic

end
