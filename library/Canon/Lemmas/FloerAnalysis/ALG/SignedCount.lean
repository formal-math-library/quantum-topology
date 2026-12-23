/-
The signed count of the generators bounds the rank of the homology.
-/
import Canon.Lemmas.FloerAnalysis.ALG.Basic
import Canon.Lemmas.FloerAnalysis.ALG.Counts

/-!
# Signed counts and ranks

Let a differential on the space spanned by finitely many generators exchange the generators of
the two signs.  Then the homology splits into an even and an odd part whose ranks differ by the
signed count of the generators, so this count is at most the rank of the homology and has its
parity.  For the hat complex of a rational homology sphere this is the bound of the order of the
first homology by the rank.

## Main results

* `FloerAnalysis.exists_rank_split`: the ranks of the two parts.
* `FloerAnalysis.abs_sum_sign_le_finrank`, `FloerAnalysis.two_dvd_finrank_sub_sum_sign`.
-/

open Finsupp Module

namespace FloerAnalysis

variable {X : Type*} [Fintype X] {d : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)} {s : X → ℤˣ}

/-- The rank of the homology is `a + b` and the signed count `a - b`, for natural numbers `a` and
`b`, when the differential exchanges the signs. -/
theorem exists_rank_split (hd : d ∘ₗ d = 0)
    (hs : ∀ x y, d (single x 1) y ≠ 0 → s y ≠ s x) :
    ∃ a b : ℕ, finrank (ZMod 2) (HeegaardFloer.differentialHomology d) = a + b ∧
      ∑ x, (s x : ℤ) = (a : ℤ) - b := by
  classical
  set E : Set X := {x | s x = 1} with hE
  set P := supported (ZMod 2) (ZMod 2) E with hP
  set N := supported (ZMod 2) (ZMod 2) Eᶜ with hN
  have hneg : ∀ x, x ∉ E → s x = -1 := fun x hx => (Int.units_eq_one_or (s x)).resolve_left hx
  have hPN : P.map d ≤ N := by
    rintro _ ⟨v, hv, rfl⟩
    exact Counts.apply_mem_supported (s := E) (t := Eᶜ)
      (fun x hx y hy hyE => hs x y hy (Eq.trans hyE (Eq.symm hx))) hv
  have hNP : N.map d ≤ P := by
    rintro _ ⟨v, hv, rfl⟩
    refine Counts.apply_mem_supported (s := Eᶜ) (t := E) (fun x hx y hy => ?_) hv
    by_contra hy'
    exact hs x y hy ((hneg y hy').trans (hneg x hx).symm)
  have hdisj : Disjoint P N := disjoint_supported_supported disjoint_compl_right
  have hsup : P ⊔ N = ⊤ := by
    rw [hP, hN, ← supported_union, Set.union_compl_self, supported_univ]
  have hrange : finrank (ZMod 2) (LinearMap.range d) =
      finrank (ZMod 2) (P.map d) + finrank (ZMod 2) (N.map d) := by
    rw [← Submodule.map_top, ← hsup, Submodule.map_sup,
      ← Submodule.finrank_sup_add_finrank_inf_eq,
      (hdisj.symm.mono hPN hNP).eq_bot, finrank_bot, add_zero]
  have hhalf : ∀ Q R : Submodule (ZMod 2) (X →₀ ZMod 2), R.map d ≤ Q →
      finrank (ZMod 2) (Q.map d) + finrank (ZMod 2) (R.map d) ≤ finrank (ZMod 2) Q := by
    intro Q R hRQ
    have h1 := LinearMap.finrank_range_add_finrank_ker (K := ZMod 2) (V := Q) (V₂ := X →₀ ZMod 2)
      (d ∘ₗ Q.subtype)
    rw [LinearMap.range_comp, Submodule.range_subtype,
      ← Submodule.finrank_map_subtype_eq Q] at h1
    have h2 : R.map d ≤ (LinearMap.ker (d ∘ₗ Q.subtype)).map Q.subtype := by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨⟨d v, hRQ ⟨v, hv, rfl⟩⟩, LinearMap.congr_fun hd v, rfl⟩
    have h3 := Submodule.finrank_mono h2
    omega
  have hp := hhalf P N hNP
  have hn := hhalf N P hPN
  have hcardP : finrank (ZMod 2) P = (Finset.univ.filter fun x => s x = 1).card := by
    rw [(supportedEquivFinsupp E).finrank_eq, finrank_finsupp_self, Fintype.card_subtype]
    rfl
  have hcardN : finrank (ZMod 2) N = (Finset.univ.filter fun x => ¬ s x = 1).card := by
    rw [(supportedEquivFinsupp Eᶜ).finrank_eq, finrank_finsupp_self, Fintype.card_subtype]
    rfl
  have hH : finrank (ZMod 2) (HeegaardFloer.differentialHomology d) +
      finrank (ZMod 2) (LinearMap.range d) = finrank (ZMod 2) (LinearMap.ker d) := by
    rw [← (Submodule.comapSubtypeEquivOfLe (LinearMap.range_le_ker_iff.2 hd)).finrank_eq]
    exact Submodule.finrank_quotient_add_finrank _
  have htot := LinearMap.finrank_range_add_finrank_ker d
  rw [finrank_finsupp_self, ← Finset.card_univ,
    ← Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset X)) (fun x => s x = 1)]
    at htot
  refine ⟨finrank (ZMod 2) P - finrank (ZMod 2) (LinearMap.range d),
    finrank (ZMod 2) N - finrank (ZMod 2) (LinearMap.range d), by omega, ?_⟩
  have hsum : ∑ x, (s x : ℤ) = ((Finset.univ.filter fun x => s x = 1).card : ℤ) -
      (Finset.univ.filter fun x => ¬ s x = 1).card := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ fun x => s x = 1,
      Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2],
      Finset.sum_congr (s₂ := Finset.univ.filter fun x => ¬ s x = 1) rfl
        fun x hx => by rw [hneg x (Finset.mem_filter.1 hx).2]]
    simp
    ring
  omega

/-- The signed count of the generators is at most the rank of the homology in absolute value. -/
theorem abs_sum_sign_le_finrank (hd : d ∘ₗ d = 0)
    (hs : ∀ x y, d (single x 1) y ≠ 0 → s y ≠ s x) :
    |∑ x, (s x : ℤ)| ≤ (finrank (ZMod 2) (HeegaardFloer.differentialHomology d) : ℤ) := by
  obtain ⟨a, b, hab, hsum⟩ := exists_rank_split hd hs
  rw [hsum, hab, abs_le]
  omega

/-- The rank of the homology and the signed count of the generators have the same parity. -/
theorem two_dvd_finrank_sub_sum_sign (hd : d ∘ₗ d = 0)
    (hs : ∀ x y, d (single x 1) y ≠ 0 → s y ≠ s x) :
    (2 : ℤ) ∣ (finrank (ZMod 2) (HeegaardFloer.differentialHomology d) : ℤ) - ∑ x, (s x : ℤ) := by
  obtain ⟨a, b, hab, hsum⟩ := exists_rank_split hd hs
  exact ⟨b, by rw [hsum, hab]; push_cast; ring⟩

end FloerAnalysis
