import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded homology along surjective nilpotent operators

A graded complex `T` has an increasing family of subcomplexes `S j` and chain operators `∂ j` of
degree `-2`, with `∂ j` mapping `S (j + 1)` onto itself with kernel `S j`, as contraction with
polynomial variables does.  If `∂ j` is, on the homology of `S (j + 1)`, minus an operator with
vanishing `p`-th power, then each step keeps the homology bounded above: the bound grows by `2 p`.

* `DerivedGeometry.SurjectiveOperators.iterate_sub_mem`: the powers of the two operators agree.
* `DerivedGeometry.SurjectiveOperators.exists_primitive`: the bound.
-/

namespace DerivedGeometry.SurjectiveOperators

variable {T : Type*} [AddCommGroup T] {deg : ℤ → AddSubgroup T} {d : T →+ T}

/-- If `D + Φ` takes cycles of `U` to boundaries from `U`, so does `D^i - (-Φ)^i`. -/
theorem iterate_sub_mem {U : AddSubgroup T} {D Φ : T →+ T} (hDd : ∀ x, D (d x) = d (D x))
    (hΦd : ∀ x, Φ (d x) = d (Φ x)) (hD : ∀ n, ∀ x ∈ U ⊓ deg n, D x ∈ U ⊓ deg (n - 2))
    (hΦ : ∀ n, ∀ x ∈ U ⊓ deg n, Φ x ∈ U ⊓ deg (n - 2))
    (hsum : ∀ n, ∀ z ∈ U ⊓ deg n, d z = 0 → D z + Φ z ∈ (U ⊓ deg (n - 2 + 1)).map d)
    {n : ℤ} {z : T} (hz : z ∈ U ⊓ deg n) (hdz : d z = 0) (i : ℕ) :
    ((⇑Φ)^[i] z ∈ U ⊓ deg (n - 2 * i) ∧ d ((⇑Φ)^[i] z) = 0) ∧
      (⇑D)^[i] z - ((-1 : ℤ) ^ i) • (⇑Φ)^[i] z ∈ (U ⊓ deg (n - 2 * i + 1)).map d := by
  induction i with
  | zero => exact ⟨⟨by simpa using hz, by simpa using hdz⟩, by simp⟩
  | succ i ih =>
    obtain ⟨⟨hm, hd⟩, w, hw, hdw⟩ := ih
    have e : n - 2 * ((i + 1 : ℕ) : ℤ) = n - 2 * i - 2 := by push_cast; ring
    rw [e]
    refine ⟨⟨by rw [Function.iterate_succ_apply']; exact hΦ _ _ hm,
      by rw [Function.iterate_succ_apply', ← hΦd, hd, map_zero]⟩, ?_⟩
    have h₁ : D ((⇑D)^[i] z) - ((-1 : ℤ) ^ i) • D ((⇑Φ)^[i] z) ∈
        (U ⊓ deg (n - 2 * i - 2 + 1)).map d := by
      refine ⟨D w, ?_, ?_⟩
      · have := hD _ w hw
        rwa [show n - 2 * (i : ℤ) + 1 - 2 = n - 2 * i - 2 + 1 by ring] at this
      · rw [← hDd, hdw, map_sub, map_zsmul]
    have h₂ := AddSubgroup.zsmul_mem _ (hsum _ _ hm hd) ((-1 : ℤ) ^ i)
    have h := add_mem h₁ h₂
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have e' : D ((⇑D)^[i] z) - ((-1 : ℤ) ^ (i + 1)) • Φ ((⇑Φ)^[i] z) =
        D ((⇑D)^[i] z) - ((-1 : ℤ) ^ i) • D ((⇑Φ)^[i] z) +
          ((-1 : ℤ) ^ i) • (D ((⇑Φ)^[i] z) + Φ ((⇑Φ)^[i] z)) := by
      rw [pow_succ, mul_neg_one, neg_smul, smul_add]
      abel
    rwa [e']

variable {S : ℕ → AddSubgroup T} {D Φ : ℕ → T →+ T}

/-- **Boundedness.** If the homology of `S 0` vanishes above `c`, that of `S r` vanishes above
`c + 2 p r`. -/
theorem exists_primitive (hS : ∀ j, S j ≤ S (j + 1))
    (hDd : ∀ j x, D j (d x) = d (D j x)) (hΦd : ∀ j x, Φ j (d x) = d (Φ j x))
    (hD : ∀ j n, ∀ x ∈ S (j + 1) ⊓ deg n, D j x ∈ S (j + 1) ⊓ deg (n - 2))
    (hdS : ∀ j n, ∀ x ∈ S j ⊓ deg n, d x ∈ S j ⊓ deg (n - 1))
    (hker : ∀ j, ∀ x ∈ S (j + 1), D j x = 0 → x ∈ S j)
    (hsurj : ∀ j n, ∀ y ∈ S (j + 1) ⊓ deg n, ∃ x ∈ S (j + 1) ⊓ deg (n + 2), D j x = y)
    (hΦ : ∀ j n, ∀ x ∈ S (j + 1) ⊓ deg n, Φ j x ∈ S (j + 1) ⊓ deg (n - 2))
    (hsum : ∀ j n, ∀ z ∈ S (j + 1) ⊓ deg n, d z = 0 →
      D j z + Φ j z ∈ (S (j + 1) ⊓ deg (n - 2 + 1)).map d)
    (hdd : ∀ x, d (d x) = 0) {p : ℕ}
    (hnil : ∀ j n, ∀ z ∈ S (j + 1) ⊓ deg n, d z = 0 →
      (⇑(Φ j))^[p] z ∈ (S (j + 1) ⊓ deg (n - 2 * p + 1)).map d)
    {c : ℤ} (h0 : ∀ n, c < n → ∀ z ∈ S 0 ⊓ deg n, d z = 0 → z ∈ (S 0 ⊓ deg (n + 1)).map d)
    (r : ℕ) {n : ℤ} (hn : c + 2 * p * r < n) {z : T} (hz : z ∈ S r ⊓ deg n) (hdz : d z = 0) :
    z ∈ (S r ⊓ deg (n + 1)).map d := by
  induction r generalizing n z with
  | zero => exact h0 n (by simpa using hn) z hz hdz
  | succ r ih =>
    have hiter : ∀ i : ℕ, (⇑(D r))^[i] z ∈ S (r + 1) ⊓ deg (n - 2 * i) ∧
        d ((⇑(D r))^[i] z) = 0 := by
      intro i
      induction i with
      | zero => exact ⟨by simpa using hz, by simpa using hdz⟩
      | succ i ih =>
        rw [Function.iterate_succ_apply', show n - 2 * ((i + 1 : ℕ) : ℤ) = n - 2 * i - 2 by
          push_cast; ring]
        exact ⟨hD r _ _ ih.1, by rw [← hDd, ih.2, map_zero]⟩
    suffices key : ∀ i : ℕ, i ≤ p →
        (⇑(D r))^[p - i] z ∈ (S (r + 1) ⊓ deg (n - 2 * ((p - i : ℕ) : ℤ) + 1)).map d by
      simpa using key p le_rfl
    intro i hi
    induction i with
    | zero =>
      obtain ⟨-, h⟩ := iterate_sub_mem (hDd r) (hΦd r) (hD r) (hΦ r) (hsum r) hz hdz p
      have := add_mem h (AddSubgroup.zsmul_mem _ (hnil r n z hz hdz) ((-1 : ℤ) ^ p))
      simpa using this
    | succ i ihi =>
      obtain ⟨w, hw, hdw⟩ := ihi (by omega)
      set l := p - (i + 1) with hl
      have e : p - i = l + 1 := by omega
      rw [e] at hw hdw
      obtain ⟨w', hw', hDw'⟩ := hsurj r _ w hw
      obtain ⟨hzl, hdzl⟩ := hiter l
      rw [Function.iterate_succ_apply'] at hdw
      have hw₂ : w' ∈ S (r + 1) ⊓ deg (n - 2 * l + 1) := by
        rwa [show n - 2 * ((l + 1 : ℕ) : ℤ) + 1 + 2 = n - 2 * l + 1 by push_cast; ring] at hw'
      have hdeg : (⇑(D r))^[l] z - d w' ∈ S (r + 1) ⊓ deg (n - 2 * l) := by
        refine sub_mem hzl ?_
        have := hdS (r + 1) _ w' hw₂
        rwa [add_sub_cancel_right] at this
      have hmem : (⇑(D r))^[l] z - d w' ∈ S r ⊓ deg (n - 2 * l) :=
        AddSubgroup.mem_inf.2 ⟨hker r _ (AddSubgroup.mem_inf.1 hdeg).1
          (by rw [map_sub, hDd, hDw', hdw, sub_self]), (AddSubgroup.mem_inf.1 hdeg).2⟩
      have hlp : (l : ℤ) < p := by exact_mod_cast (show l < p by omega)
      obtain ⟨u, hu, hdu⟩ := ih (n := n - 2 * l) (by
        push_cast at hn
        linarith) hmem
        (by rw [map_sub, hdd, hdzl, sub_self])
      refine ⟨w' + u, add_mem hw₂ ?_, by rw [map_add, hdu, add_sub_cancel]⟩
      exact AddSubgroup.mem_inf.2 ⟨hS r (AddSubgroup.mem_inf.1 hu).1, (AddSubgroup.mem_inf.1 hu).2⟩

end DerivedGeometry.SurjectiveOperators
