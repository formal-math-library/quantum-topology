/-
The dihedral type against the other types without positive excess.
-/
import Canon.Bridge.Proofs.Montesinos.Classification.Positive
import Canon.Bridge.Proofs.Montesinos.Small.Bracket
import Canon.Bridge.Proofs.Montesinos.Small.Types
import Mathlib.GroupTheory.Commutator.Basic

/-!
# The dihedral type is apart

The group of a row of the type `(2, 2, n)` is metabelian and has at most eight homomorphisms into
the group of two elements.  The groups of the polyhedral types and of `(2, 3, 6)`, `(3, 3, 3)`,
`(2, 4, 4)` map onto groups of permutations that are not metabelian, and that of `(2, 2, 2, 2)`
has sixteen homomorphisms into the group of two elements.  So a row of the type `(2, 2, n)` is
equivalent to no row of another small type.

## Main results

* `Montesinos.commutator_commutator_dihedral`
* `Montesinos.exists_eq_dihedral_of_reidemeisterEquiv`
-/

noncomputable section

open Diagram (RowGroup)
open Diagram.RowGroup (top twist top_mul_self)
open Canon.RowBracket (rowCode montesinosRow)
open scoped commutatorElement

namespace Montesinos

/-- Commuting generators commute everywhere. -/
theorem commute_of_generators {G : Type} [Group G] {c : List (ℤ × ℤ)} (m : RowGroup c →* G)
    (htt : ∀ i j, Commute (m (top i)) (m (top j))) (hth : ∀ i, Commute (m (top i)) (m (twist c)))
    (x y : RowGroup c) : Commute (m x) (m y) := by
  have key : ∀ z : G, (∀ i, Commute z (m (top i))) → Commute z (m (twist c)) →
      ∀ y, Commute z (m y) := fun z h1 h2 y => by
    have hS : (Subgroup.centralizer {z}).comap m = ⊤ := Diagram.RowGroup.eq_top_of_mem
      (fun i => Subgroup.mem_centralizer_singleton_iff.2 (h1 i).symm.eq)
      (Subgroup.mem_centralizer_singleton_iff.2 h2.symm.eq)
    exact (Subgroup.mem_centralizer_singleton_iff.1 (hS ▸ Subgroup.mem_top y :
      y ∈ (Subgroup.centralizer {z}).comap m)).symm
  exact key _ (fun i => (key _ (fun j => htt i j) (hth i) x).symm)
    (key _ (fun j => (hth j).symm) (Commute.refl _) x).symm y

/-- A representation of a row from the images of the cuts, the twist going to `1`. -/
theorem exists_hom_of_cycle {G : Type} [Group G] (e : ℤ) {r : List ℚ} (g : ℕ → G)
    (hg : ∀ i ≤ r.length, g i * g i = 1) (hband : g r.length = g 0)
    (hrel : ∀ i (hi : i < r.length), (g i * g (i + 1)) ^ r[i].den = 1) :
    ∃ ρ : RowGroup (rowValues e r) →* G, ∀ j, ρ (top j) = g j := by
  obtain ⟨ρ, hρ, -⟩ := Diagram.RowGroup.exists_hom (c := rowValues e r) (fun j => g j) 1
    (fun j => hg _ (Nat.lt_succ_iff.1 (j.2.trans_eq (length_rowValues e r))))
    (fun j => by simpa using hg _ (Nat.lt_succ_iff.1 (j.2.trans_eq (length_rowValues e r))))
    fun j => by
      obtain ⟨j, hj⟩ := j
      have hj' : j < r.length + 1 := by simpa using hj
      rw [one_zpow, Fin.getElem_fin, Diagram.rowSucc]
      simp only [length_rowValues]
      rcases (Nat.lt_succ_iff.1 hj').lt_or_eq with h | h
      · rw [getElem_rowValues h, Nat.mod_eq_of_lt (by omega), zpow_natCast]
        exact hrel j h
      · subst h
        rw [getElem_rowValues_last, Nat.mod_self, zpow_one, hband]
        exact hg 0 (Nat.zero_le _)
  exact ⟨ρ, hρ⟩

/-- A representation onto a group that is not metabelian shows that the row group is not. -/
theorem exists_commutator_ne_one_of_cycle {G : Type} [Group G] (e : ℤ) {r : List ℚ}
    (hlen : r.length = 3) (g : ℕ → G) (hg : ∀ i ≤ 3, g i * g i = 1) (hband : g 3 = g 0)
    (hrel : ∀ i (hi : i < r.length), (g i * g (i + 1)) ^ r[i].den = 1)
    (hne : ⁅⁅g 0, g 1⁆, ⁅g 1, g 2⁆⁆ ≠ 1 ∨ ⁅⁅g 1, g 2⁆, ⁅g 2, g 0⁆⁆ ≠ 1) :
    ∃ a b c d : RowGroup (rowValues e r), ⁅⁅a, b⁆, ⁅c, d⁆⁆ ≠ 1 := by
  obtain ⟨ρ, hρ⟩ := exists_hom_of_cycle e g (fun i hi => hg i (hlen ▸ hi)) (by rw [hlen, hband])
    hrel
  let t : Fin 3 → RowGroup (rowValues e r) := fun i => top ⟨i, by simp; omega⟩
  have ht : ∀ i, ρ (t i) = g i := fun i => hρ _
  rcases hne with h | h
  · refine ⟨t 0, t 1, t 1, t 2, fun h' => h ?_⟩
    simpa [map_commutatorElement, ht] using congrArg ρ h'
  · refine ⟨t 1, t 2, t 2, t 0, fun h' => h ?_⟩
    simpa [map_commutatorElement, ht] using congrArg ρ h'

/-- The values of a dihedral row. -/
theorem rowValues_dihedral (e : ℤ) {n b : ℕ} (hn : 2 ≤ n) (hb : b.Coprime n) :
    rowValues e [1 / 2, 1 / 2, (b : ℚ) / n] = [(1, 2), (1, 2), ((b : ℤ), (n : ℤ)), (e, 1)] := by
  have hq : ((b : ℚ) / n).num = b ∧ (((b : ℚ) / n).den : ℤ) = n := by
    rw [show ((b : ℚ) / n) = ((b : ℤ) : ℚ) / ((n : ℤ) : ℚ) by simp]
    exact ⟨Rat.num_div_eq_of_coprime (by omega) hb, Rat.den_div_eq_of_coprime (by omega) hb⟩
  have h2 : (1 / 2 : ℚ).num = 1 ∧ (1 / 2 : ℚ).den = 2 := by norm_num
  simp only [rowValues, List.map_cons, List.map_nil, hq.1, hq.2, h2.1, h2.2, List.cons_append,
    List.nil_append, Nat.cast_ofNat]

/-- **The group of a dihedral row is metabelian**, and its tops are three, up to twists. -/
theorem commutator_commutator_dihedral {c : List (ℤ × ℤ)} {b n e : ℤ}
    (hc : c = [(1, 2), (1, 2), (b, n), (e, 1)]) :
    (∀ a₁ a₂ a₃ a₄ : RowGroup c, ⁅⁅a₁, a₂⁆, ⁅a₃, a₄⁆⁆ = 1) ∧
      ∀ f g : RowGroup c →* Multiplicative (ZMod 2),
        (∀ j : Fin c.length, (j : ℕ) < 3 → f (top j) = g (top j)) → f = g := by
  have hlen : c.length = 4 := by simp [hc]
  set t₀ : RowGroup c := top ⟨0, by omega⟩ with ht₀
  set t₁ : RowGroup c := top ⟨1, by omega⟩ with ht₁
  set t₂ : RowGroup c := top ⟨2, by omega⟩ with ht₂
  set t₃ : RowGroup c := top ⟨3, by omega⟩ with ht₃
  set h := twist c with hh
  have hs : ∀ i : Fin 3, ![t₀, t₁, t₂] i * ![t₀, t₁, t₂] i = 1 := fun i => by
    fin_cases i <;> exact top_mul_self _
  have hinv : ∀ j : Fin c.length, (top j)⁻¹ = top j := fun j =>
    inv_eq_of_mul_eq_one_right (top_mul_self j)
  have hflip : ∀ j : Fin c.length, top j * h * top j = h⁻¹ := fun j => by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [mul_assoc (top j * h)]
    exact Diagram.RowGroup.top_mul_twist_mul_self j
  have step : ∀ (i : ℕ) (hi : i < c.length) (k : ℕ) (hk : k < c.length), (i + 1) % 4 = k →
      (top ⟨i, hi⟩ * top ⟨k, hk⟩) ^ (c)[i].2 = h ^ (c)[i].1 := fun i hi k hk hik => by
    have e₁ := Diagram.RowGroup.top_mul_top_zpow (c := c) ⟨i, hi⟩
    rwa [show Diagram.rowSucc c ⟨i, hi⟩ = ⟨k, hk⟩ from Fin.ext (by
      simp only [Diagram.rowSucc, hlen, hik])] at e₁
  have h01 : t₀ * t₁ * (t₀ * t₁) = h := by
    have e₁ := step 0 (by omega) 1 (by omega) rfl
    simpa [List.getElem_of_eq hc, zpow_ofNat, pow_two] using e₁
  have h12 : t₁ * t₂ * (t₁ * t₂) = h := by
    have e₁ := step 1 (by omega) 2 (by omega) rfl
    simpa [List.getElem_of_eq hc, zpow_ofNat, pow_two] using e₁
  have h30 : t₃ = h ^ e * t₀ := by
    have e₁ := step 3 (by omega) 0 (by omega) rfl
    have e₂ : t₃ * t₀ = h ^ e := by simpa [List.getElem_of_eq hc] using e₁
    rw [← e₂, mul_assoc, top_mul_self, mul_one]
  have hcases : ∀ j : Fin c.length, top j = t₀ ∨ top j = t₁ ∨ top j = t₂ ∨ top j = t₃ := by
    intro j
    obtain ⟨j, hj⟩ := j
    have : j < 4 := hlen ▸ hj
    interval_cases j <;> simp [ht₀, ht₁, ht₂, ht₃]
  -- the abelian subgroup
  set u := t₀ * t₂ with hu
  set A := Subgroup.closure ({h, u} : Set (RowGroup c)) with hA
  have hAh : h ∈ A := Subgroup.subset_closure (by simp)
  have hAu : u ∈ A := Subgroup.subset_closure (by simp)
  have hmove : ∀ j : Fin c.length, top j * h = h⁻¹ * top j := fun j => by
    rw [← hflip j, mul_assoc, top_mul_self, mul_one]
  have hmove' : ∀ j : Fin c.length, top j * h⁻¹ = h * top j := fun j => by
    rw [← hflip j, ← mul_assoc, ← mul_assoc, top_mul_self, one_mul]
  have huh : u * h = h * u := by
    rw [hu, mul_assoc, ht₂, hmove, ← mul_assoc, ht₀, hmove', mul_assoc]
  have hconj : ∀ (j : Fin c.length), ∀ a ∈ A, top j * a * top j ∈ A := by
    intro j
    have hgen : top j * u * top j ∈ A := by
      have h0 : t₀ * u * t₀ = u⁻¹ := by
        rw [hu, mul_inv_rev, hinv, hinv, ← mul_assoc, top_mul_self, one_mul]
      rcases hcases j with e₁ | e₁ | e₁ | e₁ <;> rw [e₁]
      · exact h0 ▸ inv_mem hAu
      · have a10 : t₁ * t₀ = t₀ * h * t₁ := by
          calc t₁ * t₀ = t₀ * t₀ * (t₁ * t₀) := by rw [show t₀ * t₀ = 1 from hs 0, one_mul]
            _ = t₀ * (t₀ * t₁ * (t₀ * t₁)) * t₁⁻¹ := by group
            _ = _ := by rw [h01, hinv]
        have a21 : t₂ * t₁ = t₁ * h * t₂ := by
          calc t₂ * t₁ = t₁ * t₁ * (t₂ * t₁) := by rw [show t₁ * t₁ = 1 from hs 1, one_mul]
            _ = t₁ * (t₁ * t₂ * (t₁ * t₂)) * t₂⁻¹ := by group
            _ = _ := by rw [h12, hinv]
        have e₂ : t₁ * u * t₁ = (t₀ * h * t₀) * (t₀ * h * t₀) * u := by
          calc t₁ * u * t₁ = (t₁ * t₀) * (t₂ * t₁) := by rw [hu]; group
            _ = t₀ * h * (t₁ * t₁) * h * t₂ := by rw [a10, a21]; group
            _ = t₀ * h * (t₀ * t₀) * h * (t₀ * t₀) * t₂ := by
                simp only [top_mul_self, ht₀, ht₁, mul_one]
            _ = _ := by rw [hu]; group
        rw [e₂, hflip]
        exact mul_mem (mul_mem (inv_mem hAh) (inv_mem hAh)) hAu
      · rw [hu, show t₂ * (t₀ * t₂) * t₂ = (t₀ * t₂)⁻¹ by
          rw [mul_inv_rev, hinv, hinv, mul_assoc, mul_assoc, top_mul_self, mul_one]]
        exact inv_mem hAu
      · rw [h30]
        have e₂ : h ^ e * t₀ * u * (h ^ e * t₀) = h ^ e * u⁻¹ * (t₀ * h ^ e * t₀) := by
          rw [← h0]
          calc h ^ e * t₀ * u * (h ^ e * t₀)
              = h ^ e * (t₀ * u * t₀) * (t₀⁻¹ * h ^ e * t₀) := by group
            _ = _ := by rw [hinv]
        rw [e₂, show t₀ * h ^ e * t₀ = (t₀ * h * t₀⁻¹) ^ e by rw [conj_zpow, hinv], hinv, hflip]
        exact mul_mem (mul_mem (zpow_mem hAh e) (inv_mem hAu)) (zpow_mem (inv_mem hAh) e)
    intro a ha
    refine (Subgroup.closure_le (K := A.comap (MulAut.conj (top j)).toMonoidHom)).2 ?_ ha |>
      fun e₁ => by simpa [hinv] using e₁
    rintro x (rfl | rfl) <;> simp only [SetLike.mem_coe, Subgroup.mem_comap,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hinv]
    · exact hflip j ▸ inv_mem hAh
    · exact hgen
  have : A.Normal := by
    rw [← Subgroup.normalizer_eq_top_iff]
    refine Diagram.RowGroup.eq_top_of_mem (fun j => ?_) (Subgroup.le_normalizer hAh)
    rw [Subgroup.mem_normalizer_iff]
    intro y
    rw [hinv]
    refine ⟨hconj j y, fun hy => ?_⟩
    have := hconj j _ hy
    simpa [← mul_assoc, top_mul_self, mul_assoc _ (top j) (top j)] using this
  set m := QuotientGroup.mk' A with hm
  have hmh : m h = 1 := (QuotientGroup.eq_one_iff h).2 hAh
  have hm02 : m t₀ = m t₂ := by
    have e₁ : m t₀ * m t₂ = 1 := by rw [← map_mul]; exact (QuotientGroup.eq_one_iff u).2 hAu
    rw [eq_inv_of_mul_eq_one_left e₁, ← map_inv, hinv]
  have hcomm : ∀ x y, Commute (m x) (m y) := by
    refine commute_of_generators m (fun i j => ?_) fun i => by
      rw [← hh, hmh]
      exact Commute.one_right _
    have h3 : m t₃ = m t₀ := by rw [h30, map_mul, map_zpow, hmh, one_zpow, one_mul]
    have hgens : ∀ j, m (top j) = m t₀ ∨ m (top j) = m t₁ := fun j => by
      rcases hcases j with e₁ | e₁ | e₁ | e₁ <;> rw [e₁]
      exacts [.inl rfl, .inr rfl, .inl hm02.symm, .inl h3]
    have hp : Commute (m t₀) (m t₁) := by
      have e₁ : m (t₀ * t₁) * m (t₀ * t₁) = 1 := by rw [← map_mul, h01, hmh]
      have e₂ := eq_inv_of_mul_eq_one_left e₁
      rw [← map_inv, mul_inv_rev, hinv, hinv, map_mul, map_mul] at e₂
      exact e₂
    rcases hgens i with e₁ | e₁ <;> rcases hgens j with e₂ | e₂ <;>
      simp only [Commute, SemiconjBy, e₁, e₂]
    exacts [hp, hp.symm]
  have hder : ∀ x y : RowGroup c, ⁅x, y⁆ ∈ A := fun x y => (QuotientGroup.eq_one_iff _).1 (by
    show m ⁅x, y⁆ = 1
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_commute.2 (hcomm x y))
  refine ⟨fun a₁ a₂ a₃ a₄ => commutatorElement_eq_one_iff_commute.2 ?_, fun f g hfg => ?_⟩
  · have hAc : IsMulCommutative A := Subgroup.isMulCommutative_closure (by
      rintro x (rfl | rfl) y (rfl | rfl)
      exacts [rfl, huh.symm, huh, rfl])
    exact Subtype.ext_iff.1 (mul_comm' (⟨_, hder a₁ a₂⟩ : A) ⟨_, hder a₃ a₄⟩)
  · have hf : ∀ f : RowGroup c →* Multiplicative (ZMod 2), f h = 1 := fun f => by
      rw [← h01, map_mul]
      generalize f (t₀ * t₁) = z
      revert z
      decide
    refine Diagram.RowGroup.hom_ext (fun j => ?_) ((hf f).trans (hf g).symm)
    rcases lt_or_ge (j : ℕ) 3 with hj | hj
    · exact hfg j hj
    · have e₁ : top j = t₃ := by
        rw [show j = ⟨3, by omega⟩ from Fin.ext (by
          have : (j : ℕ) < 4 := j.2.trans_eq hlen
          simp only
          omega)]
      rw [e₁, h30, map_mul, map_mul, map_zpow, map_zpow, hf f, hf g]
      exact congrArg _ (hfg _ (by simp))

/-- A group of permutations that shows a row group of length three not metabelian. -/
theorem exists_commutator_ne_one_of_perm {k : ℕ} (e : ℤ) {r : List ℚ} (hlen : r.length = 3)
    (a b c : Equiv.Perm (Fin k)) (hinv : a * a = 1 ∧ b * b = 1 ∧ c * c = 1)
    (hden : ∀ d ∈ [((a * b), r[0].den), ((b * c), r[1].den), ((c * a), r[2].den)], d.1 ^ d.2 = 1)
    (hne : ⁅⁅a, b⁆, ⁅b, c⁆⁆ ≠ 1 ∨ ⁅⁅b, c⁆, ⁅c, a⁆⁆ ≠ 1) :
    ∃ w x y z : RowGroup (rowValues e r), ⁅⁅w, x⁆, ⁅y, z⁆⁆ ≠ 1 := by
  obtain ⟨ha, hb, hc⟩ := hinv
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hden
  obtain ⟨h0, h1, h2⟩ := hden
  refine exists_commutator_ne_one_of_cycle e hlen
    (fun i => if i = 1 then b else if i = 2 then c else a) (fun i hi => ?_) rfl (fun i hi => ?_) hne
  · interval_cases i <;> assumption
  · rw [hlen] at hi
    interval_cases i <;> assumption

/-- A small type is dihedral, or its group is not metabelian, or it has sixteen characters. -/
theorem exists_witness {r : List ℚ} (h : IsSmallType r) (e : ℤ) :
    (∃ n b : ℕ, 2 ≤ n ∧ 0 < b ∧ b < n ∧ b.Coprime n ∧ r = [1 / 2, 1 / 2, (b : ℚ) / n]) ∨
      (∃ w x y z : RowGroup (rowValues e r), ⁅⁅w, x⁆, ⁅y, z⁆⁆ ≠ 1) ∨
      ∃ hl : r.length = 4, ∀ v : Fin 4 → ZMod 2, ∃ f : RowGroup (rowValues e r) →*
        Multiplicative (ZMod 2), ∀ i : Fin 4,
          f (top ⟨i, by rw [length_rowValues]; omega⟩) = Multiplicative.ofAdd (v i) := by
  cases h with
  | dihedral hn hb hbn hcop => exact .inl ⟨_, _, hn, hb, hbn, hcop, rfl⟩
  | tetrahedral ha hb _ =>
    refine .inr (.inl (exists_commutator_ne_one_of_perm (k := 4) e rfl (Equiv.swap 2 3)
      (Equiv.swap 0 1) (Equiv.swap 1 2) (by decide +kernel) ?_
      (.inr (by decide +kernel))))
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num <;> decide +kernel
  | octahedral ha hb =>
    refine .inr (.inl (exists_commutator_ne_one_of_perm (k := 4) e rfl
      (Equiv.swap 0 1 * Equiv.swap 2 3) (Equiv.swap 2 3) (Equiv.swap 1 2)
      (by decide +kernel) ?_
      (.inr (by decide +kernel))))
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num <;> decide +kernel
  | icosahedral ha hb =>
    refine .inr (.inl (exists_commutator_ne_one_of_perm (k := 5) e rfl
      (Equiv.swap 1 2 * Equiv.swap 3 4) (Equiv.swap 1 3 * Equiv.swap 2 4)
      (Equiv.swap 0 1 * Equiv.swap 2 4) (by decide +kernel) ?_
      (.inr (by decide +kernel))))
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      norm_num <;> decide +kernel
  | hexagonal ha hb =>
    refine .inr (.inl (exists_commutator_ne_one_of_perm (k := 4) e rfl (Equiv.swap 2 3)
      (Equiv.swap 0 1) (Equiv.swap 1 2) (by decide +kernel) ?_
      (.inr (by decide +kernel))))
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num <;> decide +kernel
  | triangular ha hb hc _ _ =>
    refine .inr (.inl (exists_commutator_ne_one_of_perm (k := 4) e rfl (Equiv.swap 2 3)
      (Equiv.swap 1 2) (Equiv.swap 0 2) (by decide +kernel) ?_
      (.inl (by decide +kernel))))
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      norm_num <;> decide +kernel
  | square ha hb _ =>
    refine .inr (.inl (exists_commutator_ne_one_of_perm (k := 6) e rfl (Equiv.swap 4 5)
      (Equiv.swap 2 3) (Equiv.swap 0 2 * Equiv.swap 1 4 * Equiv.swap 3 5)
      (by decide +kernel) ?_
      (.inr (by decide +kernel))))
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num <;> decide +kernel
  | pillow =>
    refine .inr (.inr ⟨rfl, fun v => ?_⟩)
    obtain ⟨f, hf⟩ := exists_hom_of_cycle e (r := [1 / 2, 1 / 2, 1 / 2, 1 / 2])
      (fun i => Multiplicative.ofAdd (v (Fin.ofNat 4 i)))
      (fun i _ => by generalize v (Fin.ofNat 4 i) = z; revert z; decide) rfl
      (fun i hi => by
        generalize v (Fin.ofNat 4 i) = z, v (Fin.ofNat 4 (i + 1)) = w
        simp only [List.length_cons, List.length_nil] at hi
        interval_cases i <;> norm_num <;> revert z w <;> decide)
    exact ⟨f, fun i => (hf _).trans (congrArg (fun j => Multiplicative.ofAdd (v j))
      (Fin.ext (Nat.mod_eq_of_lt i.2)))⟩

/-- The denominators of a dihedral row. -/
theorem two_le_den_dihedral {n b : ℕ} (hn : 2 ≤ n) (hb : b.Coprime n) :
    ∀ x ∈ [1 / 2, 1 / 2, (b : ℚ) / n], 2 ≤ x.den := by
  have hq : (((b : ℚ) / n).den : ℤ) = n := by
    rw [show ((b : ℚ) / n) = ((b : ℤ) : ℚ) / ((n : ℤ) : ℚ) by simp]
    exact Rat.den_div_eq_of_coprime (by omega) hb
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨by norm_num, by norm_num, by omega⟩

/-- The denominators of the small types. -/
theorem IsSmallType.two_le_den {r : List ℚ} (h : IsSmallType r) : ∀ x ∈ r, 2 ≤ x.den := by
  cases h with
  | dihedral hn _ _ hcop => exact two_le_den_dihedral hn hcop
  | tetrahedral ha hb _ => rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
  | octahedral ha hb => rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
  | icosahedral ha hb =>
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> norm_num
  | hexagonal ha hb => rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
  | triangular ha hb hc _ _ =>
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> norm_num
  | square ha hb _ => rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
  | pillow => norm_num

/-- **A dihedral row is equivalent only to dihedral rows.** -/
theorem exists_eq_dihedral_of_reidemeisterEquiv {e e' : ℤ} {n b : ℕ} (hn : 2 ≤ n)
    (hb : b.Coprime n) {r' : List ℚ} (h' : IsSmallType r')
    (h : (rowCode (montesinosRow e [1 / 2, 1 / 2, (b : ℚ) / n])).numeratorClosure.ReidemeisterEquiv
      (rowCode (montesinosRow e' r')).numeratorClosure) :
    ∃ n' b' : ℕ, 2 ≤ n' ∧ 0 < b' ∧ b' < n' ∧ b'.Coprime n' ∧
      r' = [1 / 2, 1 / 2, (b' : ℚ) / n'] := by
  obtain h₁ | h₁ | h₁ := exists_witness h' e'
  · exact h₁
  all_goals exfalso
  all_goals
    have hden' := h'.two_le_den
  all_goals
    have hv := rowValues_dihedral e hn hb
    obtain ⟨hmet, hchar⟩ := commutator_commutator_dihedral hv
    have hden := two_le_den_dihedral hn hb
    have hne' : r' ≠ [] := fun e₁ => by subst e₁; cases h'
    obtain ⟨_, _, _, _, _, _, f, -⟩ := exists_isRowEquiv (by simp) hne' hden hden'
      (.trans _ _ _ (.rel _ _ (Or.inl (Canon.RowBracket.isIso_rowCode_montesinosRow e hden).symm))
        (.trans _ _ _ h
          (.rel _ _ (Or.inl (Canon.RowBracket.isIso_rowCode_montesinosRow e' hden')))))
  · obtain ⟨w, x, y, z, hne⟩ := h₁
    refine hne (f.injective ?_)
    rw [map_one, map_commutatorElement, map_commutatorElement, map_commutatorElement]
    exact hmet _ _ _ _
  · obtain ⟨hl, hchar'⟩ := h₁
    choose F hF using hchar'
    have hinj : Function.Injective fun v : Fin 4 → ZMod 2 => fun j : Fin 3 =>
        ((F v).comp f.symm.toMonoidHom) (top ⟨j, by simp; omega⟩) := fun v w hvw => by
      have e₁ : (F v).comp f.symm.toMonoidHom = (F w).comp f.symm.toMonoidHom :=
        hchar _ _ fun j hj => congrFun hvw ⟨j, hj⟩
      funext i
      refine Multiplicative.ofAdd.injective ?_
      rw [← hF v i, ← hF w i]
      simpa using DFunLike.congr_fun e₁ (f (top ⟨i, by rw [length_rowValues]; omega⟩))
    have := Fintype.card_le_of_injective _ hinj
    simp at this

end Montesinos

end
