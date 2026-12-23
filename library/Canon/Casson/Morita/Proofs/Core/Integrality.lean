/-
The stabiliser of the surface word is perfect from genus three on, and the core is integral.
-/
import Canon.Casson.Morita.Proofs.Core.BorderedCore
import Canon.Casson.Morita.Proofs.Core.Homomorphisms
import Canon.Casson.Morita.Proofs.Core.Values
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Integral values of the core

An additive function on the stabiliser of the surface word of genus at least three to any abelian
group vanishes: in genus three the chain and lantern relations kill the chain, and a further
handle is killed by the lantern relation.  A function of the core is additive modulo the integers,
so it takes integral values, in genus two as the restriction of a function of greater genus.

## Main results

* `FiniteTypeFoundations.MoritaCore.eq_zero_of_map_mul_of_three_le`
* `FiniteTypeFoundations.MoritaCore.IsCoreFun.exists_int`
-/

open Surface.Wajnryb (lanternWord)

noncomputable section

namespace FiniteTypeFoundations.MoritaCore

open Surface.Johnson (wordStabilizer)
open JohnsonKernel

variable {g : ℕ}

/-- The chain in the twists of the handles and the joins. -/
theorem chain_eq_twist :
    chain 0 = alpha 1 ∧ chain 1 = alpha 0 ∧ chain 2 = (beta 0)⁻¹ ∧ chain 3 = (gamma 0)⁻¹ ∧
      chain 4 = (beta 1)⁻¹ ∧ chain 5 = (gamma 1)⁻¹ ∧ chain 6 = (beta 2)⁻¹ := by
  have h : ∀ (i : Fin 7) (x : wordStabilizer 3) {L : WordTable (Fin 3 ⊕ Fin 3)},
      Represents (x : Aut 3) L → (∀ a, FreeGroup.reduce (chainTable i true a) =
        FreeGroup.reduce (L a)) → chain i = x := fun i x L hx he => by
    refine Subtype.ext ?_
    simp only [chain, dif_pos i.isLt]
    exact (represents_chainAut i).ext hx he
  exact ⟨h 0 _ (represents_alpha 1) fun _ => rfl, h 1 _ (represents_alpha 0) fun _ => rfl,
    h 2 _ (represents_beta_inv 0) fun _ => rfl, h 3 _ (represents_gamma_inv 0) fun _ => rfl,
    h 4 _ (represents_beta_inv 1) fun _ => rfl, h 5 _ (represents_gamma_inv 1) fun _ => rfl,
    h 6 _ (represents_beta_inv 2) fun _ => rfl⟩

/-- **The stabiliser of the surface word is perfect from genus three on.** -/
theorem eq_zero_of_map_mul_of_three_le (hg : 3 ≤ g) {A : Type*} [AddCommGroup A]
    {f : wordStabilizer g → A} (hf : ∀ a b, f (a * b) = f a + f b) : f = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 3 := ⟨g - 3, by omega⟩
  induction n with
  | zero =>
    obtain ⟨h1, hinv, hconj⟩ := map_one_inv hf
    have hbr : ∀ {a b}, a * b * a = b * a * b → f a = f b := fun {a b} h => by
      have e := congrArg f h
      simp only [hf] at e
      linear_combination (norm := abel) e
    have b1 := fun i h₁ h₂ => hbr (chain_braid.1 i h₁ h₂)
    have hall : ∀ i ≤ 6, f (chain i) = f (chain 1) := fun i hi => by
      have e1 := b1 1 le_rfl (by omega)
      have e2 := b1 2 (by omega) (by omega)
      have e3 := b1 3 (by omega) (by omega)
      have e4 := b1 4 (by omega) (by omega)
      have e5 := b1 5 (by omega) le_rfl
      have e0 := hbr chain_braid.2
      interval_cases i
      exacts [e0.trans (e3.symm.trans (e2.symm.trans e1.symm)), rfl, e1.symm,
        e2.symm.trans e1.symm, e3.symm.trans (e2.symm.trans e1.symm),
        e4.symm.trans (e3.symm.trans (e2.symm.trans e1.symm)),
        e5.symm.trans (e4.symm.trans (e3.symm.trans (e2.symm.trans e1.symm)))]
    have hL : ∀ j, f (lanternWord chain j) = f (chain 1) := fun j => by
      rw [← hall 0 (by omega)]
      fin_cases j <;> exact hconj _ _
    have hx : f (chain 1) = 0 := by
      have e := congrArg f chain_lantern
      simp only [hf, hL, hall 0 (by omega), hall 3 (by omega), hall 5 (by omega)] at e
      linear_combination (norm := abel) -(1 : ℤ) • e
    obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := chain_eq_twist
    have hz : ∀ i ≤ 6, f (chain i) = 0 := fun i hi => (hall i hi).trans hx
    have hβ : ∀ i, f (beta i : wordStabilizer 3) = 0 := Fin.forall_fin_succ.2
      ⟨neg_eq_zero.1 (by rw [← hinv, ← c2, hz 2 (by omega)]), Fin.forall_fin_two.2
        ⟨neg_eq_zero.1 (by rw [← hinv]; exact c4 ▸ hz 4 (by omega)),
          neg_eq_zero.1 (by rw [← hinv]; exact c6 ▸ hz 6 (by omega))⟩⟩
    have hγ : ∀ k, f (gamma k : wordStabilizer 3) = 0 := Fin.forall_fin_two.2
      ⟨neg_eq_zero.1 (by rw [← hinv, ← c3, hz 3 (by omega)]),
        neg_eq_zero.1 (by rw [← hinv, ← c5, hz 5 (by omega)])⟩
    have hα1 : f (alpha (1 : Fin 3)) = 0 := c0 ▸ hz 0 (by omega)
    have hα2 : f (alpha (2 : Fin 3)) = 0 := by
      have e := congrArg (tail 2) (exchange_mul_twist (n := 0)).1
      rw [map_mul, map_mul, (tail_alpha_beta _).1, (tail_alpha_beta _).1] at e
      have e' := congrArg f e
      rw [hf, hf, show ((0 : Fin 2).succ : Fin 3) = 1 from rfl, hα1] at e'
      show f (alpha ((1 : Fin 2).succ)) = 0
      linear_combination (norm := abel) e'
    -- the twists of the first handles are words in the chain
    have hlist : ∀ l : List (Fin 7), f (l.map fun i : Fin 7 => chain i).prod = 0 := fun l => by
      induction l with
      | nil => simpa using h1
      | cons i l ih =>
        rw [List.map_cons, List.prod_cons, hf, ih, hz i (by omega), add_zero]
    have ht : f (blockTwist 0 1 (by omega) : wordStabilizer 3) = 0 ∧
        f (blockTwist 0 2 (by omega) : wordStabilizer 3) = 0 := by
      obtain ⟨e1, e2⟩ := chain_handleTwist
      exact ⟨neg_eq_zero.1 (by rw [← hinv, ← handleTwist_eq_blockTwist 1 2, ← e1]; exact hlist _),
        neg_eq_zero.1 (by rw [← hinv, ← handleTwist_eq_blockTwist 2 1, ← e2]; exact hlist _)⟩
    refine eq_zero_of_twists hf (Fin.forall_fin_succ.2 ⟨c1 ▸ hz 1 (by omega),
      Fin.forall_fin_two.2 ⟨hα1, hα2⟩⟩) hβ hγ ?_
    have hat : ∀ p h, ∀ hph : p + h ≤ 3, f (blockTwist p h hph) =
        f (blockTwist 0 h (by omega)) := by
      intro p
      induction p with
      | zero => exact fun h hph => rfl
      | succ p ihp =>
        intro h hph
        obtain ⟨γ, e⟩ := isConj_blockTwist (g := 3) hph
        rw [← hconj γ, e, ihp]
    obtain ⟨β, e⟩ := blockTwist_lantern (g := 3) (m := 1) le_rfl
    have e' := congrArg f e
    simp only [hf, hinv, hat 1, hat (1 + 1), ht.1, ht.2] at e'
    rw [← blockTwist_self]
    linear_combination (norm := abel) e'
  | succ n ih =>
    obtain ⟨h1, hinv, hconj⟩ := map_one_inv hf
    have htail : ∀ θ, f (tail (n + 3) θ) = 0 := fun θ => congrFun
      (ih (by omega) (f := fun α => f (tail (n + 3) α)) fun a b => by rw [map_mul, hf]) θ
    have hα1 : f (alpha (1 : Fin (n + 4))) = 0 := by
      rw [show (1 : Fin (n + 4)) = (0 : Fin (n + 3)).succ from rfl, ← (tail_alpha_beta _).1, htail]
    have hβ1 : f (beta (1 : Fin (n + 4))) = 0 := by
      rw [show (1 : Fin (n + 4)) = (0 : Fin (n + 3)).succ from rfl, ← (tail_alpha_beta _).2, htail]
    obtain ⟨eα, eβ⟩ := exchange_mul_twist (n := n + 2)
    have eα' := congrArg f eα
    have eβ' := congrArg f eβ
    have eγ := congrArg f (gamma_beta_braid (n := n + 2))
    rw [hf, hf, hα1] at eα'
    rw [hf, hf, hβ1] at eβ'
    simp only [hf, hβ1] at eγ
    have hγ0 : f (gamma (0 : Fin (n + 3))) = 0 := by linear_combination (norm := abel) eγ
    -- the twist of all the handles
    have hsmall : ∀ h, ∀ hh : 0 + h ≤ n + 4, h ≤ n + 3 → f (blockTwist 0 h hh) = 0 := by
      intro h hh h'
      obtain ⟨γ, e⟩ := isConj_blockTwist (g := n + 4) (p := 0) (h := h) (by omega)
      rw [← e, hconj, ← tail_blockTwist (p := 0) (by omega), htail]
    have hat : ∀ p h, ∀ hph : p + h ≤ n + 4, f (blockTwist p h hph) =
        f (blockTwist 0 h (by omega)) := by
      intro p
      induction p with
      | zero => exact fun h hph => rfl
      | succ p ihp =>
        intro h hph
        obtain ⟨γ, e⟩ := isConj_blockTwist (g := n + 4) hph
        rw [← hconj γ, e, ihp]
    obtain ⟨β, e⟩ := blockTwist_lantern (g := n + 4) (m := n + 2) le_rfl
    have e' := congrArg f e
    simp only [hf, hinv, hat (n + 2), hat (n + 2 + 1)] at e'
    rw [hsmall 1 (by omega) (by omega), hsmall 2 (by omega) (by omega),
      hsmall (n + 2) (by omega) (by omega), hsmall (n + 2 + 1) (by omega) (by omega)] at e'
    refine eq_zero_of_twists hf (fun i => ?_) (fun i => ?_) (fun k => ?_) ?_
    · induction i using Fin.cases with
      | zero => linear_combination (norm := abel) -(1 : ℤ) • eα'
      | succ i => rw [← (tail_alpha_beta i).1, htail]
    · induction i using Fin.cases with
      | zero => linear_combination (norm := abel) -(1 : ℤ) • eβ'
      | succ i => rw [← (tail_alpha_beta i).2, htail]
    · induction k using Fin.cases with
      | zero => exact hγ0
      | succ k => rw [← tail_gamma k, htail]
    rw [← blockTwist_self]
    linear_combination (norm := abel) e'

/-- **The core has integral values.** -/
theorem IsCoreFun.exists_int (hg : 2 ≤ g) {d : wordStabilizer g → ℚ} (hd : IsCoreFun 3 d)
    (a : wordStabilizer g) : ∃ m : ℤ, d a = m := by
  obtain ⟨d', hd'⟩ := exists_isCoreFun (g + 3)
  suffices h : ∀ b, ∃ m : ℤ, d' b = m by
    rw [← hd.unique hg hd'.comp_addHandles]
    exact h _
  intro b
  let f : wordStabilizer (g + 3) → AddCircle (1 : ℚ) := fun x => (d' x : AddCircle (1 : ℚ))
  have hf : ∀ x y, f (x * y) = f x + f y := fun x y => by
    refine eq_of_sub_eq_zero ?_
    show ((d' (x * y) : ℚ) : AddCircle (1 : ℚ)) -
      ((d' x : AddCircle (1 : ℚ)) + (d' y : AddCircle (1 : ℚ))) = 0
    rw [← AddCircle.coe_add, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    refine ⟨-(pairCocycle x y + 3 * sigma x y), ?_⟩
    rw [zsmul_one]
    push_cast
    linarith [hd' x y]
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff 1).1
    (congrFun (eq_zero_of_map_mul_of_three_le (by omega) hf) b)
  exact ⟨m, by simpa using hm.symm⟩

end FiniteTypeFoundations.MoritaCore
