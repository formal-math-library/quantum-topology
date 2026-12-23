/-
The stabiliser of the surface word has no homomorphism to the rationals.
-/
import Canon.Casson.Morita.Proofs.JohnsonKernel.Generation
import Canon.Casson.Morita.Proofs.JohnsonKernel.InnerPart
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.BlockTwist
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.GenusThree

/-!
# Additive functions on the stabiliser of the surface word

For genus at least two an additive rational function on the stabiliser of the surface word
vanishes.  In genus two the braid and chain relations kill it on the twists of the chain and on the
conjugation by the surface word; in higher genus the extension by one handle, the exchange, the
braid relation of a join and the lantern relation reduce to genus two.  On the automorphisms that
are inner on the closed surface such a function is given by a homomorphism of the free group that
is invariant under the stabiliser, so it vanishes as well.

## Main results

* `FiniteTypeFoundations.MoritaCore.eq_zero_of_map_mul`
-/

open scoped commutatorElement

noncomputable section

namespace FiniteTypeFoundations.MoritaCore

open Surface.Johnson (wordStabilizer genA genB)
open JohnsonKernel

variable {g n : ℕ}

/-- The table of a twist of a handle. -/
theorem represents_alpha (i : Fin g) : Represents (alpha i : Aut g) (tableA i true) := fun x => by
  rcases x with j | j <;> by_cases h : j = i <;>
    simp [alpha, tableA, letter, genA, genB, h] <;> rfl

/-- The values of the inverse twists of a handle on a generator. -/
theorem alpha_beta_inv_gen_of (i : Fin g) (x : Fin g ⊕ Fin g) :
    (alpha i : Aut g).symm (FreeGroup.of x) =
        (if x = .inr i then genB i * (genA i)⁻¹ else FreeGroup.of x) ∧
      (beta i : Aut g).symm (FreeGroup.of x) =
        (if x = .inl i then genA i * (genB i)⁻¹ else FreeGroup.of x) := by
  rcases x with j | j <;> rcases eq_or_ne j i with rfl | h
  · exact ⟨(alpha_beta_inv_gen j j).1, by simpa using (alpha_beta_inv_gen j j).2.2.1⟩
  · exact ⟨by simpa [genA] using (alpha_beta_inv_gen i j).1,
      by simpa [genA, h] using (alpha_beta_inv_gen i j).2.2.1⟩
  · exact ⟨by simpa using (alpha_beta_inv_gen j j).2.1, (alpha_beta_inv_gen j j).2.2.2⟩
  · exact ⟨by simpa [genB, h] using (alpha_beta_inv_gen i j).2.1,
      by simpa [genB] using (alpha_beta_inv_gen i j).2.2.2⟩

/-- The table of an inverse twist of a handle. -/
theorem represents_beta_inv (i : Fin g) :
    Represents ((beta i)⁻¹ : wordStabilizer g).1 (tableB i true) := fun x => by
  rw [InvMemClass.coe_inv, MulAut.inv_apply, (alpha_beta_inv_gen_of i x).2]
  rcases x with j | j <;> by_cases h : j = i <;> simp [tableB, letter, genA, genB, h] <;> rfl

/-- The table of an inverse twist along a join. -/
theorem represents_gamma_inv (k : Fin n) :
    Represents ((gamma k)⁻¹ : wordStabilizer (n + 1)).1 (tableQ k.castSucc k.succ true) :=
  fun x => by
    rw [InvMemClass.coe_inv, MulAut.inv_apply, gamma_inv_gen]
    rcases x with j | j <;> by_cases h : j = k.castSucc <;> by_cases h' : j = k.succ <;>
      simp [tableQ, bridgeWord, letter, joinImages, joinWord, h, h', genA, genB,
        (Fin.castSucc_lt_succ (i := k)).ne', (Fin.castSucc_lt_succ (i := k)).ne] <;> rfl

/-- The five twists of genus two: the chain of four and the twist along `a₁`. -/
def chainTwo : Fin 5 → wordStabilizer 2 :=
  ![alpha 1, alpha 0, (beta 0)⁻¹, (gamma 0)⁻¹, (beta 1)⁻¹]

/-- Their tables. -/
def chainTwoTable : Fin 5 → WordTable (Fin 2 ⊕ Fin 2) :=
  ![tableA 1 true, tableA 0 true, tableB 0 true, tableQ 0 1 true, tableB 1 true]

/-- The tables represent the five twists. -/
theorem represents_chainTwo (i : Fin 5) : Represents (chainTwo i : Aut 2) (chainTwoTable i) := by
  fin_cases i
  exacts [represents_alpha 1, represents_alpha 0, represents_beta_inv 0,
    represents_gamma_inv (n := 1) 0, represents_beta_inv 1]

/-- A product of the twists with the table of its letters. -/
theorem coe_prod_chainTwo (l : List (Fin 5)) :
    Represents ((l.map chainTwo).prod : wordStabilizer 2).1
      ((l.map chainTwoTable).foldl WordTable.comp WordTable.id) := by
  have h := represents_prod (fun i => (chainTwo i : Aut 2)) chainTwoTable represents_chainTwo l
  rwa [SubmonoidClass.coe_list_prod, List.map_map]

/-- Words in the twists with equal tables are equal. -/
theorem prod_chainTwo_eq {l r : List (Fin 5)}
    (h : ∀ a, FreeGroup.reduce ((l.map chainTwoTable).foldl WordTable.comp WordTable.id a) =
      FreeGroup.reduce ((r.map chainTwoTable).foldl WordTable.comp WordTable.id a)) :
    (l.map chainTwo).prod = (r.map chainTwo).prod :=
  Subtype.ext ((coe_prod_chainTwo l).ext (coe_prod_chainTwo r) h)

/-- The braid relations and the chain relation of genus two. -/
theorem chainTwo_relations :
    ([1, 2, 1].map chainTwo).prod = ([2, 1, 2].map chainTwo).prod ∧
    ([2, 3, 2].map chainTwo).prod = ([3, 2, 3].map chainTwo).prod ∧
    ([3, 4, 3].map chainTwo).prod = ([4, 3, 4].map chainTwo).prod ∧
    ([0, 4, 0].map chainTwo).prod = ([4, 0, 4].map chainTwo).prod ∧
    (([1, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 4, 3, 2, 1, 1, 2, 3, 4] : List (Fin 5)).map
        chainTwo).prod =
      (([0, 4, 3, 2, 1, 1, 2, 3, 4, 0] : List (Fin 5)).map chainTwo).prod :=
  ⟨prod_chainTwo_eq (by decide +kernel), prod_chainTwo_eq (by decide +kernel),
    prod_chainTwo_eq (by decide +kernel), prod_chainTwo_eq (by decide +kernel),
    prod_chainTwo_eq (by decide +kernel)⟩

/-- The tenth power of the chain of four is the inverse of the conjugation by the surface word. -/
theorem chainTwo_pow_ten : (((List.replicate 10 [1, 2, 3, 4]).flatten : List (Fin 5)).map
    chainTwo).prod = (relatorConj 2)⁻¹ := by
  have h : ∀ a, FreeGroup.mk ((((List.replicate 10 [1, 2, 3, 4]).flatten : List (Fin 5)).map
      chainTwoTable).foldl WordTable.comp WordTable.id a) =
        (relatorConj 2 : Aut 2)⁻¹ (FreeGroup.of a) := by
    decide +kernel
  refine Subtype.ext ((coe_prod_chainTwo _).ext (L' := fun a =>
    (((List.replicate 10 [1, 2, 3, 4]).flatten : List (Fin 5)).map chainTwoTable).foldl
      WordTable.comp WordTable.id a) (fun a => ?_) fun _ => rfl)
  exact (h a).symm

/-- The exchange carries the twists of the second handle to those of the first. -/
theorem exchange_mul_twist :
    exchange (0 : Fin (n + 1)) * alpha 1 = alpha 0 * exchange 0 ∧
      exchange (0 : Fin (n + 1)) * beta 1 = beta 0 * exchange 0 := by
  refine ⟨ext_gen (fun j => ?_) fun j => ?_, ext_gen (fun j => ?_) fun j => ?_⟩
  all_goals
    simp only [Subgroup.coe_mul, MulAut.mul_apply, alpha_beta_gen, apply_ite
      (exchange (0 : Fin (n + 1)) : Aut (n + 2)), map_mul]
  all_goals
    simp only [genA, genB, exchange_gen, exchangeImages, if_true, Sum.elim_inl, Sum.elim_inr,
      Fin.castSucc_zero, Fin.succ_zero_eq_one]
  all_goals
    rcases (by tauto : j = 0 ∨ j = 1 ∨ (j ≠ 0 ∧ j ≠ 1)) with rfl | rfl | ⟨h, h'⟩
  all_goals simp [alpha_beta_gen, commutatorElement_def, mul_assoc, *]

/-- The braid relation of the first join and the second handle. -/
theorem gamma_beta_braid :
    gamma (0 : Fin (n + 1)) * beta 1 * gamma 0 = beta 1 * gamma 0 * beta 1 := by
  refine ext_gen (fun j => ?_) fun j => ?_
  all_goals rcases (by tauto : j = 0 ∨ j = 1 ∨ (j ≠ 0 ∧ j ≠ 1)) with rfl | rfl | ⟨h, h'⟩
  all_goals
    simp [Subgroup.coe_mul, MulAut.mul_apply, genA, genB, gamma_gen, joinImages, joinWord,
      beta, *]
  all_goals group

/-- The extension by one handle moves the blocks by one. -/
theorem tail_blockTwist {p h : ℕ} (hph : p + h ≤ n) :
    tail n (blockTwist p h hph) = blockTwist (p + 1) h (by omega) := by
  have hW : blockWord (n + 1) (p + 1) h = FreeGroup.map (behind n) (blockWord n p h) := by
    induction h with
    | zero => simp [blockWord]
    | succ h ih =>
      rw [blockWord_add, blockWord_add, ih (by omega), map_mul, blockWord_one, blockWord_one]
      congr 1
      simp [handleWord, show p + h < n by omega,
        map_commutatorElement, genA, genB, behind, show p + 1 + h = p + h + 1 by omega]
  refine ext_gen (fun j => ?_) fun j => ?_ <;> induction j using Fin.cases with
  | zero =>
    simp only [tail_gen_zero]
    change _ = blockTwistAut (n + 1) (p + 1) h (FreeGroup.of _)
    simp [blockTwistAut_of, blockImages, handle, genA, genB]
  | succ j =>
    simp only [tail_gen_succ]
    change FreeGroup.map (behind n) (blockTwistAut n p h (FreeGroup.of _)) =
      blockTwistAut (n + 1) (p + 1) h (FreeGroup.of _)
    simp only [blockTwistAut_of, blockImages, handle, hW]
    by_cases hc : p ≤ (j : ℕ) ∧ (j : ℕ) < p + h <;>
      simp [hc, behind, Nat.add_right_comm p 1 h]

/-- An additive function vanishes at the unit and is odd. -/
theorem map_one_inv {G A : Type*} [Group G] [AddCommGroup A] {f : G → A}
    (hf : ∀ a b, f (a * b) = f a + f b) :
    f 1 = 0 ∧ (∀ a, f a⁻¹ = -f a) ∧ ∀ a b, f (a * b * a⁻¹) = f b := by
  have h1 : f 1 = 0 := by simpa using hf 1 1
  have hinv : ∀ a, f a⁻¹ = -f a := fun a => by
    have := hf a a⁻¹
    rw [mul_inv_cancel, h1] at this
    exact eq_neg_of_add_eq_zero_right this.symm
  exact ⟨h1, hinv, fun a b => by rw [hf, hf, hinv]; abel⟩

/-- The twist of the block of all the handles is the conjugation by the surface word. -/
theorem blockTwist_self (g : ℕ) : blockTwist 0 g (zero_add g).le = relatorConj g := by
  refine ext_gen (fun i => ?_) fun i => ?_ <;>
    change blockTwistAut g 0 g (FreeGroup.of _) = _
  all_goals rw [blockTwistAut_of, blockImages, blockWord_self,
    if_pos ⟨Nat.zero_le _, by simp [handle]⟩]
  all_goals rfl

/-- An additive function that vanishes on the twists of the handles and the joins and on the
conjugation by the surface word vanishes. -/
theorem eq_zero_of_twists {A : Type*} [AddCommGroup A] {f : wordStabilizer (n + 2) → A}
    (hf : ∀ a b, f (a * b) = f a + f b) (hα : ∀ i, f (alpha i) = 0) (hβ : ∀ i, f (beta i) = 0)
    (hγ : ∀ k : Fin (n + 1), f (gamma k) = 0) (hR : f (relatorConj (n + 2)) = 0) : f = 0 := by
  let φ : wordStabilizer (n + 2) →* Multiplicative A :=
    MonoidHom.mk' (fun a => Multiplicative.ofAdd (f a)) fun a b => by simp [hf]
  have hmem : ∀ a, a ∈ φ.ker ↔ f a = 0 := fun a => by simp [φ, MonoidHom.mem_ker]
  -- the words realised by elements where the function vanishes
  set W := realisedWords φ.ker
  have hstep : ∀ (β : wordStabilizer (n + 2)) (v : FreeGroup (Fin (n + 2) ⊕ Fin (n + 2))),
      v⁻¹ * (β : Aut (n + 2)) v ∈ W := fun β v => by
    obtain ⟨α, -, hα'⟩ : v ∈ realisedWords (⊤ : Subgroup (wordStabilizer (n + 2))) :=
      realisedWords_top (n + 1) ▸ trivial
    obtain ⟨-, hinv, hconj⟩ := map_one_inv hf
    refine ⟨α⁻¹ * (β * α * β⁻¹), (hmem _).2 (by rw [hf, hinv, hconj]; abel),
      realises_iff.2 fun z => ?_⟩
    have h1 : (QuotientGroup.mk (((β * α * β⁻¹ : wordStabilizer (n + 2)) : Aut (n + 2)) z) :
        _ ⧸ wordClosure (n + 2)) = QuotientGroup.mk
          ((β : Aut (n + 2)) v * z * ((β : Aut (n + 2)) v)⁻¹) := by
      simp only [Subgroup.coe_mul, InvMemClass.coe_inv, MulAut.mul_apply]
      rw [mk_apply_congr β (y := v * (β : Aut (n + 2))⁻¹ z * v⁻¹) (realises_iff.1 hα' _),
        map_mul, map_mul, map_inv, MulAut.apply_inv_self]
    have h2 := realises_iff.1 hα' ((α : Aut (n + 2))⁻¹ ((β : Aut (n + 2)) v * z *
      ((β : Aut (n + 2)) v)⁻¹))
    rw [MulAut.apply_inv_self] at h2
    have h3 : (QuotientGroup.mk (((α⁻¹ * (β * α * β⁻¹) : wordStabilizer (n + 2)) :
        Aut (n + 2)) z) : _ ⧸ wordClosure (n + 2)) = QuotientGroup.mk ((α : Aut (n + 2))⁻¹
          ((β : Aut (n + 2)) v * z * ((β : Aut (n + 2)) v)⁻¹)) := mk_apply_congr α⁻¹ h1
    rw [h3, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h2
    have h4 : (QuotientGroup.mk ((α : Aut (n + 2))⁻¹ ((β : Aut (n + 2)) v * z *
        ((β : Aut (n + 2)) v)⁻¹)) : _ ⧸ wordClosure (n + 2)) = (QuotientGroup.mk v)⁻¹ *
          (QuotientGroup.mk ((β : Aut (n + 2)) v) * QuotientGroup.mk z *
            (QuotientGroup.mk ((β : Aut (n + 2)) v))⁻¹) * QuotientGroup.mk v := by
      rw [h2]
      group
    rw [h4]
    group
  have hab : genA 0 ∈ W ∧ genB 0 ∈ W := by
    have ha := hstep (alpha 0) (genB 0)
    have hb := hstep (beta 0) (genA 0)
    rw [(alpha_beta_gen 0 0).2.1, if_pos rfl, inv_mul_cancel_left] at ha
    rw [(alpha_beta_gen 0 0).2.2.1, if_pos rfl, inv_mul_cancel_left] at hb
    exact ⟨ha, hb⟩
  have hW : W = ⊤ := by
    have hall : ∀ i, genA i ∈ W ∧ genB i ∈ W := fun i => by
      induction i using Fin.induction with
      | zero => exact hab
      | succ k ih =>
        rw [← (exchange_symm_gen k).1, ← (exchange_symm_gen k).2]
        exact ⟨apply_mem_realisedWords (exchange k)⁻¹ ih.1,
          apply_mem_realisedWords (exchange k)⁻¹ ih.2⟩
    rw [eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨i | i, rfl⟩
    exacts [(hall i).1, (hall i).2]
  have hW1 : alpha 1 * (beta 1)⁻¹ * (gamma 0)⁻¹ * (beta 0)⁻¹ ∈ φ.ker :=
    mul_mem (mul_mem (mul_mem ((hmem _).2 (hα 1)) (inv_mem ((hmem _).2 (hβ 1))))
      (inv_mem ((hmem _).2 (hγ 0)))) (inv_mem ((hmem _).2 (hβ 0)))
  have htop := eq_top_of_isChainAction (by omega) φ.ker (fun α ⟨w, hw⟩ => by
      obtain ⟨α', hα', hw'⟩ : w ∈ W := hW ▸ trivial
      have htriv : ∀ u, ((α'⁻¹ * α : wordStabilizer (n + 2)) : Aut (n + 2)) u * u⁻¹ ∈
          wordClosure (n + 2) := fun u => by
        have h := mk_apply_congr α'⁻¹ ((realises_iff.1 hw u).trans (realises_iff.1 hw' u).symm)
        rw [InvMemClass.coe_inv, MulAut.inv_apply_self] at h
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
          mul_inv_eq_one, Subgroup.coe_mul, InvMemClass.coe_inv, MulAut.mul_apply]
        exact h
      have h := Subgroup.zpowers_le.2 ((hmem _).2 hR)
        (mem_zpowers_relatorConj_of_trivial (by omega) _ htriv)
      simpa using mul_mem hα' h) (exists_chainLifts n) fun i _ => by
    unfold chainLift
    split_ifs
    exacts [mul_mem (mul_mem hW1 (inv_mem ((hmem _).2 (hα 0)))) (inv_mem hW1), (hmem _).2 (hβ _),
      (hmem _).2 (hγ _), inv_mem ((hmem _).2 (hα _))]
  exact funext fun a => (hmem a).1 (htop ▸ trivial)

/-- **An additive rational function on the stabiliser of the surface word vanishes** in genus at
least two. -/
theorem eq_zero_of_map_mul (hg : 2 ≤ g) {f : wordStabilizer g → ℚ}
    (hf : ∀ a b, f (a * b) = f a + f b) : f = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 2 := ⟨g - 2, by omega⟩
  induction n with
  | zero =>
    obtain ⟨h1, hinv, -⟩ := map_one_inv hf
    have hl : ∀ l : List (Fin 5), f (l.map chainTwo).prod = (l.map (f ∘ chainTwo)).sum := by
      intro l
      induction l with
      | nil => simpa using h1
      | cons i l ih => simp [hf, ih]
    obtain ⟨r1, r2, r3, r4, r5⟩ := chainTwo_relations
    have e1 := congrArg f r1
    have e2 := congrArg f r2
    have e3 := congrArg f r3
    have e4 := congrArg f r4
    have e5 := congrArg f r5
    have eR := congrArg f chainTwo_pow_ten
    simp only [hl] at e1 e2 e3 e4 e5 eR
    simp [chainTwo, hinv, List.replicate] at e1 e2 e3 e4 e5 eR
    exact eq_zero_of_twists (n := 0) hf
      (Fin.forall_fin_two.2 ⟨by linarith, by linarith⟩)
      (Fin.forall_fin_two.2 ⟨by linarith, by linarith⟩) (Fin.forall_fin_one.2 (by linarith))
      (by linarith)
  | succ n ih =>
    obtain ⟨h1, hinv, hconj⟩ := map_one_inv hf
    have htail : ∀ θ, f (tail (n + 2) θ) = 0 := fun θ => congrFun
      (ih (by omega) (f := fun α => f (tail (n + 2) α)) fun a b => by rw [map_mul, hf]) θ
    have hα1 : f (alpha (1 : Fin (n + 3))) = 0 := by
      rw [show (1 : Fin (n + 3)) = (0 : Fin (n + 2)).succ from rfl, ← (tail_alpha_beta _).1, htail]
    have hβ1 : f (beta (1 : Fin (n + 3))) = 0 := by
      rw [show (1 : Fin (n + 3)) = (0 : Fin (n + 2)).succ from rfl, ← (tail_alpha_beta _).2, htail]
    obtain ⟨eα, eβ⟩ := exchange_mul_twist (n := n + 1)
    have eα' := congrArg f eα
    have eβ' := congrArg f eβ
    have eγ := congrArg f (gamma_beta_braid (n := n + 1))
    rw [hf, hf, hα1] at eα'
    rw [hf, hf, hβ1] at eβ'
    simp only [hf, hβ1] at eγ
    -- the twists about the blocks that miss the first handle
    have hsmall : ∀ h, ∀ hh : 0 + h ≤ n + 3, h ≤ n + 2 → f (blockTwist 0 h hh) = 0 := by
      intro h hh h'
      obtain ⟨γ, e⟩ := isConj_blockTwist (g := n + 3) (p := 0) (h := h) (by omega)
      rw [← e, hconj, ← tail_blockTwist (p := 0) (by omega), htail]
    have hat : ∀ p h, ∀ hph : p + h ≤ n + 3, f (blockTwist p h hph) =
        f (blockTwist 0 h (by omega)) := by
      intro p
      induction p with
      | zero => exact fun h hph => rfl
      | succ p ihp =>
        intro h hph
        obtain ⟨γ, e⟩ := isConj_blockTwist (g := n + 3) hph
        rw [← hconj γ, e, ihp]
    obtain ⟨β, e⟩ := blockTwist_lantern (g := n + 3) (m := n + 1) le_rfl
    have e' := congrArg f e
    simp only [hf, hinv, hat (n + 1), hat (n + 1 + 1)] at e'
    have s1 := hsmall 1 (by omega) (by omega)
    have s2 := hsmall 2 (by omega) (by omega)
    have s3 := hsmall (n + 1) (by omega) (by omega)
    have s4 := hsmall (n + 1 + 1) (by omega) (by omega)
    rw [s1, s2, s3, s4] at e'
    have hα0 : f (alpha (0 : Fin (n + 3))) = 0 := by linarith
    have hβ0 : f (beta (0 : Fin (n + 3))) = 0 := by linarith
    refine eq_zero_of_twists hf (fun i => ?_) (fun i => ?_) (fun k => ?_) ?_
    · induction i using Fin.cases with
      | zero => exact hα0
      | succ i => rw [← (tail_alpha_beta i).1, htail]
    · induction i using Fin.cases with
      | zero => exact hβ0
      | succ i => rw [← (tail_alpha_beta i).2, htail]
    · induction k using Fin.cases with
      | zero => linarith
      | succ k => rw [← tail_gamma k, htail]
    rw [← blockTwist_self]
    linarith

end FiniteTypeFoundations.MoritaCore
