/-
The inclusion of the retract of the cyclic closed third move is a homotopy equivalence.
-/
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveSplit
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveWitness
import Canon.Lemmas.ClarkMorrisonWalker.EntryHomotopy

/-!
# Simplifying the cyclic closed third move

Cancelling the small circle against the states before and after it gives a chain map homotopic to
the identity that goes through the inclusion of the retract and fixes it.

## Main results

* `ClarkMorrisonWalker.CyclicClosure.exists_simplification`.
-/

noncomputable section

namespace ClarkMorrisonWalker.CyclicClosure

open BarNatan CategoryTheory Sum Diagram Diagram.PD

set_option synthInstance.maxSize 32768

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The contraction of the cancelled states. -/
def contractEntry : ∀ i k : Fin 8,
    stateObject R ω frame₀ (num₀ i) ⟶ stateObject R ω frame₀ (num₀ k)
  | 1, 0 => ((ω⁻¹ : Rˣ) : R) • capHom
  | 2, 1 => ((ω⁻¹ : Rˣ) : R) • highCirc
  | _, _ => 0

/-- The contraction only joins the circle to the state before it and the state after it to the
circle. -/
theorem contractEntry_eq_zero {i k : Fin 8} (h : ¬ (i = 1 ∧ k = 0 ∨ i = 2 ∧ k = 1)) :
    (contractEntry i k : stateObject R ω frame₀ _ ⟶ _) = 0 := by
  fin_cases i <;> fin_cases k <;> first | rfl | exact absurd h (by decide)

/-- The identity between numbered states. -/
def idEntry (i k : Fin 8) : stateObject R ω frame₀ (num₀ i) ⟶ stateObject R ω frame₀ (num₀ k) :=
  if h : i = k then eqToHom (congrArg (fun j => stateObject R ω frame₀ (num₀ j)) h) else 0

/-- The identity less the composites of the contraction with the differential. -/
def simplifyEntry (i k : Fin 8) :
    stateObject R ω frame₀ (num₀ i) ⟶ stateObject R ω frame₀ (num₀ k) :=
  idEntry i k - (∑ t, diff₀ i t ≫ contractEntry t k + ∑ t, contractEntry i t ≫ diff₀ t k)

/-- Without an edge there is no differential. -/
theorem diff₀_eq_zero {i k : Fin 8} (h : isEdge i k = false) :
    (diff₀ i k : stateObject R ω frame₀ _ ⟶ _) = 0 := by
  rw [diff₀, h, if_neg Bool.false_ne_true]

/-- An edge without sign is its saddle. -/
theorem diff₀_eq_saddle {i k : Fin 8} (h : isEdge i k = true)
    (hs : negEdges.contains (i, k) = false) :
    (diff₀ i k : stateObject R ω frame₀ _ ⟶ _) = sad₀ (num₀ i) (num₀ k) := by
  rw [diff₀, if_pos h, edgeSign, hs, if_neg Bool.false_ne_true]
  exact one_smul _ _

/-- The composites with the differential before the contraction, into the state before the
circle. -/
theorem sum_contract_low (i : Fin 8) :
    ∑ t, diff₀ i t ≫ contractEntry t 0 =
      (diff₀ i 1 : stateObject R ω frame₀ _ ⟶ _) ≫ (((ω⁻¹ : Rˣ) : R) • capHom) :=
  (Finset.sum_eq_single (1 : Fin 8) (fun t _ ht => by
    rw [contractEntry_eq_zero (by revert ht t; decide), Limits.comp_zero]) (by simp)).trans rfl

/-- The composites with the differential before the contraction, into the circle. -/
theorem sum_contract_circle (i : Fin 8) :
    ∑ t, diff₀ i t ≫ contractEntry t 1 =
      (diff₀ i 2 : stateObject R ω frame₀ _ ⟶ _) ≫ (((ω⁻¹ : Rˣ) : R) • highCirc) :=
  (Finset.sum_eq_single (2 : Fin 8) (fun t _ ht => by
    rw [contractEntry_eq_zero (by revert ht t; decide), Limits.comp_zero]) (by simp)).trans rfl

/-- The composites with the differential before the contraction, into any other state. -/
theorem sum_contract_other (i k : Fin 8) (h₀ : k ≠ 0) (h₁ : k ≠ 1) :
    ∑ t, diff₀ i t ≫ contractEntry t k = (0 : stateObject R ω frame₀ _ ⟶ _) :=
  Finset.sum_eq_zero fun t _ => by
    rw [contractEntry_eq_zero (fun h => h.elim (fun e => h₀ e.2) fun e => h₁ e.2),
      Limits.comp_zero]

/-- The composites with the differential after the contraction, out of the circle. -/
theorem contract_sum_circle (k : Fin 8) :
    ∑ t, contractEntry 1 t ≫ diff₀ t k =
      (((ω⁻¹ : Rˣ) : R) • capHom) ≫ (diff₀ 0 k : stateObject R ω frame₀ _ ⟶ _) :=
  (Finset.sum_eq_single (0 : Fin 8) (fun t _ ht => by
    rw [contractEntry_eq_zero (by revert ht t; decide), Limits.zero_comp]) (by simp)).trans rfl

/-- The composites with the differential after the contraction, out of the state after the
circle. -/
theorem contract_sum_high (k : Fin 8) :
    ∑ t, contractEntry 2 t ≫ diff₀ t k =
      (((ω⁻¹ : Rˣ) : R) • highCirc) ≫ (diff₀ 1 k : stateObject R ω frame₀ _ ⟶ _) :=
  (Finset.sum_eq_single (1 : Fin 8) (fun t _ ht => by
    rw [contractEntry_eq_zero (by revert ht t; decide), Limits.zero_comp]) (by simp)).trans rfl

/-- The composites with the differential after the contraction, out of any other state. -/
theorem contract_sum_other (i k : Fin 8) (h₁ : i ≠ 1) (h₂ : i ≠ 2) :
    ∑ t, contractEntry i t ≫ diff₀ t k = (0 : stateObject R ω frame₀ _ ⟶ _) :=
  Finset.sum_eq_zero fun t _ => by
    rw [contractEntry_eq_zero (fun h => h.elim (fun e => h₁ e.1) fun e => h₂ e.1),
      Limits.zero_comp]

/-- The identity at a number. -/
theorem idEntry_self (i : Fin 8) : idEntry i i = 𝟙 (stateObject R ω frame₀ (num₀ i)) :=
  (dif_pos rfl).trans (eqToHom_refl _ _)

/-- The identity between two numbers. -/
theorem idEntry_of_ne {i k : Fin 8} (h : i ≠ k) :
    (idEntry i k : stateObject R ω frame₀ _ ⟶ _) = 0 :=
  dif_neg h

/-- The square of a cancelled saddle with its contraction, times the inverse parameter. -/
theorem saddle_contract {A B : DisCob R ω} {f : A ⟶ B} {g : B ⟶ A}
    (h : f ≫ g = (ω : R) • 𝟙 A) : f ≫ (((ω⁻¹ : Rˣ) : R) • g) = 𝟙 A := by
  rw [Linear.comp_smul, h, smul_smul, Units.inv_mul, one_smul]

/-- A contraction before its saddle, times the inverse parameter. -/
theorem contract_saddle {A B : DisCob R ω} {f : A ⟶ B} {g : B ⟶ A}
    (h : f ≫ g = (ω : R) • 𝟙 A) : (((ω⁻¹ : Rˣ) : R) • f) ≫ g = 𝟙 A := by
  rw [Linear.smul_comp, h, smul_smul, Units.inv_mul, one_smul]

/-- An edge with a sign is minus its saddle. -/
theorem diff₀_eq_neg {i k : Fin 8} (h : isEdge i k = true)
    (hs : negEdges.contains (i, k) = true) :
    (diff₀ i k : stateObject R ω frame₀ _ ⟶ _) = (-1 : R) • sad₀ (num₀ i) (num₀ k) := by
  rw [diff₀, if_pos h, edgeSign, hs, if_pos rfl]

/-- Nothing is left at the two cancelled states beside the circle. -/
theorem simplifyEntry_cancelled (i k : Fin 8) (hk : k = 0 ∨ k = 2) :
    (simplifyEntry i k : stateObject R ω frame₀ _ ⟶ _) = 0 := by
  rcases hk with rfl | rfl
  · rw [simplifyEntry, sum_contract_low]
    by_cases h₀ : i = 0
    · subst h₀
      rw [idEntry_self, contract_sum_other 0 0 (by decide) (by decide), add_zero,
        diff₀_eq_saddle rfl (by decide)]
      exact sub_eq_zero.2 (saddle_contract saddle_capCircle).symm
    · rw [idEntry_of_ne h₀, diff₀_eq_zero (by revert h₀ i; decide +kernel), Limits.zero_comp,
        zero_add, Finset.sum_eq_zero fun t _ => ?_, sub_zero]
      by_cases h : i = 1 ∧ t = 0 ∨ i = 2 ∧ t = 1
      · rw [diff₀_eq_zero (by revert h t i; decide +kernel), Limits.comp_zero]
      · rw [contractEntry_eq_zero h, Limits.zero_comp]
  · rw [simplifyEntry, sum_contract_other i 2 (by decide) (by decide), zero_add]
    by_cases h₂ : i = 2
    · subst h₂
      rw [idEntry_self, contract_sum_high, diff₀_eq_saddle rfl (by decide)]
      exact sub_eq_zero.2 (contract_saddle highCirc_saddle).symm
    · rw [idEntry_of_ne h₂, Finset.sum_eq_zero fun t _ => ?_, sub_zero]
      by_cases h : i = 1 ∧ t = 0 ∨ i = 2 ∧ t = 1
      · rw [diff₀_eq_zero (by revert h t h₂ i; decide +kernel), Limits.comp_zero]
      · rw [contractEntry_eq_zero h, Limits.zero_comp]

/-- At a state of the retract the map is the inclusion. -/
theorem simplifyEntry_kept (hω : (ω : R) ^ 2 = -1) (i k : Fin 8) (hi : 3 ≤ i.val) :
    (simplifyEntry i k : stateObject R ω frame₀ _ ⟶ _) = includeEntry i k := by
  have h12 : i ≠ 1 ∧ i ≠ 2 := by revert hi i; decide
  have hw : -((ω⁻¹ : Rˣ) : R) = (ω : R) := by
    linear_combination -((ω⁻¹ : Rˣ) : R) * hω + (ω : R) * Units.inv_mul ω
  rw [simplifyEntry, contract_sum_other i k h12.1 h12.2, add_zero]
  have hd : ∀ i : Fin 8, 3 ≤ i.val → isEdge i 1 = false ∧ (i ≠ 3 → isEdge i 2 = false) := by
    decide +kernel
  by_cases h₀ : k = 0
  · subst h₀
    rw [sum_contract_low, diff₀_eq_zero (hd i hi).1, Limits.zero_comp, sub_zero,
      idEntry_of_ne (by revert hi i; decide), includeEntry_eq_zero (by revert hi i; decide)]
  by_cases h₁ : k = 1
  · subst h₁
    rw [sum_contract_circle, idEntry_of_ne (by revert hi i; decide)]
    by_cases h₃ : i = 3
    · subst h₃
      rw [diff₀_eq_saddle rfl (by decide)]
      have key : ∀ {A B C : DisCob R ω} (f : A ⟶ B) (g : B ⟶ C) (x : A ⟶ C), f ≫ g = x →
          0 - f ≫ (((ω⁻¹ : Rˣ) : R) • g) = (ω : R) • x := by
        rintro A B C f g x rfl
        rw [Linear.comp_smul, zero_sub, ← neg_smul, hw]
      have hincl : (sad₀ straight₀ high₀ : stateObject R ω frame₀ straight₀ ⟶ _) ≫ highCirc =
          incl := by
        have e := congrArg (incl ≫ ·) (id_circ (R := R) (ω := ω))
        simp only [Category.comp_id, Preadditive.comp_add, Linear.comp_smul, ← Category.assoc,
          inclusion_capCircle, Limits.zero_comp, zero_add, inclusion_saddle, Linear.smul_comp,
          smul_smul, Units.inv_mul, one_smul] at e
        exact e.symm
      exact key _ _ _ hincl
    · rw [diff₀_eq_zero ((hd i hi).2 h₃), Limits.zero_comp, sub_zero,
        includeEntry_eq_zero (by revert hi h₃ i; decide)]
  rw [sum_contract_other i k h₀ h₁, sub_zero]
  by_cases hik : i = k
  · subst hik
    rw [idEntry_self, includeEntry_self]
  · rw [idEntry_of_ne hik, includeEntry_eq_zero fun h => h.elim (fun e => hik e.symm) fun e =>
        h₁ e.2]

/-- **The part at the circle follows the straight state into it.** -/
theorem simplifyEntry_circle (hω : (ω : R) ^ 2 = -1) (i : Fin 8) :
    (simplifyEntry i 1 : stateObject R ω frame₀ _ ⟶ _) =
      simplifyEntry i 3 ≫ ((ω : R) • incl) := by
  by_cases hi : 3 ≤ i.val
  · rw [simplifyEntry_kept hω i 1 hi, simplifyEntry_kept hω i 3 hi]
    by_cases h₃ : i = 3
    · subst h₃
      rw [includeEntry_self]
      exact (Category.id_comp _).symm
    · rw [includeEntry_eq_zero (fun h => h.elim (by revert hi i; decide) fun e => h₃ e.1),
        includeEntry_eq_zero (fun h => h.elim (fun e => h₃ e.symm) fun e => h₃ e.1),
        Limits.zero_comp]
  have col₃ : ∀ i : Fin 8, ∑ t, diff₀ i t ≫ contractEntry t 3 =
      (0 : stateObject R ω frame₀ _ ⟶ _) := fun i =>
    sum_contract_other i 3 (by decide) (by decide)
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by revert hi i; decide
  rw [simplifyEntry, simplifyEntry, sum_contract_circle, col₃ i]
  rcases hcases with rfl | rfl | rfl
  · rw [idEntry_of_ne (by decide), idEntry_of_ne (by decide),
      contract_sum_other 0 1 (by decide) (by decide),
      contract_sum_other 0 3 (by decide) (by decide), diff₀_eq_zero rfl]
    simp only [Limits.zero_comp, add_zero, sub_zero]
  · rw [idEntry_self, idEntry_of_ne (by decide), contract_sum_circle, contract_sum_circle,
      diff₀_eq_saddle rfl (by decide), diff₀_eq_saddle rfl (by decide), zero_add, zero_sub,
      diff₀_eq_neg (i := 0) (k := 3) rfl (by decide)]
    have hu : ((ω⁻¹ : Rˣ) : R) * (ω : R) = 1 := Units.inv_mul ω
    have hincl : (incl : stateObject R ω frame₀ straight₀ ⟶ _) =
        sad₀ straight₀ high₀ ≫ highCirc := by
      have e := congrArg (incl ≫ ·) (id_circ (R := R) (ω := ω))
      simp only [Category.comp_id, Preadditive.comp_add, Linear.comp_smul, ← Category.assoc,
        inclusion_capCircle, Limits.zero_comp, zero_add, inclusion_saddle, Linear.smul_comp,
        smul_smul, Units.inv_mul, one_smul] at e
      exact e
    have hX : (sad₀ low₀ circ₀ : stateObject R ω frame₀ low₀ ⟶ _) =
        (ω : R) • lowCirc + ((ω⁻¹ : Rˣ) : R) • (sad₀ low₀ straight₀ ≫ incl) := by
      have e := congrArg (sad₀ low₀ circ₀ ≫ ·) (id_circ (R := R) (ω := ω))
      simp only [Category.comp_id, Preadditive.comp_add, Linear.comp_smul, ← Category.assoc,
        saddle_capCircle, Linear.smul_comp, Category.id_comp] at e
      rwa [← square_low_high, Category.assoc, ← hincl] at e
    have key : ∀ (A : stateObject R ω frame₀ circ₀ ⟶ stateObject R ω frame₀ circ₀),
        A = sad₀ circ₀ high₀ ≫ (((ω⁻¹ : Rˣ) : R) • highCirc) →
        ∀ (x : stateObject R ω frame₀ low₀ ⟶ stateObject R ω frame₀ straight₀),
          x = sad₀ low₀ straight₀ →
        𝟙 _ - (A + (((ω⁻¹ : Rˣ) : R) • capHom) ≫ sad₀ low₀ circ₀) =
          (-((((ω⁻¹ : Rˣ) : R) • capHom) ≫ ((-1 : R) • x))) ≫ ((ω : R) • incl) := by
      rintro A rfl x rfl
      rw [hX, id_circ (R := R) (ω := ω)]
      have hsq : ((ω⁻¹ : Rˣ) : R) * ((ω⁻¹ : Rˣ) : R) = -1 := by
        linear_combination (((ω⁻¹ : Rˣ) : R) * ((ω⁻¹ : Rˣ) : R)) * hω -
          (((ω⁻¹ : Rˣ) : R) * (ω : R) + 1) * hu
      simp only [Preadditive.neg_comp, Linear.smul_comp, Linear.comp_smul, Preadditive.comp_add,
        Category.assoc, smul_smul, smul_neg]
      match_scalars
      · linear_combination -hu
      · ring
      · linear_combination -hu - hsq
    exact key _ rfl _ rfl
  · rw [idEntry_of_ne (by decide), idEntry_of_ne (by decide), contract_sum_high, contract_sum_high,
      diff₀_eq_zero (i := 2) (k := 2) rfl, diff₀_eq_zero (i := 1) (k := 1) rfl,
      diff₀_eq_zero (i := 1) (k := 3) rfl]
    simp only [Limits.zero_comp, Limits.comp_zero, add_zero, sub_zero]

/-- The map goes through the inclusion of the retract. -/
theorem simplifyEntry_through (hω : (ω : R) ^ 2 = -1) (i k : Fin 8) :
    (simplifyEntry i k : stateObject R ω frame₀ _ ⟶ _) =
      ∑ u : Fin 8, if 3 ≤ u.val then simplifyEntry i u ≫ includeEntry u k else 0 := by
  by_cases hk : 3 ≤ k.val
  · rw [Finset.sum_eq_single k (fun u _ hu => ?_) (by simp), if_pos hk, includeEntry_self,
      Category.comp_id]
    split
    · rw [includeEntry_eq_zero (fun h => h.elim (fun e => hu e.symm) fun e => by
        rw [e.2] at hk; exact absurd hk (by decide)), Limits.comp_zero]
    · rfl
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by revert hk k; decide
  by_cases h₁ : k = 1
  · subst h₁
    rw [simplifyEntry_circle hω, Finset.sum_eq_single (3 : Fin 8) (fun u _ hu => ?_) (by simp),
      if_pos (show 3 ≤ (3 : Fin 8).val from le_rfl)]
    · rfl
    · split <;> rename_i h
      · rw [includeEntry_eq_zero (fun e => e.elim (fun e => by
          rw [← e] at h; exact absurd h (by decide)) fun e => hu e.1), Limits.comp_zero]
      · rfl
  rw [simplifyEntry_cancelled i k (by tauto)]
  refine (Finset.sum_eq_zero fun u _ => ?_).symm
  split <;> rename_i h
  · rw [includeEntry_eq_zero (fun e => e.elim (fun e => hk (by rw [e]; exact h)) fun e => h₁ e.2),
      Limits.comp_zero]
  · rfl

/-- The inclusion is fixed. -/
theorem include_simplifyEntry (hω : (ω : R) ^ 2 = -1) (i k : Fin 8) (hi : 3 ≤ i.val) :
    ∑ v, includeEntry i v ≫ simplifyEntry v k =
      (includeEntry i k : stateObject R ω frame₀ _ ⟶ _) := by
  rw [Finset.sum_eq_single i (fun v _ hv => ?_) (by simp), includeEntry_self, Category.id_comp,
    simplifyEntry_kept hω i k hi]
  by_cases h : i = 3 ∧ v = 1
  · obtain ⟨rfl, rfl⟩ := h
    rw [simplifyEntry_through hω, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun u _ => ?_
    split <;> rename_i hu
    · have cap : ∀ {A : DisCob R ω} (x : stateObject R ω frame₀ low₀ ⟶ A),
          ((ω : R) • (incl : stateObject R ω frame₀ straight₀ ⟶ _)) ≫
            ((((ω⁻¹ : Rˣ) : R) • capHom) ≫ x) = 0 := fun x => by
        rw [← Category.assoc, smul_comp_smul_eq_zero inclusion_capCircle, Limits.zero_comp]
      have h1 : (simplifyEntry 1 u : stateObject R ω frame₀ _ ⟶ _) =
          -((((ω⁻¹ : Rˣ) : R) • capHom) ≫ diff₀ 0 u) := by
        rw [simplifyEntry, idEntry_of_ne (by revert hu u; decide),
          sum_contract_other 1 u (by revert hu u; decide) (by revert hu u; decide),
          contract_sum_circle, zero_add, zero_sub]
      rw [h1, Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc]
      exact (congrArg (- ·) (cap _)).trans neg_zero
    · exact Limits.comp_zero
  · rw [includeEntry_eq_zero (not_or.2 ⟨hv, h⟩), Limits.zero_comp]

/-- The map at all pairs of states. -/
def simplifyMatrix (a b : frame₀.toCode.1.State) :
    stateObject R ω frame₀ a ⟶ stateObject R ω frame₀ b :=
  spread (X := stateObject R ω frame₀) (Y := stateObject R ω frame₀) num₀ num₀ simplifyEntry a b

/-- The map between numbered states. -/
theorem simplifyMatrix_num (i k : Fin 8) :
    simplifyMatrix (num₀ i) (num₀ k) = (simplifyEntry i k : stateObject R ω frame₀ _ ⟶ _) :=
  spread_apply (X := stateObject R ω frame₀) (Y := stateObject R ω frame₀) num₀_bijective.1
    num₀_bijective.1 simplifyEntry i k

/-- **The inclusion of the retract is a homotopy equivalence**: a chain map homotopic to the
identity has the entries of `simplifyMatrix`, which go through the inclusion and fix it. -/
theorem exists_simplification :
    ∃ ρ : recordComplex R ω frame₀ ⟶ recordComplex R ω frame₀,
      Nonempty (Homotopy ρ (𝟙 _)) ∧
        ∀ a b, chainEntry ρ a b = (simplifyMatrix a b : stateObject R ω frame₀ a ⟶ _) := by
  let H : ∀ a b, stateObject R ω frame₀ a ⟶ stateObject R ω frame₀ b :=
    spread (X := stateObject R ω frame₀) (Y := stateObject R ω frame₀) num₀ num₀ contractEntry
  have hH : ∀ i k, H (num₀ i) (num₀ k) = contractEntry i k := fun i k =>
    spread_apply (X := stateObject R ω frame₀) (Y := stateObject R ω frame₀) num₀_bijective.1
      num₀_bijective.1 _ i k
  obtain ⟨ρ, hρ, he⟩ := exists_hom_homotopic_id H fun a b hab => by
    obtain ⟨i, rfl⟩ := num₀_bijective.2 a
    obtain ⟨k, rfl⟩ := num₀_bijective.2 b
    rw [hH, contractEntry_eq_zero]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hab (by decide +kernel)
  refine ⟨ρ, hρ, fun a b => ?_⟩
  obtain ⟨i, rfl⟩ := num₀_bijective.2 a
  obtain ⟨k, rfl⟩ := num₀_bijective.2 b
  refine (he _ _).trans (Eq.trans ?_ (simplifyMatrix_num i k).symm)
  refine congrArg₂ (· - ·) ?_ (congrArg₂ (· + ·)
    ((sum_numbered num₀_bijective _).trans (Finset.sum_congr rfl fun t _ =>
      congrArg₂ (· ≫ ·) (edgeMap₀ i t) (hH t k)))
    ((sum_numbered num₀_bijective _).trans (Finset.sum_congr rfl fun t _ =>
      congrArg₂ (· ≫ ·) (hH i t) (edgeMap₀ t k))))
  by_cases h : i = k
  · subst h
    exact (chainEntry_id_self _).trans (idEntry_self i).symm
  · exact (chainEntry_id_of_ne fun e => h (num₀_bijective.1 e)).trans (idEntry_of_ne h).symm

end ClarkMorrisonWalker.CyclicClosure

end
