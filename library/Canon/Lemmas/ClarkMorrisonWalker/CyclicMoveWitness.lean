/-
The inclusion of the retract of the cyclic closed third move.
-/
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveMap

/-!
# The inclusion of the retract

The states of the retract of the cyclic closed third move include as a subcomplex, and the map of
`CyclicMoveMap` agrees with this inclusion followed by itself.

## Main results

* `ClarkMorrisonWalker.CyclicClosure.includeEntry_comm`: the inclusion is a subcomplex.
* `ClarkMorrisonWalker.CyclicClosure.include_comp_move`: the inclusion followed by the map.
-/

noncomputable section

namespace ClarkMorrisonWalker.CyclicClosure

open BarNatan CategoryTheory Sum Diagram Diagram.PD

set_option synthInstance.maxSize 32768

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- Multiples of morphisms with composite zero have composite zero. -/
theorem smul_comp_smul_eq_zero {X Y Z : DisCob R ω} {f : X ⟶ Y} {g : Y ⟶ Z} (h : f ≫ g = 0)
    {a b : R} : (a • f) ≫ (b • g) = 0 := by
  rw [Linear.smul_comp, Linear.comp_smul, h, smul_zero, smul_zero]

/-- The inclusion of the retract on the first side, at numbered states. -/
def includeEntry : ∀ i k : Fin 8, stateObject R ω frame₀ (num₀ i) ⟶ stateObject R ω frame₀ (num₀ k)
  | 0, 0 => 𝟙 _
  | 1, 1 => 𝟙 _
  | 2, 2 => 𝟙 _
  | 3, 3 => 𝟙 _
  | 4, 4 => 𝟙 _
  | 5, 5 => 𝟙 _
  | 6, 6 => 𝟙 _
  | 7, 7 => 𝟙 _
  | 3, 1 => (ω : R) • incl
  | _, _ => 0

/-- The inclusion is the identity at each state. -/
theorem includeEntry_self (i : Fin 8) :
    includeEntry i i = 𝟙 (stateObject R ω frame₀ (num₀ i)) := by
  fin_cases i <;> rfl

/-- Besides that the inclusion only goes from the straight state to the circle. -/
theorem includeEntry_eq_zero {i k : Fin 8} (h : ¬ (k = i ∨ i = 3 ∧ k = 1)) :
    (includeEntry i k : stateObject R ω frame₀ _ ⟶ _) = 0 := by
  fin_cases i <;> fin_cases k <;> first | rfl | exact absurd h (by decide)

/-- The inclusion followed by the map is the map, from a state of the retract. -/
theorem include_comp_move (i : Fin 8) (j : Fin 8) :
    ∑ k, includeEntry i k ≫ moveEntry k j = (moveEntry i j : stateObject R ω frame₀ _ ⟶ _) := by
  rw [Finset.sum_eq_single i ?_ (by simp)]
  · rw [includeEntry_self]; exact Category.id_comp _
  intro k _ hk
  by_cases h : i = 3 ∧ k = 1
  · obtain ⟨rfl, rfl⟩ := h
    by_cases hj : support.contains (1, j) = true
    · simp only [support, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hj
      rcases hj with h | h | h | h | h | h | h | h | h | h <;> obtain ⟨h, rfl⟩ := h <;>
        first
          | exact absurd h (by decide)
          | exact smul_comp_smul_eq_zero ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ _) inclusion_capCircle).trans Limits.zero_comp))
    · rw [moveEntry_eq_zero (Bool.eq_false_iff.2 hj), Limits.comp_zero]
  · rw [includeEntry_eq_zero (not_or.2 ⟨hk, h⟩), Limits.zero_comp]

/-- The saddle between is the inclusion followed by the saddle after it, times `-ω`. -/
theorem saddle_straight (hω : (ω : R) ^ 2 = -1) :
    𝟙 _ ≫ (sad₀ straight₀ high₀ : stateObject R ω frame₀ straight₀ ⟶ _) =
      -(ω : R) • (incl ≫ sad₀ circ₀ high₀) := by
  rw [Category.id_comp, inclusion_saddle, smul_smul, neg_mul, ← sq, hω, neg_neg, one_smul]

/-- The inclusion is a subcomplex, at numbered states. -/
theorem includeEntry_comm (hω : (ω : R) ^ 2 = -1) (i l : Fin 8) (hi : 3 ≤ i.val) :
    ∑ k, includeEntry i k ≫ (diff₀ k l : stateObject R ω frame₀ _ ⟶ _) =
      ∑ u : Fin 8, if 3 ≤ u.val then
        (∑ k, includeEntry i k ≫ diff₀ k u) ≫
          includeEntry u l else 0 := by
  let x : ∀ u, stateObject R ω frame₀ (num₀ i) ⟶ stateObject R ω frame₀ (num₀ u) := fun u =>
    ∑ k, includeEntry i k ≫ diff₀ k u
  have hx : ∀ u : Fin 8, isEdge i u = false → (i = 3 → isEdge 1 u = false) → x u = 0 :=
    fun u h₁ h₂ => Finset.sum_eq_zero fun k _ => by
      by_cases hk : k = i ∨ i = 3 ∧ k = 1
      · rcases hk with rfl | ⟨rfl, rfl⟩
        · rw [diff₀, h₁, if_neg Bool.false_ne_true, Limits.comp_zero]
        · rw [diff₀, h₂ rfl, if_neg Bool.false_ne_true, Limits.comp_zero]
      · rw [includeEntry_eq_zero hk, Limits.zero_comp]
  have hlow : ∀ u : Fin 8, u.val < 3 → x u = 0 := fun u hu => by
    by_cases h : i = 3 ∧ u = 2
    · obtain ⟨rfl, rfl⟩ := h
      show ∑ k, _ = 0
      rw [← Finset.sum_subset (Finset.subset_univ ({3, 1} : Finset (Fin 8))) fun k _ hk => by
        rw [includeEntry_eq_zero (fun hk' => hk (by rcases hk' with rfl | ⟨-, rfl⟩ <;> simp)),
          Limits.zero_comp], Finset.sum_pair (by decide)]
      refine (congrArg (· + _) ((congrArg (· ≫ _) (one_smul R _).symm))).trans ?_
      exact smul_path_add_eq_zero (w := -(ω : R)) (saddle_straight hω)
        (by simp [edgeSign, negEdges, ← sq, hω])
    · have key : ∀ i u : Fin 8, 3 ≤ i.val → u.val < 3 → ¬ (i = 3 ∧ u = 2) →
          isEdge i u = false ∧ (i = 3 → isEdge 1 u = false) := by decide +kernel
      exact hx u (key i u hi hu h).1 (key i u hi hu h).2
  show x l = ∑ u : Fin 8, if 3 ≤ u.val then x u ≫ includeEntry u l else 0
  rw [Finset.sum_eq_single l ?_ (by simp)]
  · split
    · rw [includeEntry_self]; exact (Category.comp_id _).symm
    · exact hlow l (by omega)
  · intro u _ hu
    split
    · by_cases h : u = 3 ∧ l = 1
      · obtain ⟨rfl, rfl⟩ := h
        have key : ∀ i : Fin 8, 3 ≤ i.val → isEdge i 3 = false ∧ isEdge 1 3 = false := by
          decide +kernel
        rw [hx 3 (key i hi).1 fun _ => (key i hi).2, Limits.zero_comp]
      · rw [includeEntry_eq_zero (not_or.2 ⟨Ne.symm hu, h⟩), Limits.comp_zero]
    · rfl

/-- The smoothings of the three crossings at a numbered state. -/
def localState : Fin 8 → Fin 3 → Bool :=
  ![![false, false, false], ![false, true, false], ![true, true, false], ![true, false, false],
    ![false, false, true], ![false, true, true], ![true, false, true], ![true, true, true]]

/-- The states in the hole of the first side. -/
theorem holeState_num₀ (i : Fin 8) :
    holeState L₀ others (num₀ i) = localState i := by
  have key : ∀ (i : Fin 8) (k : Fin 3),
      num₀ i ((holeCrossing L₀ others).symm (inl k)) = localState i k := by
    decide +kernel
  exact funext (key i)

/-- The states in the hole of the second side. -/
theorem holeState_num₁ (i : Fin 8) :
    holeState L₁ others (num₁ i) = localState i := by
  have key : ∀ (i : Fin 8) (k : Fin 3),
      num₁ i ((holeCrossing L₁ others).symm (inl k)) = localState i k := by
    decide +kernel
  exact funext (key i)

/-- The inclusion of the retract at all pairs of states. -/
def inclusionMatrix (a b : frame₀.toCode.1.State) :
    stateObject R ω frame₀ a ⟶ stateObject R ω frame₀ b :=
  spread (X := stateObject R ω frame₀) (Y := stateObject R ω frame₀) num₀ num₀ includeEntry a b

/-- The inclusion between numbered states. -/
theorem inclusionMatrix_num (i k : Fin 8) : 
    inclusionMatrix (num₀ i) (num₀ k) = (includeEntry i k : stateObject R ω frame₀ _ ⟶ _) :=
  spread_apply (X := stateObject R ω frame₀) (Y := stateObject R ω frame₀) num₀_bijective.1
    num₀_bijective.1
    includeEntry i k

end ClarkMorrisonWalker.CyclicClosure

end
