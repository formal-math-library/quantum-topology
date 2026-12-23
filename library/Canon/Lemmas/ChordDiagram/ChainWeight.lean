/-
The unframed weight system of order three.
-/
import Canon.ChordDiagram.WeightSystem
import Canon.Lemmas.ChordDiagram.FourTermSmall

/-!
# The weight systems of order three

Every four-term combination of chord diagrams with three chords on one circle cancels in pairs
or is, up to sign, one of the two relations of the example of CDM, Section 4.1. So a function on
the diagrams of order three that satisfies these two relations is a weight system
(`ChordDiagram.mem_weightSystem_three_of_relations`). In particular the function that is `1` at
the diagram in which one chord crosses the two others, `2` at the diagram of three chords that
cross pairwise, and `0` at the three diagrams with an isolated chord, is an unframed weight
system (`ChordDiagram.chainIndicator_mem_unframedWeightSystem`): the space of unframed weight
systems of order three is spanned by it.
-/

namespace ChordDiagram

open Finsupp

variable (R : Type*) [CommRing R]

/-- The extension by zero of a function on the diagrams of order `n`, at the diagram of a code
whose standard codes are those of a diagram `T` of order `n`, is the value at `T`. -/
theorem extendByZero_mk_of_codes_eq {n : ℕ} (f : {D : OnCircles 1 // D.order = n} → R)
    {w : Fin 1 → List ℕ} (g : IsCode w) (T : {D : OnCircles 1 // D.order = n})
    (h : codes w = T.1.1) : extendByZero R n f (OnCircles.mk w g) = f T := by
  obtain ⟨T, hT⟩ := T
  have e : OnCircles.mk w g = T := Subtype.ext h
  subst e
  unfold extendByZero
  rw [dif_pos hT]

/-- A function on the chord diagrams of order three on one circle that takes the same value at
the diagram `0 0 1 1 2 2` and at the diagram `0 0 1 2 2 1`, and whose value at `0 0 1 2 1 2`,
minus twice its value at `0 1 0 2 1 2`, plus its value at `0 1 2 0 1 2`, is zero, is a weight
system of order three. -/
theorem mem_weightSystem_three_of_relations (f : {D : OnCircles 1 // D.order = 3} → R)
    (hr₁ : f ⟨OnCircles.mk ![[0, 0, 1, 1, 2, 2]] (by decide), by decide⟩
      = f ⟨OnCircles.mk ![[0, 0, 1, 2, 2, 1]] (by decide), by decide⟩)
    (hr₂ : f ⟨OnCircles.mk ![[0, 0, 1, 2, 1, 2]] (by decide), by decide⟩
      - 2 * f ⟨OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide), by decide⟩
      + f ⟨OnCircles.mk ![[0, 1, 2, 0, 1, 2]] (by decide), by decide⟩ = 0) :
    f ∈ weightSystem R 3 := by
  intro x hx
  have v₁ : ∀ {w : Fin 1 → List ℕ} (g : IsCode w), codes w = codes ![[0, 0, 1, 1, 2, 2]] →
      extendByZero R 3 f (OnCircles.mk w g)
        = f ⟨OnCircles.mk ![[0, 0, 1, 1, 2, 2]] (by decide), by decide⟩ :=
    fun g h => extendByZero_mk_of_codes_eq R f g _ h
  have v₂ : ∀ {w : Fin 1 → List ℕ} (g : IsCode w), codes w = codes ![[0, 0, 1, 2, 2, 1]] →
      extendByZero R 3 f (OnCircles.mk w g)
        = f ⟨OnCircles.mk ![[0, 0, 1, 2, 2, 1]] (by decide), by decide⟩ :=
    fun g h => extendByZero_mk_of_codes_eq R f g _ h
  have v₃ : ∀ {w : Fin 1 → List ℕ} (g : IsCode w), codes w = codes ![[0, 0, 1, 2, 1, 2]] →
      extendByZero R 3 f (OnCircles.mk w g)
        = f ⟨OnCircles.mk ![[0, 0, 1, 2, 1, 2]] (by decide), by decide⟩ :=
    fun g h => extendByZero_mk_of_codes_eq R f g _ h
  have v₄ : ∀ {w : Fin 1 → List ℕ} (g : IsCode w), codes w = codes ![[0, 1, 0, 2, 1, 2]] →
      extendByZero R 3 f (OnCircles.mk w g)
        = f ⟨OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide), by decide⟩ :=
    fun g h => extendByZero_mk_of_codes_eq R f g _ h
  have v₅ : ∀ {w : Fin 1 → List ℕ} (g : IsCode w), codes w = codes ![[0, 1, 2, 0, 1, 2]] →
      extendByZero R 3 f (OnCircles.mk w g)
        = f ⟨OnCircles.mk ![[0, 1, 2, 0, 1, 2]] (by decide), by decide⟩ :=
    fun g h => extendByZero_mk_of_codes_eq R f g _ h
  have hle : fourTerm R 1 ≤ LinearMap.ker (Finsupp.linearCombination R (extendByZero R 3 f)) := by
    refine Submodule.span_le.mpr ?_
    rintro y ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    simp only [map_sub, map_add, Finsupp.linearCombination_single, one_smul]
    obtain ⟨l, b', g₁, g₂, g₃, g₄, hl, hb', hi₁, hi₂, hne', ha, e₁, e₂, e₃, e₄⟩ :=
      exists_standard_form w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne
    rw [e₁, e₂, e₃, e₄]
    by_cases hlen : l.length = 5
    · rcases l with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, _ | ⟨x₅, t⟩⟩⟩⟩⟩⟩ <;>
        simp only [List.length_cons, List.length_nil] at hlen <;> try omega
      have h0 : x₀ = 0 := Nat.le_zero.mp (hl 0 (by simp))
      have h1 : x₁ < 2 := Nat.lt_succ_of_le (hl 1 (by simp))
      have h2 : x₂ < 3 := Nat.lt_succ_of_le (hl 2 (by simp))
      have h3 : x₃ < 4 := Nat.lt_succ_of_le (hl 3 (by simp))
      have h4 : x₄ < 5 := Nat.lt_succ_of_le (hl 4 (by simp))
      subst h0
      have hcl := standard_form_three ⟨x₁, h1⟩ ⟨x₂, h2⟩ ⟨x₃, h3⟩ ⟨x₄, h4⟩ ⟨b', hb'⟩ ⟨i₁, hi₁⟩
        ⟨i₂, hi₂⟩ (fun h => hne' (congrArg Fin.val h)) ha g₁
      rcases hcl with ⟨e14, e23⟩ | ⟨e23, ⟨k₁, k₄⟩ | ⟨k₁, k₄⟩⟩ | ⟨e14, ⟨k₂, k₃⟩ | ⟨k₂, k₃⟩⟩ |
        ⟨k₂, k₄, ⟨k₁, k₃⟩ | ⟨k₁, k₃⟩⟩ | ⟨k₁, k₃, ⟨k₂, k₄⟩ | ⟨k₂, k₄⟩⟩
      · have e14' : OnCircles.mk _ g₁ = OnCircles.mk _ g₄ := Subtype.ext e14
        have e23' : OnCircles.mk _ g₂ = OnCircles.mk _ g₃ := Subtype.ext e23
        rw [e14', e23']
        ring
      · have e23' : OnCircles.mk _ g₂ = OnCircles.mk _ g₃ := Subtype.ext e23
        rw [e23', v₁ g₁ k₁, v₂ g₄ k₄]
        linear_combination hr₁
      · have e23' : OnCircles.mk _ g₂ = OnCircles.mk _ g₃ := Subtype.ext e23
        rw [e23', v₂ g₁ k₁, v₁ g₄ k₄]
        linear_combination -hr₁
      · have e14' : OnCircles.mk _ g₁ = OnCircles.mk _ g₄ := Subtype.ext e14
        rw [e14', v₁ g₂ k₂, v₂ g₃ k₃]
        linear_combination -hr₁
      · have e14' : OnCircles.mk _ g₁ = OnCircles.mk _ g₄ := Subtype.ext e14
        rw [e14', v₂ g₂ k₂, v₁ g₃ k₃]
        linear_combination hr₁
      · rw [v₃ g₁ k₁, v₄ g₂ k₂, v₅ g₃ k₃, v₄ g₄ k₄]
        linear_combination hr₂
      · rw [v₅ g₁ k₁, v₄ g₂ k₂, v₃ g₃ k₃, v₄ g₄ k₄]
        linear_combination hr₂
      · rw [v₄ g₁ k₁, v₃ g₂ k₂, v₄ g₃ k₃, v₅ g₄ k₄]
        linear_combination -hr₂
      · rw [v₄ g₁ k₁, v₅ g₂ k₂, v₄ g₃ k₃, v₃ g₄ k₄]
        linear_combination -hr₂
    · have h2 := (two_le_order_of_standard_form g₁ hi₁ hi₂ hne').2
      have hz : ∀ {i : ℕ} (hi : i ≤ l.length) (g : IsCode fun _ : Fin 1 => l.insertIdx i b'),
          extendByZero R 3 f (OnCircles.mk _ g) = 0 := by
        intro i hi g
        unfold extendByZero
        rw [dif_neg]
        rw [OnCircles.order_mk_insertIdx hi]
        omega
      rw [hz hi₁.le, hz hi₁, hz hi₂.le, hz hi₂]
      simp
  exact LinearMap.mem_ker.1 (hle hx)

/-- The function on the chord diagrams of order three that is `1` at the diagram `0 1 0 2 1 2`,
in which one chord crosses the two others, `2` at the diagram `0 1 2 0 1 2` of three chords that
cross pairwise, and `0` at the three other diagrams, is an unframed weight system. -/
theorem chainIndicator_mem_unframedWeightSystem :
    (fun D : {D : OnCircles 1 // D.order = 3} =>
      if D.1 = OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide) then (1 : R)
      else if D.1 = OnCircles.mk ![[0, 1, 2, 0, 1, 2]] (by decide) then 2 else 0)
      ∈ unframedWeightSystem R 3 := by
  refine ⟨mem_weightSystem_three_of_relations R _ ?_ ?_, fun D hD => ?_⟩
  · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  · rw [if_neg (by decide), if_neg (by decide), if_pos rfl, if_neg (by decide), if_pos rfl]
    ring
  · show (if D.1 = OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide) then (1 : R)
      else if D.1 = OnCircles.mk ![[0, 1, 2, 0, 1, 2]] (by decide) then 2 else 0) = 0
    rw [if_neg, if_neg]
    · intro h
      rw [h] at hD
      exact absurd hD (by decide)
    · intro h
      rw [h] at hD
      exact absurd hD (by decide)

end ChordDiagram
