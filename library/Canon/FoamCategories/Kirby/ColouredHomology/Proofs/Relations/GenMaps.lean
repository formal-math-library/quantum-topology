/-
The maps of cups, caps and dots in one place of a cable and their commutation.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Interchange
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.DotPairs

/-!
# Maps of the generators

A generator in one place of a tuple acts on the homology of the cables by the map of a birth, of a
death or of a dot.  Generators that do not overlap commute.

## Main definitions and results

* `FoamCat.KirbyColour.genMap`: the maps, for a label of the dot.
* `FoamCat.KirbyColour.genMap_comm`: disjoint generators commute.
-/

open scoped Manifold ContDiff Topology DirectSum
open Function

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {m m' : Fin n → ℕ} {i : Fin n} {a b : ℕ}

/-- A generator that adds two strands in one place gives a pair more. -/
theorem addPair_eq_of_place (hn : a + 0 + b = m i) (hm : a + 2 + b = m' i)
    (ho : ∀ j, j ≠ i → m j = m' j) : addPair m i = m' := by
  funext j
  by_cases h : j = i
  · subst h
    simp only [addPair, Pi.add_apply, Pi.single_eq_same]
    omega
  · simp [addPair, h, ho j h]

/-- A generator that keeps the strands in one place keeps the tuple. -/
theorem eq_of_place (hn : a + 1 + b = m i) (hm : a + 1 + b = m' i)
    (ho : ∀ j, j ≠ i → m j = m' j) : m = m' := by
  funext j
  by_cases h : j = i
  · subst h; omega
  · exact ho j h

variable {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Knot.Tube L)
  {R : Type} [CommRing R] {N : ℕ} (A : Lasagna.Theory.{0} R N)
  {deg : ℤ × ℤ} (x : A.space Lasagna.roundUnknot deg)

/-- **The map of a generator** with `a` strands on its left in the `i`-th place, the dot with the
label `x`. -/
def genMap (i : Fin n) : ∀ (g : DottedTLGen) (a b : ℕ) {m m' : Fin n → ℕ},
    a + g.dom + b = m i → a + g.cod + b = m' i → (∀ j, j ≠ i → m j = m' j) →
      (⨁ q, A.space (framedCable T m) q) →ₗ[R] ⨁ q, A.space (framedCable T m') q
  | .cup, a, b, _, _, hn, hm, ho =>
    birthMap A T (i := i) (j := a) (by simp only [DottedTLGen.dom] at hn; omega)
      (addPair_eq_of_place (b := b) hn hm ho)
  | .cap, a, b, _, _, hn, hm, ho =>
    deathMap A T (i := i) (j := a) (by simp only [DottedTLGen.cod] at hm; omega)
      (addPair_eq_of_place (b := b) hm hn fun j h => (ho j h).symm)
  | .dot, a, b, m, _, hn, hm, ho =>
    eq_of_place (b := b) hn hm ho ▸
      parallelDot T A ⟨i, ⟨a, by simp only [DottedTLGen.dom] at hn; omega⟩⟩ x

/-- A cup acts by the map of a birth. -/
theorem genMap_cup (hn hm ho) (hj : a ≤ m i) (h : addPair m i = m') :
    genMap T A x i .cup a b (m := m) (m' := m') hn hm ho = birthMap A T hj h :=
  rfl

/-- A cap acts by the map of a death. -/
theorem genMap_cap (hn hm ho) (hj : a ≤ m' i) (h : addPair m' i = m) :
    genMap T A x i .cap a b (m := m) (m' := m') hn hm ho = deathMap A T hj h :=
  rfl

/-- A dot acts by the map of a dot on its parallel. -/
theorem genMap_dot (hn hm ho) (ha : a < m i) :
    genMap T A x i .dot a b (m := m) (m' := m) hn hm ho = parallelDot T A ⟨i, ⟨a, ha⟩⟩ x :=
  rfl

variable {i' : Fin n} {b' c c' d d' : ℕ} {m₁ m₂ m₃ : Fin n → ℕ}

/-- The generator `g'` at `c` becomes one at `c'` after the generator `g` at `a`: it is in another
place, or to the right of `g` in the same one. -/
def IsShiftedBy (g : DottedTLGen) (i : Fin n) (a : ℕ) (i' : Fin n) (c c' : ℕ) : Prop :=
  (i ≠ i' ∧ c' = c) ∨ ∃ q, i = i' ∧ c = a + g.dom + q ∧ c' = a + g.cod + q

/-- Two pairs born in the places of shifted generators are side by side. -/
theorem IsShiftedBy.sideBySide {g : DottedTLGen} (h : IsShiftedBy g i a i' c c') :
    g ≠ .dot → IsSideBySide i a i' (min c c') (max c c') := by
  intro hg
  rcases g with ⟨⟨⟩⟩ | _ | _
  · exact absurd rfl hg
  all_goals
    rcases h with ⟨hne, rfl⟩ | ⟨q, rfl, rfl, rfl⟩
    · simpa using isSideBySide_of_ne hne a c'
    · simp only [DottedTLGen.dom, DottedTLGen.cod]
      rw [show min _ _ = a + q by omega, show max _ _ = a + q + 2 by omega]
      exact isSideBySide_of_le i (Nat.le_add_right a q)

/-- A dot left of a pair or in another place keeps its number. -/
theorem IsShiftedBy.newNumber_left (h : IsShiftedBy .dot i a i' c c') (ha : a < m i) :
    newNumber i' c (⟨i, ⟨a, ha⟩⟩ : Parallel m) = a ∧ c' = c := by
  rcases h with ⟨hne, rfl⟩ | ⟨q, rfl, rfl, rfl⟩
  · exact ⟨if_neg hne, rfl⟩
  · refine ⟨?_, rfl⟩
    show (if i = i then skipPair (a + 1 + q) a else a) = a
    rw [if_pos rfl, skipPair, if_pos (by omega)]

/-- A dot right of a born pair or in another place is shifted. -/
theorem IsShiftedBy.newNumber_right (h : IsShiftedBy .cup i a i' c c') (hc : c < m i') :
    newNumber i a (⟨i', ⟨c, hc⟩⟩ : Parallel m) = c' := by
  rcases h with ⟨hne, rfl⟩ | ⟨q, rfl, rfl, rfl⟩
  · exact if_neg hne.symm
  · show (if i = i then skipPair a (a + 0 + q) else _) = a + 2 + q
    rw [if_pos rfl, skipPair, if_neg (by omega)]
    omega

/-- A dot right of a dying pair or in another place is shifted back. -/
theorem IsShiftedBy.newNumber_right' (h : IsShiftedBy .cap i a i' c c') (hc : c' < m i') :
    newNumber i a (⟨i', ⟨c', hc⟩⟩ : Parallel m) = c := by
  rcases h with ⟨hne, rfl⟩ | ⟨q, rfl, rfl, rfl⟩
  · exact if_neg hne.symm
  · show (if i = i then skipPair a (a + 0 + q) else _) = a + 2 + q
    rw [if_pos rfl, skipPair, if_neg (by omega)]
    omega

/-- **Generators that do not overlap commute.** -/
theorem genMap_comm (hdeg : Even deg.1) (g g' : DottedTLGen) (h : IsShiftedBy g i a i' c c')
    (hn hm ho hn₁ hm₁ ho₁ hn' hm' ho' hn₂ hm₂ ho₂) :
    genMap T A x i' g' c' d (m := m₁) (m' := m₃) hn₁ hm₁ ho₁ ∘ₗ
        genMap T A x i g a b (m := m) (m' := m₁) hn hm ho =
      genMap T A x i g a b' (m := m₂) (m' := m₃) hn₂ hm₂ ho₂ ∘ₗ
        genMap T A x i' g' c d' (m := m) (m' := m₂) hn' hm' ho' := by
  rcases g with ⟨⟨⟩⟩ | _ | _ <;> rcases g' with ⟨⟨⟩⟩ | _ | _
  -- dot and dot
  · obtain rfl := eq_of_place hn hm ho
    obtain rfl := eq_of_place hn' hm' ho'
    obtain rfl := eq_of_place hn₁ hm₁ ho₁
    have hn0 := hn
    have hn'0 := hn'
    simp only [DottedTLGen.dom] at hn0 hn'0
    obtain ⟨-, rfl⟩ := h.newNumber_left (show a < m i by omega)
    exact parallelDot_comp_comm T A _ _ hdeg x
  -- dot and cup
  · obtain rfl := eq_of_place hn hm ho
    obtain rfl := eq_of_place hn₂ hm₂ ho₂
    have hn0 := hn
    have hn'0 := hn'
    simp only [DottedTLGen.dom] at hn0 hn'0
    have ha : a < m i := by omega
    obtain ⟨hk, rfl⟩ := h.newNumber_left ha
    have hj : c' ≤ m i' := by omega
    have hp := addPair_eq_of_place hn' hm' ho'
    subst hp
    rw [genMap_cup T A x hn₁ hm₁ ho₁ hj rfl, genMap_dot T A x _ _ _ ha,
      genMap_cup T A x hn' hm' ho' hj rfl]
    refine (parallelDot_comp_birthMap T A hj ⟨i, ⟨a, ha⟩⟩ hdeg x).symm.trans ?_
    exact congrArg (fun z => parallelDot T A z x ∘ₗ birthMap A T hj rfl)
      (parallel_ext (b := ⟨i, ⟨a, _⟩⟩) rfl hk)
  -- dot and cap
  · obtain rfl := eq_of_place hn hm ho
    obtain rfl := eq_of_place hn₂ hm₂ ho₂
    have hn0 := hn
    have hm'0 := hm'
    have hn₂0 := hn₂
    simp only [DottedTLGen.dom, DottedTLGen.cod] at hn0 hm'0 hn₂0
    have ha : a < m₂ i := by omega
    obtain ⟨hk, rfl⟩ := h.newNumber_left ha
    have hj : c' ≤ m₂ i' := by omega
    have hp := addPair_eq_of_place hm' hn' fun j h => (ho' j h).symm
    subst hp
    rw [genMap_cap T A x hn₁ hm₁ ho₁ hj rfl, genMap_dot T A x _ _ _ ha,
      genMap_cap T A x hn' hm' ho' hj rfl]
    refine Eq.trans ?_ (deathMap_comp_parallelDot T A hj ⟨i, ⟨a, ha⟩⟩ hdeg x).symm
    exact congrArg (fun z => deathMap A T hj rfl ∘ₗ parallelDot T A z x)
      (parallel_ext (a := ⟨i, ⟨a, _⟩⟩) rfl hk.symm)
  -- cup and dot
  · obtain rfl := eq_of_place hn' hm' ho'
    obtain rfl := eq_of_place hn₁ hm₁ ho₁
    have hn0 := hn
    have hn'0 := hn'
    simp only [DottedTLGen.dom] at hn0 hn'0
    have hc : c < m i' := by omega
    have hk := h.newNumber_right hc
    have hj : a ≤ m i := by omega
    have hp := addPair_eq_of_place hn hm ho
    subst hp
    rw [genMap_cup T A x hn hm ho hj rfl, genMap_cup T A x hn₂ hm₂ ho₂ hj rfl,
      genMap_dot T A x hn' hm' ho' hc]
    refine Eq.trans ?_ (parallelDot_comp_birthMap T A hj ⟨i', ⟨c, hc⟩⟩ hdeg x)
    exact congrArg (fun z => parallelDot T A z x ∘ₗ birthMap A T hj rfl)
      (parallel_ext (a := ⟨i', ⟨c', _⟩⟩) rfl hk.symm)
  -- cup and cup
  · simp only [DottedTLGen.dom, DottedTLGen.cod] at hn hm hn₁ hm₁ hn' hm' hn₂ hm₂
    have hs := h.sideBySide (by simp)
    have hle : c ≤ c' := by rcases h with ⟨-, rfl⟩ | ⟨q, -, rfl, rfl⟩ <;> simp [DottedTLGen.dom,
      DottedTLGen.cod]
    rw [min_eq_left hle, max_eq_right hle] at hs
    exact birthMap_comp_comm A T hs (by omega) (by omega) (by omega) (by omega)
      (addPair_eq_of_place hn hm ho) (addPair_eq_of_place hn₁ hm₁ ho₁)
      (addPair_eq_of_place hn' hm' ho') (addPair_eq_of_place hn₂ hm₂ ho₂)
  -- cup and cap
  · simp only [DottedTLGen.dom, DottedTLGen.cod] at hn hm hn₁ hm₁ hn' hm' hn₂ hm₂
    have hs := h.sideBySide (by simp)
    have hle : c ≤ c' := by rcases h with ⟨-, rfl⟩ | ⟨q, -, rfl, rfl⟩ <;> simp [DottedTLGen.dom,
      DottedTLGen.cod]
    rw [min_eq_left hle, max_eq_right hle] at hs
    exact deathMap_comp_birthMap_comm A T hs (by omega) (by omega) (by omega) (by omega)
      (addPair_eq_of_place hm' hn' fun j h => (ho' j h).symm)
      (addPair_eq_of_place hn₂ hm₂ ho₂) (addPair_eq_of_place hn hm ho)
      (addPair_eq_of_place hm₁ hn₁ fun j h => (ho₁ j h).symm)
  -- cap and dot
  · obtain rfl := eq_of_place hn' hm' ho'
    obtain rfl := eq_of_place hn₁ hm₁ ho₁
    have hm0 := hm
    have hn₁0 := hn₁
    simp only [DottedTLGen.dom, DottedTLGen.cod] at hm0 hn₁0
    have hc : c' < m₁ i' := by omega
    have hk := h.newNumber_right' hc
    have hj : a ≤ m₁ i := by omega
    have hp := addPair_eq_of_place hm hn fun j h => (ho j h).symm
    subst hp
    rw [genMap_cap T A x hn hm ho hj rfl, genMap_cap T A x hn₂ hm₂ ho₂ hj rfl,
      genMap_dot T A x hn₁ hm₁ ho₁ hc]
    refine (deathMap_comp_parallelDot T A hj ⟨i', ⟨c', hc⟩⟩ hdeg x).trans ?_
    exact congrArg (fun z => deathMap A T hj rfl ∘ₗ parallelDot T A z x)
      (parallel_ext (b := ⟨i', ⟨c, _⟩⟩) rfl hk)
  -- cap and cup
  · simp only [DottedTLGen.dom, DottedTLGen.cod] at hn hm hn₁ hm₁ hn' hm' hn₂ hm₂
    have hs := h.sideBySide (by simp)
    have hle : c' ≤ c := by rcases h with ⟨-, rfl⟩ | ⟨q, -, rfl, rfl⟩ <;> simp [DottedTLGen.dom,
      DottedTLGen.cod]
    rw [min_eq_right hle, max_eq_left hle] at hs
    exact (deathMap_comp_birthMap_comm' A T hs (by omega) (by omega) (by omega) (by omega)
      (addPair_eq_of_place hn₁ hm₁ ho₁) (addPair_eq_of_place hm hn fun j h => (ho j h).symm)
      (addPair_eq_of_place hm₂ hn₂ fun j h => (ho₂ j h).symm)
      (addPair_eq_of_place hn' hm' ho')).symm
  -- cap and cap
  · simp only [DottedTLGen.dom, DottedTLGen.cod] at hn hm hn₁ hm₁ hn' hm' hn₂ hm₂
    have hs := h.sideBySide (by simp)
    have hle : c' ≤ c := by rcases h with ⟨-, rfl⟩ | ⟨q, -, rfl, rfl⟩ <;> simp [DottedTLGen.dom,
      DottedTLGen.cod]
    rw [min_eq_right hle, max_eq_left hle] at hs
    exact (deathMap_comp_comm A T hs (by omega) (by omega) (by omega) (by omega)
      (addPair_eq_of_place hm₂ hn₂ fun j h => (ho₂ j h).symm)
      (addPair_eq_of_place hm' hn' fun j h => (ho' j h).symm)
      (addPair_eq_of_place hm₁ hn₁ fun j h => (ho₁ j h).symm)
      (addPair_eq_of_place hm hn fun j h => (ho j h).symm)).symm

end FoamCat.KirbyColour

end
