import Canon.ChordDiagram.WeightSystem
import Canon.Lemmas.ChordDiagram.OrderCount
import Canon.Lemmas.ChordDiagram.FourTermSmall
import Mathlib.Tactic

/-!
# Tests for weight systems

The values of the extension by zero. The four-term identity satisfied by a weight system, and
conversely; weight systems as linear functionals on the space of chord diagrams. Constant
functions are weight systems. In the orders `0`, `1` and `2` every function is a weight system;
the unframed weight systems are all functions in order `0`, only zero in order `1`, and the
functions that vanish on the diagram with two parallel chords in order `2`. In order `3` the
weight systems are the functions that satisfy the two relations of the example of CDM,
Section 4.1, and the unframed ones are determined by one value; a function on the diagrams of
order `3` that satisfies the one-term relations and is not a weight system.
-/

namespace ChordDiagram
namespace WeightSystemSanity

open Finsupp

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The extension by zero of a function on the diagrams of order `n` takes the value of the
function at a diagram of order `n`. -/
theorem extendByZero_of_order_eq (f : {D : OnCircles 1 // D.order = n} → R) (D : OnCircles 1)
    (h : D.order = n) : extendByZero R n f D = f ⟨D, h⟩ := by
  simp [extendByZero, h]

/-- The extension by zero vanishes at the diagrams of the other orders. -/
theorem extendByZero_of_order_ne (f : {D : OnCircles 1 // D.order = n} → R) (D : OnCircles 1)
    (h : D.order ≠ n) : extendByZero R n f D = 0 := by
  simp [extendByZero, h]

/-- The extension by zero of the constant function `1` on the diagrams of order two, at the
diagram without chords, at the diagram with one chord and at the diagram with two crossing
chords. -/
theorem extendByZero_one_values :
    extendByZero ℤ 2 (fun _ => 1) (OnCircles.mk ![[]] (by decide)) = 0 ∧
      extendByZero ℤ 2 (fun _ => 1) (OnCircles.mk ![[0, 0]] (by decide)) = 0 ∧
      extendByZero ℤ 2 (fun _ => 1) (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact extendByZero_of_order_ne ℤ 2 _ _ (by decide)
  · exact extendByZero_of_order_ne ℤ 2 _ _ (by decide)
  · rw [extendByZero_of_order_eq ℤ 2 _ _ (by decide)]

/-- The value of the extension by zero at the diagram of a code whose standard codes are those
of a diagram `T` of order `n`. -/
theorem extendByZero_mk (f : {D : OnCircles 1 // D.order = n} → R) {w : Fin 1 → List ℕ}
    (g : IsCode w) (T : {D : OnCircles 1 // D.order = n}) (h : codes w = T.1.1) :
    extendByZero R n f (OnCircles.mk w g) = f T := by
  obtain ⟨T, hT⟩ := T
  have e : OnCircles.mk w g = T := Subtype.ext h
  subst e
  exact extendByZero_of_order_eq R n f _ hT

/-- **The four-term identity.** A weight system `f` satisfies
`f D₁ - f D₂ + f D₃ - f D₄ = 0` for the four diagrams of every four-term combination: a chord `a`
and all chords but one foot of a chord `b` are fixed, and the last foot of `b` is put just before
and just after the first foot of `a`, and just before and just after the second foot of `a`. -/
theorem fourTerm_identity {f : {D : OnCircles 1 // D.order = n} → R} (hf : f ∈ weightSystem R n)
    (w : Fin 1 → List ℕ) (a b : ℕ) (c₁ c₂ : Fin 1) (i₁ i₂ : ℕ)
    (h₁ : IsCode (insertAt w c₁ i₁ b)) (h₂ : IsCode (insertAt w c₁ (i₁ + 1) b))
    (h₃ : IsCode (insertAt w c₂ i₂ b)) (h₄ : IsCode (insertAt w c₂ (i₂ + 1) b))
    (ha₁ : (w c₁)[i₁]? = some a) (ha₂ : (w c₂)[i₂]? = some a) (hne : (c₁, i₁) ≠ (c₂, i₂)) :
    extendByZero R n f (OnCircles.mk _ h₁) - extendByZero R n f (OnCircles.mk _ h₂) +
      extendByZero R n f (OnCircles.mk _ h₃) - extendByZero R n f (OnCircles.mk _ h₄) = 0 := by
  have h := hf _ (Submodule.subset_span
    ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩)
  simpa [map_sub, map_add, Finsupp.linearCombination_single] using h

/-- A function that satisfies the four-term identity for all four-term combinations is a weight
system. -/
theorem mem_weightSystem_of_fourTerm_identity {f : {D : OnCircles 1 // D.order = n} → R}
    (hf : ∀ (w : Fin 1 → List ℕ) (a b : ℕ) (c₁ c₂ : Fin 1) (i₁ i₂ : ℕ)
      (h₁ : IsCode (insertAt w c₁ i₁ b)) (h₂ : IsCode (insertAt w c₁ (i₁ + 1) b))
      (h₃ : IsCode (insertAt w c₂ i₂ b)) (h₄ : IsCode (insertAt w c₂ (i₂ + 1) b)),
      (w c₁)[i₁]? = some a → (w c₂)[i₂]? = some a → (c₁, i₁) ≠ (c₂, i₂) →
        extendByZero R n f (OnCircles.mk _ h₁) - extendByZero R n f (OnCircles.mk _ h₂) +
          extendByZero R n f (OnCircles.mk _ h₃) - extendByZero R n f (OnCircles.mk _ h₄) = 0) :
    f ∈ weightSystem R n := by
  intro x hx
  have hle : fourTerm R 1 ≤ LinearMap.ker (Finsupp.linearCombination R (extendByZero R n f)) := by
    refine Submodule.span_le.mpr ?_
    rintro y ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    simpa [map_sub, map_add, Finsupp.linearCombination_single] using
      hf w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne
  exact LinearMap.mem_ker.1 (hle hx)

/-- A function on the diagrams of order `n` is a weight system exactly when its extension by
zero is induced by a linear functional on the space of chord diagrams modulo the four-term
relations. -/
theorem mem_weightSystem_iff_exists_linearMap (f : {D : OnCircles 1 // D.order = n} → R) :
    f ∈ weightSystem R n ↔
      ∃ φ : Space R 1 →ₗ[R] R, ∀ D, φ (Space.of R D) = extendByZero R n f D := by
  constructor
  · intro hf
    exact ⟨(fourTerm R 1).liftQ (Finsupp.linearCombination R (extendByZero R n f))
      (fun x hx => LinearMap.mem_ker.mpr (hf x hx)), fun D =>
        (Finsupp.linearCombination_single R (1 : R) D).trans (one_smul R _)⟩
  · rintro ⟨φ, hφ⟩ x hx
    have h : Finsupp.linearCombination R (extendByZero R n f) =
        φ.comp (fourTerm R 1).mkQ := by
      refine Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
        one_smul]
      exact (hφ D).symm
    have hx0 : (fourTerm R 1).mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
    rw [h]
    exact (congrArg φ hx0).trans (map_zero φ)

/-- Every constant function on the diagrams of order `n` is a weight system: the four diagrams of
a four-term combination have the same order. -/
theorem const_mem_weightSystem (c : R) :
    (fun _ : {D : OnCircles 1 // D.order = n} => c) ∈ weightSystem R n := by
  intro x hx
  have h1 : extendByZero R n (fun _ : {D : OnCircles 1 // D.order = n} => c) =
      c • fun D : OnCircles 1 => if D.order = n then (1 : R) else 0 := by
    funext D
    by_cases hD : D.order = n <;> simp [extendByZero, hD]
  have h2 := LinearMap.mem_ker.1 (fourTerm_le_ker_orderCount R 1 n hx)
  rw [h1]
  have h3 : Finsupp.linearCombination R
      (c • fun D : OnCircles 1 => if D.order = n then (1 : R) else 0) x =
      c • Finsupp.linearCombination R
        (fun D : OnCircles 1 => if D.order = n then (1 : R) else 0) x := by
    simp only [Finsupp.linearCombination_apply, Pi.smul_apply, Finsupp.smul_sum]
    refine Finsupp.sum_congr fun D _ => ?_
    simp only [smul_eq_mul]
    ring
  rw [h3, h2, smul_zero]

/-- An unframed weight system is a weight system. -/
theorem unframedWeightSystem_le : unframedWeightSystem R n ≤ weightSystem R n :=
  fun _ hf => hf.1

/-- An unframed weight system vanishes on the diagrams with an isolated chord. -/
theorem apply_eq_zero_of_hasIsolatedChord {f : {D : OnCircles 1 // D.order = n} → R}
    (hf : f ∈ unframedWeightSystem R n) (D : {D : OnCircles 1 // D.order = n})
    (hD : D.1.HasIsolatedChord) : f D = 0 :=
  hf.2 D hD

/-- A weight system that vanishes on the diagrams with an isolated chord is unframed. -/
theorem mem_unframedWeightSystem_iff (f : {D : OnCircles 1 // D.order = n} → R) :
    f ∈ unframedWeightSystem R n ↔
      f ∈ weightSystem R n ∧ ∀ D : {D : OnCircles 1 // D.order = n},
        D.1.HasIsolatedChord → f D = 0 :=
  Iff.rfl

/-- In the orders `0` and `1` every function is a weight system: a four-term combination has at
least two chords. -/
theorem weightSystem_eq_top_of_lt_two (hn : n < 2) : weightSystem R n = ⊤ := by
  refine eq_top_iff.mpr fun f _ => mem_weightSystem_of_fourTerm_identity R n ?_
  intro w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne
  obtain ⟨l, b', g₁, g₂, g₃, g₄, -, -, hi₁, hi₂, hne', -, e₁, e₂, e₃, e₄⟩ :=
    exists_standard_form w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne
  have h2 := (two_le_order_of_standard_form g₁ hi₁ hi₂ hne').1
  rw [e₁, e₂, e₃, e₄,
    extendByZero_of_order_ne R n f _ (by rw [OnCircles.order_mk_insertIdx hi₁.le]; omega),
    extendByZero_of_order_ne R n f _ (by rw [OnCircles.order_mk_insertIdx hi₁]; omega),
    extendByZero_of_order_ne R n f _ (by rw [OnCircles.order_mk_insertIdx hi₂.le]; omega),
    extendByZero_of_order_ne R n f _ (by rw [OnCircles.order_mk_insertIdx hi₂]; omega)]
  simp

/-- In order `0` every function is an unframed weight system: the diagram without chords has no
isolated chord. -/
theorem unframedWeightSystem_zero : unframedWeightSystem R 0 = ⊤ := by
  refine eq_top_iff.mpr fun f _ => ⟨?_, ?_⟩
  · rw [weightSystem_eq_top_of_lt_two R 0 (by decide)]
    trivial
  · rintro ⟨D, hD⟩ hiso
    have h : ∀ D ∈ OnCircles.ofOrder 1 0, ¬ D.HasIsolatedChord := by decide
    exact absurd hiso (h D ((OnCircles.mem_ofOrder (k := 1) (m := 0) (D := D)).mpr hD))

/-- In order `1` the only unframed weight system is zero: the diagram with one chord has an
isolated chord. -/
theorem unframedWeightSystem_one : unframedWeightSystem R 1 = ⊥ := by
  refine eq_bot_iff.mpr fun f hf => ?_
  rw [Submodule.mem_bot]
  funext D
  obtain ⟨D, hD⟩ := D
  have h : ∀ D ∈ OnCircles.ofOrder 1 1, D.HasIsolatedChord := by decide
  exact hf.2 ⟨D, hD⟩ (h D ((OnCircles.mem_ofOrder (k := 1) (m := 1) (D := D)).mpr hD))

/-- The diagram of order two with two crossing chords, `0 1 0 1`. -/
def crossing : {D : OnCircles 1 // D.order = 2} :=
  ⟨OnCircles.mk ![[0, 1, 0, 1]] (by decide), by decide⟩

/-- The diagram of order two with two parallel chords, `0 1 1 0`. -/
def parallel : {D : OnCircles 1 // D.order = 2} :=
  ⟨OnCircles.mk ![[0, 1, 1, 0]] (by decide), by decide⟩

/-- There are two diagrams of order two, different from each other; in the parallel one both
chords are isolated and in the crossing one none is. -/
theorem order_two_cases :
    (∀ D : {D : OnCircles 1 // D.order = 2}, D = crossing ∨ D = parallel) ∧
      crossing ≠ parallel ∧ ¬ crossing.1.HasIsolatedChord ∧ parallel.1.HasIsolatedChord := by
  refine ⟨?_, by decide, by decide, by decide⟩
  rintro ⟨D, hD⟩
  have h : ∀ D ∈ OnCircles.ofOrder 1 2, D = crossing.1 ∨ D = parallel.1 := by decide
  rcases h D ((OnCircles.mem_ofOrder (k := 1) (m := 2) (D := D)).mpr hD) with e | e
  · exact Or.inl (Subtype.ext e)
  · exact Or.inr (Subtype.ext e)

/-- In order `2` every function is a weight system: the four diagrams of a four-term combination
with two chords cancel in pairs. -/
theorem weightSystem_two : weightSystem R 2 = ⊤ := by
  refine eq_top_iff.mpr fun f _ => mem_weightSystem_of_fourTerm_identity R 2 ?_
  intro w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne
  obtain ⟨l, b', g₁, g₂, g₃, g₄, hl, hb', hi₁, hi₂, hne', ha, e₁, e₂, e₃, e₄⟩ :=
    exists_standard_form w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne
  rw [e₁, e₂, e₃, e₄]
  by_cases hlen : l.length = 3
  · obtain ⟨x₀, x₁, x₂, rfl⟩ := List.length_eq_three.mp hlen
    have h0 : x₀ = 0 := Nat.le_zero.mp (hl 0 (by simp))
    have h1 : x₁ < 2 := Nat.lt_succ_of_le (hl 1 (by simp))
    have h2 : x₂ < 3 := Nat.lt_succ_of_le (hl 2 (by simp))
    subst h0
    obtain ⟨e14, e23⟩ := standard_form_two ⟨x₁, h1⟩ ⟨x₂, h2⟩ ⟨b', hb'⟩ ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩
      (fun h => hne' (congrArg Fin.val h)) ha g₁
    have e14' : OnCircles.mk _ g₁ = OnCircles.mk _ g₄ := Subtype.ext e14
    have e23' : OnCircles.mk _ g₂ = OnCircles.mk _ g₃ := Subtype.ext e23
    rw [e14', e23']
    ring
  · have h2 := (two_le_order_of_standard_form g₁ hi₁ hi₂ hne').2
    rw [extendByZero_of_order_ne R 2 f _ (by rw [OnCircles.order_mk_insertIdx hi₁.le]; omega),
      extendByZero_of_order_ne R 2 f _ (by rw [OnCircles.order_mk_insertIdx hi₁]; omega),
      extendByZero_of_order_ne R 2 f _ (by rw [OnCircles.order_mk_insertIdx hi₂.le]; omega),
      extendByZero_of_order_ne R 2 f _ (by rw [OnCircles.order_mk_insertIdx hi₂]; omega)]
    simp

/-- The unframed weight systems of order `2` are the functions that vanish on the diagram with
two parallel chords. -/
theorem mem_unframedWeightSystem_two_iff (f : {D : OnCircles 1 // D.order = 2} → R) :
    f ∈ unframedWeightSystem R 2 ↔ f parallel = 0 := by
  constructor
  · intro hf
    exact hf.2 _ order_two_cases.2.2.2
  · intro h
    refine ⟨by rw [weightSystem_two]; trivial, ?_⟩
    intro D hiso
    rcases order_two_cases.1 D with rfl | rfl
    · exact absurd hiso order_two_cases.2.2.1
    · exact h

/-- The function that is `1` on the diagram with two crossing chords and `0` on the diagram with
two parallel chords is an unframed weight system of order `2`. -/
theorem single_crossing_mem_unframedWeightSystem :
    Pi.single crossing (1 : R) ∈ unframedWeightSystem R 2 := by
  rw [mem_unframedWeightSystem_two_iff]
  exact Pi.single_eq_of_ne (Ne.symm order_two_cases.2.1) _

/-- The function that is `1` on the diagram with two parallel chords and `0` on the diagram with
two crossing chords is a weight system of order `2`, and over a ring with `0 ≠ 1` it is not
unframed. -/
theorem single_parallel_mem_weightSystem_not_mem_unframedWeightSystem [Nontrivial R] :
    Pi.single parallel (1 : R) ∈ weightSystem R 2 ∧
      Pi.single parallel (1 : R) ∉ unframedWeightSystem R 2 := by
  refine ⟨by rw [weightSystem_two]; trivial, ?_⟩
  rw [mem_unframedWeightSystem_two_iff, Pi.single_eq_same]
  exact one_ne_zero

/-- The diagram of order three with three chords side by side, `0 0 1 1 2 2`: no two chords
cross and no chord separates the two others. -/
def threeApart : {D : OnCircles 1 // D.order = 3} :=
  ⟨OnCircles.mk ![[0, 0, 1, 1, 2, 2]] (by decide), by decide⟩

/-- The diagram of order three with three parallel chords, `0 0 1 2 2 1`: no two chords cross
and the chord `1` separates the two others. -/
def threeParallel : {D : OnCircles 1 // D.order = 3} :=
  ⟨OnCircles.mk ![[0, 0, 1, 2, 2, 1]] (by decide), by decide⟩

/-- The diagram of order three with two crossing chords and a chord aside, `0 0 1 2 1 2`. -/
def crossingApart : {D : OnCircles 1 // D.order = 3} :=
  ⟨OnCircles.mk ![[0, 0, 1, 2, 1, 2]] (by decide), by decide⟩

/-- The diagram of order three in which one chord crosses the two others, which do not cross
each other, `0 1 0 2 1 2`. -/
def chain : {D : OnCircles 1 // D.order = 3} :=
  ⟨OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide), by decide⟩

/-- The diagram of order three with three chords crossing pairwise, `0 1 2 0 1 2`. -/
def triangle : {D : OnCircles 1 // D.order = 3} :=
  ⟨OnCircles.mk ![[0, 1, 2, 0, 1, 2]] (by decide), by decide⟩

/-- There are five diagrams of order three. -/
theorem order_three_cases (D : {D : OnCircles 1 // D.order = 3}) :
    D = threeApart ∨ D = threeParallel ∨ D = crossingApart ∨ D = chain ∨ D = triangle := by
  obtain ⟨D, hD⟩ := D
  have h : ∀ D ∈ OnCircles.ofOrder 1 3, D = threeApart.1 ∨ D = threeParallel.1 ∨
      D = crossingApart.1 ∨ D = chain.1 ∨ D = triangle.1 := by decide +kernel
  rcases h D ((OnCircles.mem_ofOrder (k := 1) (m := 3) (D := D)).mpr hD) with e | e | e | e | e
  · exact Or.inl (Subtype.ext e)
  · exact Or.inr (Or.inl (Subtype.ext e))
  · exact Or.inr (Or.inr (Or.inl (Subtype.ext e)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext e))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Subtype.ext e))))

/-- The five diagrams of order three are different from each other. -/
theorem order_three_ne :
    threeApart ≠ threeParallel ∧ threeApart ≠ crossingApart ∧ threeApart ≠ chain ∧
      threeApart ≠ triangle ∧ threeParallel ≠ crossingApart ∧ threeParallel ≠ chain ∧
      threeParallel ≠ triangle ∧ crossingApart ≠ chain ∧ crossingApart ≠ triangle ∧
      chain ≠ triangle := by
  decide +kernel

/-- Of the five diagrams of order three, three have an isolated chord. -/
theorem hasIsolatedChord_three :
    threeApart.1.HasIsolatedChord ∧ threeParallel.1.HasIsolatedChord ∧
      crossingApart.1.HasIsolatedChord ∧ ¬ chain.1.HasIsolatedChord ∧
      ¬ triangle.1.HasIsolatedChord := by
  decide +kernel

/-- The two four-term relations of order `3` (CDM, the example of Section 4.1). A weight system
of order `3` takes the same value at the diagram with three chords side by side and at the
diagram with three parallel chords; and its value at the diagram with two crossing chords and a
chord aside, minus twice its value at the diagram in which one chord crosses the two others, plus
its value at the diagram with three chords crossing pairwise, is zero. -/
theorem relations_of_mem_weightSystem_three {f : {D : OnCircles 1 // D.order = 3} → R}
    (hf : f ∈ weightSystem R 3) :
    f threeApart = f threeParallel ∧ f crossingApart - 2 * f chain + f triangle = 0 := by
  constructor
  · have h := fourTerm_identity R 3 hf ![[0, 0, 1, 1, 2]] 0 2 0 0 0 1 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [extendByZero_mk R 3 f _ threeApart (by decide +kernel),
      extendByZero_mk R 3 f _ crossingApart (by decide +kernel),
      extendByZero_mk R 3 f _ threeParallel (by decide +kernel)] at h
    linear_combination h
  · have h := fourTerm_identity R 3 hf ![[0, 1, 0, 1, 2]] 0 2 0 0 0 2 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [extendByZero_mk R 3 f _ crossingApart (by decide +kernel),
      extendByZero_mk R 3 f _ chain (by decide +kernel),
      extendByZero_mk R 3 f _ triangle (by decide +kernel),
      extendByZero_mk R 3 f _ chain (by decide +kernel)] at h
    linear_combination h

/-- The weight systems of order `3` are the functions that satisfy the two four-term relations of
order `3` (CDM, the example of Section 4.1): every four-term combination of diagrams with three
chords cancels in pairs or is one of these two relations, up to sign. -/
theorem mem_weightSystem_three_iff (f : {D : OnCircles 1 // D.order = 3} → R) :
    f ∈ weightSystem R 3 ↔
      f threeApart = f threeParallel ∧ f crossingApart - 2 * f chain + f triangle = 0 := by
  refine ⟨relations_of_mem_weightSystem_three R, ?_⟩
  rintro ⟨hr₁, hr₂⟩
  refine mem_weightSystem_of_fourTerm_identity R 3 ?_
  intro w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne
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
      rw [e23', extendByZero_mk R 3 f g₁ threeApart k₁,
        extendByZero_mk R 3 f g₄ threeParallel k₄]
      linear_combination hr₁
    · have e23' : OnCircles.mk _ g₂ = OnCircles.mk _ g₃ := Subtype.ext e23
      rw [e23', extendByZero_mk R 3 f g₁ threeParallel k₁,
        extendByZero_mk R 3 f g₄ threeApart k₄]
      linear_combination -hr₁
    · have e14' : OnCircles.mk _ g₁ = OnCircles.mk _ g₄ := Subtype.ext e14
      rw [e14', extendByZero_mk R 3 f g₂ threeApart k₂,
        extendByZero_mk R 3 f g₃ threeParallel k₃]
      linear_combination -hr₁
    · have e14' : OnCircles.mk _ g₁ = OnCircles.mk _ g₄ := Subtype.ext e14
      rw [e14', extendByZero_mk R 3 f g₂ threeParallel k₂,
        extendByZero_mk R 3 f g₃ threeApart k₃]
      linear_combination hr₁
    · rw [extendByZero_mk R 3 f g₁ crossingApart k₁, extendByZero_mk R 3 f g₂ chain k₂,
        extendByZero_mk R 3 f g₃ triangle k₃, extendByZero_mk R 3 f g₄ chain k₄]
      linear_combination hr₂
    · rw [extendByZero_mk R 3 f g₁ triangle k₁, extendByZero_mk R 3 f g₂ chain k₂,
        extendByZero_mk R 3 f g₃ crossingApart k₃, extendByZero_mk R 3 f g₄ chain k₄]
      linear_combination hr₂
    · rw [extendByZero_mk R 3 f g₁ chain k₁, extendByZero_mk R 3 f g₂ crossingApart k₂,
        extendByZero_mk R 3 f g₃ chain k₃, extendByZero_mk R 3 f g₄ triangle k₄]
      linear_combination -hr₂
    · rw [extendByZero_mk R 3 f g₁ chain k₁, extendByZero_mk R 3 f g₂ triangle k₂,
        extendByZero_mk R 3 f g₃ chain k₃, extendByZero_mk R 3 f g₄ crossingApart k₄]
      linear_combination -hr₂
  · have h2 := (two_le_order_of_standard_form g₁ hi₁ hi₂ hne').2
    rw [extendByZero_of_order_ne R 3 f _ (by rw [OnCircles.order_mk_insertIdx hi₁.le]; omega),
      extendByZero_of_order_ne R 3 f _ (by rw [OnCircles.order_mk_insertIdx hi₁]; omega),
      extendByZero_of_order_ne R 3 f _ (by rw [OnCircles.order_mk_insertIdx hi₂.le]; omega),
      extendByZero_of_order_ne R 3 f _ (by rw [OnCircles.order_mk_insertIdx hi₂]; omega)]
    simp

/-- The unframed weight systems of order `3` are the functions that vanish on the three diagrams
with an isolated chord and whose value at the diagram with three chords crossing pairwise is
twice the value at the diagram in which one chord crosses the two others. -/
theorem mem_unframedWeightSystem_three_iff (f : {D : OnCircles 1 // D.order = 3} → R) :
    f ∈ unframedWeightSystem R 3 ↔
      f threeApart = 0 ∧ f threeParallel = 0 ∧ f crossingApart = 0 ∧
        f triangle = 2 * f chain := by
  obtain ⟨i₁, i₂, i₃, i₄, i₅⟩ := hasIsolatedChord_three
  constructor
  · intro hf
    have h₃ := hf.2 crossingApart i₃
    refine ⟨hf.2 _ i₁, hf.2 _ i₂, h₃, ?_⟩
    have hr := (relations_of_mem_weightSystem_three R hf.1).2
    rw [h₃] at hr
    linear_combination hr
  · rintro ⟨h₁, h₂, h₃, h₅⟩
    refine ⟨(mem_weightSystem_three_iff R f).mpr ⟨by rw [h₁, h₂], by rw [h₃, h₅]; ring⟩, ?_⟩
    intro D hiso
    rcases order_three_cases D with rfl | rfl | rfl | rfl | rfl
    · exact h₁
    · exact h₂
    · exact h₃
    · exact absurd hiso i₄
    · exact absurd hiso i₅

/-- An unframed weight system of order `3` is determined by its value at the diagram in which one
chord crosses the two others. -/
theorem unframedWeightSystem_three_ext {f g : {D : OnCircles 1 // D.order = 3} → R}
    (hf : f ∈ unframedWeightSystem R 3) (hg : g ∈ unframedWeightSystem R 3)
    (h : f chain = g chain) : f = g := by
  obtain ⟨f₁, f₂, f₃, f₅⟩ := (mem_unframedWeightSystem_three_iff R f).mp hf
  obtain ⟨g₁, g₂, g₃, g₅⟩ := (mem_unframedWeightSystem_three_iff R g).mp hg
  funext D
  rcases order_three_cases D with rfl | rfl | rfl | rfl | rfl
  · rw [f₁, g₁]
  · rw [f₂, g₂]
  · rw [f₃, g₃]
  · exact h
  · rw [f₅, g₅, h]

/-- Every element of the ring is the value of an unframed weight system of order `3` at the
diagram in which one chord crosses the two others. -/
theorem exists_mem_unframedWeightSystem_three (r : R) :
    ∃ f ∈ unframedWeightSystem R 3, f chain = r := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀⟩ := order_three_ne
  refine ⟨Pi.single chain r + Pi.single triangle (2 * r), ?_, ?_⟩
  · rw [mem_unframedWeightSystem_three_iff]
    simp only [Pi.add_apply]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Pi.single_eq_of_ne n₃, Pi.single_eq_of_ne n₄, add_zero]
    · rw [Pi.single_eq_of_ne n₆, Pi.single_eq_of_ne n₇, add_zero]
    · rw [Pi.single_eq_of_ne n₈, Pi.single_eq_of_ne n₉, add_zero]
    · rw [Pi.single_eq_of_ne (Ne.symm n₁₀), Pi.single_eq_same, Pi.single_eq_same,
        Pi.single_eq_of_ne n₁₀]
      ring
  · simp only [Pi.add_apply]
    rw [Pi.single_eq_same, Pi.single_eq_of_ne n₁₀, add_zero]

/-- A function that is not a weight system: over a ring with `0 ≠ 1`, the function on the
diagrams of order `3` that is `1` on the diagram with three chords crossing pairwise and `0` on
the four other diagrams. It vanishes on the diagrams with an isolated chord, so it satisfies the
one-term relations, but it is not an unframed weight system either. -/
theorem single_triangle_not_mem_weightSystem [Nontrivial R] :
    Pi.single triangle (1 : R) ∉ weightSystem R 3 ∧
      (∀ D : {D : OnCircles 1 // D.order = 3}, D.1.HasIsolatedChord →
        (Pi.single triangle (1 : R) : {D : OnCircles 1 // D.order = 3} → R) D = 0) ∧
      Pi.single triangle (1 : R) ∉ unframedWeightSystem R 3 := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀⟩ := order_three_ne
  have hnot : Pi.single triangle (1 : R) ∉ weightSystem R 3 := by
    intro h
    have hr := (relations_of_mem_weightSystem_three R h).2
    rw [Pi.single_eq_of_ne n₉, Pi.single_eq_of_ne n₁₀, Pi.single_eq_same] at hr
    simp at hr
  refine ⟨hnot, ?_, fun h => hnot h.1⟩
  intro D hiso
  refine Pi.single_eq_of_ne ?_ _
  rintro rfl
  exact hasIsolatedChord_three.2.2.2.2 hiso

end WeightSystemSanity
end ChordDiagram
