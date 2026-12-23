import Canon.ChordDiagram.FourTermLaw
import Canon.ChordDiagram.WeightSystemRelations.Sanity
import Canon.ChordDiagram.WeightSystem.Sanity
import Mathlib.Tactic

/-!
# Tests for the four-term relations of a function on chord diagrams

The four diagrams of a configuration have the same order, at least two. The configurations with
two chords and the two configurations with three chords of the example of CDM, Section 4.1. A
function satisfies the four-term relations exactly when it lies in `ChordDiagram.weightSystem`,
that is, when its linear extension kills the span of the four-term combinations, and exactly when
it is induced by a linear functional on the space of chord diagrams. Constant functions, sums and
multiples; every function in the orders below three; the two relations of order three, with a
function that counts the crossings and a function that fails; the functions of order three that
satisfy the relations are given by three free values. These functions are the framed weight
systems, and they need not vanish on a diagram with an isolated chord.
-/

namespace ChordDiagram
namespace FourTermLawSanity

open WeightSystemSanity

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The order of the diagram obtained by putting a letter into the word of a code on one
circle. -/
theorem order_mk_insertAt (w : Fin 1 → List ℕ) (i b : ℕ) (hi : i ≤ (w 0).length)
    (h : IsCode (insertAt w 0 i b)) : (OnCircles.mk _ h).order = ((w 0).length + 1) / 2 := by
  rw [OnCircles.order_mk, Fin.sum_univ_one]
  simp only [insertAt, Function.update_self]
  rw [List.length_insertIdx_of_le_length hi]

/-- The extension by zero of a function on the diagrams of order `n` takes the value of the
function at a diagram of order `n`. -/
theorem extendByZero_val (f : {D : OnCircles 1 // D.order = n} → R)
    (D : {D : OnCircles 1 // D.order = n}) : extendByZero R n f D.1 = f D := by
  obtain ⟨D, hD⟩ := D
  exact extendByZero_of_order_eq R n f D hD

/-! ### Configurations -/

/-- The four diagrams of a configuration have the same number of chords, so that the relations
for the diagrams of order `n` are all the relations that involve a diagram of order `n`. -/
theorem order_eq_of_isFourTermQuadruple {D₁ D₂ D₃ D₄ : OnCircles 1}
    (h : IsFourTermQuadruple D₁ D₂ D₃ D₄) :
    D₂.order = D₁.order ∧ D₃.order = D₁.order ∧ D₄.order = D₁.order := by
  obtain ⟨w, a, b, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, -, rfl, rfl, rfl, rfl⟩ := h
  have hi₁ : i₁ < (w 0).length := (List.getElem?_eq_some_iff.mp ha₁).1
  have hi₂ : i₂ < (w 0).length := (List.getElem?_eq_some_iff.mp ha₂).1
  rw [order_mk_insertAt w i₁ b hi₁.le h₁, order_mk_insertAt w (i₁ + 1) b hi₁ h₂,
    order_mk_insertAt w i₂ b hi₂.le h₃, order_mk_insertAt w (i₂ + 1) b hi₂ h₄]
  exact ⟨rfl, rfl, rfl⟩

/-- The diagrams of a configuration have at least two chords: the fixed one and the moving
one. -/
theorem two_le_order_of_isFourTermQuadruple {D₁ D₂ D₃ D₄ : OnCircles 1}
    (h : IsFourTermQuadruple D₁ D₂ D₃ D₄) : 2 ≤ D₁.order := by
  obtain ⟨w, a, b, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl, rfl, rfl, rfl⟩ := h
  have hi₁ : i₁ < (w 0).length := (List.getElem?_eq_some_iff.mp ha₁).1
  have hi₂ : i₂ < (w 0).length := (List.getElem?_eq_some_iff.mp ha₂).1
  rw [order_mk_insertAt w i₁ b hi₁.le h₁]
  have hlen := h₁.length_flat
  rw [length_flat, Fin.sum_univ_one] at hlen
  simp only [insertAt, Function.update_self] at hlen
  rw [List.length_insertIdx_of_le_length hi₁.le] at hlen
  omega

/-- Either foot of the fixed chord may be taken first: the diagrams are the same, and so is the
relation `f D₁ - f D₂ + f D₃ - f D₄ = 0`. -/
theorem isFourTermQuadruple_swap {D₁ D₂ D₃ D₄ : OnCircles 1}
    (h : IsFourTermQuadruple D₁ D₂ D₃ D₄) : IsFourTermQuadruple D₃ D₄ D₁ D₂ := by
  obtain ⟨w, a, b, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, e₁, e₂, e₃, e₄⟩ := h
  exact ⟨w, a, b, i₂, i₁, h₃, h₄, h₁, h₂, ha₂, ha₁, hne.symm, e₃, e₄, e₁, e₂⟩

/-- The configuration with two chords: the fixed chord `0 0` and a point after it. The free foot
of the moving chord gives the diagram with two parallel chords before the first foot and after
the second foot, and the diagram with two crossing chords between the feet. -/
theorem isFourTermQuadruple_two :
    IsFourTermQuadruple parallel.1 crossing.1 crossing.1 parallel.1 :=
  ⟨![[0, 0, 1]], 0, 1, 0, 1, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

/-- The first configuration of order three of the example of CDM, Section 4.1: two chords side
by side and a point after them; the free foot goes around the first chord. -/
theorem isFourTermQuadruple_three_first :
    IsFourTermQuadruple threeApart.1 crossingApart.1 crossingApart.1 threeParallel.1 :=
  ⟨![[0, 0, 1, 1, 2]], 0, 2, 0, 1, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- The second configuration of order three: two crossing chords and a point after them; the free
foot goes around one of the two chords. -/
theorem isFourTermQuadruple_three_second :
    IsFourTermQuadruple crossingApart.1 chain.1 triangle.1 chain.1 :=
  ⟨![[0, 1, 0, 1, 2]], 0, 2, 0, 2, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-! ### The four-term relations -/

/-- A function satisfies the four-term relations exactly when it is an element of
`ChordDiagram.weightSystem`: its linear extension to the free module on the chord diagrams
vanishes on the span of the four-term combinations. -/
theorem satisfiesFourTermRelations_iff_mem_weightSystem
    (f : {D : OnCircles 1 // D.order = n} → R) :
    SatisfiesFourTermRelations f ↔ f ∈ weightSystem R n := by
  constructor
  · intro hf
    refine mem_weightSystem_of_fourTerm_identity R n ?_
    intro w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne
    have hc₁ : c₁ = 0 := Subsingleton.elim _ _
    have hc₂ : c₂ = 0 := Subsingleton.elim _ _
    subst hc₁ hc₂
    have hi₁ : i₁ < (w 0).length := (List.getElem?_eq_some_iff.mp ha₁).1
    have hi₂ : i₂ < (w 0).length := (List.getElem?_eq_some_iff.mp ha₂).1
    have hne' : i₁ ≠ i₂ := fun h => hne (by rw [h])
    have o₁ := order_mk_insertAt w i₁ b hi₁.le h₁
    have o₂ := order_mk_insertAt w (i₁ + 1) b hi₁ h₂
    have o₃ := order_mk_insertAt w i₂ b hi₂.le h₃
    have o₄ := order_mk_insertAt w (i₂ + 1) b hi₂ h₄
    by_cases hn : ((w 0).length + 1) / 2 = n
    · have h := hf ⟨_, o₁.trans hn⟩ ⟨_, o₂.trans hn⟩ ⟨_, o₃.trans hn⟩ ⟨_, o₄.trans hn⟩
        ⟨w, a, b, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne', rfl, rfl, rfl, rfl⟩
      rw [extendByZero_of_order_eq R n f _ (o₁.trans hn),
        extendByZero_of_order_eq R n f _ (o₂.trans hn),
        extendByZero_of_order_eq R n f _ (o₃.trans hn),
        extendByZero_of_order_eq R n f _ (o₄.trans hn)]
      exact h
    · rw [extendByZero_of_order_ne R n f _ (by rw [o₁]; exact hn),
        extendByZero_of_order_ne R n f _ (by rw [o₂]; exact hn),
        extendByZero_of_order_ne R n f _ (by rw [o₃]; exact hn),
        extendByZero_of_order_ne R n f _ (by rw [o₄]; exact hn)]
      simp
  · rintro hf D₁ D₂ D₃ D₄ ⟨w, a, b, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, e₁, e₂, e₃, e₄⟩
    have h := fourTerm_identity R n hf w a b 0 0 i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂
      (fun h => hne (congrArg Prod.snd h))
    rw [← e₁, ← e₂, ← e₃, ← e₄, extendByZero_val, extendByZero_val, extendByZero_val,
      extendByZero_val] at h
    exact h

/-- The functions that satisfy the four-term relations are the restrictions to the diagrams of
order `n` of the linear functionals on the space of chord diagrams modulo the four-term
relations. -/
theorem satisfiesFourTermRelations_iff_exists_linearMap
    (f : {D : OnCircles 1 // D.order = n} → R) :
    SatisfiesFourTermRelations f ↔
      ∃ φ : Space R 1 →ₗ[R] R, ∀ D : {D : OnCircles 1 // D.order = n},
        φ (Space.of R D.1) = f D := by
  rw [satisfiesFourTermRelations_iff_mem_weightSystem]
  constructor
  · intro hf
    obtain ⟨φ, hφ⟩ := (mem_weightSystem_iff_exists_linearMap R n f).mp hf
    exact ⟨φ, fun D => (hφ D.1).trans (extendByZero_val R n f D)⟩
  · rintro ⟨φ, hφ⟩
    refine (satisfiesFourTermRelations_iff_mem_weightSystem R n f).mp ?_
    rintro D₁ D₂ D₃ D₄ ⟨w, a, b, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, e₁, e₂, e₃, e₄⟩
    have hx : Finsupp.single (OnCircles.mk _ h₁) (1 : R) - Finsupp.single (OnCircles.mk _ h₂) 1
        + Finsupp.single (OnCircles.mk _ h₃) 1 - Finsupp.single (OnCircles.mk _ h₄) 1
        ∈ fourTerm R 1 :=
      Submodule.subset_span ⟨w, a, b, 0, 0, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂,
        fun h => hne (congrArg Prod.snd h), rfl⟩
    have h0 : (φ.comp (fourTerm R 1).mkQ) (Finsupp.single (OnCircles.mk _ h₁) (1 : R)
        - Finsupp.single (OnCircles.mk _ h₂) 1 + Finsupp.single (OnCircles.mk _ h₃) 1
        - Finsupp.single (OnCircles.mk _ h₄) 1) = 0 :=
      (congrArg φ ((Submodule.Quotient.mk_eq_zero (fourTerm R 1)).mpr hx)).trans (map_zero φ)
    rw [map_sub, map_add, map_sub] at h0
    rw [← hφ D₁, ← hφ D₂, ← hφ D₃, ← hφ D₄, e₁, e₂, e₃, e₄]
    exact h0

/-- Every constant function satisfies the four-term relations. -/
theorem satisfiesFourTermRelations_const (c : R) :
    SatisfiesFourTermRelations (fun _ : {D : OnCircles 1 // D.order = n} => c) := by
  intro D₁ D₂ D₃ D₄ _
  ring

/-- The sum of two functions that satisfy the four-term relations satisfies them. -/
theorem satisfiesFourTermRelations_add {f g : {D : OnCircles 1 // D.order = n} → R}
    (hf : SatisfiesFourTermRelations f) (hg : SatisfiesFourTermRelations g) :
    SatisfiesFourTermRelations (f + g) := by
  intro D₁ D₂ D₃ D₄ h
  simp only [Pi.add_apply]
  linear_combination hf D₁ D₂ D₃ D₄ h + hg D₁ D₂ D₃ D₄ h

/-- A multiple of a function that satisfies the four-term relations satisfies them. -/
theorem satisfiesFourTermRelations_smul (c : R) {f : {D : OnCircles 1 // D.order = n} → R}
    (hf : SatisfiesFourTermRelations f) : SatisfiesFourTermRelations (c • f) := by
  intro D₁ D₂ D₃ D₄ h
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination c * hf D₁ D₂ D₃ D₄ h

/-- In the orders `0` and `1` there is no configuration, and every function satisfies the
four-term relations. -/
theorem satisfiesFourTermRelations_of_lt_two (hn : n < 2)
    (f : {D : OnCircles 1 // D.order = n} → R) : SatisfiesFourTermRelations f := by
  intro D₁ D₂ D₃ D₄ h
  have h2 := two_le_order_of_isFourTermQuadruple h
  rw [D₁.2] at h2
  omega

/-- In order `2` every function satisfies the four-term relations: in each configuration the
four diagrams cancel in pairs. -/
theorem satisfiesFourTermRelations_two (f : {D : OnCircles 1 // D.order = 2} → R) :
    SatisfiesFourTermRelations f := by
  rw [satisfiesFourTermRelations_iff_mem_weightSystem, weightSystem_two]
  trivial

/-- In order `3` the four-term relations amount to the two relations of the example of CDM,
Section 4.1: the function takes the same value at the diagram with three chords side by side
and at the diagram with three parallel chords, and its value at the diagram with two crossing
chords and a chord aside, minus twice its value at the diagram in which one chord crosses the
two others, plus its value at the diagram with three chords crossing pairwise, is zero. -/
theorem satisfiesFourTermRelations_three_iff (f : {D : OnCircles 1 // D.order = 3} → R) :
    SatisfiesFourTermRelations f ↔
      f threeApart = f threeParallel ∧ f crossingApart - 2 * f chain + f triangle = 0 := by
  rw [satisfiesFourTermRelations_iff_mem_weightSystem, mem_weightSystem_three_iff]

/-- The two relations of order three, read off from the two configurations. -/
theorem relations_of_satisfiesFourTermRelations_three
    {f : {D : OnCircles 1 // D.order = 3} → R} (hf : SatisfiesFourTermRelations f) :
    f threeApart - f crossingApart + f crossingApart - f threeParallel = 0 ∧
      f crossingApart - f chain + f triangle - f chain = 0 :=
  ⟨hf _ _ _ _ isFourTermQuadruple_three_first, hf _ _ _ _ isFourTermQuadruple_three_second⟩

/-- The number of pairs of crossing chords of a diagram of order three: `0` for three chords
side by side and for three parallel chords, `1`, `2` and `3` for the diagrams with one, two and
three crossings. -/
def crossingNumber (D : {D : OnCircles 1 // D.order = 3}) : R :=
  if D = crossingApart then 1 else if D = chain then 2 else if D = triangle then 3 else 0

/-- The number of pairs of crossing chords satisfies the four-term relations in order `3`. -/
theorem satisfiesFourTermRelations_crossingNumber :
    SatisfiesFourTermRelations (crossingNumber R) := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀⟩ := order_three_ne
  rw [satisfiesFourTermRelations_three_iff]
  refine ⟨?_, ?_⟩
  · simp only [crossingNumber, n₂, n₃, n₄, n₅, n₆, n₇, if_false]
  · simp only [crossingNumber, n₈, n₉, n₁₀, n₈.symm, n₉.symm, n₁₀.symm, if_true, if_false]
    ring

/-- Over a ring with `0 ≠ 1`, the function on the diagrams of order `3` that is `1` on the
diagram with three chords crossing pairwise and `0` elsewhere does not satisfy the four-term
relations. -/
theorem not_satisfiesFourTermRelations_single_triangle [Nontrivial R] :
    ¬ SatisfiesFourTermRelations
      (Pi.single triangle (1 : R) : {D : OnCircles 1 // D.order = 3} → R) := by
  rw [satisfiesFourTermRelations_iff_mem_weightSystem]
  exact (single_triangle_not_mem_weightSystem R).1

/-- Three diagrams with two crossing chords and one with two parallel chords are not the
diagrams of a configuration: the indicator function of the crossing diagram would violate the
relation. -/
theorem not_isFourTermQuadruple_two :
    ¬ IsFourTermQuadruple crossing.1 crossing.1 crossing.1 parallel.1 := by
  intro h
  have hf := satisfiesFourTermRelations_two ℤ (Pi.single crossing (1 : ℤ)) crossing crossing
    crossing parallel h
  rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm order_two_cases.2.1)] at hf
  norm_num at hf

/-! ### Weight systems -/

/-- The functions that satisfy the four-term relations are the framed weight systems of order
`n` (`ChordDiagram.IsFramedWeightSystem`). -/
theorem satisfiesFourTermRelations_iff_isFramedWeightSystem
    (f : {D : OnCircles 1 // D.order = n} → R) :
    SatisfiesFourTermRelations f ↔ IsFramedWeightSystem R n f :=
  (satisfiesFourTermRelations_iff_mem_weightSystem R n f).trans
    (WeightSystemRelationsSanity.isFramedWeightSystem_iff_mem R n f).symm

/-- The functions on the diagrams of order `n` that satisfy the four-term relations make up the
carrier of the submodule `ChordDiagram.weightSystem R n` of the module of all functions. -/
theorem setOf_satisfiesFourTermRelations :
    {f : {D : OnCircles 1 // D.order = n} → R | SatisfiesFourTermRelations f}
      = (weightSystem R n : Set ({D : OnCircles 1 // D.order = n} → R)) :=
  Set.ext fun f => satisfiesFourTermRelations_iff_mem_weightSystem R n f

/-- The four-term relations say nothing about isolated chords: over a ring with `0 ≠ 1`, the
function that is `1` on the diagram with two parallel chords and `0` on the diagram with two
crossing chords satisfies them, although the diagram with two parallel chords has an isolated
chord; this function is not an unframed weight system. -/
theorem satisfiesFourTermRelations_single_parallel [Nontrivial R] :
    SatisfiesFourTermRelations
        (Pi.single parallel (1 : R) : {D : OnCircles 1 // D.order = 2} → R) ∧
      parallel.1.HasIsolatedChord ∧
      (Pi.single parallel (1 : R) : {D : OnCircles 1 // D.order = 2} → R) parallel ≠ 0 ∧
      Pi.single parallel (1 : R) ∉ unframedWeightSystem R 2 := by
  refine ⟨satisfiesFourTermRelations_two R _, order_two_cases.2.2.2, ?_,
    (single_parallel_mem_weightSystem_not_mem_unframedWeightSystem R).2⟩
  rw [Pi.single_eq_same]
  exact one_ne_zero

/-- A function on the diagrams of order `3` that satisfies the four-term relations is determined
by its values at the diagram with three chords side by side, at the diagram with two crossing
chords and a chord aside, and at the diagram in which one chord crosses the two others. -/
theorem satisfiesFourTermRelations_three_ext {f g : {D : OnCircles 1 // D.order = 3} → R}
    (hf : SatisfiesFourTermRelations f) (hg : SatisfiesFourTermRelations g)
    (h₁ : f threeApart = g threeApart) (h₂ : f crossingApart = g crossingApart)
    (h₃ : f chain = g chain) : f = g := by
  obtain ⟨f₁, f₂⟩ := (satisfiesFourTermRelations_three_iff R f).mp hf
  obtain ⟨g₁, g₂⟩ := (satisfiesFourTermRelations_three_iff R g).mp hg
  funext D
  rcases order_three_cases D with rfl | rfl | rfl | rfl | rfl
  · exact h₁
  · rw [← f₁, ← g₁, h₁]
  · exact h₂
  · exact h₃
  · linear_combination f₂ - g₂ - h₂ + 2 * h₃

/-- Every three elements of the ring are the values at these three diagrams of a function that
satisfies the four-term relations in order `3`; so these functions form a free module of rank
three. -/
theorem exists_satisfiesFourTermRelations_three (r s t : R) :
    ∃ f : {D : OnCircles 1 // D.order = 3} → R, SatisfiesFourTermRelations f ∧
      f threeApart = r ∧ f crossingApart = s ∧ f chain = t := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀⟩ := order_three_ne
  refine ⟨fun D => if D = threeApart then r else if D = threeParallel then r else
    if D = crossingApart then s else if D = chain then t else 2 * t - s, ?_, ?_, ?_, ?_⟩
  · rw [satisfiesFourTermRelations_three_iff]
    refine ⟨?_, ?_⟩
    · simp only [n₁.symm, if_true, if_false]
    · simp only [n₂.symm, n₃.symm, n₄.symm, n₅.symm, n₆.symm, n₇.symm, n₈.symm, n₉.symm, n₁₀.symm,
        if_true, if_false]
      ring
  · simp only [if_true]
  · simp only [n₂.symm, n₅.symm, if_true, if_false]
  · simp only [n₃.symm, n₆.symm, n₈.symm, if_true, if_false]

end FourTermLawSanity
end ChordDiagram
