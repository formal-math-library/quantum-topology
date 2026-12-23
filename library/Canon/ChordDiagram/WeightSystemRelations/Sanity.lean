import Canon.ChordDiagram.WeightSystemRelations
import Canon.ChordDiagram.WeightSystem.Sanity
import Canon.Lemmas.ChordDiagram.ChordsMeet

/-!
# Weight systems and the one-term relations as properties of a function: tests

The framed weight systems are the elements of the module `ChordDiagram.weightSystem`, which is
defined through the span of the four-term combinations; so constants are weight systems, in the
orders up to two every function is one, and in order three the weight systems are cut out by the
two four-term relations of that order, so that the function that is `1` on the diagram with three
pairwise crossing chords is not one.

The diagrams on which the one-term relations ask a function to vanish are the diagrams with
`ChordDiagram.OnCircles.HasIsolatedChord`, where a chord is isolated when one of the two arcs
between its feet is closed under chords. The relations are decided in the orders zero to three;
they hold for the function that is `1` on the diagram with two crossing chords and fail for a
nonzero constant in order one. A diagram with five chords shows that an isolated chord need not
have neighbouring feet. The two properties together are the membership in the module of
unframed weight systems, and neither implies the other.
-/

namespace ChordDiagram

namespace WeightSystemRelationsSanity

open WeightSystemSanity

variable (R : Type*) [CommRing R] (n : ℕ)

/-! ### Framed weight systems -/

/-- Putting a letter into the word of a code on one circle, at a place of the word or at its end,
gives a diagram whose number of chords is half the new length. The four diagrams of a four-term
relation have therefore the same number of chords. -/
theorem order_mk_insertAt {w : Fin 1 → List ℕ} {i b : ℕ} (hi : i ≤ (w 0).length)
    (h : IsCode (insertAt w 0 i b)) : (OnCircles.mk _ h).order = ((w 0).length + 1) / 2 := by
  rw [OnCircles.order_mk, Fin.sum_univ_one, insertAt_one, List.length_insertIdx_of_le_length hi]

/-- Link: the framed weight systems of order `n` are the elements of the module
`ChordDiagram.weightSystem R n`, the functions whose linear extension vanishes on the span of the
four-term combinations. -/
theorem isFramedWeightSystem_iff_mem (f : {D : OnCircles 1 // D.order = n} → R) :
    IsFramedWeightSystem R n f ↔ f ∈ weightSystem R n := by
  constructor
  · intro hf
    refine mem_weightSystem_of_fourTerm_identity R n ?_
    intro w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne
    obtain rfl : c₁ = 0 := Subsingleton.elim _ _
    obtain rfl : c₂ = 0 := Subsingleton.elim _ _
    have hi₁ : i₁ < (w 0).length := (List.getElem?_eq_some_iff.mp ha₁).1
    have hi₂ : i₂ < (w 0).length := (List.getElem?_eq_some_iff.mp ha₂).1
    have o₁ := order_mk_insertAt hi₁.le h₁
    have o₂ := order_mk_insertAt hi₁ h₂
    have o₃ := order_mk_insertAt hi₂.le h₃
    have o₄ := order_mk_insertAt hi₂ h₄
    by_cases hn : ((w 0).length + 1) / 2 = n
    · rw [extendByZero_of_order_eq R n f _ (o₁.trans hn),
        extendByZero_of_order_eq R n f _ (o₂.trans hn),
        extendByZero_of_order_eq R n f _ (o₃.trans hn),
        extendByZero_of_order_eq R n f _ (o₄.trans hn)]
      exact hf w a b i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ (fun h => hne (by rw [h])) _ _ _ _
    · rw [extendByZero_of_order_ne R n f _ (by rw [o₁]; exact hn),
        extendByZero_of_order_ne R n f _ (by rw [o₂]; exact hn),
        extendByZero_of_order_ne R n f _ (by rw [o₃]; exact hn),
        extendByZero_of_order_ne R n f _ (by rw [o₄]; exact hn)]
      simp
  · intro hf w a b i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne e₁ e₂ e₃ e₄
    have h := fourTerm_identity R n hf w a b 0 0 i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂
      (fun h => hne (congrArg Prod.snd h))
    rwa [extendByZero_of_order_eq R n f _ e₁, extendByZero_of_order_eq R n f _ e₂,
      extendByZero_of_order_eq R n f _ e₃, extendByZero_of_order_eq R n f _ e₄] at h

/-- The zero function is a framed weight system. -/
theorem isFramedWeightSystem_zero : IsFramedWeightSystem R n 0 :=
  (isFramedWeightSystem_iff_mem R n 0).mpr (weightSystem R n).zero_mem

/-- The sum of two framed weight systems is one. -/
theorem isFramedWeightSystem_add {f g : {D : OnCircles 1 // D.order = n} → R}
    (hf : IsFramedWeightSystem R n f) (hg : IsFramedWeightSystem R n g) :
    IsFramedWeightSystem R n (f + g) :=
  (isFramedWeightSystem_iff_mem R n _).mpr <| (weightSystem R n).add_mem
    ((isFramedWeightSystem_iff_mem R n f).mp hf) ((isFramedWeightSystem_iff_mem R n g).mp hg)

/-- A multiple of a framed weight system is one. -/
theorem isFramedWeightSystem_smul (c : R) {f : {D : OnCircles 1 // D.order = n} → R}
    (hf : IsFramedWeightSystem R n f) : IsFramedWeightSystem R n (c • f) :=
  (isFramedWeightSystem_iff_mem R n _).mpr <| (weightSystem R n).smul_mem c
    ((isFramedWeightSystem_iff_mem R n f).mp hf)

/-- Example: every constant function is a framed weight system. -/
theorem isFramedWeightSystem_const (c : R) :
    IsFramedWeightSystem R n fun _ : {D : OnCircles 1 // D.order = n} => c :=
  (isFramedWeightSystem_iff_mem R n _).mpr (const_mem_weightSystem R n c)

/-- In the orders `0`, `1` and `2` every function is a framed weight system. -/
theorem isFramedWeightSystem_of_le_two (hn : n ≤ 2) (f : {D : OnCircles 1 // D.order = n} → R) :
    IsFramedWeightSystem R n f := by
  rw [isFramedWeightSystem_iff_mem]
  rcases Nat.lt_or_ge n 2 with h | h
  · rw [weightSystem_eq_top_of_lt_two R n h]
    trivial
  · obtain rfl : n = 2 := le_antisymm hn h
    rw [weightSystem_two]
    trivial

/-- Order three (the example of the source): the framed weight systems are the functions with
equal values at the diagram with three chords side by side and at the diagram with three parallel
chords, and whose value at the diagram with two crossing chords and a chord aside, minus twice
the value at the diagram in which one chord crosses the two others, plus the value at the diagram
with three pairwise crossing chords, is zero. -/
theorem isFramedWeightSystem_three_iff (f : {D : OnCircles 1 // D.order = 3} → R) :
    IsFramedWeightSystem R 3 f ↔
      f threeApart = f threeParallel ∧ f crossingApart - 2 * f chain + f triangle = 0 :=
  (isFramedWeightSystem_iff_mem R 3 f).trans (mem_weightSystem_three_iff R f)

/-- The diagram without chords. -/
def noChord : {D : OnCircles 1 // D.order = 0} :=
  ⟨OnCircles.mk ![[]] (by decide), by decide⟩

/-- The diagram with one chord, `0 0`. -/
def oneChord : {D : OnCircles 1 // D.order = 1} :=
  ⟨OnCircles.mk ![[0, 0]] (by decide), by decide⟩

/-- The diagram of order two with two crossing chords, `0 1 0 1`. -/
def cross : {D : OnCircles 1 // D.order = 2} :=
  ⟨OnCircles.mk ![[0, 1, 0, 1]] (by decide), by decide⟩

/-- The diagram of order three with three chords crossing pairwise, `0 1 2 0 1 2`. -/
def tri : {D : OnCircles 1 // D.order = 3} :=
  ⟨OnCircles.mk ![[0, 1, 2, 0, 1, 2]] (by decide), by decide⟩

/-- Example: the integer function with value `1` at the diagram with one chord is a framed weight
system of order one. -/
theorem isFramedWeightSystem_single_oneChord :
    IsFramedWeightSystem ℤ 1 (Pi.single oneChord 1) :=
  isFramedWeightSystem_of_le_two ℤ 1 (by decide) _

/-- Example: the integer function that is `1` on the diagram with two crossing chords and `0` on
the diagram with two chords side by side is a framed weight system of order two. The four-term
relations of order two say `f(cross) - f(side by side) + f(side by side) - f(cross) = 0`. -/
theorem isFramedWeightSystem_single_cross :
    IsFramedWeightSystem ℤ 2 (Pi.single cross 1) :=
  isFramedWeightSystem_of_le_two ℤ 2 le_rfl _

/-- Non-example: the integer function that is `1` on the diagram with three pairwise crossing
chords and `0` on the other diagrams of order three is not a framed weight system. -/
theorem not_isFramedWeightSystem_single_tri : ¬ IsFramedWeightSystem ℤ 3 (Pi.single tri 1) :=
  fun h => (single_triangle_not_mem_weightSystem ℤ).1 ((isFramedWeightSystem_iff_mem ℤ 3 _).mp h)

/-! ### The one-term relations -/

/-- Link: the diagrams with a chord that meets no other chord are the diagrams with an isolated
chord in the sense of `ChordDiagram.OnCircles.HasIsolatedChord`, a chord one of whose two arcs is
closed under chords. So a function satisfies the one-term relations exactly when it vanishes on
these diagrams. -/
theorem isFramingIndependent_iff_hasIsolatedChord (f : {D : OnCircles 1 // D.order = n} → R) :
    IsFramingIndependent R n f ↔
      ∀ D : {D : OnCircles 1 // D.order = n}, D.1.HasIsolatedChord → f D = 0 := by
  constructor
  · rintro hf ⟨D, hD⟩ hiso
    obtain ⟨w, hw, rfl, hno⟩ := hiso.exists_meets_no_other
    exact hf w hw hD hno
  · rintro hf w hw e ⟨a, ha, hno⟩
    exact hf ⟨_, e⟩ (OnCircles.hasIsolatedChord_mk_of_meets_no_other hw ha hno)

/-- The zero function satisfies the one-term relations. -/
theorem isFramingIndependent_zero : IsFramingIndependent R n 0 :=
  fun _ _ _ _ => rfl

/-- The sum of two functions that satisfy the one-term relations satisfies them. -/
theorem isFramingIndependent_add {f g : {D : OnCircles 1 // D.order = n} → R}
    (hf : IsFramingIndependent R n f) (hg : IsFramingIndependent R n g) :
    IsFramingIndependent R n (f + g) := by
  intro w h e hw
  rw [Pi.add_apply, hf w h e hw, hg w h e hw, add_zero]

/-- Link: the unframed weight systems of order `n` are the framed weight systems of order `n`
that satisfy the one-term relations. -/
theorem mem_unframedWeightSystem_iff_isFramedWeightSystem_and
    (f : {D : OnCircles 1 // D.order = n} → R) :
    f ∈ unframedWeightSystem R n ↔ IsFramedWeightSystem R n f ∧ IsFramingIndependent R n f := by
  rw [isFramedWeightSystem_iff_mem, isFramingIndependent_iff_hasIsolatedChord]
  exact Iff.rfl

/-- Order zero: every function satisfies the one-term relations, as the diagram without chords
has no isolated chord. -/
theorem isFramingIndependent_order_zero (f : {D : OnCircles 1 // D.order = 0} → R) :
    IsFramingIndependent R 0 f := by
  have h : f ∈ unframedWeightSystem R 0 := by
    rw [unframedWeightSystem_zero]
    trivial
  exact ((mem_unframedWeightSystem_iff_isFramedWeightSystem_and R 0 f).mp h).2

/-- Example: the integer function with value `1` at the diagram without chords satisfies the
one-term relations. -/
theorem isFramingIndependent_single_noChord :
    IsFramingIndependent ℤ 0 (Pi.single noChord 1) :=
  isFramingIndependent_order_zero ℤ _

/-- Order one: only the zero function satisfies the one-term relations, as the chord of the
diagram with one chord is isolated. -/
theorem isFramingIndependent_order_one_iff (f : {D : OnCircles 1 // D.order = 1} → R) :
    IsFramingIndependent R 1 f ↔ f = 0 := by
  constructor
  · intro hf
    have h : f ∈ unframedWeightSystem R 1 :=
      (mem_unframedWeightSystem_iff_isFramedWeightSystem_and R 1 f).mpr
        ⟨isFramedWeightSystem_of_le_two R 1 (by decide) f, hf⟩
    rw [unframedWeightSystem_one, Submodule.mem_bot] at h
    exact h
  · rintro rfl
    exact isFramingIndependent_zero R 1

/-- Order two: a function satisfies the one-term relations exactly when it vanishes on the
diagram with two parallel chords. -/
theorem isFramingIndependent_order_two_iff (f : {D : OnCircles 1 // D.order = 2} → R) :
    IsFramingIndependent R 2 f ↔ f parallel = 0 := by
  rw [← mem_unframedWeightSystem_two_iff, mem_unframedWeightSystem_iff_isFramedWeightSystem_and]
  exact ⟨fun hf => ⟨isFramedWeightSystem_of_le_two R 2 le_rfl f, hf⟩, fun hf => hf.2⟩

/-- Order three: a function satisfies the one-term relations exactly when it vanishes on the
three diagrams with an isolated chord: three chords side by side, three parallel chords, and two
crossing chords with a chord aside. -/
theorem isFramingIndependent_order_three_iff (f : {D : OnCircles 1 // D.order = 3} → R) :
    IsFramingIndependent R 3 f ↔ f threeApart = 0 ∧ f threeParallel = 0 ∧ f crossingApart = 0 := by
  rw [isFramingIndependent_iff_hasIsolatedChord]
  obtain ⟨i₁, i₂, i₃, i₄, i₅⟩ := hasIsolatedChord_three
  constructor
  · intro hf
    exact ⟨hf _ i₁, hf _ i₂, hf _ i₃⟩
  · rintro ⟨h₁, h₂, h₃⟩ D hiso
    rcases order_three_cases D with rfl | rfl | rfl | rfl | rfl
    · exact h₁
    · exact h₂
    · exact h₃
    · exact absurd hiso i₄
    · exact absurd hiso i₅

/-- Example: the integer function that is `1` on the diagram with two crossing chords and `0` on
the diagram with two parallel chords satisfies the one-term relations. -/
theorem isFramingIndependent_single_cross : IsFramingIndependent ℤ 2 (Pi.single cross 1) := by
  rw [isFramingIndependent_order_two_iff]
  exact Pi.single_eq_of_ne (by decide) _

/-- Non-example: the integer function with value `1` at the diagram with one chord does not
satisfy the one-term relations, although it is a framed weight system. -/
theorem not_isFramingIndependent_single_oneChord :
    ¬ IsFramingIndependent ℤ 1 (Pi.single oneChord 1) := by
  rw [isFramingIndependent_order_one_iff]
  intro h
  have h1 := congrFun h oneChord
  rw [Pi.single_eq_same] at h1
  exact one_ne_zero h1

/-- The diagram of order five `0 1 2 1 2 0 3 4 3 4`: the chord `0` separates two pairs of
crossing chords. -/
def separated : {D : OnCircles 1 // D.order = 5} :=
  ⟨OnCircles.mk ![[0, 1, 2, 1, 2, 0, 3, 4, 3, 4]] (by decide), by decide⟩

/-- An isolated chord need not join neighbouring points. In the diagram `0 1 2 1 2 0 3 4 3 4` no
chord has its two feet next to each other on the circle, in any of the standard codes; but the
chord `0` meets no other chord, so the integer function that is `1` on this diagram does not
satisfy the one-term relations. -/
theorem not_isFramingIndependent_single_separated :
    (∀ w ∈ separated.1.1, ∀ a ∈ w 0, ¬ [a, a] <:+: w 0) ∧
      ¬ IsFramingIndependent ℤ 5 (Pi.single separated 1) := by
  refine ⟨by decide, fun h => ?_⟩
  rw [isFramingIndependent_iff_hasIsolatedChord] at h
  have hiso : separated.1.HasIsolatedChord :=
    OnCircles.hasIsolatedChord_mk (W := ![[0, 1, 2, 1, 2, 0, 3, 4, 3, 4]]) (by decide) (c := 0)
      (a := 0) (s := [1, 2, 1, 2]) (v := [3, 4, 3, 4]) rfl (by decide)
  have h1 := h separated hiso
  rw [Pi.single_eq_same] at h1
  exact one_ne_zero h1

/-- The one-term relations do not imply the four-term relations: the integer function that is `1`
on the diagram with three pairwise crossing chords satisfies the one-term relations and is not a
framed weight system. -/
theorem isFramingIndependent_single_tri : IsFramingIndependent ℤ 3 (Pi.single tri 1) :=
  (isFramingIndependent_iff_hasIsolatedChord ℤ 3 _).mpr (single_triangle_not_mem_weightSystem ℤ).2.1

end WeightSystemRelationsSanity

end ChordDiagram
