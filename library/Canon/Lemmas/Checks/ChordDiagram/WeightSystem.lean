/-
Weight systems as functions of drawn chord diagrams.
-/
import Canon.ChordDiagram.WeightSystem
import Canon.Lemmas.Checks.ChordDiagram.FourTerm
import Canon.Lemmas.Checks.ChordDiagram.IsolatedChord

/-!
# Weight systems

A weight system of order `n` is a function on the chord diagrams with `n` chords whose alternating
sum vanishes on the four diagrams of every four-term relation, and an unframed weight system also
vanishes on the diagrams with an isolated chord. Here both conditions are stated for chords drawn
in the unit disc, and it is shown that `ChordDiagram.weightSystem` and
`ChordDiagram.unframedWeightSystem` consist of exactly these functions. The four-term relation is
given in both of its forms: with two chords of a circle, and with three vertical pieces of the
circle of arbitrary directions, where the number of ends on the pieces directed downwards gives
the signs.

## Main results

* `Checks.Chords.mem_weightSystem_iff`, `Checks.Chords.mem_unframedWeightSystem_iff`: weight
  systems in drawings.
* `Checks.Chords.mem_weightSystem_iff_horizontal`: the horizontal four-term relations.
-/

open ChordDiagram

namespace Checks.Chords

variable {R : Type*} [CommRing R] {n : ℕ}

/-- **Weight systems.** A function on the chord diagrams of order `n` is a weight system exactly
when its alternating sum vanishes on the four drawings of every four-term relation. -/
theorem mem_weightSystem_iff {f : {D : OnCircles 1 // D.order = n} → R} :
    f ∈ weightSystem R n ↔ ∀ S₁ S₂ S₃ S₄ : Drawing 1 n, IsFourTerm S₁.1 S₂.1 S₃.1 S₄.1 →
      f S₁.toDiagram - f S₂.toDiagram + f S₃.toDiagram - f S₄.toDiagram = 0 := by
  have hf : ∀ (S : Chords (Fin 1 × Circle)) (h : S.pairs.ncard = n),
      extendByZero R n f S.diagram = f (Drawing.toDiagram ⟨S, h⟩) := fun S h => dif_pos _
  show (∀ x ∈ fourTerm R 1, Finsupp.linearCombination R (extendByZero R n f) x = 0) ↔ _
  rw [fourTerm_eq_span]
  constructor
  · intro h S₁ S₂ S₃ S₄ hS
    have h' := h _ (Submodule.subset_span ⟨_, _, _, _, hS, rfl⟩)
    simpa only [map_sub, map_add, Finsupp.linearCombination_single, one_smul, hf _ S₁.2, hf _ S₂.2,
      hf _ S₃.2, hf _ S₄.2] using h'
  · intro h x hx
    refine (Submodule.span_le (p := LinearMap.ker _)).2 ?_ hx
    rintro _ ⟨S₁, S₂, S₃, S₄, hS, rfl⟩
    obtain ⟨h₂, h₃, h₄⟩ := hS.ncard_eq
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add,
      Finsupp.linearCombination_single, one_smul]
    by_cases hn : S₁.pairs.ncard = n
    · rw [hf S₁ hn, hf S₂ (h₂.trans hn), hf S₃ (h₃.trans hn), hf S₄ (h₄.trans hn)]
      exact h _ _ _ _ hS
    · simp [extendByZero, order_diagram, h₂, h₃, h₄, hn]

/-- **Unframed weight systems** are the weight systems that vanish on every diagram drawn with a
chord that does not intersect any other chord. -/
theorem mem_unframedWeightSystem_iff {f : {D : OnCircles 1 // D.order = n} → R} :
    f ∈ unframedWeightSystem R n ↔ f ∈ weightSystem R n ∧ ∀ S : Drawing 1 n,
      (∃ x ∈ S.1.pairs, ∀ y ∈ S.1.pairs, y ≠ x → Disjoint (straight x) (straight y)) →
        f S.toDiagram = 0 := by
  refine and_congr_right fun _ => ⟨fun h S hS => h _ (hasIsolatedChord_diagram_iff.2 hS),
    fun h => ?_⟩
  rintro ⟨D, hD⟩ hi
  obtain ⟨S, rfl⟩ := exists_diagram_eq D
  exact h ⟨S, (order_diagram S).symm.trans hD⟩ (hasIsolatedChord_diagram_iff.1 hi)

/-! ### The horizontal four-term relations -/

/-- A short piece of the circle around `p` is drawn as a vertical segment, directed upwards if `u`
is true and downwards if `u` is false. On this segment `x` lies just above `p`. -/
def IsAbove (F : Set (Fin 1 × Circle)) (u : Bool) (p x : Fin 1 × Circle) : Prop :=
  if u then IsNext F p x else IsNext F x p

/-- The four drawings of a horizontal four-term relation. Three pieces of the circle are drawn as
vertical segments, and `u` tells which of them are directed upwards. The fixed chord joins the
ends `p` and `p'` on the first two segments. The moving chord has one end `q` on the third
segment, and its other end is just above `p`, just below `p`, just above `p'` and just below
`p'`. -/
def IsHorizontalFourTerm (u : Fin 3 → Bool) (S₁ S₂ S₃ S₄ : Chords (Fin 1 × Circle)) : Prop :=
  ∃ (S : Chords (Fin 1 × Circle)) (p p' q x₁ x₂ x₃ x₄ : Fin 1 × Circle),
    s(p, p') ∈ S.pairs ∧ q ∉ S.feet ∧
    S₁.pairs = insert s(q, x₁) S.pairs ∧ S₂.pairs = insert s(q, x₂) S.pairs ∧
    S₃.pairs = insert s(q, x₃) S.pairs ∧ S₄.pairs = insert s(q, x₄) S.pairs ∧
    IsAbove (insert q S.feet) (u 0) p x₁ ∧ IsAbove (insert q S.feet) (!u 0) p x₂ ∧
    IsAbove (insert q S.feet) (u 1) p' x₃ ∧ IsAbove (insert q S.feet) (!u 1) p' x₄

/-- The sign of a diagram in a horizontal four-term relation: minus one to the number of the ends
of the fixed and the moving chord on segments directed downwards. The four ends lie on the
segments `0`, `1`, `2` and `a`. -/
def downSign (u : Fin 3 → Bool) (a : Fin 3) : ℤ :=
  (-1) ^ [u 0, u 1, u 2, u a].count false

/-- Above means after on a segment directed upwards, and before on the others. -/
theorem isHorizontalFourTerm_iff {u : Fin 3 → Bool} {S₁ S₂ S₃ S₄ : Chords (Fin 1 × Circle)} :
    IsHorizontalFourTerm u S₁ S₂ S₃ S₄ ↔ IsFourTerm (bif u 0 then S₂ else S₁)
      (bif u 0 then S₁ else S₂) (bif u 1 then S₄ else S₃) (bif u 1 then S₃ else S₄) := by
  unfold IsHorizontalFourTerm IsFourTerm IsAbove
  constructor
  · rintro ⟨S, p, p', q, x₁, x₂, x₃, x₄, h, hq, h₁, h₂, h₃, h₄, n₁, n₂, n₃, n₄⟩
    refine ⟨S, p, p', q, bif u 0 then x₂ else x₁, bif u 0 then x₁ else x₂,
      bif u 1 then x₄ else x₃, bif u 1 then x₃ else x₄, h, hq, ?_⟩
    cases h0 : u 0 <;> cases h1 : u 1 <;> simp_all
  · rintro ⟨S, p, p', q, x₁, x₂, x₃, x₄, h, hq, h₁, h₂, h₃, h₄, n₁, n₂, n₃, n₄⟩
    refine ⟨S, p, p', q, bif u 0 then x₂ else x₁, bif u 0 then x₁ else x₂,
      bif u 1 then x₄ else x₃, bif u 1 then x₃ else x₄, h, hq, ?_⟩
    cases h0 : u 0 <;> cases h1 : u 1 <;> simp_all

/-- **The horizontal four-term relations.** Weight systems are the functions that satisfy the
horizontal four-term relations for one, or for every, choice of the directions. -/
theorem mem_weightSystem_iff_horizontal {f : {D : OnCircles 1 // D.order = n} → R}
    (u : Fin 3 → Bool) :
    f ∈ weightSystem R n ↔ ∀ S₁ S₂ S₃ S₄ : Drawing 1 n, IsHorizontalFourTerm u S₁.1 S₂.1 S₃.1 S₄.1 →
      downSign u 0 • f S₁.toDiagram - downSign u 0 • f S₂.toDiagram +
        downSign u 1 • f S₃.toDiagram - downSign u 1 • f S₄.toDiagram = 0 := by
  rw [mem_weightSystem_iff]
  constructor <;> intro h S₁ S₂ S₃ S₄ hS
  · have h' := h (bif u 0 then S₂ else S₁) (bif u 0 then S₁ else S₂) (bif u 1 then S₄ else S₃)
      (bif u 1 then S₃ else S₄)
      (by simpa only [Bool.apply_cond] using isHorizontalFourTerm_iff.1 hS)
    cases h0 : u 0 <;> cases h1 : u 1 <;> cases h2 : u 2 <;>
      simp only [downSign, h0, h1, h2, cond_true, cond_false] at h' ⊢ <;> simp <;>
      first | linear_combination h' | linear_combination -h'
  · have h' := h (bif u 0 then S₂ else S₁) (bif u 0 then S₁ else S₂) (bif u 1 then S₄ else S₃)
      (bif u 1 then S₃ else S₄) (isHorizontalFourTerm_iff.2 (by
        cases h0 : u 0 <;> cases h1 : u 1 <;> exact hS))
    cases h0 : u 0 <;> cases h1 : u 1 <;> cases h2 : u 2 <;>
      simp [downSign, h0, h1, h2] at h' ⊢ <;>
      first | linear_combination h' | linear_combination -h'

end Checks.Chords
