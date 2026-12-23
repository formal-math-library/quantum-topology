/-
Tests of `Clasper.StringLink.IsStacking`: the formula of the source for the components of a
stacking, the stacking of two turning braids on two strings as an example, stackings in the
wrong order as non-examples, stacking of pure braids as concatenation of loops, the trivial
string link as a unit, and the composite and the factors determining each other.
-/
import Canon.Clasper.StringLinkStacking
import Canon.Clasper.TrivialStringLink.Sanity

namespace Clasper.StringLinkStackingSanity

open scoped Manifold ContDiff
open Set Clasper.StringLinkSanity Clasper.TrivialStringLinkSanity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}

/-! ### The formula of the source -/

/-- Stacking is the composition of string links of the library. -/
theorem isStacking_iff_isComposition {x : Fin n → S} (γ γ' δ : StringLink I x) :
    γ.IsStacking γ' δ ↔ IsComposition γ γ' δ :=
  Iff.rfl

/-- The components of a stacking: a point `(y, s)` lies on the `i`-th arc of the stacking of `γ`
and `γ'` exactly when `s = t / 2` for a point `(y, t)` of the `i`-th arc of `γ`, or
`s = 1/2 + t / 2` for a point `(y, t)` of the `i`-th arc of `γ'`. -/
theorem isStacking_iff_mem {x : Fin n → S} (γ γ' δ : StringLink I x) :
    γ.IsStacking γ' δ ↔ ∀ (i : Fin n) (y : S) (s : unitInterval),
      (y, s) ∈ range (δ.arc i) ↔
        (∃ t : unitInterval, (y, t) ∈ range (γ.arc i) ∧ (s : ℝ) = t / 2) ∨
          ∃ t : unitInterval, (y, t) ∈ range (γ'.arc i) ∧ (s : ℝ) = 1 / 2 + t / 2 := by
  have key : ∀ (A B : Set (S × unitInterval)) (y : S) (s : unitInterval),
      (y, s) ∈ lowerHalf '' A ∪ upperHalf '' B ↔
        (∃ t : unitInterval, (y, t) ∈ A ∧ (s : ℝ) = t / 2) ∨
          ∃ t : unitInterval, (y, t) ∈ B ∧ (s : ℝ) = 1 / 2 + t / 2 := by
    intro A B y s
    constructor
    · rintro (⟨r, hr, hrq⟩ | ⟨r, hr, hrq⟩)
      · obtain rfl : r.1 = y := congrArg Prod.fst hrq
        exact Or.inl ⟨r.2, hr, (congrArg (fun u : S × unitInterval => (u.2 : ℝ)) hrq).symm⟩
      · obtain rfl : r.1 = y := congrArg Prod.fst hrq
        exact Or.inr ⟨r.2, hr, (congrArg (fun u : S × unitInterval => (u.2 : ℝ)) hrq).symm⟩
    · rintro (⟨t, ht, hs⟩ | ⟨t, ht, hs⟩)
      · exact Or.inl ⟨(y, t), ht, Prod.ext rfl (Subtype.ext hs.symm)⟩
      · exact Or.inr ⟨(y, t), ht, Prod.ext rfl (Subtype.ext hs.symm)⟩
  constructor
  · intro h i y s
    rw [h i]
    exact key _ _ y s
  · intro h i
    ext ⟨y, s⟩
    rw [h i y s]
    exact (key _ _ y s).symm

/-! ### Examples -/

/-- Two pure braids on two strings in the thickened plane: the braid of `a` full turns followed
by `b` full turns is the stacking of the braid of `a` full turns and the braid of `b` full turns,
in this order. -/
theorem isStacking_turnBraid (a b : ℤ) :
    StringLink.IsStacking (I := 𝓘(ℝ, ℂ)) (x := basePoints) (turnBraid a) (turnBraid b)
      (twoTurnBraid a b) :=
  isComposition_turnBraid a b

/-- For string links swept by moving points, with `i`-th arcs `t ↦ (p i t, t)`, `t ↦ (p' i t, t)`
and `t ↦ (p'' i t, t)`, the third is the stacking of the first two exactly when `p''` runs
through `p` at double speed during the first half of the time and through `p'` at double speed
during the second half. -/
theorem isStacking_iff_of_graph {x : Fin n → S} {γ γ' δ : StringLink I x}
    {p p' p'' : Fin n → unitInterval → S} (hγ : ∀ i t, γ.arc i t = (p i t, t))
    (hγ' : ∀ i t, γ'.arc i t = (p' i t, t)) (hδ : ∀ i t, δ.arc i t = (p'' i t, t)) :
    γ.IsStacking γ' δ ↔
      ∀ (i : Fin n) (t : unitInterval), ((t : ℝ) ≤ 1 / 2 → p'' i t = p i (doubleTime t)) ∧
        (1 / 2 ≤ (t : ℝ) → p'' i t = p' i (doubleTimeSub t)) :=
  isComposition_iff_of_graph hγ hγ' hδ

/-- Stacking pure braids is concatenating loops: for string links over the points `x` swept by
loops `P i`, `P' i` and `P'' i` based at `x i`, the third is the stacking of the first two
exactly when each `P'' i` is the concatenation of `P i` and `P' i`. -/
theorem isStacking_iff_trans {x : Fin n → S} {γ γ' δ : StringLink I x}
    {P P' P'' : ∀ i, Path (x i) (x i)} (hγ : ∀ i t, γ.arc i t = (P i t, t))
    (hγ' : ∀ i t, γ'.arc i t = (P' i t, t)) (hδ : ∀ i t, δ.arc i t = (P'' i t, t)) :
    γ.IsStacking γ' δ ↔ ∀ i, P'' i = (P i).trans (P' i) :=
  isComposition_iff_trans hγ hγ' hδ

/-! ### Non-examples -/

/-- The order of the factors matters: the braid that makes a full turn during the first half of
the time and then rests is the stacking of the braid of a full turn and the braid without turn,
but not of these two in the other order. -/
theorem isStacking_turnBraid_one_zero_and_not_swap :
    StringLink.IsStacking (I := 𝓘(ℝ, ℂ)) (x := basePoints) (turnBraid 1) (turnBraid 0)
        (twoTurnBraid 1 0) ∧
      ¬ StringLink.IsStacking (I := 𝓘(ℝ, ℂ)) (x := basePoints) (turnBraid 0) (turnBraid 1)
        (twoTurnBraid 1 0) :=
  ⟨isComposition_turnBraid 1 0, not_isComposition_swap⟩

/-- A braid that turns is not the stacking of two braids without turn. -/
theorem not_isStacking_trivial_turn :
    ¬ StringLink.IsStacking (I := 𝓘(ℝ, ℂ)) (x := basePoints) (turnBraid 0) (turnBraid 0)
      (twoTurnBraid 1 0) :=
  not_isComposition_trivial_turn

/-- A stacking with a factor that turns is not the braid without turn: the braid without turn is
not the stacking of the braid of a full turn and the braid without turn. -/
theorem not_isStacking_turnBraid_one_zero_zero :
    ¬ StringLink.IsStacking (I := 𝓘(ℝ, ℂ)) (x := basePoints) (turnBraid 1) (turnBraid 0)
      (turnBraid 0) := fun h =>
  not_isTrivial_turnBraid_one ((isTrivial_iff_of_isComposition h).1 isTrivial_turnBraid_zero).1

/-! ### Properties -/

/-- The two factors of a stacking are joined at the level `1/2` over the points `x i`: the point
`(x i, 1/2)` lies on the `i`-th arc of the stacking. -/
theorem IsStacking.junction_mem {x : Fin n → S} {γ γ' δ : StringLink I x}
    (h : γ.IsStacking γ' δ) (i : Fin n) :
    (x i, (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) ∈ range (δ.arc i) := by
  refine ((isStacking_iff_mem γ γ' δ).1 h i (x i) _).2 (Or.inl ⟨1, ?_, ?_⟩)
  · exact ⟨1, stringLink_arc_one γ i⟩
  · show (1 / 2 : ℝ) = ((1 : unitInterval) : ℝ) / 2
    norm_num

/-- The stacking of two string links is unique up to a change of parameter: if `δ₁` and `δ₂` are
both stackings of `γ` and `γ'`, then each arc of `δ₁` is the corresponding arc of `δ₂`
precomposed with a homeomorphism of `[0, 1]` that fixes `0`. -/
theorem IsStacking.exists_reparametrization [T2Space S] {x : Fin n → S}
    {γ γ' δ₁ δ₂ : StringLink I x} (h₁ : γ.IsStacking γ' δ₁) (h₂ : γ.IsStacking γ' δ₂)
    (i : Fin n) :
    ∃ φ : unitInterval ≃ₜ unitInterval, φ 0 = 0 ∧ ∀ t, δ₂.arc i (φ t) = δ₁.arc i t :=
  exists_reparametrization_of_isComposition h₁ h₂ i

/-- The factors are determined by the stacking: if one string link is the stacking of `γ₁` and
`γ₁'` and also of `γ₂` and `γ₂'`, then the `i`-th arcs of `γ₁` and `γ₂` have the same image, and
so do those of `γ₁'` and `γ₂'`. -/
theorem IsStacking.range_arc_eq {x : Fin n → S} {γ₁ γ₁' γ₂ γ₂' δ : StringLink I x}
    (h₁ : γ₁.IsStacking γ₁' δ) (h₂ : γ₂.IsStacking γ₂' δ) (i : Fin n) :
    range (γ₁.arc i) = range (γ₂.arc i) ∧ range (γ₁'.arc i) = range (γ₂'.arc i) :=
  IsComposition.range_arc_eq h₁ h₂ i

/-- The trivial string link is a unit for stacking, on the level of string links, in the
following sense: a stacking is trivial exactly when both factors are, and a trivial string link
is the stacking of itself with itself. -/
theorem isStacking_trivial {x : Fin n → S} {γ γ' δ : StringLink I x} (h : γ.IsStacking γ' δ) :
    (δ.IsTrivial ↔ γ.IsTrivial ∧ γ'.IsTrivial) ∧ (δ.IsTrivial → δ.IsStacking δ δ) :=
  ⟨isTrivial_iff_of_isComposition h, fun hδ => IsTrivial.isComposition_self hδ⟩

end Clasper.StringLinkStackingSanity
