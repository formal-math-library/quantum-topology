import Canon.AlgebraicTopology.ModelCategory.BousfieldLocalization.Basic
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.Data.Sum.Order

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace BousfieldWideningFibrant

/-- The bounded linear order `ℕ ⊕ₗ ℕᵒᵈ`, a thin category: a copy of `ℕ` followed by a reversed
copy of `ℕ`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.2.4.
See more: Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067,
Definition 2.6; Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definitions
4.2–4.4.

Catalogue: ht-def-l-fibration-and-l-fibrant-object. -/
abbrev Chain : Type := Lex (ℕ ⊕ ℕᵒᵈ)

/-- The element `n` of the lower copy of `ℕ`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.2.4.
See more: Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067,
Definition 2.6; Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definitions
4.2–4.4.

Catalogue: ht-def-l-fibration-and-l-fibrant-object. -/
abbrev lo (n : ℕ) : Chain := toLex (Sum.inl n)

/-- The element `n'` of the upper, reversed copy of `ℕ`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.2.4.
See more: Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067,
Definition 2.6; Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definitions
4.2–4.4.

Catalogue: ht-def-l-fibration-and-l-fibrant-object. -/
abbrev hi (n : ℕ) : Chain := toLex (Sum.inr (OrderDual.toDual n))

/-- The weak equivalences of the minimal model structure on `Chain`: the isomorphisms.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.2.4.
See more: Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067,
Definition 2.6; Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definitions
4.2–4.4.

Catalogue: ht-def-l-fibration-and-l-fibrant-object. -/
abbrev isoWeakEquivalences : CategoryWithWeakEquivalences Chain := ⟨isomorphisms Chain⟩

/-- The fibrations of the minimal model structure on `Chain`: all maps.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.2.4.
See more: Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067,
Definition 2.6; Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definitions
4.2–4.4.

Catalogue: ht-def-l-fibration-and-l-fibrant-object. -/
abbrev topFibrations : CategoryWithFibrations Chain := ⟨⊤⟩

/-- The cofibrations of the minimal model structure on `Chain`: all maps.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.2.4.
See more: Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067,
Definition 2.6; Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definitions
4.2–4.4.

Catalogue: ht-def-l-fibration-and-l-fibrant-object. -/
abbrev topCofibrations : CategoryWithCofibrations Chain := ⟨⊤⟩

attribute [local instance] isoWeakEquivalences topFibrations topCofibrations

/-- The minimal model structure on `Chain`: the weak equivalences are the isomorphisms, and every
map is both a fibration and a cofibration. Finite limits and colimits are meets and joins.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.2.4.
See more: Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067,
Definition 2.6; Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definitions
4.2–4.4.

Catalogue: ht-def-l-fibration-and-l-fibrant-object. -/
abbrev minimalModelCategory : ModelCategory Chain where
  categoryWithFibrations := topFibrations
  categoryWithCofibrations := topCofibrations
  categoryWithWeakEquivalences := isoWeakEquivalences
  cm2 := inferInstanceAs (isomorphisms Chain).HasTwoOutOfThreeProperty
  cm3a := inferInstanceAs (isomorphisms Chain).IsStableUnderRetracts
  cm3b := ⟨fun _ _ ↦ trivial⟩
  cm3c := ⟨fun _ _ ↦ trivial⟩
  cm4a i _ _ _ _ := by
    have : IsIso i := mem_weakEquivalences i
    infer_instance
  cm4b _ p _ _ _ := by
    have : IsIso p := mem_weakEquivalences p
    infer_instance
  cm5a := ⟨fun f ↦ ⟨⟨_, 𝟙 _, f, Category.id_comp f,
    ⟨trivial, isomorphisms.infer_property (𝟙 _)⟩, trivial⟩⟩⟩
  cm5b := ⟨fun f ↦ ⟨⟨_, f, 𝟙 _, Category.comp_id f, trivial,
    ⟨trivial, isomorphisms.infer_property (𝟙 _)⟩⟩⟩⟩

attribute [local instance] minimalModelCategory

/-- The dropped assumption fails: `Chain` is not cocomplete. A coproduct of the chain
`0 < 1 < 2 < ⋯` would be its supremum; it is not some `k` (it lies above `k + 1`), and it is not
some `n'` (it lies below `(n + 1)'`).
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.2.4.
See more: Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067,
Definition 2.6; Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definitions
4.2–4.4.
Catalogue: ht-def-l-fibration-and-l-fibrant-object. -/
theorem not_hasColimits : ¬ HasColimits Chain := fun _ ↦ by
  obtain ⟨c, hc, hd⟩ : ∃ c : Chain, (∀ n : ℕ, lo n ≤ c) ∧
      ∀ d : Chain, (∀ n : ℕ, lo n ≤ d) → c ≤ d :=
    ⟨∐ lo, fun n ↦ leOfHom (Sigma.ι lo n),
      fun d hd ↦ leOfHom (Sigma.desc (P := d) fun n ↦ homOfLE (hd n))⟩
  rcases hc' : ofLex c with k | o
  · have := hc (k + 1)
    rw [← toLex_ofLex c, hc', Sum.Lex.inl_le_inl_iff] at this
    omega
  · have := hd (hi (OrderDual.ofDual o + 1)) fun _ ↦ Sum.Lex.inl_le_inr _ _
    rw [← toLex_ofLex c, hc', Sum.Lex.inr_le_inr_iff, OrderDual.le_toDual] at this
    omega

/-- The dropped assumption fails: `Chain` is not a bicomplete
category.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.2.4.
See more: Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067,
Definition 2.6; Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definitions
4.2–4.4.
Catalogue: ht-def-l-fibration-and-l-fibrant-object. -/
theorem not_bicomplete : ¬ (HasLimits Chain ∧ HasColimits Chain) :=
  fun h ↦ not_hasColimits h.2

/-- Which half of `Chain` an element lies in: `true` for the lower copy of `ℕ`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.2.4.
See more: Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067,
Definition 2.6; Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definitions
4.2–4.4.

Catalogue: ht-def-l-fibration-and-l-fibrant-object. -/
def lower (x : Chain) : Bool := (ofLex x).isLeft

/-- The maps `x ⟶ y` of `Chain` between two elements of the same half.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.2.4.
See more: Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067,
Definition 2.6; Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definitions
4.2–4.4.

Catalogue: ht-def-l-fibration-and-l-fibrant-object. -/
def sameHalf : MorphismProperty Chain := fun X Y _ ↦ lower X = lower Y

/-- The greatest element `0'` of `Chain` lies above every element.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.2.4.
See more: Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067,
Definition 2.6; Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definitions
4.2–4.4.

Catalogue: ht-def-l-fibration-and-l-fibrant-object. -/
theorem le_hi_zero (x : Chain) : x ≤ hi 0 := le_top

/-- The declaration at the instance: in the minimal model structure on the non-cocomplete order
`Chain`, the greatest element `0'` is fibrant for the maps within one half: every lifting
problem against `0' ⟶ ∗` has the lift `B ⟶ 0'`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.2.4.
See more: Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067,
Definition 2.6; Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definitions
4.2–4.4.
Catalogue: ht-def-l-fibration-and-l-fibrant-object. -/
theorem isLocalFibrant_hi_zero : IsLocalFibrant sameHalf (hi 0) := by
  intro _ B _ _
  refine ⟨fun _ ↦ ⟨⟨?_⟩⟩⟩
  exact
    { l := homOfLE (le_hi_zero B)
      fac_left := Subsingleton.elim _ _
      fac_right := Subsingleton.elim _ _ }

/-- The fibrant clause bites at the instance: `1'` is fibrant (every map is a fibration), yet it
is not fibrant for the maps within one half: the square with `1' ⟶ 0'` on the left and the
identity of `1'` on top has no lift `0' ⟶ 1'`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.2.4.
See more: Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067,
Definition 2.6; Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definitions
4.2–4.4.
Catalogue: ht-def-l-fibration-and-l-fibrant-object. -/
theorem not_isLocalFibrant_hi_one :
    IsFibrant (hi 1) ∧ ¬ IsLocalFibrant sameHalf (hi 1) := by
  refine ⟨⟨trivial⟩, fun h ↦ ?_⟩
  have sq : CommSq (𝟙 (hi 1)) (homOfLE (le_hi_zero (hi 1))) (terminal.from (hi 1))
      (terminal.from (hi 0)) := ⟨Subsingleton.elim _ _⟩
  have := (h (homOfLE (le_hi_zero (hi 1))) ⟨rfl, trivial⟩).sq_hasLift sq
  have h01 : hi 0 ≤ hi 1 := leOfHom sq.lift
  rw [Sum.Lex.inr_le_inr_iff, OrderDual.toDual_le_toDual] at h01
  omega

/-- The class of `W`-fibrations at the instance: the map `0 ⟶ 1` is a fibration but not a
fibration for the maps within one half: the square with `0 ⟶ 1` on both sides and identities on
top and bottom has no lift `1 ⟶ 0`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.2.4.
See more: Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067,
Definition 2.6; Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definitions
4.2–4.4.
Catalogue: ht-def-l-fibration-and-l-fibrant-object. -/
theorem not_localFibrations_lo_zero_lo_one :
    fibrations Chain (homOfLE (Sum.Lex.inl_le_inl_iff.2 zero_le_one : lo 0 ≤ lo 1)) ∧
      ¬ localFibrations sameHalf
        (homOfLE (Sum.Lex.inl_le_inl_iff.2 zero_le_one : lo 0 ≤ lo 1)) := by
  refine ⟨trivial, fun h ↦ ?_⟩
  have sq : CommSq (𝟙 (lo 0)) (homOfLE (Sum.Lex.inl_le_inl_iff.2 zero_le_one : lo 0 ≤ lo 1))
      (homOfLE (Sum.Lex.inl_le_inl_iff.2 zero_le_one : lo 0 ≤ lo 1)) (𝟙 (lo 1)) :=
    ⟨Subsingleton.elim _ _⟩
  have := (h (homOfLE (Sum.Lex.inl_le_inl_iff.2 zero_le_one : lo 0 ≤ lo 1))
    ⟨rfl, trivial⟩).sq_hasLift sq
  have h10 : lo 1 ≤ lo 0 := leOfHom sq.lift
  rw [Sum.Lex.inl_le_inl_iff] at h10
  omega

/-- The width, in one statement: there is a model category that is not bicomplete and a class
`W` in it with a `W`-fibrant object `Z`, and a fibration that is not a `W`-fibration.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.2.4.
See more: Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067,
Definition 2.6; Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definitions
4.2–4.4.
Catalogue: ht-def-l-fibration-and-l-fibrant-object. -/
theorem exists_isLocalFibrant_not_bicomplete :
    ∃ (C : Type) (_ : SmallCategory C) (_ : ModelCategory C) (W : MorphismProperty C) (Z : C),
      IsLocalFibrant W Z ∧ ¬ fibrations C ≤ localFibrations W ∧
        ¬ (HasLimits C ∧ HasColimits C) :=
  ⟨Chain, inferInstance, minimalModelCategory, sameHalf, hi 0, isLocalFibrant_hi_zero,
    fun h ↦ not_localFibrations_lo_zero_lo_one.2 (h _ not_localFibrations_lo_zero_lo_one.1),
    not_bicomplete⟩

end BousfieldWideningFibrant
