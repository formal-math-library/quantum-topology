import Canon.AlgebraicTopology.ModelCategory.BousfieldLocalization.Basic
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.Data.Sum.Order

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace BousfieldWideningLocal

/-- The bounded linear order `ℕ ⊕ₗ ℕᵒᵈ`, a thin category: a copy of `ℕ` followed by a reversed
copy of `ℕ`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.2.1.
See more: Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definitions 4.2–4.4;
Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067, Definition
2.6.

Catalogue: ht-def-local-object-and-localization-bousfield-localization. -/
abbrev Chain : Type := Lex (ℕ ⊕ ℕᵒᵈ)

/-- The element `n` of the lower copy of `ℕ`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.2.1.
See more: Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definitions 4.2–4.4;
Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067, Definition
2.6.

Catalogue: ht-def-local-object-and-localization-bousfield-localization. -/
abbrev lo (n : ℕ) : Chain := toLex (Sum.inl n)

/-- The element `n'` of the upper, reversed copy of `ℕ`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.2.1.
See more: Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definitions 4.2–4.4;
Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067, Definition
2.6.

Catalogue: ht-def-local-object-and-localization-bousfield-localization. -/
abbrev hi (n : ℕ) : Chain := toLex (Sum.inr (OrderDual.toDual n))

/-- The weak equivalences of the minimal model structure on `Chain`: the isomorphisms.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.2.1.
See more: Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definitions 4.2–4.4;
Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067, Definition
2.6.

Catalogue: ht-def-local-object-and-localization-bousfield-localization. -/
abbrev isoWeakEquivalences : CategoryWithWeakEquivalences Chain := ⟨isomorphisms Chain⟩

/-- The fibrations of the minimal model structure on `Chain`: all maps.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.2.1.
See more: Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definitions 4.2–4.4;
Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067, Definition
2.6.

Catalogue: ht-def-local-object-and-localization-bousfield-localization. -/
abbrev topFibrations : CategoryWithFibrations Chain := ⟨⊤⟩

/-- The cofibrations of the minimal model structure on `Chain`: all maps.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.2.1.
See more: Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definitions 4.2–4.4;
Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067, Definition
2.6.

Catalogue: ht-def-local-object-and-localization-bousfield-localization. -/
abbrev topCofibrations : CategoryWithCofibrations Chain := ⟨⊤⟩

attribute [local instance] isoWeakEquivalences topFibrations topCofibrations

/-- The minimal model structure on `Chain`: the weak equivalences are the isomorphisms, and every
map is both a fibration and a cofibration. Finite limits and colimits are meets and joins.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.2.1.
See more: Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definitions 4.2–4.4;
Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067, Definition
2.6.

Catalogue: ht-def-local-object-and-localization-bousfield-localization. -/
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

/-- The identity functor of `Chain` is a localization of the minimal model structure at its weak
equivalences: they are already isomorphisms. So `[X, Y]` is the set of maps `X ⟶ Y`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.2.1.
See more: Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definitions 4.2–4.4;
Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067, Definition
2.6.

Catalogue: ht-def-local-object-and-localization-bousfield-localization. -/
theorem id_isLocalization : (𝟭 Chain).IsLocalization (weakEquivalences Chain) :=
  Functor.IsLocalization.for_id _ (fun _ _ _ h ↦ h)

attribute [local instance] id_isLocalization

/-- The dropped assumption fails: `Chain` is not cocomplete. A coproduct of the chain
`0 < 1 < 2 < ⋯` would be its supremum; it is not some `k` (it lies above `k + 1`), and it is not
some `n'` (it lies below `(n + 1)'`).
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.2.1.
See more: Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definitions 4.2–4.4;
Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067, Definition
2.6.
Catalogue: ht-def-local-object-and-localization-bousfield-localization. -/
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

/-- The dropped assumption fails: `Chain`, with its minimal model structure, is not a bicomplete
category.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.2.1.
See more: Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definitions 4.2–4.4;
Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067, Definition
2.6.
Catalogue: ht-def-local-object-and-localization-bousfield-localization. -/
theorem not_bicomplete : ¬ (HasLimits Chain ∧ HasColimits Chain) :=
  fun h ↦ not_hasColimits h.2

/-- Which half of `Chain` an element lies in: `true` for the lower copy of `ℕ`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.2.1.
See more: Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definitions 4.2–4.4;
Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067, Definition
2.6.

Catalogue: ht-def-local-object-and-localization-bousfield-localization. -/
def lower (x : Chain) : Bool := (ofLex x).isLeft

/-- The maps `x ⟶ y` of `Chain` between two elements of the same half.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.2.1.
See more: Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definitions 4.2–4.4;
Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067, Definition
2.6.

Catalogue: ht-def-local-object-and-localization-bousfield-localization. -/
def sameHalf : MorphismProperty Chain := fun X Y _ ↦ lower X = lower Y

/-- The greatest element `0'` of `Chain` lies above every element.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.2.1.
See more: Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definitions 4.2–4.4;
Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067, Definition
2.6.

Catalogue: ht-def-local-object-and-localization-bousfield-localization. -/
theorem le_hi_zero (x : Chain) : x ≤ hi 0 := le_top

/-- The declaration at the instance: in the minimal model structure on the non-cocomplete order
`Chain`, the greatest element `0'` is local for the maps within one half.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.2.1.
See more: Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definitions 4.2–4.4;
Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067, Definition
2.6.
Catalogue: ht-def-local-object-and-localization-bousfield-localization. -/
theorem isLocalObject_hi_zero : IsLocalObject sameHalf (𝟭 Chain) (hi 0) :=
  ⟨⟨trivial⟩, fun _ Y _ _ ↦ ⟨fun _ _ _ ↦ Subsingleton.elim _ _,
    fun _ ↦ ⟨homOfLE (le_hi_zero Y), Subsingleton.elim _ _⟩⟩⟩

/-- The local clause bites at the instance: `1'` is fibrant (every object is), yet it is not
local for the maps within one half: the identity of `1'` does not extend along `1' ⟶ 0'`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.2.1.
See more: Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definitions 4.2–4.4;
Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067, Definition
2.6.
Catalogue: ht-def-local-object-and-localization-bousfield-localization. -/
theorem not_isLocalObject_hi_one :
    IsFibrant (hi 1) ∧ ¬ IsLocalObject sameHalf (𝟭 Chain) (hi 1) := by
  refine ⟨⟨trivial⟩, fun h ↦ ?_⟩
  obtain ⟨g, -⟩ := (h.2 (homOfLE (le_hi_zero (hi 1))) rfl).2 (𝟙 _)
  have h01 : hi 0 ≤ hi 1 := leOfHom g
  rw [Sum.Lex.inr_le_inr_iff, OrderDual.toDual_le_toDual] at h01
  omega

end BousfieldWideningLocal
