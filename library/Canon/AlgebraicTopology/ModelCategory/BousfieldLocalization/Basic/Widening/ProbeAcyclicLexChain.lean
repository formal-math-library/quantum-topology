import Canon.AlgebraicTopology.ModelCategory.BousfieldLocalization.Basic
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.Data.Sum.Order

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace BousfieldWideningAcyclic

/-- The bounded linear order `ℕ ⊕ₗ ℕᵒᵈ`, a thin category: a copy of `ℕ` followed by a reversed
copy of `ℕ`.
Original citation: May, Ponto, More Concise Algebraic Topology, §19.1.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.

Catalogue: ht-def-w-acyclic-map. -/
abbrev Chain : Type := Lex (ℕ ⊕ ℕᵒᵈ)

/-- The element `n` of the lower copy of `ℕ`.
Original citation: May, Ponto, More Concise Algebraic Topology, §19.1.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.

Catalogue: ht-def-w-acyclic-map. -/
abbrev lo (n : ℕ) : Chain := toLex (Sum.inl n)

/-- The element `n'` of the upper, reversed copy of `ℕ`.
Original citation: May, Ponto, More Concise Algebraic Topology, §19.1.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.

Catalogue: ht-def-w-acyclic-map. -/
abbrev hi (n : ℕ) : Chain := toLex (Sum.inr (OrderDual.toDual n))

/-- The weak equivalences of the minimal model structure on `Chain`: the isomorphisms.
Original citation: May, Ponto, More Concise Algebraic Topology, §19.1.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.

Catalogue: ht-def-w-acyclic-map. -/
abbrev isoWeakEquivalences : CategoryWithWeakEquivalences Chain := ⟨isomorphisms Chain⟩

/-- The fibrations of the minimal model structure on `Chain`: all maps.
Original citation: May, Ponto, More Concise Algebraic Topology, §19.1.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.

Catalogue: ht-def-w-acyclic-map. -/
abbrev topFibrations : CategoryWithFibrations Chain := ⟨⊤⟩

/-- The cofibrations of the minimal model structure on `Chain`: all maps.
Original citation: May, Ponto, More Concise Algebraic Topology, §19.1.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.

Catalogue: ht-def-w-acyclic-map. -/
abbrev topCofibrations : CategoryWithCofibrations Chain := ⟨⊤⟩

attribute [local instance] isoWeakEquivalences topFibrations topCofibrations

/-- The minimal model structure on `Chain`: the weak equivalences are the isomorphisms, and every
map is both a fibration and a cofibration. Finite limits and colimits are meets and joins.
Original citation: May, Ponto, More Concise Algebraic Topology, §19.1.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.

Catalogue: ht-def-w-acyclic-map. -/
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
Original citation: May, Ponto, More Concise Algebraic Topology, §19.1.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-def-w-acyclic-map. -/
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

/-- The dropped assumption fails: `Chain` is not a bicomplete category.
Original citation: May, Ponto, More Concise Algebraic Topology, §19.1.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-def-w-acyclic-map. -/
theorem not_bicomplete : ¬ (HasLimits Chain ∧ HasColimits Chain) :=
  fun h ↦ not_hasColimits h.2

/-- Which half of `Chain` an element lies in: `true` for the lower copy of `ℕ`.
Original citation: May, Ponto, More Concise Algebraic Topology, §19.1.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.

Catalogue: ht-def-w-acyclic-map. -/
def lower (x : Chain) : Bool := (ofLex x).isLeft

/-- The maps `X ⟶ Y` of `Chain` between two elements of the same half: the maps `X ⟶ Y` with
`lower X = lower Y`.
Original citation: May, Ponto, More Concise Algebraic Topology, §19.1.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.

Catalogue: ht-def-w-acyclic-map. -/
def sameHalf : MorphismProperty Chain := fun X Y _ ↦ lower X = lower Y

/-- The maps within one half satisfy two-out-of-three.
Original citation: May, Ponto, More Concise Algebraic Topology, §19.1.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.

Catalogue: ht-def-w-acyclic-map. -/
instance sameHalf_twoOutOfThree : sameHalf.HasTwoOutOfThreeProperty where
  comp_mem _ _ hf hg := Eq.trans hf hg
  of_postcomp _ _ hg hfg := Eq.trans hfg (Eq.symm hg)
  of_precomp _ _ hf hfg := Eq.trans (Eq.symm hf) hfg

/-- The maps within one half contain the identities.
Original citation: May, Ponto, More Concise Algebraic Topology, §19.1.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.

Catalogue: ht-def-w-acyclic-map. -/
instance sameHalf_containsIdentities : sameHalf.ContainsIdentities :=
  ⟨fun _ ↦ rfl⟩

/-- The maps within one half are stable under retracts: in a partial order a retract of an
arrow is the arrow itself.
Original citation: May, Ponto, More Concise Algebraic Topology, §19.1.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.

Catalogue: ht-def-w-acyclic-map. -/
instance sameHalf_retracts : sameHalf.IsStableUnderRetracts :=
  ⟨fun {X Y Z W _ _} h hg ↦ by
    have e₁ : X = Z := le_antisymm (leOfHom h.i.left) (leOfHom h.r.left)
    have e₂ : Y = W := le_antisymm (leOfHom h.i.right) (leOfHom h.r.right)
    show lower X = lower Y
    rw [e₁, e₂]
    exact hg⟩

/-- The declaration at the instance: in the minimal model structure on the non-cocomplete order
`Chain`, the maps within one half form a subcategory of weak equivalences containing `H`.
Original citation: May, Ponto, More Concise Algebraic Topology, §19.1.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-def-w-acyclic-map. -/
theorem isAcyclicClass_sameHalf : IsAcyclicClass sameHalf where
  weakEquivalences_le X Y f hf := by
    have : IsIso f := hf
    have e : X = Y := le_antisymm (leOfHom f) (leOfHom (inv f))
    show lower X = lower Y
    rw [e]

/-- Non-degeneracy of `isAcyclicClass_sameHalf`: `0 ⟶ 1` lies in the class but is not a weak
equivalence, and `0 ⟶ 0'` does not lie in the class; so the class is neither `H` nor `⊤`.
Original citation: May, Ponto, More Concise Algebraic Topology, §19.1.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-def-w-acyclic-map. -/
theorem sameHalf_ne :
    sameHalf (homOfLE (Sum.Lex.inl_le_inl_iff.2 zero_le_one : lo 0 ≤ lo 1)) ∧
      ¬ weakEquivalences Chain (homOfLE (Sum.Lex.inl_le_inl_iff.2 zero_le_one : lo 0 ≤ lo 1)) ∧
      ¬ sameHalf (homOfLE (Sum.Lex.inl_le_inr _ _ : lo 0 ≤ hi 0)) := by
  refine ⟨rfl, fun h ↦ ?_, fun h ↦ Bool.noConfusion h⟩
  have : IsIso (homOfLE (Sum.Lex.inl_le_inl_iff.2 zero_le_one : lo 0 ≤ lo 1)) := h
  have h10 := leOfHom (inv (homOfLE (Sum.Lex.inl_le_inl_iff.2 zero_le_one : lo 0 ≤ lo 1)))
  rw [Sum.Lex.inl_le_inl_iff] at h10
  omega

/-- The width, in one statement: there is a model category that is not bicomplete, and in it a
class `W` with `IsAcyclicClass W` that is neither the weak equivalences nor all maps.
Original citation: May, Ponto, More Concise Algebraic Topology, §19.1.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-def-w-acyclic-map. -/
theorem exists_isAcyclicClass_not_bicomplete :
    ∃ (C : Type) (_ : SmallCategory C) (_ : ModelCategory C) (W : MorphismProperty C),
      IsAcyclicClass W ∧ W ≠ weakEquivalences C ∧ W ≠ ⊤ ∧ ¬ (HasLimits C ∧ HasColimits C) := by
  refine ⟨Chain, inferInstance, minimalModelCategory, sameHalf, isAcyclicClass_sameHalf,
    fun h ↦ ?_, fun h ↦ ?_, not_bicomplete⟩
  · have h1 := sameHalf_ne.1
    rw [h] at h1
    exact sameHalf_ne.2.1 h1
  · apply sameHalf_ne.2.2
    rw [h]
    trivial

end BousfieldWideningAcyclic
