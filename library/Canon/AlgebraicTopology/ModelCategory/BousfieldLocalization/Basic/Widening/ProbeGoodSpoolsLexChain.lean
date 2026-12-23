import Canon.AlgebraicTopology.ModelCategory.BousfieldLocalization.Basic
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.Data.Sum.Order

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace BousfieldWideningSpools

/-- The bounded linear order `ℕ ⊕ₗ ℕᵒᵈ`, a thin category: a copy of `ℕ` followed by a reversed
copy of `ℕ`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.5.11.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.

Catalogue: ht-def-good-spools-for-a-subcategory-of-weak-equivalences. -/
abbrev Chain : Type := Lex (ℕ ⊕ ℕᵒᵈ)

/-- The element `n` of the lower copy of `ℕ`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.5.11.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.

Catalogue: ht-def-good-spools-for-a-subcategory-of-weak-equivalences. -/
abbrev lo (n : ℕ) : Chain := toLex (Sum.inl n)

/-- The element `n'` of the upper, reversed copy of `ℕ`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.5.11.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.

Catalogue: ht-def-good-spools-for-a-subcategory-of-weak-equivalences. -/
abbrev hi (n : ℕ) : Chain := toLex (Sum.inr (OrderDual.toDual n))

/-- The weak equivalences of the minimal model structure on `Chain`: the isomorphisms.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.5.11.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.

Catalogue: ht-def-good-spools-for-a-subcategory-of-weak-equivalences. -/
abbrev isoWeakEquivalences : CategoryWithWeakEquivalences Chain := ⟨isomorphisms Chain⟩

/-- The fibrations of the minimal model structure on `Chain`: all maps.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.5.11.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.

Catalogue: ht-def-good-spools-for-a-subcategory-of-weak-equivalences. -/
abbrev topFibrations : CategoryWithFibrations Chain := ⟨⊤⟩

/-- The cofibrations of the minimal model structure on `Chain`: all maps.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.5.11.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.

Catalogue: ht-def-good-spools-for-a-subcategory-of-weak-equivalences. -/
abbrev topCofibrations : CategoryWithCofibrations Chain := ⟨⊤⟩

attribute [local instance] isoWeakEquivalences topFibrations topCofibrations

/-- The minimal model structure on `Chain`: the weak equivalences are the isomorphisms, and every
map is both a fibration and a cofibration. Finite limits and colimits are meets and joins.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.5.11.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.

Catalogue: ht-def-good-spools-for-a-subcategory-of-weak-equivalences. -/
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
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.5.11.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-def-good-spools-for-a-subcategory-of-weak-equivalences. -/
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
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.5.11.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-def-good-spools-for-a-subcategory-of-weak-equivalences. -/
theorem not_bicomplete : ¬ (HasLimits Chain ∧ HasColimits Chain) :=
  fun h ↦ not_hasColimits h.2

/-- Which half of `Chain` an element lies in: `true` for the lower copy of `ℕ`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.5.11.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.

Catalogue: ht-def-good-spools-for-a-subcategory-of-weak-equivalences. -/
def lower (x : Chain) : Bool := (ofLex x).isLeft

/-- The maps `x ⟶ y` of `Chain` between two elements of the same half.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.5.11.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.

Catalogue: ht-def-good-spools-for-a-subcategory-of-weak-equivalences. -/
def sameHalf : MorphismProperty Chain := fun X Y _ ↦ lower X = lower Y

/-- The maps within one half satisfy two-out-of-three.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.5.11.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.

Catalogue: ht-def-good-spools-for-a-subcategory-of-weak-equivalences. -/
instance sameHalf_twoOutOfThree : sameHalf.HasTwoOutOfThreeProperty where
  comp_mem _ _ hf hg := Eq.trans hf hg
  of_postcomp _ _ hg hfg := Eq.trans hfg (Eq.symm hg)
  of_precomp _ _ hf hfg := Eq.trans (Eq.symm hf) hfg

/-- The maps within one half contain the identities.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.5.11.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.

Catalogue: ht-def-good-spools-for-a-subcategory-of-weak-equivalences. -/
instance sameHalf_containsIdentities : sameHalf.ContainsIdentities :=
  ⟨fun _ ↦ rfl⟩

/-- The maps within one half are stable under retracts: in a partial order a retract of an
arrow is the arrow itself.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.5.11.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.

Catalogue: ht-def-good-spools-for-a-subcategory-of-weak-equivalences. -/
instance sameHalf_retracts : sameHalf.IsStableUnderRetracts :=
  ⟨fun {X Y Z W _ _} h hg ↦ by
    have e₁ : X = Z := le_antisymm (leOfHom h.i.left) (leOfHom h.r.left)
    have e₂ : Y = W := le_antisymm (leOfHom h.i.right) (leOfHom h.r.right)
    show lower X = lower Y
    rw [e₁, e₂]
    exact hg⟩

/-- The identity cylinder `(𝟙, 𝟙, 𝟙)` on an element `x` of the thin category `Chain`: `x ⊔ x` is
`x`, and the identity is a weak equivalence.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.5.11.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.

Catalogue: ht-def-good-spools-for-a-subcategory-of-weak-equivalences. -/
abbrev idCylinder (x : Chain) : Cylinder x where
  I := x
  i₀ := 𝟙 x
  i₁ := 𝟙 x
  π := 𝟙 x
  i₀_π := Subsingleton.elim _ _
  i₁_π := Subsingleton.elim _ _

/-- The declaration at the instance: in the minimal model structure on the non-cocomplete order
`Chain`, the maps within one half have good spools. For a map `i : A ⟶ X` of the class, take the
identity cylinders on `A` and on `X` and `c = i`; the spool `Spl i` lies between `X ⊔ X = X` and
`X`, so it is `X`, and `k : Spl i ⟶ X` is a map within one half.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.5.11.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-def-good-spools-for-a-subcategory-of-weak-equivalences. -/
theorem hasGoodSpools_sameHalf : HasGoodSpools sameHalf := by
  have hW : sameHalf.IsWeakEquivalenceClass := {}
  refine ⟨hW, fun A X i _ _ _ _ ↦ ?_⟩
  have hQ : (idCylinder A).IsGood := ⟨⟨trivial⟩⟩
  have hc : (idCylinder A).i ≫ i = coprod.map i i ≫ (idCylinder X).i := Subsingleton.elim _ _
  refine ⟨idCylinder A, hQ, idCylinder X, i, hc, Subsingleton.elim _ _, ?_, ⟨trivial⟩⟩
  have e : pushout (coprod.map i i) (idCylinder A).i = X :=
    le_antisymm (leOfHom ((idCylinder A).spoolComparison (idCylinder X) i i hc))
      (leOfHom (coprod.inl ≫ pushout.inl _ _))
  exact congrArg lower e

/-- Non-degeneracy: `0 ⟶ 1` lies in the class but is not a weak equivalence, and `0 ⟶ 0'` does
not lie in the class; so the class with good spools is neither `H` nor `⊤`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.5.11.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-def-good-spools-for-a-subcategory-of-weak-equivalences. -/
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
class `W`, neither the weak equivalences nor all maps, that has good spools.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.5.11.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-def-good-spools-for-a-subcategory-of-weak-equivalences. -/
theorem exists_hasGoodSpools_not_bicomplete :
    ∃ (C : Type) (_ : SmallCategory C) (_ : ModelCategory C) (W : MorphismProperty C),
      HasGoodSpools W ∧ W ≠ weakEquivalences C ∧ W ≠ ⊤ ∧ ¬ (HasLimits C ∧ HasColimits C) := by
  refine ⟨Chain, inferInstance, minimalModelCategory, sameHalf, hasGoodSpools_sameHalf,
    fun h ↦ ?_, fun h ↦ ?_, not_bicomplete⟩
  · have h1 := sameHalf_ne.1
    rw [h] at h1
    exact sameHalf_ne.2.1 h1
  · apply sameHalf_ne.2.2
    rw [h]
    trivial

end BousfieldWideningSpools
