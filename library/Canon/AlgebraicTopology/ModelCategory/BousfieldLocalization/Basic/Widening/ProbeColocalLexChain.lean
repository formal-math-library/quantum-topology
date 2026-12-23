import Canon.AlgebraicTopology.ModelCategory.BousfieldLocalization.Basic
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.Data.Sum.Order

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace BousfieldWideningColocal

/-- The bounded linear order `ℕ ⊕ₗ ℕᵒᵈ`, a thin category: a copy of `ℕ` followed by a reversed
copy of `ℕ`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.1.1.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.

Catalogue: ht-def-colocal-object-and-colocalization. -/
abbrev Chain : Type := Lex (ℕ ⊕ ℕᵒᵈ)

/-- The element `n` of the lower copy of `ℕ`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.1.1.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.

Catalogue: ht-def-colocal-object-and-colocalization. -/
abbrev lo (n : ℕ) : Chain := toLex (Sum.inl n)

/-- The element `n'` of the upper, reversed copy of `ℕ`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.1.1.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.

Catalogue: ht-def-colocal-object-and-colocalization. -/
abbrev hi (n : ℕ) : Chain := toLex (Sum.inr (OrderDual.toDual n))

/-- The weak equivalences of the minimal model structure on `Chain`: the isomorphisms.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.1.1.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.

Catalogue: ht-def-colocal-object-and-colocalization. -/
abbrev isoWeakEquivalences : CategoryWithWeakEquivalences Chain := ⟨isomorphisms Chain⟩

/-- The fibrations of the minimal model structure on `Chain`: all maps.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.1.1.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.

Catalogue: ht-def-colocal-object-and-colocalization. -/
abbrev topFibrations : CategoryWithFibrations Chain := ⟨⊤⟩

/-- The cofibrations of the minimal model structure on `Chain`: all maps.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.1.1.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.

Catalogue: ht-def-colocal-object-and-colocalization. -/
abbrev topCofibrations : CategoryWithCofibrations Chain := ⟨⊤⟩

attribute [local instance] isoWeakEquivalences topFibrations topCofibrations

/-- The minimal model structure on `Chain`: the weak equivalences are the isomorphisms, and every
map is both a fibration and a cofibration. Finite limits and colimits are meets and joins.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.1.1.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.

Catalogue: ht-def-colocal-object-and-colocalization. -/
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
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.1.1.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.

Catalogue: ht-def-colocal-object-and-colocalization. -/
theorem id_isLocalization : (𝟭 Chain).IsLocalization (weakEquivalences Chain) :=
  Functor.IsLocalization.for_id _ (fun _ _ _ h ↦ h)

attribute [local instance] id_isLocalization

/-- The dropped assumption fails: `Chain` is not cocomplete. A coproduct of the chain
`0 < 1 < 2 < ⋯` would be its supremum; it is not some `k` (it lies above `k + 1`), and it is not
some `n'` (it lies below `(n + 1)'`).
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.1.1.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-def-colocal-object-and-colocalization. -/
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
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.1.1.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-def-colocal-object-and-colocalization. -/
theorem not_bicomplete : ¬ (HasLimits Chain ∧ HasColimits Chain) :=
  fun h ↦ not_hasColimits h.2

/-- Which half of `Chain` an element lies in: `true` for the lower copy of `ℕ`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.1.1.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.

Catalogue: ht-def-colocal-object-and-colocalization. -/
def lower (x : Chain) : Bool := (ofLex x).isLeft

/-- The maps `x ⟶ y` of `Chain` between two elements of the same half.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.1.1.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.

Catalogue: ht-def-colocal-object-and-colocalization. -/
def sameHalf : MorphismProperty Chain := fun X Y _ ↦ lower X = lower Y

/-- The least element `0` of `Chain` lies below every element.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.1.1.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.

Catalogue: ht-def-colocal-object-and-colocalization. -/
theorem lo_zero_le (x : Chain) : lo 0 ≤ x := bot_le

/-- The declaration at the instance: in the minimal model structure on the non-cocomplete order
`Chain`, the least element `0` is colocal for the maps within one half.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.1.1.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-def-colocal-object-and-colocalization. -/
theorem isColocalObject_lo_zero : IsColocalObject sameHalf (𝟭 Chain) (lo 0) :=
  ⟨⟨trivial⟩, fun X _ _ _ ↦ ⟨fun _ _ _ ↦ Subsingleton.elim _ _,
    fun _ ↦ ⟨homOfLE (lo_zero_le X), Subsingleton.elim _ _⟩⟩⟩

/-- The colocal clause bites at the instance: `1` is cofibrant (every object is), yet it is not
colocal for the maps within one half: the identity of `1` does not lift along `0 ⟶ 1`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.1.1.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-def-colocal-object-and-colocalization. -/
theorem not_isColocalObject_lo_one :
    IsCofibrant (lo 1) ∧ ¬ IsColocalObject sameHalf (𝟭 Chain) (lo 1) := by
  refine ⟨⟨trivial⟩, fun h ↦ ?_⟩
  obtain ⟨g, -⟩ := (h.2 (homOfLE (lo_zero_le (lo 1))) rfl).2 (𝟙 _)
  have h10 : lo 1 ≤ lo 0 := leOfHom g
  rw [Sum.Lex.inl_le_inl_iff] at h10
  omega

/-- The declaration at the instance: `0 ⟶ 5` is a colocalization of `5` for the maps within one
half.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.1.1.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-def-colocal-object-and-colocalization. -/
theorem isColocalizationMap_lo_zero_lo_five :
    IsColocalizationMap sameHalf (𝟭 Chain) (homOfLE (lo_zero_le (lo 5))) :=
  ⟨rfl, isColocalObject_lo_zero⟩

/-- The colocalization clause bites at the instance: `0'` has no colocalization for the maps
within one half. The source `A` would lie in the upper half, `A = k'`, and the identity of `k'`
does not lift along `(k + 1)' ⟶ k'`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.1.1.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-def-colocal-object-and-colocalization. -/
theorem not_exists_isColocalizationMap_hi_zero :
    ¬ ∃ (A : Chain) (r : A ⟶ hi 0), IsColocalizationMap sameHalf (𝟭 Chain) r := by
  rintro ⟨A, r, hr, hA⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ ⊕ ℕᵒᵈ, toLex a = A := ⟨ofLex A, rfl⟩
  subst ha
  rcases a with k | k
  · exact Bool.noConfusion hr
  · have hle : hi (OrderDual.ofDual k + 1) ≤ toLex (Sum.inr k) := by
      rw [Sum.Lex.inr_le_inr_iff, OrderDual.toDual_le]
      omega
    obtain ⟨g, -⟩ := (hA.2 (homOfLE hle) rfl).2 (𝟙 _)
    have h : toLex (Sum.inr k) ≤ hi (OrderDual.ofDual k + 1) := leOfHom g
    rw [Sum.Lex.inr_le_inr_iff, OrderDual.le_toDual] at h
    omega

/-- The width, in one statement: there is a model category that is not bicomplete, a class `W`
and a localization `γ` at the weak equivalences such that `0` is `W`-colocal and `0 ⟶ 5` is a
`W`-colocalization.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.1.1.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-def-colocal-object-and-colocalization. -/
theorem exists_isColocalizationMap_not_bicomplete :
    ∃ (C : Type) (_ : SmallCategory C) (_ : ModelCategory C) (W : MorphismProperty C)
      (γ : C ⥤ C) (_ : γ.IsLocalization (weakEquivalences C)) (A X : C) (r : A ⟶ X),
      IsColocalizationMap W γ r ∧ ¬ (HasLimits C ∧ HasColimits C) :=
  ⟨Chain, inferInstance, minimalModelCategory, sameHalf, 𝟭 Chain, id_isLocalization, lo 0, lo 5,
    _, isColocalizationMap_lo_zero_lo_five, not_bicomplete⟩

end BousfieldWideningColocal
