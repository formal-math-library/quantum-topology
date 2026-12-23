import Canon.AlgebraicTopology.Quasicategory.Cosmos.InfinityCosmos.Axioms
import Canon.AlgebraicTopology.Quasicategory.Cosmos.InfinityCosmos.Sanity
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying
import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

universe v u

open CategoryTheory MonoidalCategory Limits Simplicial SimplicialCategory Opposite
  HomotopicalAlgebra InfinityCosmos

namespace InfinityCosmosSanity

section General

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Non-instance: a category whose class of isofibrations is empty is not an ∞-cosmos.
Catalogue: ht-def-cosmos-2. -/
theorem not_infinityCosmos_of_fibrations_eq_bot [CategoryWithFibrations C] [Nonempty C]
    (h : fibrations C = ⊥) : ¬ InfinityCosmos C := by
  intro hK
  obtain ⟨X⟩ := ‹Nonempty C›
  have := (InfinityCosmos.fibration_of_isIso (𝟙 X)).mem
  rw [h] at this
  exact this

/-- Degenerate case: an ∞-cosmos has a terminal ∞-category `1` with every `Fun(X, 1)` terminal.
Catalogue: ht-def-cosmos-2. -/
theorem exists_terminal [CategoryWithFibrations C] [InfinityCosmos C] :
    ∃ T : C, ∀ X : C, Nonempty (IsTerminal (sHom X T)) := by
  obtain ⟨c, hc⟩ := InfinityCosmos.exists_product (C := C) PEmpty.{v + 1} (Functor.empty C)
  exact ⟨c.pt, isTerminal_sHom_of_isEnrichedLimit c hc⟩

/-- Characterisation: every ∞-category is fibrant: for a terminal object `T` and objects `X`,
`A`, the map `Fun(X, A) ⟶ Fun(X, T)` is an isofibration of quasi-categories (a fibration in
`SSet.joyalFibrations`). Catalogue: ht-def-cosmos-2. -/
theorem joyalFibrations_sHom_to_terminal [CategoryWithFibrations C] [InfinityCosmos C] {T : C}
    (hT : IsTerminal T) (X A : C) : SSet.joyalFibrations (eHomWhiskerLeft SSet X (hT.from A)) :=
  InfinityCosmos.fun_fibration X _ (InfinityCosmos.fibration_of_isTerminal _ hT)

/-- Degenerate case: identities of an ∞-cosmos are trivial fibrations.
Catalogue: ht-def-trivial-fibration-in-an-cosmos. -/
theorem isTrivialFibration_id [CategoryWithFibrations C] [InfinityCosmos C] (A : C) :
    IsTrivialFibration (𝟙 A) :=
  ⟨InfinityCosmos.fibration_of_isIso _, isEquivalence_id A⟩

/-- Characterisation: for an isofibration `p : Y ⟶ Z` and objects `A`, `X`, the map
`Fun(X, Y^A) ⟶ Fun(X, Z^A)` induced by `p^A` is a fibration in `SSet.joyalFibrations`.
Catalogue: ht-def-cartesian-closed-cosmos. -/
theorem joyalFibrations_sHom_ihom_map [CategoryWithFibrations C] [InfinityCosmos C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] [IsCartesianClosed C] (A X : C) {Y Z : C}
    (p : Y ⟶ Z) (hp : Fibration p) :
    SSet.joyalFibrations (eHomWhiskerLeft SSet X ((ihom A).map p)) :=
  InfinityCosmos.fun_fibration X _ (IsCartesianClosed.fibration_ihom A p hp)

/-- Characterisation: the cotensors of an ∞-cosmos have the simplicially enriched universal
property (1.2.7): the comparison `Fun(X, A^U) ⟶ Fun(X, A)^U` is a bijection on `n`-simplices for
every `n`, not on vertices alone. `P` is chosen after `X` and `n`; one cotensor for all `X`, `n`
is not stated. Catalogue: ht-def-cosmos-2. -/
theorem exists_cotensor_bijective_simplices [CategoryWithFibrations C] [InfinityCosmos C]
    (U : SSet.{v}) (A X : C) (n : ℕ) : ∃ P : EnrichedCotensor SSet.{v} U A,
      Function.Bijective ((cotensorComparison SSet.{v} P.counit X).app (op ⦋n⦌)) := by
  obtain ⟨P⟩ := EnrichedCategory.Cotensored.nonempty_cotensor (V := SSet.{v}) U A
  have := P.isIso_comparison X
  exact ⟨P, (isIso_iff_bijective _).1 inferInstance⟩

/-- Degenerate case: an ∞-cosmos has a cotensor `A^∅` by the empty simplicial set, and every
`Fun(X, A^∅) ≅ Fun(X, A)^∅` is terminal. `P` is chosen after `X`; one cotensor for all `X` is not
stated. Catalogue: ht-def-cosmos-2. -/
theorem exists_cotensor_empty_isTerminal [CategoryWithFibrations C] [InfinityCosmos C]
    (A X : C) : ∃ P : EnrichedCotensor SSet.{v} (⊥ : (Δ[0] : SSet.{v}).Subcomplex).toSSet A,
      Nonempty (IsTerminal (sHom X P.obj)) := by
  obtain ⟨P⟩ := EnrichedCategory.Cotensored.nonempty_cotensor (V := SSet.{v})
    (⊥ : (Δ[0] : SSet.{v}).Subcomplex).toSSet A
  exact ⟨P, isTerminal_sHom_cotensor_empty P X⟩

end General

section Inhabitants

open CartesianMonoidalCategory MonoidalClosed

open CartesianMonoidalCategory

/-- Degenerate witness: the one-object, one-morphism category `PtCat`, with `Fun(X, Y) = Δ⁰` and
every map an isofibration, is an ∞-cosmos (the terminal ∞-cosmos): every cosmological limit is
the point, and every `Fun(X, p)` is an isomorphism, hence a Joyal fibration.
Catalogue: ht-def-cosmos-2. -/
theorem ptCat_infinityCosmos : InfinityCosmos PtCat where
  quasicategory _ _ := inferInstanceAs (SSet.Quasicategory (𝟙_ SSet.{0}))
  nonempty_cotensor U A := ⟨ptCotensor U A⟩
  exists_product _ F := ⟨ptCone F, ptIsEnrichedLimit _⟩
  exists_pullback F _ := ⟨ptCone F, ptIsEnrichedLimit _⟩
  exists_tower F _ := ⟨ptCone F, ptIsEnrichedLimit _⟩
  fibration_of_isIso _ := ⟨trivial⟩
  fibration_of_isTerminal _ _ := ⟨trivial⟩
  comp := ⟨by intros; trivial⟩
  product _ := ⟨by intros; trivial⟩
  baseChange := ⟨by intros; trivial⟩
  tower _ _ _ _ := ⟨trivial⟩
  leibniz := by intros; exact ⟨trivial⟩
  fun_fibration X A B p _ := by
    have : IsIso (eHomWhiskerLeft SSet.{0} X p) :=
      isIso_of_isTerminal (ptIsTerminal_eHom X A) (ptIsTerminal_eHom X B) _
    exact MorphismProperty.rlp_of_isIso _ _

end Inhabitants

end InfinityCosmosSanity
