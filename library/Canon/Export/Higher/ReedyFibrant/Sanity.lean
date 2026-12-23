import Canon.Export.Higher.ReedyFibrant
import Canon.Lemmas.Export.Higher.ReedyFibrantLevels

/-!
# Tests for Reedy fibrant simplicial spaces

* `isReedyFibrant_discrete_nerve`: every simplicial space with discrete levels, such as a nerve,
  is one.
* `kanComplex_of_isReedyFibrant`: every level of one is a Kan complex.
* `isReedyFibrant_powers_iff`: the powers `K, K ^ 2, K ^ 3, …` of a simplicial set, whose matching
  maps are isomorphisms but for the first, form one if and only if `K` is a Kan complex.
* `not_isReedyFibrant_const_of_edge`, `exists_isSegalSpace_not_isReedyFibrant`: a constant
  simplicial space with an edge between two vertices is none, even if it is a Segal space with
  Kan complexes as levels.
* `isReedyFibrant_iff_isReedyFibrantSpace`, `isReedyFibrant_iff_of_fibrations`: agreement with
  the notion for model categories whose fibrations are the Kan fibrations.
-/

namespace Export.ReedyFibrantSanity

open CategoryTheory Simplicial HomotopicalAlgebra

universe u

/-- The discrete simplicial space of the nerve of a small category is Reedy fibrant. -/
theorem isReedyFibrant_discrete_nerve (C : Type) [SmallCategory C] :
    IsReedyFibrant (nerve C ⋙ SimplicialObject.const Type) :=
  isReedyFibrant_comp_const _

/-- A simplicial space with discrete levels is Reedy fibrant. -/
theorem isReedyFibrant_discrete (K : SSet.{0}) :
    IsReedyFibrant (K ⋙ SimplicialObject.const Type) :=
  isReedyFibrant_comp_const K

/-- The one-point simplicial space, constant at the point, is Reedy fibrant. -/
theorem isReedyFibrant_discrete_point :
    IsReedyFibrant ((Δ[0] : SSet.{0}) ⋙ SimplicialObject.const Type) :=
  isReedyFibrant_comp_const _

/-- Every level of a Reedy fibrant simplicial space is a Kan complex. -/
theorem kanComplex_of_isReedyFibrant {X : SimplicialObject SSet.{u}} (hX : IsReedyFibrant X)
    (n : ℕ) : SSet.KanComplex (X _⦋n⦌) :=
  hX.kanComplex n

/-- The simplicial space of the powers `K ^ (n + 1)` of a simplicial set is Reedy fibrant if and
only if `K` is a Kan complex: the matching map of level `0` is `K ⟶ *`, and all others are
isomorphisms. -/
theorem isReedyFibrant_powers_iff (K : SSet.{u}) :
    IsReedyFibrant (cechNerveTerminalFrom K) ↔ SSet.KanComplex K :=
  isReedyFibrant_cechNerveTerminalFrom_iff K

/-- A constant simplicial space at a space with a non-loop edge is not Reedy fibrant. -/
theorem not_isReedyFibrant_const_of_edge {K : SSet.{0}} (e : K _⦋1⦌)
    (he : K.δ 0 e ≠ K.δ 1 e) : ¬ IsReedyFibrant ((Functor.const SimplexCategoryᵒᵖ).obj K) :=
  not_isReedyFibrant_const e he

/-- A Segal space need not be Reedy fibrant. -/
theorem exists_isSegalSpace_not_isReedyFibrant :
    ∃ X : SimplicialObject SSet.{0}, HigherCat.IsSegalSpace X ∧ ¬ IsReedyFibrant X :=
  exists_isSegalSpace_and_not_isReedyFibrant

/-- It is the library's Reedy fibrancy for the class of Kan fibrations. -/
theorem isReedyFibrant_iff_isReedyFibrantSpace (X : SimplicialObject SSet.{u}) :
    IsReedyFibrant X ↔ X.IsReedyFibrantSpace :=
  Iff.rfl

/-- For any model structure on simplicial sets with Kan fibrations as fibrations it is the Reedy
fibrancy of that model category. -/
theorem isReedyFibrant_iff_of_fibrations [ModelCategory SSet.{u}]
    (h : fibrations SSet.{u} = SSet.modelCategoryQuillen.J.{u}.rlp)
    (X : SimplicialObject SSet.{u}) : IsReedyFibrant X ↔ X.IsReedyFibrant := by
  rw [CategoryTheory.SimplicialObject.IsReedyFibrant, h]
  exact Iff.rfl

end Export.ReedyFibrantSanity
