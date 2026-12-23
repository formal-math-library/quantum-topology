import Canon.AlgebraicTopology.Quasicategory.Complicial.Marked
import Mathlib.Data.Set.Card

/-!
# Saturated complicial sets

Every thin simplex of a complicial set is an equivalence. In a saturated one the converse holds in
every dimension: each equivalence is thin. This is an extension property. In the 3-simplex `Δ[3]eq`
the edges `{0, 2}` and `{1, 3}` are thin, so that the four other edges are equivalences, and
extension from it to `Δ[3]♯` makes these thin; joins with simplices on both sides do the same for
the higher equivalences.

## Main definitions

* `SSet.Stratified.joinTetrahedron`: the join of a marked 3-simplex with two simplices.
* `SSet.Stratified.saturationExtensions`: the extensions that make equivalences thin.
* `SSet.Stratified.IsSaturated`: saturated marked simplicial sets.
-/

universe u

open CategoryTheory Simplicial MorphismProperty

namespace SSet.Stratified

/-- The join `Δ[a - 1] ⋆ T ⋆ Δ[b - 1]`, with `Δ[-1]` empty, of a marked 3-simplex `T` with simplices
on both sides. The thin non-degenerate simplices of `T` are those with vertex sets in `𝒯`. A simplex
of the join is thin when it is degenerate or when its part in `T` is thin in `T`. -/
def joinTetrahedron (a b : ℕ) (𝒯 : Set (Set (Fin 4))) : Stratified.{u} where
  toSSet := Δ[a + 3 + b]
  thin m := {x | x ∈ Δ[a + 3 + b].degenerate (m + 1) ∨
    {i : Fin 4 | (⟨a + i, by omega⟩ : Fin (a + 3 + b + 1)) ∈ Set.range x} ∈ 𝒯}
  degenerate_subset _ _ hx := Or.inl hx

/-- The entire inclusion of such a join in the one with more thin simplices. -/
def joinTetrahedronMap (a b : ℕ) {𝒯 𝒯' : Set (Set (Fin 4))} (h : 𝒯 ⊆ 𝒯') :
    joinTetrahedron.{u} a b 𝒯 ⟶ joinTetrahedron a b 𝒯' :=
  ⟨𝟙 _, fun _ _ hx ↦ hx.imp_right fun hx ↦ h hx⟩

/-- The vertex sets of the thin non-degenerate simplices of `Δ[3]eq`: the edges `{0, 2}` and
`{1, 3}` and all simplices of dimension above one. -/
def twoOfSix : Set (Set (Fin 4)) :=
  {s | s = {0, 2} ∨ s = {1, 3} ∨ 2 < s.ncard}

/-- The simplices of positive dimension are those with more than one vertex. -/
theorem twoOfSix_subset : twoOfSix ⊆ {s | s.Nontrivial} := by
  rintro s (rfl | rfl | h)
  · exact Set.nontrivial_pair (by decide)
  · exact Set.nontrivial_pair (by decide)
  · exact Set.one_lt_ncard_iff_nontrivial.1 (by omega)

/-- The saturation extensions `Δ[j] ⋆ Δ[3]eq ⋆ Δ[k] ↪_e Δ[j] ⋆ Δ[3]♯ ⋆ Δ[k]`, `j, k ≥ -1`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Proposition E.3.9.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 3.2.7; Ozornova, Rovelli,
Model structures for (∞,n)-categories, arXiv:1809.10621, Definition 1.19. -/
def saturationExtensions : MorphismProperty Stratified.{u} :=
  ofHoms fun p : ℕ × ℕ ↦ joinTetrahedronMap p.1 p.2 twoOfSix_subset

/-- A marked simplicial set is *saturated* if it has the extension property against the saturation
extensions. In a complicial set this says that every equivalence, of whatever dimension, is thin.
Original citation: Riehl, Verity, Elements of ∞-Category Theory.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 3.2.7; Ozornova, Rovelli,
Model structures for (∞,n)-categories, arXiv:1809.10621, Definition 1.19. -/
def IsSaturated (X : Stratified.{u}) : Prop :=
  ∀ ⦃A B : Stratified.{u}⦄ (j : A ⟶ B), saturationExtensions j →
    ∀ f : A ⟶ X, ∃ g : B ⟶ X, j ≫ g = f

end SSet.Stratified
