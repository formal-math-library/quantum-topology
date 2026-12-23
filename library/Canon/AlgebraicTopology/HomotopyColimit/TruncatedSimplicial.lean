import Canon.CategoryTheory.Comma.Final
import Canon.AlgebraicTopology.HomotopyColimit.Cofinality
import Canon.AlgebraicTopology.HomotopyColimit.BarFormula
import Canon.AlgebraicTopology.SimplicialSet.Subdivision
import Mathlib.AlgebraicTopology.SimplexCategory.Truncated
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.Data.Finset.Sort

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory
open scoped SimplexCategory.Truncated

namespace SimplexCategory

/-- The *cube category* `Subₙ`: the poset of all subsets of `[n] = {0, …, n}` ordered by
inclusion, regarded as a category (a map `S ⟶ T` exists, and is unique, exactly when `S ⊆ T`).
It is the cube of sub-simplices of `Δ[n]`, the empty subset included.

See more: Dugger, A primer on homotopy colimits, §21.6, unnumbered.
Catalogue: ht-def-the-cube-category-subn-of-subsets-of-0-n-and-its-subcategory. -/
abbrev SubsetCube (n : ℕ) : Type :=
  Finset (Fin (n + 1))

/-- The category `iSubₙ`: the full subcategory of the cube `Subₙ` on the nonempty subsets of
`[n]`, i.e. `Subₙ` with its initial object `∅` removed (the ⸢i⸣ is for ⸢initial⸣); equivalently
the poset of (nonempty) faces of `Δ[n]`. It has the terminal object `[n]`.

See more: Dugger, A primer on homotopy colimits, §21.6, unnumbered.
Catalogue: ht-def-the-cube-category-subn-of-subsets-of-0-n-and-its-subcategory. -/
abbrev NonemptySubsets (n : ℕ) : Type :=
  {S : SubsetCube n // S.Nonempty}

namespace NonemptySubsets

variable {n : ℕ}

/-- The dimension `k = |S| - 1` of the face `S = {i₀ < ⋯ < iₖ}` of `Δ[n]`.

See more: Dugger, A primer on homotopy colimits, §21.6, unnumbered (preceding Proposition 21.7).
Catalogue: ht-con-the-functor-isubn-n. -/
def dim (S : NonemptySubsets n) : ℕ :=
  S.1.card - 1

/-- The unique order-preserving bijection `[k] ≃o S` for a face `S` of dimension `k`.

See more: Dugger, A primer on homotopy colimits, §21.6, unnumbered (preceding Proposition 21.7).
Catalogue: ht-con-the-functor-isubn-n. -/
def orderIso (S : NonemptySubsets n) : Fin (S.dim + 1) ≃o S.1 :=
  S.1.orderIsoOfFin ((Nat.sub_add_cancel S.2.card_pos).symm.trans rfl)

/-- The monotone map `[dim S] → [dim T]` induced by an inclusion `S ⊆ T`, transported along the
order-preserving bijections `[dim S] ≃o S` and `[dim T] ≃o T`.

See more: Dugger, A primer on homotopy colimits, §21.6, unnumbered (preceding Proposition 21.7).
Catalogue: ht-con-the-functor-isubn-n. -/
def inclusionOrderHom {S T : NonemptySubsets n} (h : S.1 ⊆ T.1) :
    Fin (S.dim + 1) →o Fin (T.dim + 1) where
  toFun i := T.orderIso.symm ⟨S.orderIso i, h (S.orderIso i).2⟩
  monotone' _ _ hij := T.orderIso.symm.monotone (S.orderIso.monotone hij)

variable (n) in
/-- The functor `Γ : iSubₙ ⥤ Δ≤n`: a nonempty subset `S = {i₀ < ⋯ < iₖ}` of `[n]` goes to `⦋k⦌`,
and an inclusion `S ⊆ T` to the induced injective monotone map `⦋dim S⦌ ⟶ ⦋dim T⦌`; e.g.
`{1, 3} ⊆ {1, 2, 3}` goes to the map `⦋1⦌ ⟶ ⦋2⦌` with image `{0, 2}`.

See more: Dugger, A primer on homotopy colimits, §21.6, unnumbered (preceding Proposition 21.7).
Catalogue: ht-con-the-functor-isubn-n. -/
def toTruncated : NonemptySubsets n ⥤ SimplexCategory.Truncated n where
  obj S := ⦋S.dim, Nat.sub_le_iff_le_add.2 (by simpa only [Fintype.card_fin] using
    S.1.card_le_univ)⦌ₙ
  map {S T} f := Truncated.Hom.tr (mkHom (inclusionOrderHom (leOfHom f)))
    (Nat.sub_le_iff_le_add.2 (by simpa only [Fintype.card_fin] using S.1.card_le_univ))
    (Nat.sub_le_iff_le_add.2 (by simpa only [Fintype.card_fin] using T.1.card_le_univ))
  map_id S := by
    ext i : 3
    simp only [mkHom, inclusionOrderHom, Subtype.coe_eta, OrderIso.symm_apply_apply,
      ObjectProperty.homMk_hom, Hom.toOrderHom_mk, OrderHom.coe_mk,
      ObjectProperty.FullSubcategory.id_hom, id_toOrderHom, OrderHom.id_coe, id_eq]
  map_comp {S T U} f g := by
    ext i : 3
    change U.orderIso.symm _ = U.orderIso.symm _
    congr 1
    exact Subtype.ext (congrArg Subtype.val (T.orderIso.apply_symm_apply
      ⟨(S.orderIso i : Fin (n + 1)), (leOfHom f : S.1 ⊆ T.1) (S.orderIso i).2⟩)).symm

/-- The overcategory `Iₙ,ₖ = (iSubₙ ↓ ⦋k⦌)` of the functor `Γ` over `⦋k⦌`, for `k ≤ n`: its
objects are pairs `(σ, φ)` of a nonempty `σ ⊆ [n]` and a monotone `φ : Γ σ ⟶ ⦋k⦌`, and a map
`(σ, φ) ⟶ (σ', φ')` is an inclusion `σ ⊆ σ'` along which `φ` is the restriction of `φ'`.

See more: Dugger, A primer on homotopy colimits, §21.6, unnumbered.
Catalogue: ht-con-the-overcategory-in-k-isubn-k. -/
abbrev OverSimplex (n k : ℕ) (hk : k ≤ n) : Type :=
  CostructuredArrow (toTruncated n) ⦋k, hk⦌ₙ

end NonemptySubsets

end SimplexCategory

namespace SSet.stdSimplex

/-- The simplicial complex `Lₙ,ₖ`, as the subcomplex of `Δ[n] ⊗ Δ[k]` which is the union of the
graphs `(𝟙, α) : Δ[n] ⟶ Δ[n] ⊗ Δ[k]` of the monotone maps `α : [n] → [k]`. Its `n`-simplices are
the monotone sequences `a₀ ⋯ aₙ` in `{0, …, k}`; a face of the graph of `a` which omits the
positions `j₁, …, jᵢ` is Dugger's sequence with those entries replaced by `?`. An `m`-simplex
`(s, a)` of `Δ[n] ⊗ Δ[k]` lies in `Lₙ,ₖ` exactly when `a` factors through `s`. It is defined for all
`k`; Dugger uses it for `k ≤ n`.

See more: Dugger, A primer on homotopy colimits, §21.6, unnumbered (preceding Lemma 21.10).
Catalogue: ht-con-the-simplicial-complex-ln-k. -/
noncomputable def graphUnion (n k : ℕ) : (Δ[n] ⊗ Δ[k] : SSet.{u}).Subcomplex :=
  ⨆ α : ⦋n⦌ ⟶ ⦋k⦌, Subcomplex.range (lift (𝟙 Δ[n]) (SSet.stdSimplex.{u}.map α))

end SSet.stdSimplex
