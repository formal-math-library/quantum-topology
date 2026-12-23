import Canon.AlgebraicTopology.Quasicategory.LeftFibration.Basic
import Canon.InfinityCat.Colimit
import Canon.InfinityCat.Colimit.JoinSlice
import Canon.InfinityCat.Equivalence
import Canon.Published3.InfinityCategory.CoconeSlice

/-!
# Colimits in the slice and in the alternative slice

For a diagram `p : K ⟶ C` in an infinity-category the slices `C_{p/}` and `C^{p/}` are equivalent
over `C`, and the colimits of `p` in the sense of the first are the colimit cocones in the sense of
the second.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory

namespace ComparisonTheorems.ColimitSlice

/-- Let `C` be an infinity-category and `p : K ⟶ C` a diagram.

* The slice `C_{p/}` is an infinity-category, and its projection to `C` is a left fibration.
* The natural map from `C_{p/}` to the alternative slice `C^{p/}` is an equivalence of
  infinity-categories and commutes with the projections to `C`.
* A vertex of `C_{p/}` is initial, which means that it is a colimit of `p`, if and only if its image
  in `C^{p/}` is strongly initial.
* A vertex `h` of `C^{p/}` with cone point `x` is strongly initial if and only if there are an
  initial vertex of `C_{p/}` with cone point `x` and an invertible edge of `C^{p/}` that goes from
  the image of this vertex to `h` and lies over the identity of `x`.
* For every vertex `x` of `C` the diagram `p` has a colimit with cone point `x` if and only if it
  has a colimit cocone with cone point `x`.

Catalogue: qt-thm-w-std-bridge-2-4-is-colimit-cocone
First proved or stated (we believe): Lurie (2009), Higher Topos Theory. -/
theorem isEquivalence_comparison_and_isColimitVertex_iff {K C : SSet.{u}} [SSet.Quasicategory C]
    (p : K ⟶ C) :
    (SSet.Quasicategory (SSet.sliceUnder p) ∧ SSet.leftFibrations (projection p)) ∧
    (InfinityCat.IsEquivalence (comparison p) ∧
      comparison p ≫ Published3.CoconeSlice.apex p = projection p) ∧
    (∀ c : (SSet.sliceUnder p) _⦋0⦌,
      SSet.IsColimitVertex c ↔ InfinityCat.IsStronglyInitial ((comparison p).app _ c)) ∧
    (∀ (x : C _⦋0⦌) (h : (InfinityCat.altSlice p) _⦋0⦌),
      (Published3.CoconeSlice.apex p).app _ h = x →
        (InfinityCat.IsStronglyInitial h ↔
          ∃ c : (SSet.sliceUnder p) _⦋0⦌, SSet.IsColimitVertex c ∧ (projection p).app _ c = x ∧
            ∃ e : SSet.Edge ((comparison p).app _ c) h, Nonempty e.InvStruct ∧
              (Published3.CoconeSlice.apex p).app _ e.edge = C.σ 0 x)) ∧
    ∀ x : C _⦋0⦌,
      (∃ c : (SSet.sliceUnder p) _⦋0⦌, SSet.IsColimitVertex c ∧ (projection p).app _ c = x) ↔
        ∃ h : K ⊗ Δ[1] ⟶ C, SSet.ι₀ ≫ h = p ∧ InfinityCat.IsColimitCocone h x := sorry

end ComparisonTheorems.ColimitSlice
