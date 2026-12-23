/-
The restriction of an algebra on `[-1, 1]` to the open interval, read on the line through a
decreasing bijection.
-/
import Canon.Lemmas.FactorizationHomology.Interval

/-!
# The line read backwards in the interval `[-1, 1]`

An increasing bijection `φ` from the real line onto the open interval `(-1, 1)` gives the
decreasing bijection `x ↦ φ (-x)`.  It carries the disc-like open subsets of the line to
disc-like open subsets of `[-1, 1]`, and it exchanges left and right.  An algebra on `[-1, 1]`
restricts along it to an algebra on the line whose multiplication has the two factors
exchanged; the tests of the pairs of modules use it to see that the bijection in their
definition has to be increasing.

## Main definitions and results

* `FactorizationHomology.IntervalOp.IsDiscLike.image_neg`: the reflection `x ↦ -x` carries a
  disc-like open subset of the line to a disc-like open subset.
* `FactorizationHomology.IntervalOp.Fam.reverseFunctor φ`: the functor from the finite families
  of disc-like open subsets of the line to those of `[-1, 1]` that replaces every member by its
  image under `x ↦ φ (-x)`.
* `FactorizationHomology.IntervalOp.reverse φ`: its nerve.
-/

universe u

open CategoryTheory Set InfinityCat

namespace FactorizationHomology

namespace IntervalOp

variable {U : Set ℝ}

/-- The reflection `x ↦ -x` carries a basic interval of the real line to a basic interval. -/
theorem IsBasic.image_neg (h : IsBasic univ U) : IsBasic univ ((fun x : ℝ => -x) '' U) := by
  obtain ⟨hne, hord, ho⟩ := isBasic_univ_iff.1 h
  have himg : (fun x : ℝ => -x) '' U = (fun x : ℝ => -x) ⁻¹' U :=
    Set.ext fun x => ⟨by
      rintro ⟨y, hy, rfl⟩
      change - -y ∈ U
      rwa [neg_neg], fun hx => ⟨-x, hx, neg_neg x⟩⟩
  refine isBasic_univ_iff.2 ⟨hne.image _, ?_, ?_⟩
  · rw [himg]
    exact hord.preimage_anti fun _ _ hab => neg_le_neg hab
  · rw [himg]
    exact ho.preimage continuous_neg

/-- The reflection `x ↦ -x` carries a disc-like open subset of the real line to a disc-like
open subset. -/
theorem IsDiscLike.image_neg (h : IsDiscLike univ U) :
    IsDiscLike univ ((fun x : ℝ => -x) '' U) := by
  obtain ⟨k, I, hI, hd, rfl⟩ := h
  exact ⟨k, fun i => (fun x : ℝ => -x) '' I i, fun i => (hI i).image_neg,
    fun _ _ hij => (disjoint_image_iff neg_injective).2 (hd hij), image_iUnion⟩

/-- The functor from the families of disc-like open subsets of the real line to those of
`[-1, 1]` given by the decreasing bijection `x ↦ φ (-x)` from the line onto the open interval
`(-1, 1)`, for an increasing bijection `φ`: every member of a family is replaced by its image,
and the maps of index sets are kept.  A member that lies to the left of another is sent to
one that lies to its right. -/
def Fam.reverseFunctor (φ : ℝ ≃o Ioo (-1 : ℝ) 1) :
    Fam.{u} univ ⥤ Fam.{u} (Icc (-1 : ℝ) 1) where
  obj X := Fam.of fun i => ⟨(fun x : ℝ => (φ x : ℝ)) '' ((fun x : ℝ => -x) '' X.mem i),
    (X.down.2 i).2.image_neg.image_orderIso φ⟩
  map f := Fam.homMk f.down.1
    ⟨fun i i' j hi hi' hne =>
        (disjoint_image_iff (isOpenEmbedding_coe_orderIso φ).injective).2
          ((disjoint_image_iff neg_injective).2 (f.down.2.1 i i' j hi hi' hne)),
      fun i j hi => image_mono (image_mono (f.down.2.2 i j hi))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The map from the simplicial set of families of disc-like open subsets of the real line to
that of `[-1, 1]` given by the decreasing bijection `x ↦ φ (-x)` from the line onto the open
interval `(-1, 1)`, for an increasing bijection `φ`. -/
def reverse (φ : ℝ ≃o Ioo (-1 : ℝ) 1) :
    (IntervalOp.{u} univ).1 ⟶ (IntervalOp.{u} (Icc (-1 : ℝ) 1)).1 :=
  nerveMap (Fam.reverseFunctor φ)

end IntervalOp

end FactorizationHomology
