import Canon.InfinityCat.FilteredExtension
import Canon.InfinityCat.FullSubcomplex
import Canon.AlgebraicTopology.Quasicategory.Stable.Stabilization

/-!
# Small filtered colimits in infinity-categories

The vocabulary of the universal property of Ind-completions: targets that have small filtered
colimits, functors that preserve them, and sets of objects that generate under them.

## Main definitions

* `InfinityCat.HasFilteredColimits C`: every small filtered diagram in `C` has a colimit.
* `InfinityCat.filteredColimitFunctors A D`: the functors from `A` to `D` that preserve small
  filtered colimits, as a full subcategory of all functors.
* `InfinityCat.GeneratesUnderFilteredColimits S`: every object is reached from the set `S` of
  objects by small filtered colimits.
-/

universe w u

open CategoryTheory Simplicial Cardinal

namespace InfinityCat

/-- A simplicial set `C` has small filtered colimits if every diagram in it indexed by a small
filtered infinity-category has a colimit cocone.

See more: lurie-htt p.424
Convention: small means `w`-small, `C` being of any size; filtered is `κ`-filtered for κ = ℵ₀; for C not a quasicategory the same condition is used. -/
def HasFilteredColimits (C : SSet.{u}) : Prop :=
  ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), SSet.IsCardinalFiltered.{w} ℵ₀ K →
    ∀ p : K ⟶ C, ∃ c : (SSet.coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c

/-- The full subcategory of `Fun(A, D)` on the functors that preserve small filtered colimits.

See more: lurie-htt p.424
Convention: small means `w`-small; this is the source's category of κ-continuous functors for κ = ℵ₀; A and D are any simplicial sets, quasicategories in the source. -/
noncomputable def filteredColimitFunctors (A D : SSet.{u}) : ((ihom A).obj D).Subcomplex :=
  fullSubcomplex _ {F | PreservesFilteredColimits.{w} (SSet.homOfVertex F)}

/-- A set `S` of objects of `D` generates `D` under small filtered colimits if every property of
objects that holds on `S` and passes from the values of a small filtered diagram to the apex of
each of its colimit cocones holds for all objects.

See more: lurie-htt p.425
Convention: generation means that no proper full subcategory closed under small filtered colimits in D contains S; small means `w`-small. An object equivalent to one of S is a colimit of a diagram on a point, so S need not be closed under equivalence. -/
def GeneratesUnderFilteredColimits {D : SSet.{u}} (S : Set (D _⦋0⦌)) : Prop :=
  ∀ P : D _⦋0⦌ → Prop, (∀ x ∈ S, P x) →
    (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ D)
      (c : (SSet.coconeSpace p) _⦋0⦌), SSet.IsCardinalFiltered.{w} ℵ₀ K →
        SSet.IsColimitCocone c → (∀ k : K _⦋0⦌, P (p.app _ k)) → P (SSet.coconeApex c)) →
    ∀ x, P x

end InfinityCat
