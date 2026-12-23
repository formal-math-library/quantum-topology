import Canon.InfinityCat.FullSubcomplex
import Canon.InfinityCat.SiftedColimitPreservation

/-!
# Sifted colimits in infinity-categories

## Main definitions

* `InfinityCat.HasSiftedColimits C`: every small sifted diagram in `C` has a colimit.
* `InfinityCat.IsClosedUnderSiftedColimits A`: a subcomplex `A` contains the colimits of the small
  sifted diagrams in it, computed in the ambient simplicial set.
-/

universe w u

open CategoryTheory Simplicial

namespace InfinityCat

/-- A simplicial set `C` has small sifted colimits if every diagram in it indexed by a small
sifted simplicial set has a colimit cocone.

See more: lurie-htt p.528 ; lurie-htt p.524
Convention: small means `w`-small, the simplicial sets being of any size; for C not a quasicategory the same condition is used. -/
def HasSiftedColimits (C : SSet.{u}) : Prop :=
  ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), IsSifted K →
    ∀ p : K ⟶ C, ∃ c : (SSet.coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c

/-- A simplicial subset `A` of `X` is closed under small sifted colimits if, for every diagram
in `A` indexed by a small sifted simplicial set, the apex of each colimit cocone of the diagram
in `X` is a vertex of `A`.

See more: lurie-htt p.526 ; lurie-htt p.524
Convention: small means `w`-small; that `X` has these colimits is not part of the condition. -/
def IsClosedUnderSiftedColimits {X : SSet.{u}} (A : X.Subcomplex) : Prop :=
  ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), IsSifted K →
    ∀ (p : K ⟶ (A : SSet.{u})) (c : (SSet.coconeSpace (p ≫ A.ι)) _⦋0⦌),
      SSet.IsColimitCocone c → SSet.coconeApex c ∈ A.obj (Opposite.op ⦋0⦌)

end InfinityCat
