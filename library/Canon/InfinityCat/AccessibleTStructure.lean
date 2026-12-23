import Canon.InfinityCat.FullSubcomplex
import Canon.InfinityCat.PresentableCategory
import Canon.InfinityCat.TStructure

/-!
# Accessible t-structures

## Main definitions

* `InfinityCat.IsAccessibleTStructure C P Q`: `P`, `Q` is a t-structure on the presentable stable
  quasicategory `C` and its connective part `P` is presentable.
-/

universe w u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- The full subcategory on the class of objects `P` is a presentable quasicategory. -/
def IsPresentableClass (C : SSet.{u}) (P : Set (C _⦋0⦌)) : Prop :=
  ∃ _ : Quasicategory (fullSubcomplex C P : SSet.{u}),
    IsPresentable.{w} (fullSubcomplex C P : SSet.{u})

/-- The pair `P`, `Q` is an accessible t-structure on `C`: `C` is a presentable stable
quasicategory, `P` and `Q` are the connective and coconnective part of a t-structure on it, and
the full subcategory on `P` is presentable.

See more: lurie-ha p.160
Convention: the t-structure is given by both of its parts; small means `w`-small. -/
def IsAccessibleTStructure (C : SSet.{u}) (P Q : Set (C _⦋0⦌)) : Prop :=
  (∃ _ : Quasicategory C, IsPresentable.{w} C) ∧ IsTStructure C P Q ∧ IsPresentableClass.{w} C P

end InfinityCat
