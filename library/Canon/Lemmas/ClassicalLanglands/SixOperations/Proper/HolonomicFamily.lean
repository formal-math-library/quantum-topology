import Canon.ClassicalLanglands.DModule.ExceptionalDirectImage
import Canon.ClassicalLanglands.DModule.HolonomicComplexes
import Canon.ClassicalLanglands.DModule.StarPullback
import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageTriangulated
import Canon.Lemmas.ClassicalLanglands.SixOperations.HolonomicClosure
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.PointComparison

/-!
# The operations on the categories of holonomic complexes

For smooth separated schemes of finite type over a field of characteristic zero the bounded
complexes with holonomic cohomology form pretriangulated categories. Once duality, the direct
images and the extraordinary inverse images keep them, those functors, `f_!` and `f^*` restrict
to them. This is the family to which the formal comparison of direct images along proper maps is
applied.

## Main definitions

* `ClassicalLanglands.ProperComparison.Hol`: the category `Hol(X)` of a smooth variety.
* `ClassicalLanglands.ProperComparison.HolonomicPreservation`: the three preservation statements.
* `ClassicalLanglands.ProperComparison.holPush`, `holPull`, `holBang`, `holStar`, `holDual`.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite

namespace ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

instance : (holonomicComplexes X).IsTriangulated :=
  inferInstanceAs (DerivedCategory.boundedHomologyIn (IsHolonomicDModule (X := X))).IsTriangulated

instance : (holonomicComplexes X).IsClosedUnderIsomorphisms :=
  inferInstanceAs
    (DerivedCategory.boundedHomologyIn (IsHolonomicDModule (X := X))).IsClosedUnderIsomorphisms

section Conjugate

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {E : Type u₂} [Category.{v₂} E] (P : ObjectProperty C)
  (Q : ObjectProperty E) (A : Cᵒᵖ ⥤ C) (G : C ⥤ E) (B : Eᵒᵖ ⥤ E)

/-- A functor conjugated by contravariant ones restricts to full subcategories as the conjugate of
its restriction. -/
def conjugateLiftIso (hA : ∀ M, P M → P (A.obj (op M))) (hG : ∀ M, P M → Q (G.obj M))
    (hB : ∀ N, Q N → Q (B.obj (op N))) (h : ∀ M : P.FullSubcategory,
      Q ((P.ι ⋙ A.rightOp ⋙ G.op ⋙ B).obj M)) :
    Q.lift (P.ι ⋙ A.rightOp ⋙ G.op ⋙ B) h ≅
      (P.lift (P.ι.op ⋙ A) fun M => hA _ M.unop.property).rightOp ⋙
        (Q.lift (P.ι ⋙ G) fun M => hG _ M.property).op ⋙
          Q.lift (Q.ι.op ⋙ B) fun N => hB _ N.unop.property :=
  Iso.refl _

end Conjugate

namespace ProperComparison

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- The category of bounded complexes with holonomic cohomology on a smooth variety. -/
abbrev Hol (X : SmoothVariety k) :=
  (holonomicComplexes X.obj).FullSubcategory

variable (k) in
/-- Duality, direct and extraordinary inverse images keep bounded complexes with holonomic
cohomology. -/
structure HolonomicPreservation : Prop where
  dual (X : SmoothVariety k) : ∀ M, holonomicComplexes X.obj M →
    holonomicComplexes X.obj ((duality X.obj).obj (op M))
  push {X Y : SmoothVariety k} (f : X ⟶ Y) : ∀ M, holonomicComplexes X.obj M →
    holonomicComplexes Y.obj ((directImage f.hom).obj M)
  pull {X Y : SmoothVariety k} (f : X ⟶ Y) : ∀ N, holonomicComplexes Y.obj N →
    holonomicComplexes X.obj ((shriekPullback f.hom).obj N)

namespace HolonomicPreservation

variable (P : HolonomicPreservation.{w} k) {X Y : SmoothVariety k} (f : X ⟶ Y)

include P in
theorem bang : ∀ M, holonomicComplexes X.obj M →
    holonomicComplexes Y.obj ((exceptionalDirectImage f.hom).obj M) :=
  fun M hM => P.dual Y _ (P.push f _ (P.dual X M hM))

include P in
theorem star : ∀ N, holonomicComplexes Y.obj N →
    holonomicComplexes X.obj ((starPullback f.hom).obj N) :=
  fun N hN => P.dual X _ (P.pull f _ (P.dual Y N hN))

/-- Duality on `Hol(X)`. -/
abbrev holDual (X : SmoothVariety k) : (Hol.{w} X)ᵒᵖ ⥤ Hol.{w} X :=
  (holonomicComplexes X.obj).lift ((holonomicComplexes X.obj).ι.op ⋙ duality X.obj)
    fun M => P.dual X _ M.unop.property

/-- The direct image on `Hol`. -/
abbrev holPush : Hol.{w} X ⥤ Hol.{w} Y :=
  (holonomicComplexes Y.obj).lift ((holonomicComplexes X.obj).ι ⋙ directImage f.hom)
    fun M => P.push f _ M.property

/-- The extraordinary inverse image on `Hol`. -/
abbrev holPull : Hol.{w} Y ⥤ Hol.{w} X :=
  (holonomicComplexes X.obj).lift ((holonomicComplexes Y.obj).ι ⋙ shriekPullback f.hom)
    fun N => P.pull f _ N.property

/-- The proper direct image on `Hol`. -/
abbrev holBang : Hol.{w} X ⥤ Hol.{w} Y :=
  (holonomicComplexes Y.obj).lift ((holonomicComplexes X.obj).ι ⋙ exceptionalDirectImage f.hom)
    fun M => P.bang f _ M.property

/-- The inverse image conjugated by duality on `Hol`. -/
abbrev holStar : Hol.{w} Y ⥤ Hol.{w} X :=
  (holonomicComplexes X.obj).lift ((holonomicComplexes Y.obj).ι ⋙ starPullback f.hom)
    fun N => P.star f _ N.property

/-- `f_!` is the conjugate of `f_*`. -/
def holBangIso :
    P.holBang f ≅ (P.holDual X).rightOp ⋙ (P.holPush f).op ⋙ P.holDual Y :=
  conjugateLiftIso _ _ (duality X.obj) (directImage f.hom) (duality Y.obj) (P.dual X) (P.push f)
    (P.dual Y) fun M => P.bang f _ M.property

/-- `f^*` is the conjugate of `f^!`. -/
def holStarIso :
    P.holStar f ≅ (P.holDual Y).rightOp ⋙ (P.holPull f).op ⋙ P.holDual X :=
  conjugateLiftIso _ _ (duality Y.obj) (shriekPullback f.hom) (duality X.obj) (P.dual Y) (P.pull f)
    (P.dual X) fun M => P.star f _ M.property

end HolonomicPreservation

end ProperComparison

end ClassicalLanglands
