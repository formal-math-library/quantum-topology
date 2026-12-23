/-
Values of families with cocones through which multilinear cocones factor.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.Values
import Canon.Bridge.Proofs.FactorizationHomology.Families.Restricted
import Canon.Lemmas.PrOperad.Cells

/-!
# Values at families

Let coherent data be given on the families of objects with a property.

* `FamPseudoOn.IsMultiLeg`: a functor of the variables with a given index map.
* `FamPseudoOn.Pick`: values at the members of a family with a cocone through which the cocones
  with multilinear legs factor, with unique comparisons.
* `FamPseudoOn.Pick.taut`: the values of the data at a family with the property.
-/

open CategoryTheory InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam OperadicNerve

universe w

variable {k : Type w} [CommRing k] {C : Type (w + 2)} [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {Q : FamClass U hC} {P : C → Prop} (V : FamPseudoOn k Q P)

namespace FamPseudoOn

theorem isStrictId_diskFunctor : V.diskFunctor.IsStrictId :=
  ⟨fun X => congrArg PrOp.Fam.Hom.functor (V.val_id X), fun _ => rfl⟩

/-- A functor out of the product of values that is that of a morphism of families with the given
index map. -/
def IsMultiLeg {D : Q.In P} {Y : PrOp.Fam.{w} k} (α : Fin D.1.fam.1 → Option (Fin Y.1))
    (Φ : (V.obj D).total ⥤ Y.total) : Prop :=
  ∃ h : V.obj D ⟶ Y, PrOp.Fam.Hom.index h = α ∧ PrOp.Fam.Hom.functor h = Φ

/-- An index map sends the members with the property `Large` to zero categories. -/
def IsAdmissible (Large : C → Prop) (X : Q.Wide) {Y : PrOp.Fam.{w} k}
    (α : Fin X.fam.1 → Option (Fin Y.1)) : Prop :=
  ∀ i j, α i = some j → Large (X.fam.2 i) → IsZeroCat (Y.2 j).carrier

/-- The legs of a cocone at `X` are functors of several variables along an index map. -/
def HasMultiLegs {X : Q.Wide} {Y : PrOp.Fam.{w} k} (α : Fin X.fam.1 → Option (Fin Y.1))
    (G : V.diskFunctor.PathCocone X Y.total) : Prop :=
  ∀ (D : Q.In P) (d : D.1 ⟶ X),
    V.IsMultiLeg (fun i => (OperadicNerve.Fam.Hom.index d.1 i).bind α) (G.cocone.leg D d)

/-- A morphism of families with an index map and an isomorphism of the composite cocone with
another. -/
structure Factor {X : Q.Wide} {Y Z : PrOp.Fam.{w} k}
    (col : V.diskFunctor.PathCocone X Y.total) (α : Fin Y.1 → Option (Fin Z.1))
    (G : V.diskFunctor.PathCocone X Z.total) where
  /-- The morphism of families. -/
  hom : Y ⟶ Z
  index_hom : PrOp.Fam.Hom.index hom = α
  /-- The isomorphism of cocones. -/
  iso : col.postcomp (PrOp.Fam.Hom.functor hom) ≅ G

variable (Large : C → Prop)

/-- Values at the members of a family with a cocone: cocones with multilinear legs factor through
it by morphisms of families, with unique comparisons. -/
structure Pick (X : Q.Wide) (value : Fin X.fam.1 → Pr.{w, w, w+1} k) where
  /-- The cocone. -/
  col : V.diskFunctor.PathCocone X (PrOp.Fam.of value).total
  hasMultiLegs : V.HasMultiLegs (Y := PrOp.Fam.of value) some col
  /-- A factorisation of a cocone with multilinear legs. -/
  out : ∀ (Y : PrOp.Fam.{w} k) (α : Fin X.fam.1 → Option (Fin Y.1)),
    IsAdmissible Large X α → ∀ G : V.diskFunctor.PathCocone X Y.total, V.HasMultiLegs α G →
      V.Factor col α G
  existsUnique : ∀ (Y : PrOp.Fam.{w} k) (α : Fin X.fam.1 → Option (Fin Y.1)),
    IsAdmissible Large X α → ∀ h h' : PrOp.Fam.of value ⟶ Y,
      PrOp.Fam.Hom.index h = α → PrOp.Fam.Hom.index h' = α →
        ∀ e : col.postcomp (PrOp.Fam.Hom.functor h) ≅ col.postcomp (PrOp.Fam.Hom.functor h'),
          ∃! θ : PrOp.Fam.Hom.functor h ≅ PrOp.Fam.Hom.functor h', ∀ D d x,
            θ.hom.app ((col.cocone.leg D d).obj x) = (e.hom.hom.app D d).app x
  isZeroCat : ∀ i, Large (X.fam.2 i) → IsZeroCat (value i).carrier

/-- The values of the data at a family with the property. -/
def Pick.taut (D : Q.In P) (hD : ∀ i, ¬ Large (D.1.fam.2 i)) :
    V.Pick Large D.1 fun i => V.value (D.1.fam.2 i) (D.2 i) where
  col := V.diskFunctor.tautCocone D
  hasMultiLegs E d := ⟨(V.val E D).obj ⟨d⟩,
    funext fun i => (congrFun (V.index_val d) i).trans (Option.bind_fun_some _).symm, rfl⟩
  out _ _ _ G hG := ⟨(hG D (𝟙 D.1)).choose, (hG D (𝟙 D.1)).choose_spec.1,
    eqToIso (congrArg (V.diskFunctor.tautCocone D).postcomp (hG D (𝟙 D.1)).choose_spec.2) ≪≫
      DiskFunctor.tautFiller G⟩
  existsUnique _ _ _ _ _ _ _ e := DiskFunctor.tautCocone_existsUnique e
  isZeroCat i h := absurd h (hD i)

end FamPseudoOn

end FactorizationHomology.Bridge

end
