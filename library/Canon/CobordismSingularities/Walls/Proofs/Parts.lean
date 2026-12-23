import Canon.CobordismSingularities.Walls.Proofs.Defs

/-!
# Maps into the bordisms with a domain wall given by their two halves

A bordism with a domain wall is determined by its positive and its negative part.  So two natural
families of bordisms with free boundary that are, pointwise, the two parts of some bordism with a
domain wall are the two parts of a unique natural family of these.

## Main definitions

* `CobordismSingularities.Walls.glueMap`: the map with given positive and negative part.

## Main results

* `CobordismSingularities.Walls.glueMap_plusPart`, `glueMap_minusPart`: its two parts.
* `CobordismSingularities.Walls.wallMap_ext`: maps with the same parts are equal.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismProgram CobordismProgram.Fold

noncomputable section

namespace CobordismSingularities.Walls

variable {n d l m : ℕ} {k : Fin d → ℕ}

/-- A tuple with a domain wall is determined by its two parts. -/
theorem eq_of_plus_eq {q q' : StableWallTuple n d m k l} (h : q.plus = q'.plus)
    (h' : (reflTuple q).plus = (reflTuple q').plus) : q = q' := by
  refine Subtype.ext (Subtype.ext (Prod.ext (congrArg (fun p => p.1.1.1) h :) (funext fun β => ?_)))
  have e := congrFun (congrArg (fun p => p.1.1.2) h) β
  have e' := congrFun (congrArg (fun p => p.1.1.2) h') β
  change q.1.1.2 β ∩ _ = q'.1.1.2 β ∩ _ at e
  change reflTriple '' q.1.1.2 β ∩ _ = reflTriple '' q'.1.1.2 β ∩ _ at e'
  ext z
  rcases le_total 0 (z.1.1.1 0) with hz | hz
  · simpa [GraphInf.halfSpace, hz] using Set.ext_iff.1 e z
  · rw [image_reflTriple, image_reflTriple] at e'
    have hz' : 0 ≤ (reflTriple z).1.1.1 0 := neg_nonneg.2 hz
    simpa [GraphInf.halfSpace, hz'] using Set.ext_iff.1 e' (reflTriple z)


variable {A : SegalGamma ⥤ (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}

/-- Two maps into the bordisms with a domain wall with equal parts are equal. -/
theorem wallMap_ext {f g : A ⟶ PBordFrWallGamma n d}
    (h : f ≫ PBordFrWallGamma.plusPart n d = g ≫ PBordFrWallGamma.plusPart n d)
    (h' : f ≫ minusPart n d = g ≫ minusPart n d) : f = g := by
  ext M K L x : 8
  exact eq_of_plus_eq
    (ConcreteCategory.congr_hom
      (congrArg (fun e : A ⟶ PBordFrBdryGamma n d => ((e.app M).app K).app L) h) x)
    (ConcreteCategory.congr_hom
      (congrArg (fun e : A ⟶ PBordFrBdryGamma n d => ((e.app M).app K).app L) h') x)

variable (a b : A ⟶ PBordFrBdryGamma n d)

/-- The families `a` and `b` are, pointwise, the two parts of a bordism with a domain wall. -/
def AreHalves : Prop :=
  ∀ (M : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (x : ((A.obj M).obj K).obj L),
    ∃ q : (((PBordFrWallGamma n d).obj M).obj K).obj L,
      (((PBordFrWallGamma.plusPart n d).app M).app K).app L q = ((a.app M).app K).app L x ∧
        (((minusPart n d).app M).app K).app L q = ((b.app M).app K).app L x

variable {a b}

/-- The bordism with a domain wall with the parts of an element. -/
def glueElem (h : AreHalves a b) {M : SegalGamma} {K : (Fin d → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (x : ((A.obj M).obj K).obj L) :
    (((PBordFrWallGamma n d).obj M).obj K).obj L :=
  (h M K L x).choose

/-- Its two parts. -/
theorem glueElem_spec (h : AreHalves a b) {M : SegalGamma}
    {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ} (x : ((A.obj M).obj K).obj L) :
    (((PBordFrWallGamma.plusPart n d).app M).app K).app L (glueElem h x) =
        ((a.app M).app K).app L x ∧
      (((minusPart n d).app M).app K).app L (glueElem h x) = ((b.app M).app K).app L x :=
  (h M K L x).choose_spec

variable (a b) in
/-- **The map with the parts `a` and `b`.** -/
def glueMap (h : AreHalves a b) : A ⟶ PBordFrWallGamma n d where
  app M :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom (glueElem h)
          naturality := fun L L' f => by
            ext x : 3
            refine eq_of_plus_eq ?_ ?_
            · exact (glueElem_spec h _).1.trans
                ((NatTrans.naturality_apply ((a.app M).app K) f x).trans
                  ((congrArg _ (glueElem_spec h x).1.symm).trans
                    (NatTrans.naturality_apply (((PBordFrWallGamma.plusPart n d).app M).app K) f
                      (glueElem h x)).symm))
            · exact (glueElem_spec h _).2.trans
                ((NatTrans.naturality_apply ((b.app M).app K) f x).trans
                  ((congrArg _ (glueElem_spec h x).2.symm).trans
                    (NatTrans.naturality_apply (((minusPart n d).app M).app K) f
                      (glueElem h x)).symm)) }
      naturality := fun K K' g => by
        ext L x : 4
        refine eq_of_plus_eq ?_ ?_
        · exact (glueElem_spec h _).1.trans
            ((ConcreteCategory.congr_hom (congr_app ((a.app M).naturality g) L) x).trans
              ((congrArg ((((PBordFrBdryGamma n d).obj M).map g).app L)
                (glueElem_spec h x).1.symm).trans
                (ConcreteCategory.congr_hom
                  (congr_app (((PBordFrWallGamma.plusPart n d).app M).naturality g) L)
                    (glueElem h x)).symm))
        · exact (glueElem_spec h _).2.trans
            ((ConcreteCategory.congr_hom (congr_app ((b.app M).naturality g) L) x).trans
              ((congrArg ((((PBordFrBdryGamma n d).obj M).map g).app L)
                (glueElem_spec h x).2.symm).trans
                (ConcreteCategory.congr_hom
                  (congr_app (((minusPart n d).app M).naturality g) L) (glueElem h x)).symm)) }
  naturality M M' f := by
    ext K L x : 6
    refine eq_of_plus_eq ?_ ?_
    · exact (glueElem_spec h _).1.trans
        ((ConcreteCategory.congr_hom (congr_app (congr_app (a.naturality f) K) L) x).trans
          ((congrArg ((((PBordFrBdryGamma n d).map f).app K).app L)
            (glueElem_spec h x).1.symm).trans
            (ConcreteCategory.congr_hom
              (congr_app (congr_app ((PBordFrWallGamma.plusPart n d).naturality f) K) L)
                (glueElem h x)).symm))
    · exact (glueElem_spec h _).2.trans
        ((ConcreteCategory.congr_hom (congr_app (congr_app (b.naturality f) K) L) x).trans
          ((congrArg ((((PBordFrBdryGamma n d).map f).app K).app L)
            (glueElem_spec h x).2.symm).trans
            (ConcreteCategory.congr_hom
              (congr_app (congr_app ((minusPart n d).naturality f) K) L) (glueElem h x)).symm))

/-- The positive part of the glued map. -/
theorem glueMap_plusPart (h : AreHalves a b) :
    glueMap a b h ≫ PBordFrWallGamma.plusPart n d = a := by
  ext M K L x : 8
  exact (glueElem_spec h x).1

/-- The negative part of the glued map. -/
theorem glueMap_minusPart (h : AreHalves a b) : glueMap a b h ≫ minusPart n d = b := by
  ext M K L x : 8
  exact (glueElem_spec h x).2

/-- The glued map is injective where the two parts are jointly injective. -/
theorem glueMap_injective (h : AreHalves a b) {M : SegalGamma}
    {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (hinj : ∀ x y : ((A.obj M).obj K).obj L, ((a.app M).app K).app L x = ((a.app M).app K).app L y →
      ((b.app M).app K).app L x = ((b.app M).app K).app L y → x = y) :
    Function.Injective ((((glueMap a b h).app M).app K).app L) := fun x y e =>
  hinj x y ((glueElem_spec h x).1.symm.trans ((congrArg _ e).trans (glueElem_spec h y).1))
    ((glueElem_spec h x).2.symm.trans ((congrArg _ e).trans (glueElem_spec h y).2))

/-- A bordism with a domain wall is glued from an element with the same parts. -/
theorem glueMap_eq (h : AreHalves a b) {M : SegalGamma}
    {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ} {x : ((A.obj M).obj K).obj L}
    {q : (((PBordFrWallGamma n d).obj M).obj K).obj L}
    (hp : (((PBordFrWallGamma.plusPart n d).app M).app K).app L q = ((a.app M).app K).app L x)
    (hm : (((minusPart n d).app M).app K).app L q = ((b.app M).app K).app L x) :
    (((glueMap a b h).app M).app K).app L x = q :=
  eq_of_plus_eq ((glueElem_spec h x).1.trans hp.symm) ((glueElem_spec h x).2.trans hm.symm)

end CobordismSingularities.Walls
