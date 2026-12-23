/-
Operations on the cells by chosen gluings, and their values on representatives.
-/
import Canon.Lemmas.BordismPresentation.Signature.Bicat.Operations
import Canon.Lemmas.BordismPresentation.Signature.Laws.Horizontal

/-!
# Operations by chosen gluings

Where identities, composites, 2-morphisms of weight zero and gluings of representatives exist,
choices of them give operations on the cells.  The composite 1-morphisms are collared gluings.
Where the signature of a gluing is local and determines the classes, every stacked gluing of
representatives represents the vertical composite, and every collared horizontal gluing over the
chosen composites the horizontal one.

## Main definitions

* `BordismPresentation.Signature.GluingData`: identities, composites and the existence of
  2-morphisms of weight zero and of gluings.
* `BordismPresentation.Signature.GluingData.operations`: the operations.
* `BordismPresentation.Signature.IsLocal`: signatures are local and determine classes.

## Main results

* `BordismPresentation.Signature.GluingData.vcomp_mk`, `GluingData.hcomp_mk`: the values on
  representatives.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig BordismB.TwoBordism

/-- Identity and composite 1-morphisms over cylinders and glued surfaces, the composites being
collared gluings, together with the existence of 2-morphisms of weight zero over every class and
of stacked and collared horizontal gluings of representatives. -/
structure GluingData where
  /-- The bounding data of an identity. -/
  idData (A : Obj) : HomOver A A (BordismB.cylinder A.manifold)
  isProductOver_idData (A : Obj) : (idData A).toHom.IsProductOver id
  /-- The bounding data of a composite. -/
  compData {A B C : Obj} (f : CSig.Hom A B) (g : CSig.Hom B C) :
    HomOver A C (glue f.bordism g.bordism)
  /-- The inclusion of the bounding 3-manifold of the first factor of a composite. -/
  boundInl {A B C : Obj} (f : CSig.Hom A B) (g : CSig.Hom B C) :
    f.bounding.carrier → (compData f g).bounding.carrier
  /-- The inclusion of the bounding 3-manifold of the second factor of a composite. -/
  boundInr {A B C : Obj} (f : CSig.Hom A B) (g : CSig.Hom B C) :
    g.bounding.carrier → (compData f g).bounding.carrier
  isCollaredGluing {A B C : Obj} (f : CSig.Hom A B) (g : CSig.Hom B C) :
    f.IsCollaredGluing g (compData f g).toHom (glueL f.bordism g.bordism)
      (glueR f.bordism g.bordism) (boundInl f g) (boundInr f g)
  exists_hasZeroSignature {A B : Obj} (f g : CSig.Hom A B)
    (K : TwoBordism.Class f.bordism g.bordism) :
    ∃ c : TwoClass f g, c.bordismClass = K ∧ c.HasZeroSignature
  exists_stacked {A B : Obj} {f g h : CSig.Hom A B} (x : TwoHom f g) (y : TwoHom g h) :
    ∃ (z : TwoHom f h) (j₁ : x.bordism.carrier → z.bordism.carrier)
      (j₂ : y.bordism.carrier → z.bordism.carrier) (i₁ : x.bounding.carrier → z.bounding.carrier)
      (i₂ : y.bounding.carrier → z.bounding.carrier), IsStackedGluing x y z j₁ j₂ i₁ i₂
  exists_horizontal {A B C : Obj} {f f' : CSig.Hom A B} {g g' : CSig.Hom B C}
    (x : TwoHom f f') (y : TwoHom g g') :
    ∃ (z : TwoHom (compData f g).toHom (compData f' g').toHom)
      (j : x.bordism.carrier → z.bordism.carrier) (j' : y.bordism.carrier → z.bordism.carrier)
      (i : x.bounding.carrier → z.bounding.carrier)
      (i' : y.bounding.carrier → z.bounding.carrier),
      IsCollaredHGluing (glueL f.bordism g.bordism) (glueR f.bordism g.bordism)
        (glueL f'.bordism g'.bordism) (glueR f'.bordism g'.bordism) (boundInl f g) (boundInr f g)
        (boundInl f' g') (boundInr f' g') x y z j j' i i'

/-- Signatures of stacked and of collared horizontal gluings are local, and signatures determine
the classes. -/
structure IsLocal : Prop where
  determine (A B : Obj) : WeightsDetermine A B
  stacked (A B : Obj) : StackedLocality A B
  horizontal (A B C : Obj) : HorizontalLocality A B C

namespace GluingData

variable (G : GluingData) {A B C : Obj}

/-- The chosen vertical gluing of two representatives. -/
def vglue {f g h : CSig.Hom A B} (x : TwoHom f g) (y : TwoHom g h) : TwoHom f h :=
  Classical.choose (G.exists_stacked x y)

/-- The chosen vertical gluing is a stacked gluing. -/
theorem exists_isStackedGluing_vglue {f g h : CSig.Hom A B} (x : TwoHom f g) (y : TwoHom g h) :
    ∃ j₁ j₂ i₁ i₂, IsStackedGluing x y (G.vglue x y) j₁ j₂ i₁ i₂ :=
  Classical.choose_spec (G.exists_stacked x y)

/-- The chosen horizontal gluing of two representatives. -/
def hglue {f f' : CSig.Hom A B} {g g' : CSig.Hom B C} (x : TwoHom f f') (y : TwoHom g g') :
    TwoHom (G.compData f g).toHom (G.compData f' g').toHom :=
  Classical.choose (G.exists_horizontal x y)

/-- The chosen horizontal gluing is a collared horizontal gluing. -/
theorem exists_isCollaredHGluing_hglue {f f' : CSig.Hom A B} {g g' : CSig.Hom B C}
    (x : TwoHom f f') (y : TwoHom g g') :
    ∃ j j' i i', IsCollaredHGluing (glueL f.bordism g.bordism) (glueR f.bordism g.bordism)
      (glueL f'.bordism g'.bordism) (glueR f'.bordism g'.bordism) (G.boundInl f g)
      (G.boundInr f g) (G.boundInl f' g') (G.boundInr f' g') x y (G.hglue x y) j j' i i' :=
  Classical.choose_spec (G.exists_horizontal x y)

/-- The operations of the chosen gluings. -/
def operations : Operations where
  idData := G.idData
  isProductOver_idData := G.isProductOver_idData
  compData := G.compData
  boundInl := G.boundInl
  boundInr := G.boundInr
  isGluing_compData f g := (G.isCollaredGluing f g).isGluing
  lift f g K := Classical.choose (G.exists_hasZeroSignature f g K)
  bordismClass_lift f g K := (Classical.choose_spec (G.exists_hasZeroSignature f g K)).1
  hasZeroSignature_lift f g K := (Classical.choose_spec (G.exists_hasZeroSignature f g K)).2
  vcomp a b := TwoClass.mk (G.vglue (Quot.out a) (Quot.out b))
  hcomp a b := TwoClass.mk (G.hglue (Quot.out a) (Quot.out b))
  bordismClass_vcomp a b := by
    obtain ⟨j₁, j₂, i₁, i₂, hz⟩ := G.exists_isStackedGluing_vglue (Quot.out a) (Quot.out b)
    exact Class.IsVComp.eq_vcomp ⟨_, _, _, j₁, j₂, congrArg TwoClass.bordismClass (Quot.out_eq a),
      congrArg TwoClass.bordismClass (Quot.out_eq b), rfl, hz.1⟩
  bordismClass_hcomp a b := by
    obtain ⟨j, j', i, i', hz⟩ := G.exists_isCollaredHGluing_hglue (Quot.out a) (Quot.out b)
    exact Class.IsHComp.unique ⟨_, _, _, j, j', congrArg TwoClass.bordismClass (Quot.out_eq a),
      congrArg TwoClass.bordismClass (Quot.out_eq b), rfl, hz.bordism⟩ (Class.isHComp_hglue _ _)
  isVComp a b := by
    obtain ⟨j₁, j₂, i₁, i₂, hz⟩ := G.exists_isStackedGluing_vglue (Quot.out a) (Quot.out b)
    exact ⟨_, _, _, Quot.out_eq a, Quot.out_eq b, rfl, hz.isVerticalGluing⟩
  isHComp a b := by
    obtain ⟨j, j', i, i', hz⟩ := G.exists_isCollaredHGluing_hglue (Quot.out a) (Quot.out b)
    exact ⟨_, _, _, Quot.out_eq a, Quot.out_eq b, rfl, hz.isHorizontalGluing⟩

/-- **Vertical composition on representatives**: every stacked gluing represents it. -/
theorem vcomp_mk (hL : IsLocal) {f g h : CSig.Hom A B} {x : TwoHom f g} {y : TwoHom g h}
    {z : TwoHom f h} {j₁ : x.bordism.carrier → z.bordism.carrier}
    {j₂ : y.bordism.carrier → z.bordism.carrier} {i₁ : x.bounding.carrier → z.bounding.carrier}
    {i₂ : y.bounding.carrier → z.bounding.carrier} (hz : IsStackedGluing x y z j₁ j₂ i₁ i₂) :
    G.operations.vcomp (TwoClass.mk x) (TwoClass.mk y) = TwoClass.mk z := by
  obtain ⟨_, _, _, _, hz'⟩ :=
    G.exists_isStackedGluing_vglue (Quot.out (TwoClass.mk x)) (Quot.out (TwoClass.mk y))
  exact mk_eq_mk_of_isStackedGluing (hL.determine A B) (hL.stacked A B) (Quot.out_eq _)
    (Quot.out_eq _) hz' hz

/-- **Horizontal composition on representatives**: every collared horizontal gluing over the
chosen composites represents it. -/
theorem hcomp_mk (hL : IsLocal) {f f' : CSig.Hom A B} {g g' : CSig.Hom B C} {x : TwoHom f f'}
    {y : TwoHom g g'} {z : TwoHom (G.compData f g).toHom (G.compData f' g').toHom}
    {j : x.bordism.carrier → z.bordism.carrier} {j' : y.bordism.carrier → z.bordism.carrier}
    {i : x.bounding.carrier → z.bounding.carrier} {i' : y.bounding.carrier → z.bounding.carrier}
    (hz : IsCollaredHGluing (glueL f.bordism g.bordism) (glueR f.bordism g.bordism)
      (glueL f'.bordism g'.bordism) (glueR f'.bordism g'.bordism) (G.boundInl f g)
      (G.boundInr f g) (G.boundInl f' g') (G.boundInr f' g') x y z j j' i i') :
    G.operations.hcomp (TwoClass.mk x) (TwoClass.mk y) = TwoClass.mk z := by
  obtain ⟨_, _, _, _, hz'⟩ :=
    G.exists_isCollaredHGluing_hglue (Quot.out (TwoClass.mk x)) (Quot.out (TwoClass.mk y))
  exact mk_eq_mk_of_isCollaredHGluing (hL.determine A C) (hL.horizontal A B C) (Quot.out_eq _)
    (Quot.out_eq _) hz' hz

end GluingData

end BordismPresentation.Signature

end
