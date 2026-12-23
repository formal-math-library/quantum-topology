/-
The comparisons of the disjoint union with cylinders and with gluings, as 2-morphisms of the
oriented bordism bicategory.
-/
import Canon.Lemmas.Bordism.Oriented.TensorCoherence

/-!
# The comparison 2-morphisms of the oriented disjoint union

The disjoint union of two oriented cylinders is an oriented cylinder over the disjoint union, and
the disjoint union of two gluings is a gluing of disjoint unions, by isomorphisms which preserve
the orientations and the collars.  Their mapping cylinders are invertible 2-morphisms of the
bordism bicategory, by which the disjoint union respects identities and composition.

## Main definitions

* `Oriented.CobBicat.tensorMapId X Y`: the 2-isomorphism from the disjoint union of two
  identities to the identity of the disjoint union.
* `Oriented.CobBicat.tensorMapComp f g f' g'`: the 2-isomorphism from the disjoint union of two
  composites to the composite of the disjoint unions.

## Main results

* `Oriented.CobBicat.IsSumCylinder.eq`, `Oriented.CobBicat.IsSumGluing.eq`: each of the two
  identifications is the only isomorphism of its kind, so nothing is chosen.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory

namespace Oriented

noncomputable section

open BordismB BordismB.TwoBordism

namespace CobBicat

variable {m : ℕ}

/-- The disjoint union of two objects of the bordism bicategory, as an object. -/
abbrev sum (X Y : CobBicat m) : CobBicat m :=
  ClosedOrientedManifold.sum X Y

/-- The isomorphism `p` from the disjoint union of the cylinders over `X` and `Y` onto the
cylinder over `X ⊔ Y` *keeps the coordinates*: the point at height `u` over a point of either
summand goes to the point at height `u` over the same point of the disjoint union. -/
def IsSumCylinder (X Y : CobBicat m)
    (p : CollarDiffeo ((cylinder X).sum (cylinder Y)) (cylinder (X.sum Y))) : Prop :=
  (∀ c, p (Sum.inl c) = (cylinderDiffeomorph (X.sum Y).as).symm
      ((cylinderDiffeomorph X.as c).1, Sum.inl (cylinderDiffeomorph X.as c).2)) ∧
    ∀ c, p (Sum.inr c) = (cylinderDiffeomorph (X.sum Y).as).symm
      ((cylinderDiffeomorph Y.as c).1, Sum.inr (cylinderDiffeomorph Y.as c).2)

/-- An isomorphism which keeps the coordinates exists. -/
theorem isSumCylinder_cylinderSumIso (X Y : CobBicat m) :
    IsSumCylinder X Y (cylinderSumIso X Y) :=
  ⟨cylinderSumIso_inl X Y, cylinderSumIso_inr X Y⟩

/-- Only one isomorphism keeps the coordinates. -/
theorem IsSumCylinder.eq {X Y : CobBicat m}
    {p q : CollarDiffeo ((cylinder X).sum (cylinder Y)) (cylinder (X.sum Y))}
    (hp : IsSumCylinder X Y p) (hq : IsSumCylinder X Y q) : p = q :=
  CollarDiffeo.ext fun x => by
    rcases x with c | c
    · exact (hp.1 c).trans (hq.1 c).symm
    · exact (hp.2 c).trans (hq.2 c).symm

/-- **The disjoint union respects identities**: the 2-isomorphism from the disjoint union of the
identities of `X` and `Y` to the identity of `X ⊔ Y`, the class of the mapping cylinder of the
isomorphism `([0, 1] × X) ⊔ ([0, 1] × Y) ≅ [0, 1] × (X ⊔ Y)` which keeps the coordinates.

See more: schommer-pries-thesis-2d-extended-tqft p.210
Convention: this is the identity comparison of the monoidal structure which the source promotes from diffeomorphisms; the unit of `X` is its cylinder, `X ⊔ Y` is the sum type with `X` on the left and each summand keeps its orientation. -/
def tensorMapId (X Y : CobBicat m) :
    Iso (C := X.sum Y ⟶ X.sum Y) ((cylinder X).sum (cylinder Y))
      (cylinder (X.sum Y)) where
  hom := Class.ofDiffeo
    (Classical.choose (⟨_, isSumCylinder_cylinderSumIso X Y⟩ : ∃ p, IsSumCylinder X Y p))
  inv := Class.ofDiffeo
    (Classical.choose (⟨_, isSumCylinder_cylinderSumIso X Y⟩ : ∃ p, IsSumCylinder X Y p)).symm
  hom_inv_id := Class.vcomp_ofDiffeo_symm _
  inv_hom_id := Class.vcomp_ofDiffeo_symm' _

/-- The comparison with identities is the class of `cylinderSumIso`. -/
theorem tensorMapId_hom (X Y : CobBicat m) :
    (tensorMapId X Y).hom = Class.ofDiffeo (cylinderSumIso X Y) :=
  congrArg Class.ofDiffeo ((Classical.choose_spec
    (⟨_, isSumCylinder_cylinderSumIso X Y⟩ : ∃ p, IsSumCylinder X Y p)).eq
      (isSumCylinder_cylinderSumIso X Y))

/-- The inverse of the comparison with identities is the class of the inverse of
`cylinderSumIso`. -/
theorem tensorMapId_inv (X Y : CobBicat m) :
    (tensorMapId X Y).inv = Class.ofDiffeo (cylinderSumIso X Y).symm :=
  congrArg (fun p : CollarDiffeo ((cylinder X).sum (cylinder Y)) (cylinder (X.sum Y)) =>
    Class.ofDiffeo p.symm) ((Classical.choose_spec
      (⟨_, isSumCylinder_cylinderSumIso X Y⟩ : ∃ p, IsSumCylinder X Y p)).eq
        (isSumCylinder_cylinderSumIso X Y))

section Comp

variable {X Y Z X' Y' Z' : CobBicat m}

/-- The isomorphism `p` from the gluing of two disjoint unions onto the disjoint union of the two
gluings *respects the four pieces*: each point of `f`, `f'`, `g` and `g'` goes to the same point
in the gluing to which its bordism belongs. -/
def IsSumGluing (f : X ⟶ Y) (g : Y ⟶ Z) (f' : X' ⟶ Y') (g' : Y' ⟶ Z')
    (p : CollarDiffeo (glue (BordismB.sum f f') (BordismB.sum g g'))
      (BordismB.sum (glue f g) (glue f' g'))) : Prop :=
  (∀ w, p (glueL (BordismB.sum f f') (BordismB.sum g g') w) =
      Sum.map (glueL f g) (glueL f' g') w) ∧
    ∀ w, p (glueR (BordismB.sum f f') (BordismB.sum g g') w) =
      Sum.map (glueR f g) (glueR f' g') w

/-- Only one isomorphism respects the four pieces: they cover the gluing. -/
theorem IsSumGluing.eq {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    {p q : CollarDiffeo (glue (BordismB.sum f f') (BordismB.sum g g'))
      (BordismB.sum (glue f g) (glue f' g'))}
    (hp : IsSumGluing f g f' g' p) (hq : IsSumGluing f g f' g' q) : p = q :=
  (isGluing_glueL_glueR _ _).collarDiffeo_ext (fun w => (hp.1 w).trans (hq.1 w).symm)
    fun w => (hp.2 w).trans (hq.2 w).symm

/-- **The disjoint union respects composition**: the 2-isomorphism from the disjoint union of two
composites `f ≫ g` and `f' ≫ g'` to the composite of the disjoint unions, the class of the
mapping cylinder of the isomorphism of gluings which respects the four pieces.

See more: schommer-pries-thesis-2d-extended-tqft p.210
Convention: this is the composition comparison of the monoidal structure which the source promotes from diffeomorphisms; `f ≫ g` is the source's `g ∘ f`, the unprimed factor is on the left and each piece keeps its orientation; the two inclusions cover a gluing, so only one isomorphism respects the four pieces. -/
def tensorMapComp (f : X ⟶ Y) (g : Y ⟶ Z) (f' : X' ⟶ Y') (g' : Y' ⟶ Z') :
    Iso (C := X.sum X' ⟶ Z.sum Z') ((glue f g).sum (glue f' g'))
      (glue (BordismB.sum f f') (BordismB.sum g g')) where
  hom := Class.ofDiffeo
    (Classical.choose (p := IsSumGluing f g f' g') (exists_sumGlueDiffeo f f' g g')).symm
  inv := Class.ofDiffeo
    (Classical.choose (p := IsSumGluing f g f' g') (exists_sumGlueDiffeo f f' g g'))
  hom_inv_id := Class.vcomp_ofDiffeo_symm' _
  inv_hom_id := Class.vcomp_ofDiffeo_symm _

/-- The comparison with composites is the class of the inverse of `sumGlueDiffeo`. -/
theorem tensorMapComp_hom (f : X ⟶ Y) (g : Y ⟶ Z) (f' : X' ⟶ Y') (g' : Y' ⟶ Z') :
    (tensorMapComp f g f' g').hom = Class.ofDiffeo (sumGlueDiffeo f f' g g').symm :=
  rfl

/-- The inverse of the comparison with composites is the class of `sumGlueDiffeo`. -/
theorem tensorMapComp_inv (f : X ⟶ Y) (g : Y ⟶ Z) (f' : X' ⟶ Y') (g' : Y' ⟶ Z') :
    (tensorMapComp f g f' g').inv = Class.ofDiffeo (sumGlueDiffeo f f' g g') :=
  rfl

end Comp

end CobBicat

end

end Oriented
