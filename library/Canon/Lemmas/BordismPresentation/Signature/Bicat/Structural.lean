/-
The structure 2-morphisms of the operations by chosen gluings form a closed class of weight zero.
-/
import Canon.Lemmas.BordismPresentation.Signature.Bicat.AssocFilling
import Canon.Lemmas.BordismPresentation.Signature.Bicat.LawsUnit
import Canon.Lemmas.BordismPresentation.Signature.Bicat.LeftUnitFilling
import Canon.Lemmas.BordismPresentation.Signature.Bicat.RightUnitFilling
import Canon.Lemmas.BordismPresentation.Signature.Laws.Neutral

/-!
# Structural 2-morphisms

A 2-morphism is structural when it has signature weight zero and its class of bordisms is that of
the mapping cylinder of a diffeomorphism which extends over the bounding 3-manifolds.  The
associators, the unitors and the identities of the operations by chosen gluings are structural,
and so are composites of structural 2-morphisms, if good pieces of weight zero glue to weight
zero.

## Main definitions

* `BordismPresentation.Signature.IsStructuralCell a`.
* `BordismPresentation.Signature.IsZeroGluing`: good pieces of weight zero glue horizontally to
  weight zero.

## Main results

* `GluingData.extendsOverBounding_assocDiffeo`, `GluingData.isClosedStructural`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig BordismB.TwoBordism

variable {A B C D : Obj}

/-- The 2-morphism has weight zero, and is over the mapping cylinder of a diffeomorphism which
extends over the bounding 3-manifolds. -/
def IsStructuralCell {f g : CSig.Hom A B} (a : TwoClass f g) : Prop :=
  a.HasZeroSignature ∧ ∃ p : CollarDiffeo f.bordism g.bordism,
    a.bordismClass = Class.ofDiffeo p ∧ ExtendsOverBounding (f := f) (g := g) p

/-- Collared horizontal gluings of representatives of weight zero which are good at both ends
have weight zero. -/
def IsZeroGluing : Prop :=
  ∀ {A B C : Obj} {f f' : CSig.Hom A B} {g g' : CSig.Hom B C} {h h' : CSig.Hom A C}
    {a₁ : f.bordism.carrier → h.bordism.carrier} {a₂ : g.bordism.carrier → h.bordism.carrier}
    {b₁ : f'.bordism.carrier → h'.bordism.carrier} {b₂ : g'.bordism.carrier → h'.bordism.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    {l₁ : f'.bounding.carrier → h'.bounding.carrier}
    {l₂ : g'.bounding.carrier → h'.bounding.carrier}
    {x : TwoHom f f'} {y : TwoHom g g'} {z : TwoHom h h'}
    {j : x.bordism.carrier → z.bordism.carrier} {j' : y.bordism.carrier → z.bordism.carrier}
    {i : x.bounding.carrier → z.bounding.carrier} {i' : y.bounding.carrier → z.bounding.carrier},
    IsCollaredHGluing a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ x y z j j' i i' →
    IsTargetGood x ∧ IsSourceGood x → IsTargetGood y ∧ IsSourceGood y →
    x.bounding.HasZeroSignature → y.bounding.HasZeroSignature → z.bounding.HasZeroSignature

/-- A structural 2-morphism has a representative of weight zero which is good at both ends. -/
theorem IsStructuralCell.exists_rep {f g : CSig.Hom A B} {a : TwoClass f g}
    (ha : IsStructuralCell a) :
    ∃ x : TwoHom f g, TwoClass.mk x = a ∧ x.bounding.HasZeroSignature ∧
      (IsTargetGood x ∧ IsSourceGood x) := by
  obtain ⟨⟨x, rfl, hx⟩, p, hp, he⟩ := ha
  refine ⟨x, rfl, hx, he.isGood ?_⟩
  rw [show Class.mk x.bordism = Class.ofDiffeo p from hp]
  exact Oriented.CobBicat.isMappingCylinder_ofDiffeo p

namespace GluingData

variable (G : GluingData)

/-- The associativity diffeomorphism extends over the bounding 3-manifolds of the composites. -/
theorem extendsOverBounding_assocDiffeo (f : CSig.Hom A B) (g : CSig.Hom B C)
    (h : CSig.Hom C D) :
    ExtendsOverBounding (f := (G.compData (G.compData f g).toHom h).toHom)
      (g := (G.compData f (G.compData g h).toHom).toHom)
      (assocDiffeo f.bordism g.bordism h.bordism) :=
  extendsOverBounding_of_regroup (G.isCollaredGluing f g).isGluing
    (G.isCollaredGluing (G.compData f g).toHom h).isGluing (G.isCollaredGluing g h).isGluing
    (G.isCollaredGluing f (G.compData g h).toHom).isGluing (assocDiffeo_left _ _ _)
    (assocDiffeo_middle _ _ _) (assocDiffeo_right _ _ _)

/-- The left unit diffeomorphism extends over the bounding 3-manifolds of the composite. -/
theorem extendsOverBounding_leftUnit (f : CSig.Hom A B) :
    ExtendsOverBounding (f := (G.compData (G.idData A).toHom f).toHom) (g := f)
      (leftUnitDiffeo f.bordism 1 one_pos) :=
  extendsOverBounding_leftUnitDiffeo (G.isProductOver_idData A) f
    (G.isCollaredGluing (G.idData A).toHom f).isGluing

/-- The right unit diffeomorphism extends over the bounding 3-manifolds of the composite. -/
theorem extendsOverBounding_rightUnit (f : CSig.Hom A B) :
    ExtendsOverBounding (f := (G.compData f (G.idData B).toHom).toHom) (g := f)
      (rightUnitDiffeo f.bordism 1 one_pos) :=
  extendsOverBounding_rightUnitDiffeo (G.isProductOver_idData B) f
    (G.isCollaredGluing f (G.idData B).toHom).isGluing

/-- The 2-morphism of weight zero over the mapping cylinder of an extending diffeomorphism is
structural. -/
theorem isStructuralCell_cyl {f g : CSig.Hom A B} {p : CollarDiffeo f.bordism g.bordism}
    (hp : ExtendsOverBounding (f := f) (g := g) p) :
    IsStructuralCell (G.operations.cyl f g p) :=
  ⟨G.operations.hasZeroSignature_lift f g _, p, G.operations.bordismClass_lift f g _, hp⟩

/-- **The structural 2-morphisms form a closed class of weight zero.** -/
theorem isClosedStructural (hL : IsLocal) (hN : IsNeutral) (hZ : IsZeroGluing) :
    IsClosedStructural G.operations fun _ _ _ _ a => IsStructuralCell a where
  idCell f := G.isStructuralCell_cyl (extendsOverBounding_id f)
  assocHom f g h := G.isStructuralCell_cyl (G.extendsOverBounding_assocDiffeo f g h)
  assocInv f g h := G.isStructuralCell_cyl (G.extendsOverBounding_assocDiffeo f g h).symm
  leftHom f := G.isStructuralCell_cyl (G.extendsOverBounding_leftUnit f)
  leftInv f := G.isStructuralCell_cyl (G.extendsOverBounding_leftUnit f).symm
  rightHom f := G.isStructuralCell_cyl (G.extendsOverBounding_rightUnit f)
  rightInv f := G.isStructuralCell_cyl (G.extendsOverBounding_rightUnit f).symm
  vcomp {A B f g h a b} ha hb := by
    obtain ⟨x, hx, hx0, -⟩ := ha.exists_rep
    obtain ⟨y, hy, hy0, -, hys⟩ := hb.exists_rep
    obtain ⟨z, _, _, _, _, hz⟩ := G.exists_stacked x y
    refine ⟨⟨z, ?_, (hN.stacked_left hz hys hy0).hasZeroSignature hx0⟩, ?_⟩
    · rw [← hx, ← hy, G.vcomp_mk hL hz]
    · obtain ⟨-, p, hp, hpe⟩ := ha
      obtain ⟨-, q, hq, hqe⟩ := hb
      refine ⟨p.trans q, ?_, ?_⟩
      · rw [G.operations.bordismClass_vcomp, hp, hq, Class.vcomp_ofDiffeo]
      · exact isFillable_id_iff.1
          ((isFillable_id_iff.2 hpe).comp (isFillable_id_iff.2 hqe))
  hcomp {A B C f f' g g' a b} ha hb := by
    obtain ⟨x, hx, hx0, hxg⟩ := ha.exists_rep
    obtain ⟨y, hy, hy0, hyg⟩ := hb.exists_rep
    obtain ⟨z, _, _, _, _, hz⟩ := G.exists_horizontal x y
    refine ⟨⟨z, ?_, hZ hz hxg hyg hx0 hy0⟩, ?_⟩
    · rw [← hx, ← hy, G.hcomp_mk hL hz]
      rfl
    · obtain ⟨-, p, hp, hpe⟩ := ha
      obtain ⟨-, q, hq, hqe⟩ := hb
      refine ⟨glueDiffeo p q, ?_, ?_⟩
      · rw [G.operations.bordismClass_hcomp, hp, hq]
        exact Class.hglue_ofDiffeo p q
      · exact isFillable_id_iff.1 (IsFillable.glue (G.isCollaredGluing f g).isGluing
          (G.isCollaredGluing f' g').isGluing (isFillable_id_iff.2 hpe) (isFillable_id_iff.2 hqe)
          surjective_id (glueDiffeo_glueL p q) (glueDiffeo_glueR p q))
  hasZeroSignature ha := ha.1

end GluingData

end BordismPresentation.Signature

end
