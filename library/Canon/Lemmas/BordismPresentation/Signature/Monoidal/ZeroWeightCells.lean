/-
The structure 2-cells of symmetric monoidal data with bounding manifolds have weight zero.
-/
import Canon.Bordism.SignatureBicategory
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.TensorCompanions
import Canon.Lemmas.Bicategory.Companions.Symmetric

/-!
# The weight of the structure 2-cells

The comparisons of disjoint unions and the 2-morphisms of squares are lifts of weight zero.  The
units, counits, pentagonators, 2-unitors, hexagonators and syllepses compare markings, and the
markings which occur are composites of structural isomorphisms, so these 2-cells are structural.

## Main results

* `BordismPresentation.Signature.isStructuralIso_comparison`,
  `BordismPresentation.Signature.isStructuralIso_cancelIso`.
* `BordismPresentation.Signature.hasZeroWeightCells`.
-/

open CategoryTheory Bicategory BordismB BordismB.CSig
open scoped CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Signature

variable {O : Operations} {hO : OperationLaws O} {T : CompanionData O}
  {P : ∀ ⦃A B : Obj⦄ ⦃f g : CSig.Hom A B⦄, TwoClass f g → Prop}
  (hP : IsClosedCompanion O T P) (hS : SumLaws O) {a b c a' b' : SigCat hO}

/-- The marking of an identity is structural. -/
theorem isStructuralIso_markedId (a : SigCat hO) :
    IsStructuralIso P (Companions.markedId (tensorCompanions hP hS).toCompanions a).iso :=
  isStructuralIso_liftIso hP.toIsClosedStructural _ (hP.unit a.as)

/-- The marking of a composite is structural when those of the factors are. -/
theorem isStructuralIso_markedComp {f : a ⟶ b} {g : b ⟶ c}
    {mf : (tensorCompanions hP hS).toCompanions.Marked f}
    {mg : (tensorCompanions hP hS).toCompanions.Marked g} (hf : IsStructuralIso P mf.iso)
    (hg : IsStructuralIso P mg.iso) :
    IsStructuralIso P (Companions.markedComp (tensorCompanions hP hS).toCompanions f g).iso :=
  .trans hP.toIsClosedStructural (.whiskerRight hP.toIsClosedStructural hf g)
    (.trans hP.toIsClosedStructural (.whiskerLeft hP.toIsClosedStructural _ hg)
      (isStructuralIso_liftIso hP.toIsClosedStructural _ (hP.comp mf.tight mg.tight)))

/-- The marking of a disjoint union is structural when those of the summands are. -/
theorem isStructuralIso_markedTensor {f : a ⟶ b} {g : a' ⟶ b'}
    {mf : (tensorCompanions hP hS).toCompanions.Marked f}
    {mg : (tensorCompanions hP hS).toCompanions.Marked g} (hf : IsStructuralIso P mf.iso)
    (hg : IsStructuralIso P mg.iso) :
    IsStructuralIso P (TensorCompanions.markedTensor (tensorCompanions hP hS) f g).iso :=
  .trans hP.toIsClosedStructural (.sum hP hS hf hg)
    (isStructuralIso_liftIso hP.toIsClosedStructural _ (hP.sum mf.tight mg.tight))

/-- The comparison of two structural markings is structural. -/
theorem isStructuralIso_comparison {f g : a ⟶ b}
    {mf : (tensorCompanions hP hS).toCompanions.Marked f}
    {mg : (tensorCompanions hP hS).toCompanions.Marked g} (hf : IsStructuralIso P mf.iso)
    (hg : IsStructuralIso P mg.iso) (h : mf.tight = mg.tight) :
    IsStructuralIso P ((tensorCompanions hP hS).toCompanions.comparison f g h) :=
  .trans hP.toIsClosedStructural hf (.trans hP.toIsClosedStructural
    (.eqToIso hP.toIsClosedStructural _) (.symm hP.toIsClosedStructural hg))

/-- The comparison of inverse companions with an identity is structural. -/
theorem isStructuralIso_cancelIso {φ : (tensorCompanions hP hS).Tight a b}
    {ψ : (tensorCompanions hP hS).Tight b a}
    (h : (tensorCompanions hP hS).trans φ ψ = (tensorCompanions hP hS).refl a) :
    IsStructuralIso P ((tensorCompanions hP hS).toCompanions.cancelIso h) :=
  .trans hP.toIsClosedStructural
    (isStructuralIso_liftIso hP.toIsClosedStructural _ (hP.comp φ ψ))
    (.trans hP.toIsClosedStructural (.eqToIso hP.toIsClosedStructural _)
      (.symm hP.toIsClosedStructural
        (isStructuralIso_liftIso hP.toIsClosedStructural _ (hP.unit a.as))))

variable {hP hS}

/-- **The structure 2-cells of symmetric monoidal data have signature weight zero.** -/
theorem hasZeroWeightCells (M : SymMonCompanions (tensorCompanions (hO := hO) hP hS)) :
    HasZeroWeightCells M.toSymMonBicat (fun a => a.as) (fun f => f) (fun η => η) := by
  have s := hP.toIsClosedStructural
  have zero : ∀ {x y : SigCat hO} {f g : x ⟶ y} {e : f ≅ g}, IsStructuralIso P e →
      CSig.TwoClass.HasZeroSignature (A := x.as) (B := y.as) (f := f) (g := g) e.hom ∧
        CSig.TwoClass.HasZeroSignature (A := x.as) (B := y.as) (f := g) (g := f) e.inv :=
    fun h => ⟨s.hasZeroSignature h.1, s.hasZeroSignature h.2⟩
  have one := fun {x y : SigCat hO} (φ : (tensorCompanions hP hS).Tight x y) =>
    IsStructuralIso.refl s ((tensorCompanions hP hS).companion φ)
  have i := isStructuralIso_markedId (hO := hO) hP hS
  refine ⟨fun _ _ => O.hasZeroSignature_lift _ _ _, fun _ _ _ _ => O.hasZeroSignature_lift _ _ _,
    fun _ _ _ => O.hasZeroSignature_lift _ _ _,
    fun a b c => ⟨(zero (isStructuralIso_cancelIso hP hS (M.assoc.hom_inv_app ((a, b), c)))).2,
      (zero (isStructuralIso_cancelIso hP hS (M.assoc.inv_hom_app ((a, b), c)))).1⟩,
    fun a b c d => (zero (isStructuralIso_comparison hP hS
      (isStructuralIso_markedComp hP hS (isStructuralIso_markedTensor hP hS (one _) (i _))
        (isStructuralIso_markedComp hP hS (one _)
          (isStructuralIso_markedTensor hP hS (i _) (one _))))
      (isStructuralIso_markedComp hP hS (one _) (one _)) (M.pentagon_app a b c d))).1,
    fun _ => O.hasZeroSignature_lift _ _ _,
    fun a => ⟨(zero (isStructuralIso_cancelIso hP hS (M.left.hom_inv_app a))).2,
      (zero (isStructuralIso_cancelIso hP hS (M.left.inv_hom_app a))).1⟩,
    fun _ => O.hasZeroSignature_lift _ _ _,
    fun a => ⟨(zero (isStructuralIso_cancelIso hP hS (M.right.hom_inv_app a))).2,
      (zero (isStructuralIso_cancelIso hP hS (M.right.inv_hom_app a))).1⟩,
    fun a b => ⟨(zero (isStructuralIso_comparison hP hS
        (isStructuralIso_markedComp hP hS (one _) (one _))
        (isStructuralIso_markedTensor hP hS (one _) (i _)) (M.left_triangle_app a b))).1,
      (zero (isStructuralIso_comparison hP hS
        (isStructuralIso_markedComp hP hS (one _)
          (isStructuralIso_markedTensor hP hS (i _) (one _)))
        (isStructuralIso_markedTensor hP hS (one _) (i _)) (M.middle_triangle_app a b))).1,
      (zero (isStructuralIso_comparison hP hS
        (isStructuralIso_markedComp hP hS (one _)
          (isStructuralIso_markedTensor hP hS (i _) (one _)))
        (one _) (M.right_triangle_app a b))).1⟩,
    fun _ _ => O.hasZeroSignature_lift _ _ _,
    fun a b => ⟨(zero (isStructuralIso_cancelIso hP hS (M.braid.hom_inv_app (a, b)))).2,
      (zero (isStructuralIso_cancelIso hP hS (M.braid.inv_hom_app (a, b)))).1⟩,
    fun a b c => ⟨(zero (isStructuralIso_comparison hP hS
        (isStructuralIso_markedComp hP hS (one _)
          (isStructuralIso_markedComp hP hS (one _) (one _)))
        (isStructuralIso_markedComp hP hS (isStructuralIso_markedTensor hP hS (one _) (i _))
          (isStructuralIso_markedComp hP hS (one _)
            (isStructuralIso_markedTensor hP hS (i _) (one _)))) (M.hexR_app a b c))).1,
      (zero (isStructuralIso_comparison hP hS
        (isStructuralIso_markedComp hP hS (one _)
          (isStructuralIso_markedComp hP hS (one _) (one _)))
        (isStructuralIso_markedComp hP hS (isStructuralIso_markedTensor hP hS (i _) (one _))
          (isStructuralIso_markedComp hP hS (one _)
            (isStructuralIso_markedTensor hP hS (one _) (i _)))) (M.hexS_app a b c))).1⟩,
    fun a b => (zero (isStructuralIso_comparison hP hS (one _) (one _) (M.symm_app a b))).1⟩

end BordismPresentation.Signature

end
