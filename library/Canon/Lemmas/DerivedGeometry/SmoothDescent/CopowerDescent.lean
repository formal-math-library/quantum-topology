import Canon.InfinityCat.PowerFunctor
import Canon.Lemmas.DerivedGeometry.SmoothDescent.CechImage
import Canon.Lemmas.DerivedGeometry.SmoothDescent.DiscreteSliceTuples
import Canon.Lemmas.InfinityCat.MarkedDescent.UnderNerveSection
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Mathlib.CategoryTheory.Category.ULift

/-!
# Descent to the objects under a vertex along its copowers

Let `F` be a functor from finite sets to a quasicategory `L` that takes every finite set to the
coproduct of copies of its value `s` at the point.  Then coCartesian sections descend to the full
simplicial subset of the objects receiving a map from `s` exactly when they descend along the
cosimplicial object of `F`.

## Main results

* `DerivedGeometry.descends_iff_of_copowers`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MarkedPair (Descends)

namespace DerivedGeometry

/-- Maps out of the interval, over two points, are determined by their edge. -/
theorem hom_ext_point_interval {Z : SSet.{u}}
    {f g : ((Δ[0] : SSet.{u}) ⊗ Δ[0]) ⊗ Δ[1] ⟶ Z}
    (h : ∀ o z : (Δ[0] : SSet.{u}) _⦋1⦌,
      f.app (op ⦋1⦌) ((o, z), stdSimplex.objEquiv.symm (𝟙 _)) =
        g.app (op ⦋1⦌) ((o, z), stdSimplex.objEquiv.symm (𝟙 _))) : f = g := by
  ext d ⟨⟨o, z⟩, t⟩
  obtain ⟨θ, rfl⟩ := stdSimplex.objEquiv.symm.surjective t
  let o₁ : (Δ[0] : SSet.{u}) _⦋1⦌ :=
    stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
  have e : (((o, z), stdSimplex.objEquiv.symm θ) :
        (((Δ[0] : SSet.{u}) ⊗ Δ[0]) ⊗ Δ[1]).obj d) =
      (((Δ[0] : SSet.{u}) ⊗ Δ[0]) ⊗ Δ[1]).map θ.op
        ((o₁, o₁), stdSimplex.objEquiv.symm (𝟙 _)) :=
    Prod.ext (Prod.ext (stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
      (stdSimplex.objEquiv.injective (Subsingleton.elim _ _)))
      (stdSimplex.objEquiv.injective (Category.comp_id θ).symm)
  change f.app d _ = g.app d _
  rw [e]
  exact (NatTrans.naturality_apply f θ.op _).trans
    ((congrArg (Z.map θ.op) (h o₁ o₁)).trans (NatTrans.naturality_apply g θ.op _).symm)

/-- The simplex category made small. -/
abbrev smallSimplices : AsSmall.{u} SimplexCategory ⥤ SimplexCategory := AsSmall.down

/-- The finite set of a simplex, as a functor on the small simplex category. -/
abbrev smallSimplexToFin : AsSmall.{u} SimplexCategory ⥤ FintypeCat.Skeleton.{u} :=
  smallSimplices.{u} ⋙ simplexToFin

variable {L : SSet.{u}} (F : nerve FintypeCat.Skeleton.{u} ⟶ L)

/-- The value at the point. -/
abbrev copowerPointValue : L _⦋0⦌ :=
  F.app (op ⦋0⦌) (nerveEquiv.symm (FintypeCat.Skeleton.mk 1))

/-- The position `a` of `i`, moved to the objects under `i`. -/
def pointUnder (i : AsSmall.{u} SimplexCategory) (a : Fin ((smallSimplices.obj i).len + 1)) :
    (Functor.const (Under i)).obj (FintypeCat.Skeleton.mk.{u} 1) ⟶
      Under.forget i ⋙ smallSimplexToFin where
  app g := point _ ⟨(smallSimplices.map g.hom).toOrderHom a⟩
  naturality g g' h := by
    funext x
    change (⟨(smallSimplices.map g'.hom).toOrderHom a⟩ : ULift.{u} (Fin _)) = _
    rw [← Under.w h, Functor.map_comp]
    rfl

/-- The map to the slice under the value at the point given by a position, as a lift. -/
noncomputable def legLift (i : AsSmall.{u} SimplexCategory)
    (a : Fin ((smallSimplices.obj i).len + 1)) :
    nerve (Under i) ⟶ altSlice (SSet.const (copowerPointValue F) : Δ[0] ⟶ L) :=
  altSlice.lift (snd _ _ ▷ Δ[1] ≫ nerveHomotopy (pointUnder i a) ≫ F)
    (nerveMap (Under.forget i) ≫ nerveMap smallSimplexToFin ≫ F)
    (by
      rw [ι₀_comp_assoc, ι₀_nerveHomotopy_assoc, nerveMap_const]
      refine (congrArg (snd _ _ ≫ ·) (const_comp _ _)).trans ?_
      exact (comp_const _ _).trans (comp_const _ _).symm)
    (by rw [ι₁_comp_assoc, ι₁_nerveHomotopy_assoc]; rfl)

theorem exists_legSlice (i : AsSmall.{u} SimplexCategory)
    (a : Fin ((smallSimplices.obj i).len + 1)) :
    ∃ φ : nerve (Under i) ⟶ altSlice (SSet.const (copowerPointValue F) : Δ[0] ⟶ L), φ = legLift F i a :=
  ⟨_, rfl⟩

/-- The map to the slice under the value at the point given by a position.  It is `legLift`, and
is chosen so that it is not unfolded inside the tuples. -/
noncomputable def legSlice (i : AsSmall.{u} SimplexCategory)
    (a : Fin ((smallSimplices.obj i).len + 1)) :
    nerve (Under i) ⟶ altSlice (SSet.const (copowerPointValue F) : Δ[0] ⟶ L) :=
  (exists_legSlice F i a).choose

theorem legSlice_eq (i : AsSmall.{u} SimplexCategory)
    (a : Fin ((smallSimplices.obj i).len + 1)) : legSlice F i a = legLift F i a :=
  (exists_legSlice F i a).choose_spec

theorem legSlice_forget (i : AsSmall.{u} SimplexCategory)
    (a : Fin ((smallSimplices.obj i).len + 1)) :
    legSlice F i a ≫ altSlice.forget _ =
      nerveMap (Under.forget i) ≫ nerveMap smallSimplexToFin ≫ F := by
  rw [legSlice_eq, legLift]
  exact altSlice.lift_forget' _ _ _ _

theorem legSlice_app_forget (i : AsSmall.{u} SimplexCategory)
    (a : Fin ((smallSimplices.obj i).len + 1)) (m : SimplexCategoryᵒᵖ)
    (g : (nerve (Under i)).obj m) :
    (altSlice.forget (SSet.const (copowerPointValue F) : Δ[0] ⟶ L)).app m ((legSlice F i a).app m g) =
      (nerveMap (Under.forget i) ≫ nerveMap smallSimplexToFin ≫ F).app m g :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (legSlice_forget F i a) m) g

/-- The tuples of the copowers, on the objects under `i`. -/
noncomputable def copowerTuples (i : AsSmall.{u} SimplexCategory) :
    nerve (Under i) ⟶
      fibrePowerObj (altSlice.forget (SSet.const (copowerPointValue F) : Δ[0] ⟶ L))
        (smallSimplices.obj i) where
  app m := ↾fun g ↦ ⟨((nerveMap (Under.forget i) ≫ nerveMap smallSimplexToFin ≫ F).app m g,
    fun a ↦ (legSlice F i a).app m g), fun a ↦ legSlice_app_forget F i a m g⟩
  naturality m l φ := by
    refine ConcreteCategory.hom_ext _ _ fun g ↦ Subtype.ext (Prod.ext ?_ (funext fun a ↦ ?_))
    · exact NatTrans.naturality_apply
        (nerveMap (Under.forget i) ≫ nerveMap smallSimplexToFin ≫ F) φ g
    · exact NatTrans.naturality_apply (legSlice F i a) φ g

/-- Positions move along a map. -/
theorem nerveMap_comp_legSlice {i j : AsSmall.{u} SimplexCategory} (α : i ⟶ j)
    (a : Fin ((smallSimplices.obj i).len + 1)) :
    nerveMap (Under.map α) ≫ legSlice F i a =
      legSlice F j ((smallSimplices.map α).toOrderHom a) := by
  rw [legSlice_eq, legLift, altSlice.comp_lift, legSlice_eq, legLift]
  congr 1
  rw [← comp_whiskerRight_assoc, whiskerLeft_snd, comp_whiskerRight_assoc,
    ← Category.assoc (nerveMap _ ▷ _)]
  refine congrArg (fun t => snd _ _ ▷ Δ[1] ≫ t ≫ F) ?_
  rw [nerveMap_whiskerRight_nerveHomotopy]
  exact nerveHomotopy_congr rfl rfl fun _ => HEq.rfl

theorem copowerTuples_natural {i j : AsSmall.{u} SimplexCategory} (α : i ⟶ j) :
    nerveMap (Under.map α) ≫ copowerTuples F i = copowerTuples F j ≫
      (fibreTuples (altSlice.forget (SSet.const (copowerPointValue F) : Δ[0] ⟶ L)) smallSimplices).map
        α.op := by
  ext m g
  refine Subtype.ext (Prod.ext rfl (funext fun a => ?_))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (nerveMap_comp_legSlice F α a) m) g

/-- The tuples over the identities are strongly initial. -/
theorem isStronglyInitial_copowerTuples
    (hF : ∀ n, IsColimitCocone (nerveCocone (pointsCofan n) ≫ F)
      (F.app (op ⦋0⦌) (nerveEquiv.symm (FintypeCat.Skeleton.mk n))))
    (i : AsSmall.{u} SimplexCategory) :
    IsStronglyInitial
      ((copowerTuples F i).app (op ⦋0⦌) (nerveEquiv.symm (Under.mk (𝟙 i)))) := by
  refine isStronglyInitial_tuple_of_isColimitCocone (hF ((smallSimplices.obj i).len + 1)) ?_ _ ?_
    fun a => ?_
  · rw [← Category.assoc, nerveCocone, ι₀_nerveHomotopy]
    ext d c
    refine Eq.trans (congrArg (F.app d) ?_) (NatTrans.naturality_apply F _ _)
    exact Functor.hext (fun _ => rfl) (fun _ _ _ => heq_of_eq rfl)
  · refine congrArg (F.app _) ?_
    exact ComposableArrows.ext₀ rfl
  · change ((legSlice F i a).app _ _).1.1 = _
    rw [legSlice_eq, legLift]
    change ((Δ[0] ◁ (yonedaEquiv (n := ⦋0⦌)).symm _) ▷ Δ[1]) ≫ snd _ _ ▷ Δ[1] ≫
      nerveHomotopy (pointUnder i a) ≫ F = _
    rw [← comp_whiskerRight_assoc, whiskerLeft_snd, ← comp_whiskerRight_assoc]
    simp only [← Category.assoc]
    congr 1
    refine hom_ext_point_interval fun o z => ?_
    refine ComposableArrows.ext₁ rfl rfl ?_
    simp [pointUnder]
    rfl

variable {X S : SSet.{u}} {q : X ⟶ S}

/-- **Sections descend to the objects under the value at the point exactly when they descend
along the cosimplicial object of the copowers.** -/
theorem descends_iff_of_copowers [Quasicategory S] [Quasicategory L]
    (hq : IsCoCartesianFibration q) (v : L ⟶ S)
    (hF : ∀ n, IsColimitCocone (nerveCocone (pointsCofan n) ≫ F)
      (F.app (op ⦋0⦌) (nerveEquiv.symm (FintypeCat.Skeleton.mk n)))) :
    Descends q v (InfinityCat.fullSubcomplex L
        (imageVertices (altSlice.forget (SSet.const (copowerPointValue F) : Δ[0] ⟶ L)))).ι ↔
      Descends q v (nerveMap smallSimplexToFin ≫ F) := by
  let f := altSlice.forget (SSet.const (copowerPointValue F) : Δ[0] ⟶ L)
  let r := relativeContravariantNerve.desc (fibreTuplesImage f smallSimplices)
  have hd := relativeContravariantNerve.descends_underSection (copowerTuples F)
    (fun α => copowerTuples_natural F α) hq (r ≫ v) (isStronglyInitial_copowerTuples F hF)
  have hr : relativeContravariantNerve.underSection (copowerTuples F)
      (fun α => copowerTuples_natural F α) ≫ r = nerveMap smallSimplexToFin ≫ F :=
    relativeContravariantNerve.underSection_desc _ _ _ _ fun i => by
      ext m g
      rfl
  let η₀ : (Functor.const (AsSmall.{u} SimplexCategory)).obj (AsSmall.up.obj ⦋0⦌) ⟶
      smallSimplices.{u} ⋙ shiftSimplex ⋙ AsSmall.up :=
    { app := fun i => AsSmall.up.map (shiftSimplexZero.app (smallSimplices.obj i))
      naturality := fun i j α =>
        (Category.id_comp _).trans ((congrArg AsSmall.up.map
          ((shiftSimplexZero.naturality (smallSimplices.map α)).symm.trans
            (Category.id_comp _))).symm.trans (AsSmall.up.map_comp _ _)) }
  have hl := descends_lift_fibreTuples (e := smallSimplices.{u})
    (smallSimplices ⋙ shiftSimplex ⋙ AsSmall.up)
    (Functor.whiskerRight (Functor.whiskerLeft smallSimplices shiftSimplexSucc) AsSmall.up)
    η₀
    (𝟙 _) hq (altSlice.leftFibrations_forget _)
    ((InfinityCat.fullSubcomplex L (imageVertices f)).ι ≫ v) rfl
    (fun i => Category.comp_id _) (fun i a => rfl)
  rw [← hr]
  exact ⟨fun h => (h.comp hl).comp hd, fun h =>
    MarkedPair.Descends.of_comp_right hl (MarkedPair.Descends.of_comp_right hd h)⟩

end DerivedGeometry
