import Canon.HigherFusion.Condensation.Proofs.Fibration.Deformation
import Canon.HigherFusion.GappedBoundary.BarShape
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.Collage
import Canon.InfinityCat.NerveHomotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Retract
import Mathlib.CategoryTheory.PUnit

/-!
# Maps over a base out of split cocone shapes

Natural transformations give cylinders of chains in the first index. So for a right fibration
restriction of maps over the base along a functor with a left adjoint is a weak equivalence, as
is restriction to a terminal object. If the inclusion of a diagram shape followed by a functor
`v` out of its cocone shape has a left adjoint and `v` keeps the tip terminal, maps over a base
extended along `v` are therefore the same on the diagram and on the cocone.

## Main results

* `HigherFusion.SplitColimits.isWeakEquivalence_restrictOver_adjoint`
* `HigherFusion.SplitColimits.isWeakEquivalence_restrictOver_cocone`
-/

noncomputable section

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

namespace HigherFusion.SplitColimits

open Canon Canon.MultiSimplicialSpace Condensation HigherCat

section Chains

variable {A B A' B' : Type} [SmallCategory A] [SmallCategory B] [SmallCategory A']
  [SmallCategory B']

/-- The cylinder of chains given by a natural transformation. -/
def chainCylinder {P Q : A ⥤ B} (α : P ⟶ Q) : cylinder (chainShape A) ⟶ chainShape B where
  app b :=
    { app := fun _ => ↾fun x => ((SimplexCategory.toCat.map
          (SSet.stdSimplex.objEquiv x.1.2)).toFunctor.prod' x.2) ⋙
        InfinityCat.transformationFunctor α
      naturality := fun _ _ _ => rfl }
  naturality b b' f := by
    refine SSet.hom_ext fun m => ?_
    ext x
    rfl

/-- The initial end of the cylinder of chains. -/
theorem cylinderEnd_zero_chainCylinder {P Q : A ⥤ B} (α : P ⟶ Q) :
    cylinderEnd (chainShape A) 0 ≫ chainCylinder α = chainShapeMap P := by
  refine NatTrans.ext (funext fun b => SSet.hom_ext fun m => ?_)
  ext x
  exact InfinityCat.prod'_comp_transformationFunctor_zero α _ (fun _ => rfl) x

/-- The final end of the cylinder of chains. -/
theorem cylinderEnd_one_chainCylinder {P Q : A ⥤ B} (α : P ⟶ Q) :
    cylinderEnd (chainShape A) 1 ≫ chainCylinder α = chainShapeMap Q := by
  refine NatTrans.ext (funext fun b => SSet.hom_ext fun m => ?_)
  ext x
  exact InfinityCat.prod'_comp_transformationFunctor_one α _ (fun _ => rfl) x

/-- The chains of a composite. -/
theorem chainShapeMap_comp (F : A ⥤ B) (F' : B ⥤ B') :
    chainShapeMap (F ⋙ F') = chainShapeMap F ≫ chainShapeMap F' := by
  refine NatTrans.ext (funext fun b => SSet.hom_ext fun m => ?_)
  ext x
  rfl

/-- The chains of the identity. -/
theorem chainShapeMap_id : chainShapeMap (𝟭 A) = 𝟙 (chainShape A) := by
  refine NatTrans.ext (funext fun b => SSet.hom_ext fun m => ?_)
  ext x
  rfl

/-- A transformation that becomes trivial after whiskering on both sides gives a stationary
cylinder of chains. -/
theorem cylinderMap_chainCylinder {P Q : A ⥤ B} (α : P ⟶ Q) (i : A' ⥤ A) (F : B ⥤ B')
    (h : i ⋙ Q ⋙ F = i ⋙ P ⋙ F)
    (hα : ∀ j, F.map (α.app (i.obj j)) = eqToHom (Functor.congr_obj h j).symm) :
    cylinderMap (chainShapeMap i) ≫ chainCylinder α ≫ chainShapeMap F =
      cylinderProj (chainShape A') ≫ chainShapeMap (i ⋙ P ⋙ F) := by
  have hobj : ∀ v j, F.obj (((ComposableArrows.mk₁ α).obj v).obj (i.obj j)) =
      F.obj (P.obj (i.obj j)) :=
    Fin.forall_fin_two.2 ⟨fun _ => rfl, fun j => Functor.congr_obj h j⟩
  have hmap : ∀ v v', ∀ (g : v ⟶ v') (j : A'), F.map (((ComposableArrows.mk₁ α).map g).app
      (i.obj j)) = eqToHom ((hobj v j).trans (hobj v' j).symm) := by
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun g j => ?_, fun g j => ?_⟩,
      Fin.forall_fin_two.2 ⟨fun g j => ?_, fun g j => ?_⟩⟩
    · obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
      exact F.map_id _
    · obtain rfl : g = homOfLE (Fin.zero_le (1 : Fin 2)) := Subsingleton.elim _ _
      exact hα j
    · exact absurd (leOfHom g) (by simp)
    · obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
      exact F.map_id _
  have hnat : ∀ v, ∀ {a a' : A'} (f : a ⟶ a'), F.map (((ComposableArrows.mk₁ α).obj v).map
      (i.map f)) = eqToHom (hobj v a) ≫ F.map (P.map (i.map f)) ≫ eqToHom (hobj v a').symm := by
    refine Fin.forall_fin_two.2 ⟨fun f => ?_, fun f => Functor.congr_hom h f⟩
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  have e : Functor.prod (𝟭 (Fin 2)) i ⋙ InfinityCat.transformationFunctor α ⋙ F =
      CategoryTheory.Prod.snd (Fin 2) A' ⋙ i ⋙ P ⋙ F := by
    refine CategoryTheory.Functor.ext (fun x => hobj x.1 x.2) fun x y f => ?_
    change F.map (((ComposableArrows.mk₁ α).map f.1).app (i.obj x.2) ≫
      ((ComposableArrows.mk₁ α).obj y.1).map (i.map f.2)) = _
    rw [F.map_comp, hmap, hnat]
    simp
    rfl
  refine NatTrans.ext (funext fun b => SSet.hom_ext fun m => ?_)
  ext x
  exact congrArg (fun T => ((SimplexCategory.toCat.map
    (SSet.stdSimplex.objEquiv x.1.2)).toFunctor.prod' x.2) ⋙ T) e

end Chains

section Restriction

variable {n : ℕ} {E G : MultiSimplicialSpace.{0} (n + 1)} {p : E ⟶ G}
  {X X' X'' : MultiSimplicialSpace.{0} (n + 1)}

/-- Restrictions over the base compose. -/
@[reassoc]
theorem restrictOver_comp {f : X ⟶ X'} {g : X' ⟶ X''} {b : X ⟶ G} {b' : X' ⟶ G} {b'' : X'' ⟶ G}
    (w : f ≫ b' = b) (w' : g ≫ b'' = b') :
    restrictOver p g w' ≫ restrictOver p f w =
      restrictOver p (f ≫ g) (by rw [Category.assoc, w', w]) := by
  refine mapsOver.hom_ext p ?_
  simp [← mapSpace.precomp_comp]

/-- Restrictions along equal maps agree. -/
theorem restrictOver_congr {f f' : X ⟶ X'} (h : f = f') {b : X ⟶ G} {b' : X' ⟶ G}
    (w : f ≫ b' = b) : restrictOver p f w = restrictOver p f' (h ▸ w) := by
  subst h
  rfl

/-- Restriction along an identity. -/
theorem restrictOver_id {f : X ⟶ X} (h : f = 𝟙 X) {b : X ⟶ G} (w : f ≫ b = b) :
    restrictOver p f w = 𝟙 (mapsOver p b) := by
  subst h
  refine mapsOver.hom_ext p ?_
  simp [mapSpace.precomp_id]

variable (hp : IsRightFibration p) (hG : IsInjectivelyFibrant G)

include hp hG

/-- Along a map with a section and a cylinder over it from the composite to the identity,
restriction of maps over the base is a weak equivalence. -/
theorem isWeakEquivalence_restrictOver_section (i : X ⟶ X') (r : X' ⟶ X) (hir : i ≫ r = 𝟙 X)
    (H : cylinder X' ⟶ X') (h₀ : cylinderEnd X' 0 ≫ H = r ≫ i)
    (h₁ : cylinderEnd X' 1 ≫ H = 𝟙 X') (hr : H ≫ r = cylinderProj X' ≫ r) {b : X' ⟶ G}
    {b' : X ⟶ G} (w : r ≫ b' = b) :
    Canon.IsWeakEquivalence (restrictOver p r w) := by
  have hH : H ≫ b = cylinderProj X' ≫ b := by rw [← w, reassoc_of% hr]
  have hend : ∀ v, cylinderEnd X' v ≫ cylinderProj X' ≫ b = b := fun v => by
    rw [cylinderEnd_proj_assoc]
  have we₁ : Canon.IsWeakEquivalence (restrictOver p (cylinderEnd X' 1) (hend 1)) :=
    .of_rlp ((hp.restrictsTrivially_cylinderEnd hG X').rlp_restrictOver _)
  have hproj : ∀ v, restrictOver p (cylinderProj X') (rfl : _ = cylinderProj X' ≫ b) ≫
      restrictOver p (cylinderEnd X' v) (hend v) = 𝟙 _ := fun v => by
    rw [restrictOver_comp, restrictOver_id (cylinderEnd_proj X' v)]
  have wproj : Canon.IsWeakEquivalence
      (restrictOver p (cylinderProj X') (rfl : _ = cylinderProj X' ≫ b)) :=
    (IsWeakEquivalence.comp_iff_left we₁).1 (hproj 1 ▸ .of_isIso _)
  have we₀ : Canon.IsWeakEquivalence (restrictOver p (cylinderEnd X' 0) (hend 0)) :=
    (IsWeakEquivalence.comp_iff_right wproj).1 (hproj 0 ▸ .of_isIso _)
  have wH : Canon.IsWeakEquivalence (restrictOver p H hH) := by
    refine (IsWeakEquivalence.comp_iff_left we₁).1 ?_
    rw [restrictOver_comp, restrictOver_id h₁]
    exact .of_isIso _
  have wi : i ≫ b = b' := by rw [← w, reassoc_of% hir]
  refine IsWeakEquivalence.of_weakRetract (g' := restrictOver p i wi ≫ restrictOver p r w)
    (i := restrictOver p r w) (r := restrictOver p i wi) (i' := 𝟙 _) (r' := 𝟙 _) ?_
    (by rw [Category.id_comp]; exact .of_isIso _) ?_ (Category.comp_id _).symm ?_
  · rw [restrictOver_comp, restrictOver_id hir]
    exact .of_isIso _
  · rw [Category.comp_id, ← Category.assoc, restrictOver_comp (w := wi), restrictOver_id hir,
      Category.id_comp]
  · rw [restrictOver_comp, ← restrictOver_congr h₀ (by rw [Category.assoc, hH, hend]),
      ← restrictOver_comp (hend 0) hH]
    exact (IsWeakEquivalence.comp_iff_right wH).2 we₀

end Restriction

section Adjoint

variable {E G W : MultiSimplicialSpace.{0} 2} {p : E ⟶ G} (hp : IsRightFibration p)
  (hG : IsInjectivelyFibrant G) {A B : Type} [SmallCategory A] [SmallCategory B]

/-- The cylinder of a natural transformation, times a diagram. -/
def tensorCylinder {P Q : A ⥤ B} (α : P ⟶ Q) (W : MultiSimplicialSpace.{0} 2) :
    cylinder (chainShape A ⊗ W) ⟶ chainShape B ⊗ W :=
  (α_ _ _ _).inv ≫ chainCylinder α ▷ W

/-- The ends of the cylinder of a natural transformation, times a diagram. -/
theorem cylinderEnd_tensorCylinder {P Q : A ⥤ B} (α : P ⟶ Q) (v : Fin 2) :
    cylinderEnd (chainShape A ⊗ W) v ≫ tensorCylinder α W =
      (cylinderEnd (chainShape A) v ≫ chainCylinder α) ▷ W := by
  refine NatTrans.ext (funext fun b => SSet.hom_ext fun m => ?_)
  ext x
  rfl

/-- The projection of the cylinder of a product with a fixed diagram. -/
theorem associator_inv_cylinderProj (X W : MultiSimplicialSpace.{0} 2) :
    (α_ _ X W).inv ≫ cylinderProj X ▷ W = cylinderProj (X ⊗ W) := by
  ext <;> simp

include hp hG

/-- Relative restriction to a retract by functors, with a transformation from the identity to
the composite that is trivial on it, is trivial. -/
theorem restrictsTrivially_chainShapeMap (i : A ⥤ B) (L : B ⥤ A) (hiL : i ⋙ L = 𝟭 A)
    (η : 𝟭 B ⟶ L ⋙ i) (h : i ⋙ (L ⋙ i) ⋙ 𝟭 B = i ⋙ 𝟭 B ⋙ 𝟭 B)
    (hη : ∀ a, η.app (i.obj a) = eqToHom (Functor.congr_obj h a).symm) :
    RestrictsTrivially p (chainShapeMap i ▷ W) := by
  have hs : chainShapeMap i ▷ W ≫ chainShapeMap L ▷ W = 𝟙 _ := by
    rw [← comp_whiskerRight, ← chainShapeMap_comp, hiL, chainShapeMap_id, id_whiskerRight]
  have : Mono (chainShapeMap i ▷ W) := mono_of_mono_fac hs
  refine hp.restrictsTrivially_of_deformation hG _ (chainShapeMap L ▷ W) hs (tensorCylinder η W)
    ?_ ?_ ?_
  · rw [cylinderEnd_tensorCylinder, cylinderEnd_zero_chainCylinder, chainShapeMap_id,
      id_whiskerRight]
  · rw [cylinderEnd_tensorCylinder, cylinderEnd_one_chainCylinder, chainShapeMap_comp,
      comp_whiskerRight]
  · have k := cylinderMap_chainCylinder η i (𝟭 B) h hη
    rw [chainShapeMap_id, Category.comp_id, show i ⋙ 𝟭 B ⋙ 𝟭 B = i from rfl] at k
    rw [cylinderMap, tensorCylinder, associator_inv_naturality_middle_assoc, ← comp_whiskerRight,
      ← cylinderMap, k, comp_whiskerRight, ← Category.assoc, associator_inv_cylinderProj]

/-- Restriction of maps over the base along a right adjoint is a weak equivalence. -/
theorem isWeakEquivalence_restrictOver_adjoint {L : B ⥤ A} {u : A ⥤ B} (adj : L ⊣ u)
    {b : chainShape A ⊗ W ⟶ G} {b' : chainShape B ⊗ W ⟶ G}
    (w : chainShapeMap u ▷ W ≫ b' = b) :
    Canon.IsWeakEquivalence (restrictOver p (chainShapeMap u ▷ W) w) := by
  let i := Collage.baseIncl adj
  let o := Collage.overIncl adj
  let r := Collage.toRight adj
  have e : chainShapeMap u ▷ W = chainShapeMap i ▷ W ≫ chainShapeMap r ▷ W := by
    rw [← comp_whiskerRight, ← chainShapeMap_comp, Collage.baseIncl_toRight]
  have hsec : chainShapeMap o ▷ W ≫ chainShapeMap r ▷ W = 𝟙 _ := by
    rw [← comp_whiskerRight, ← chainShapeMap_comp, Collage.overIncl_toRight, chainShapeMap_id,
      id_whiskerRight]
  rw [restrictOver_congr e w,
    ← restrictOver_comp (b' := chainShapeMap r ▷ W ≫ b') (by rw [← Category.assoc, ← e, w]) rfl]
  refine (IsWeakEquivalence.comp_iff_right ?_).2 (.of_rlp ?_)
  · refine isWeakEquivalence_restrictOver_section hp hG _ _ hsec
      (tensorCylinder (Collage.toRightHom adj) W) ?_ ?_ ?_ rfl
    · rw [cylinderEnd_tensorCylinder, cylinderEnd_zero_chainCylinder, chainShapeMap_comp,
        comp_whiskerRight]
    · rw [cylinderEnd_tensorCylinder, cylinderEnd_one_chainCylinder, chainShapeMap_id,
        id_whiskerRight]
    · have k := cylinderMap_chainCylinder (Collage.toRightHom adj) (𝟭 (Collage adj)) r
        (show r = r ⋙ o ⋙ r from rfl) (fun x => Collage.toRight_map_toRightHom_app adj x)
      rw [cylinderMap, chainShapeMap_id, MonoidalCategory.whiskerLeft_id, Category.id_comp] at k
      rw [tensorCylinder, Category.assoc, ← comp_whiskerRight, k, comp_whiskerRight,
        ← Category.assoc, associator_inv_cylinderProj]
      rfl
  · exact (restrictsTrivially_chainShapeMap hp hG i (Collage.toLeft adj)
      (Collage.baseIncl_toLeft adj) (Collage.toLeftHom adj) rfl
      (fun a => Collage.toLeftHom_app_base adj a)).rlp_restrictOver _

/-- Relative restriction to a terminal object is trivial. -/
theorem restrictsTrivially_terminal (i : Discrete PUnit.{1} ⥤ B)
    (ht : IsTerminal (i.obj ⟨⟨⟩⟩)) : RestrictsTrivially p (chainShapeMap i ▷ W) :=
  restrictsTrivially_chainShapeMap hp hG i (Functor.star B) (Functor.punit_ext' _ _)
    { app := fun s => ht.from s
      naturality := fun _ _ _ => ht.hom_ext _ _ }
    (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => ht.hom_ext _ _)
    fun _ => ht.hom_ext _ _

/-- **Split cocones.** If the diagram shape included in the shape `B` along `v` has a left
adjoint and `v` sends the tip to a terminal object, restriction of maps over the base from the
cocone shape to the diagram shape is a weak equivalence for every base extended along `v`. -/
theorem isWeakEquivalence_restrictOver_cocone {J : Type} [SmallCategory J]
    (v : WithTerminal J ⥤ B) {L : B ⥤ J} (adj : L ⊣ WithTerminal.incl ⋙ v)
    (ht : IsTerminal (v.obj WithTerminal.star)) (e : chainShape B ⊗ W ⟶ G) :
    Canon.IsWeakEquivalence (restrictOver p (chainShapeMap WithTerminal.incl ▷ W)
      (rfl : _ = chainShapeMap WithTerminal.incl ▷ W ≫ chainShapeMap v ▷ W ≫ e)) := by
  let s : Discrete PUnit.{1} ⥤ WithTerminal J := Functor.fromPUnit WithTerminal.star
  have hv : Canon.IsWeakEquivalence (restrictOver p (chainShapeMap v ▷ W)
      (rfl : _ = chainShapeMap v ▷ W ≫ e)) := by
    refine (IsWeakEquivalence.comp_iff_left
      (g := restrictOver p (chainShapeMap s ▷ W) rfl) (.of_rlp
        ((restrictsTrivially_terminal hp hG s
          WithTerminal.starTerminal).rlp_restrictOver _))).1 ?_
    rw [restrictOver_comp, restrictOver_congr
      (show chainShapeMap s ▷ W ≫ chainShapeMap v ▷ W = chainShapeMap (s ⋙ v) ▷ W by
        rw [← comp_whiskerRight, ← chainShapeMap_comp])]
    exact .of_rlp ((restrictsTrivially_terminal hp hG (s ⋙ v) ht).rlp_restrictOver _)
  refine (IsWeakEquivalence.comp_iff_right hv).1 ?_
  rw [restrictOver_comp, restrictOver_congr
    (show chainShapeMap WithTerminal.incl ▷ W ≫ chainShapeMap v ▷ W =
        chainShapeMap (WithTerminal.incl ⋙ v) ▷ W by
      rw [← comp_whiskerRight, ← chainShapeMap_comp])]
  exact isWeakEquivalence_restrictOver_adjoint hp hG adj _

end Adjoint

end HigherFusion.SplitColimits
