/-
The oriented bordisms without critical points over one level, and framed curves times the interval.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.Theory
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.FixedBoundary
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.OrientedSlice
import Canon.Lemmas.FusionFieldTheory.Components.Basic

/-!
# Bordisms over one level

The oriented bordisms without critical points over one level of the last time, with their
degeneracies in that direction, sit injectively among all oriented bordisms and receive the framed
curves times the interval.

## Main definitions

* `FusionFieldTheory.Extension.levelInclusion`: these bordisms among all oriented ones.
* `FusionFieldTheory.Extension.orientedProduct`: framed curves times the interval.

## Main results

* `FusionFieldTheory.Extension.mono_levelInclusion`: the inclusion is injective.
* `FusionFieldTheory.Extension.orientedLevel_levelInclusion`: the products factor through them.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord Canon.Bordism
  HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CobordismLow (objectIndex IsDualizable)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (regularSub forgetLast appendLast appendLastAdjunction forgetAppendIso
  toRegular)
open CobordismGeneral.Assembly (framesPoint)

noncomputable section

namespace FusionFieldTheory.Extension

/-- The oriented bordisms without critical points over one level of the last time, with their
degeneracies in that direction, among all oriented bordisms. -/
def levelInclusion :
    forgetLast ⋙ appendLast ⋙ orientedRegular.toDiagram ⟶
      fieldBord (structureClassType 2 (Signs 2)) :=
  Functor.whiskerRight appendLastAdjunction.counit orientedRegular.toDiagram ≫ orientedRegular.ι

/-- A zero index forgotten and appended again is reached by a degeneracy with a section. -/
theorem isSplitMono_counit (d : CobordismLow.Local.Index 2) :
    IsSplitMono (appendLastAdjunction.counit.app d) := by
  let k := d.2.unop
  have : ∀ i, IsSplitEpi (((CobordismLow.Slices.initAppendAdjunction 1).unit.app k) i) := by
    intro i
    have hzero : ∀ {a b : SimplexCategory} (f : a ⟶ b), b = ⦋0⦌ → IsSplitEpi f := by
      rintro a _ f rfl
      exact ⟨⟨⟨SimplexCategory.const ⦋0⦌ a 0, SimplexCategory.isTerminalZero.hom_ext _ _⟩⟩⟩
    have heq : ∀ {a b : SimplexCategory} (h : a = b), IsSplitEpi (eqToHom h) := by
      rintro a _ rfl
      infer_instance
    induction i using Fin.lastCases with
    | last => exact hzero _ (appendZeroFunctor_obj_last 1 ((initFunctor 1).obj k))
    | cast j =>
      change IsSplitEpi (Fin.lastCases (motive := fun i ↦ k i ⟶
        (appendZeroFunctor 1 1).obj ((initFunctor 1).obj k) i) _ _ j.castSucc)
      rw [Fin.lastCases_castSucc]
      exact heq _
  let s := fun i ↦ section_ (((CobordismLow.Slices.initAppendAdjunction 1).unit.app k) i)
  exact ⟨⟨{
    retraction := Prod.mkHom (𝟙 _) (Quiver.Hom.op s)
    id := Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (funext fun i ↦
      IsSplitEpi.id (((CobordismLow.Slices.initAppendAdjunction 1).unit.app k) i))) }⟩⟩

/-- The inclusion is injective at every index. -/
theorem mono_levelInclusion : Mono levelInclusion := by
  have : ∀ d, Mono (levelInclusion.app d) := fun d ↦ by
    have := isSplitMono_counit d
    have h : Mono (orientedRegular.ι.app d) := Subfunctor.instMonoFunctorTypeι _
    exact mono_comp (orientedRegular.toDiagram.map (appendLastAdjunction.counit.app d))
      (orientedRegular.ι.app d)
  exact NatTrans.mono_of_mono_app _

/-- Framed curves times the interval, oriented by the positive sign. -/
def orientedProduct :
    forgetLast ⋙ fieldBord (frameType 1 1) ⟶ fieldBord (structureClassType 2 (Signs 2)) :=
  Functor.whiskerLeft forgetLast baseColour ≫ toRegular ≫ positiveFrames ≫ orientedRegular.ι

/-- The products factor through the bordisms over one level. -/
theorem orientedLevel_levelInclusion :
    Functor.whiskerLeft forgetLast orientedLevel ≫ levelInclusion = orientedProduct := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  let F := fieldBord (CobordismLow.Slices.colouredFrameType CobordismLow.Slices.Directions)
  let ε := appendLastAdjunction.counit.app d
  have hε : forgetAppendIso.inv.app (forgetLast.obj d) ≫ forgetLast.map ε = 𝟙 _ :=
    Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (funext fun i ↦ by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))))
  have hF : F.map (forgetAppendIso.inv.app (forgetLast.obj d)) ≫ F.map (forgetLast.map ε) =
      𝟙 _ := by
    rw [← F.map_comp, hε, F.map_id]
  have key : ∀ {X Y Z A B A' B' W : SSet.{0}} (b : X ⟶ Y) (i : Y ⟶ Z) (t : Z ⟶ A) (p : A ⟶ B)
      (m : B ⟶ B') (m' : A ⟶ A') (f : Z ⟶ Y) (t' : Y ⟶ A') (p' : A' ⟶ B') (w : B' ⟶ W),
      t ≫ m' = f ≫ t' → p ≫ m = m' ≫ p' → i ≫ f = 𝟙 Y →
        (b ≫ (𝟙 Y ≫ i ≫ t) ≫ p) ≫ m ≫ w = b ≫ t' ≫ p' ≫ w := by
    intro X Y Z A B A' B' W b i t p m m' f t' p' w h₁ h₂ h₃
    simp only [Category.assoc, Category.id_comp]
    rw [reassoc_of% h₂, reassoc_of% h₁, reassoc_of% h₃]
  exact key (baseColour.app (forgetLast.obj d)) (F.map (forgetAppendIso.inv.app (forgetLast.obj d)))
    (toRegular.app (appendLast.obj (forgetLast.obj d)))
    (positiveFrames.app (appendLast.obj (forgetLast.obj d))) (orientedRegular.toDiagram.map ε)
    ((regularSub (framingStructure 2)).toDiagram.map ε) (F.map (forgetLast.map ε))
    (toRegular.app d) (positiveFrames.app d) (orientedRegular.ι.app d)
    (toRegular.naturality ε).symm (positiveFrames.naturality ε).symm hF

/-- Over one level every index is reached by an isomorphism. -/
theorem isIso_counit_appendLast (x : CobordismLow.Local.Index 1) :
    IsIso (appendLastAdjunction.counit.app (appendLast.obj x)) := by
  have : IsIso (appendLastAdjunction.unit.app x) :=
    (isIso_prod_iff ..).2 ⟨inferInstanceAs (IsIso (𝟙 x.1)), by
      change IsIso ((CobordismLow.Slices.initAppendAdjunction 1).counit.app x.2.unop).op
      change IsIso ((eqToHom (appendZeroFunctor_comp_initFunctor 1)).app x.2.unop).op
      infer_instance⟩
  exact IsIso.of_isIso_fac_left (appendLastAdjunction.left_triangle_components x)

end FusionFieldTheory.Extension
