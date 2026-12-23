import Canon.HigherFusion.Condensation.Proofs.Fibration.ExponentialFibration
import Canon.HigherFusion.Condensation.Proofs.Fibration.InnerLines
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Adjoint
import Mathlib.CategoryTheory.Adjunction.Opposites
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# Powers by diagrams constant in the first index

A diagram in the directions after the first gives one constant in the first index; this is left
adjoint to the values at the vertex of the first index. The power of a map over its base by such
a diagram is again a right fibration, and its fibre over a constant section is the exponential of
the fibre.

## Main definitions

* `HigherFusion.Condensation.innerConst`, `HigherFusion.Condensation.vertexSlice`,
  `HigherFusion.Condensation.innerConstAdjunction`.
* `HigherFusion.Condensation.power p A`, `powerProj`, `powerMap`: the powers over the base.

## Main results

* `HigherFusion.Condensation.IsRightFibration.isRightFibration_powerProj`
* `HigherFusion.Condensation.isPullback_fibreToPower`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

attribute [local instance] Functor.functorCategoryMonoidalClosed

universe u

namespace HigherFusion.Condensation

open Canon Canon.MultiSimplicialSpace

section Adjunction

variable (n : ℕ)

/-- The indices after the first. -/
def innerIndex : MultiSimplex (n + 1) ⥤ MultiSimplex n :=
  (MultiSimplex.splitFirst n).functor ⋙ CategoryTheory.Prod.snd _ _

/-- Putting a point in front of the indices after the first. -/
abbrev vertexIndex : MultiSimplex n ⥤ MultiSimplex (n + 1) :=
  CategoryTheory.Prod.sectR ⦋0⦌ (MultiSimplex n) ⋙ MultiSimplex.cons n

/-- The indices after the first are left adjoint to putting a point in front. -/
def innerIndexAdjunction : innerIndex n ⊣ vertexIndex n where
  unit :=
    { app := fun v => Fin.cases (SimplexCategory.const (v 0) ⦋0⦌ 0) fun i => 𝟙 (v i.succ)
      naturality := fun v v' f => by
        funext i
        induction i using Fin.cases with
        | zero => exact Subsingleton.elim (α := v 0 ⟶ ⦋0⦌) _ _
        | succ j => exact (Category.comp_id (f j.succ)).trans (Category.id_comp (f j.succ)).symm }
  counit :=
    { app := fun k => 𝟙 k
      naturality := fun k k' f => (Category.comp_id f).trans (Category.id_comp f).symm }
  left_triangle_components v := by
    funext i
    exact Category.comp_id (𝟙 (v i.succ))
  right_triangle_components k := by
    funext i
    induction i using Fin.cases with
    | zero => exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
    | succ j => exact Category.comp_id (𝟙 (k j))

/-- Diagrams constant in the first index. -/
abbrev innerConst : MultiSimplicialSpace.{u} n ⥤ MultiSimplicialSpace.{u} (n + 1) :=
  (Functor.whiskeringLeft _ _ _).obj (innerIndex n).op

/-- The values at the vertex of the first index. -/
abbrev vertexSlice : MultiSimplicialSpace.{u} (n + 1) ⥤ MultiSimplicialSpace.{u} n :=
  (Functor.whiskeringLeft _ _ _).obj (vertexIndex n).op

/-- Diagrams constant in the first index are left adjoint to the values at its vertex. -/
def innerConstAdjunction : innerConst.{u} n ⊣ vertexSlice.{u} n :=
  (innerIndexAdjunction n).op.whiskerLeft SSet.{u}

/-- The values at the vertex of an injective fibration form one. -/
theorem isInjectiveFibration_vertexSlice_map {X Y : MultiSimplicialSpace.{u} (n + 1)} {p : X ⟶ Y}
    (hp : IsInjectiveFibration p) : IsInjectiveFibration ((vertexSlice n).map p) :=
  hp.map_of_adjunction (innerConstAdjunction n)

end Adjunction

variable {n : ℕ}

/-- Maps of a base into its exponentials constant in the exponent. -/
noncomputable abbrev constantSection (W B : MultiSimplicialSpace.{u} (n + 1)) :
    B ⟶ diagramExp W B :=
  curry (snd W B)

/-- Constant maps restrict to constant maps. -/
theorem constantSection_pre {W W' : MultiSimplicialSpace.{u} (n + 1)} (c : W ⟶ W')
    (B : MultiSimplicialSpace.{u} (n + 1)) :
    constantSection W' B ≫ (MonoidalClosed.pre c).app B = constantSection W B :=
  (curry_pre_app c _).trans (congrArg curry (CartesianMonoidalCategory.whiskerRight_snd c B))

/-- Constant maps are natural in the base. -/
theorem constantSection_naturality (W : MultiSimplicialSpace.{u} (n + 1))
    {B B' : MultiSimplicialSpace.{u} (n + 1)} (b : B ⟶ B') :
    b ≫ constantSection W B' = constantSection W B ≫ (ihom W).map b := by
  rw [← curry_natural_left, ← curry_natural_right, CartesianMonoidalCategory.whiskerLeft_snd]

variable {E B : MultiSimplicialSpace.{u} (n + 1)} (p : E ⟶ B)

/-- The power of a map over its base by a diagram constant in the first index. -/
noncomputable abbrev power (A : MultiSimplicialSpace.{u} n) : MultiSimplicialSpace.{u} (n + 1) :=
  pullback ((ihom ((innerConst n).obj A)).map p) (constantSection ((innerConst n).obj A) B)

/-- The projection of a power to the base. -/
noncomputable abbrev powerProj (A : MultiSimplicialSpace.{u} n) : power p A ⟶ B :=
  pullback.snd _ _

/-- Restriction of powers. -/
noncomputable def powerMap {A A' : MultiSimplicialSpace.{u} n} (f : A ⟶ A') :
    power p A' ⟶ power p A :=
  pullback.map _ _ _ _ ((MonoidalClosed.pre ((innerConst n).map f)).app E) (𝟙 B)
    ((MonoidalClosed.pre ((innerConst n).map f)).app B)
    ((MonoidalClosed.pre ((innerConst n).map f)).naturality p)
    (by rw [Category.id_comp, constantSection_pre])

/-- Restriction of powers is over the base. -/
@[reassoc (attr := simp)]
theorem powerMap_proj {A A' : MultiSimplicialSpace.{u} n} (f : A ⟶ A') :
    powerMap p f ≫ powerProj p A = powerProj p A' :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

variable {p}

/-- A power of a right fibration is one. -/
theorem IsRightFibration.isRightFibration_powerProj (hp : IsRightFibration p)
    (hB : IsInjectivelyFibrant B) (A : MultiSimplicialSpace.{u} n) :
    IsRightFibration (powerProj p A) :=
  (hp.ihom_map hB ((innerConst n).obj A)).of_isPullback (IsPullback.of_hasPullback _ _)

/-- The constant point is terminal. -/
def isTerminalPointDiagram (m : ℕ) : IsTerminal (pointDiagram.{u} m) :=
  IsTerminal.ofUniqueHom
    (fun _ =>
      { app := fun _ => SSet.stdSimplex.isTerminalObj₀.from _
        naturality := fun _ _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ })
    fun _ _ => NatTrans.ext (funext fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

variable (p) (A : MultiSimplicialSpace.{u} n) (t : pointDiagram.{u} (n + 1) ⟶ B)

/-- The exponential of a fibre over a constant section, in the exponential of the source. -/
theorem isPullback_ihom_fibre :
    IsPullback ((ihom ((innerConst n).obj A)).map (pullback.fst p t))
      ((isTerminalPointDiagram (n + 1)).from _) ((ihom ((innerConst n).obj A)).map p)
      (t ≫ constantSection ((innerConst n).obj A) B) := by
  let W := (innerConst.{u} n).obj A
  have := (ihom.adjunction W).rightAdjoint_preservesLimits.{0, 0}
  let hT := (isTerminalPointDiagram.{u} (n + 1)).isTerminalObj (ihom W)
  let e : pointDiagram.{u} (n + 1) ≅ diagramExp W (pointDiagram (n + 1)) :=
    (isTerminalPointDiagram _).uniqueUpToIso hT
  refine ((IsPullback.of_hasPullback p t).map (ihom W)).of_iso (Iso.refl _) (Iso.refl _) e.symm
    (Iso.refl _) ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((isTerminalPointDiagram _).hom_ext _ _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
  have h : e.symm.hom ≫ constantSection W (pointDiagram (n + 1)) = 𝟙 _ := hT.hom_ext _ _
  rw [Iso.refl_hom, Category.comp_id, constantSection_naturality, ← Category.assoc, h,
    Category.id_comp]

/-- The exponential of a fibre over a constant section, in the power. -/
noncomputable def fibreToPower :
    diagramExp ((innerConst n).obj A) (pullback p t) ⟶ power p A :=
  pullback.lift ((ihom ((innerConst n).obj A)).map (pullback.fst p t))
    ((isTerminalPointDiagram (n + 1)).from _ ≫ t)
    ((isPullback_ihom_fibre p A t).w.trans (Category.assoc _ _ _).symm)

/-- **The fibre of a power over a constant section** is the exponential of the fibre. -/
theorem isPullback_fibreToPower :
    IsPullback (fibreToPower p A t) ((isTerminalPointDiagram (n + 1)).from _) (powerProj p A)
      t := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
  rw [fibreToPower, pullback.lift_fst]
  exact isPullback_ihom_fibre p A t

/-- The identifications of fibres of powers respect restriction. -/
theorem fibreToPower_powerMap {A A' : MultiSimplicialSpace.{u} n} (f : A ⟶ A') :
    fibreToPower p A' t ≫ powerMap p f =
      (MonoidalClosed.pre ((innerConst n).map f)).app (pullback p t) ≫ fibreToPower p A t := by
  refine pullback.hom_ext ?_ ?_
  · simp only [fibreToPower, powerMap, pullback.map, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc]
    exact (MonoidalClosed.pre ((innerConst n).map f)).naturality (pullback.fst p t)
  · rw [Category.assoc, powerMap_proj, fibreToPower, pullback.lift_snd, Category.assoc,
      fibreToPower, pullback.lift_snd, ← Category.assoc]
    exact congrArg (· ≫ t) ((isTerminalPointDiagram _).hom_ext _ _)

end HigherFusion.Condensation
