/-
Values of coherent transformations on families of simplices moved by a group.
-/
import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Iso
import Canon.HigherCat.MonoidalFunAction
import Canon.Lemmas.HigherCat.Equivariant
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Basic

/-!
# Values of transformations on moved families

A family of simplices of a diagram, with parameters in `K`, takes coherent transformations to
families of maps into the cobar construction. When the family commutes with a group acting on
the parameters and on the diagram, its value on a translated transformation is the value of the
transformation at translated parameters. So orbits of transformations are read on parameters.

## Main definitions

* `FusionFieldTheory.Rotation.familyValue A`: the values of transformations on a family `A`.

## Main results

* `FusionFieldTheory.Rotation.familyValue_smulApp`: **translates are moved parameters.**
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace FusionFieldTheory.Rotation

variable {D : Type} [SmallCategory D] {F B C : D ⥤ SSet.{u}} {K : SSet.{u}}

variable (F C) in
/-- Evaluation of coherent transformations at the simplices of their source. -/
def evaluation : F ⋙ tensorRight (coherentNat F C) ⟶ Canon.InjectiveReplacement.obj C :=
  Canon.mapSpace.homEquiv (Bridge.coherentNatIso F C).hom

/-- A transformation translated by a simplex of a group takes the value of the transformation at
the simplex moved back. -/
theorem evaluation_smulApp (G : SSet.{u}) [GrpObj G] [∀ d, ModObj G (F.obj d)]
    [∀ (d d' : D) (f : d ⟶ d'), IsModHom G (F.map f)] (j : D) (l : SimplexCategoryᵒᵖ)
    (g : G.obj l) (x : (F.obj j).obj l) (φ : (coherentNat F C).obj l) :
    letI := coherentNat.modObj G F C
    ((evaluation F C).app j).app l (x, smulApp G (coherentNat F C) g φ) =
      ((evaluation F C).app j).app l (smulApp G (F.obj j) (invApp G g) x, φ) := by
  refine Canon.InjectiveReplacement.Family.ext' fun m σ a ↦ SSet.hom_ext fun c ↦ ?_
  ext ⟨s, t⟩
  obtain ⟨θ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective s
  change (φ.1 m σ).app c (smulApp G (F.obj σ.left) (invApp G (G.map (θ ≫ 𝟙 l.unop).op g))
        ((F.map a).app c ((F.obj j).map θ.op x)), t,
          SSet.stdSimplex.objEquiv.symm (θ ≫ 𝟙 l.unop)) =
    (φ.1 m σ).app c ((F.map a).app c ((F.obj j).map θ.op (smulApp G (F.obj j) (invApp G g) x)),
      t, SSet.stdSimplex.objEquiv.symm (θ ≫ 𝟙 l.unop))
  rw [Category.comp_id, map_smulApp, map_invApp,
    (isModHom_iff_smulApp G _ _ (F.map a)).1 inferInstance]

/-- The family `A` and the transformations, as one family of simplices of the target. -/
def familyEvaluation (A : B ⋙ tensorRight K ⟶ F) :
    B ⋙ tensorRight (K ⊗ coherentNat F C) ⟶ Canon.InjectiveReplacement.obj C where
  app j := (α_ _ _ _).inv ≫ A.app j ▷ _ ≫ (evaluation F C).app j
  naturality j j' b := by
    change B.map b ▷ _ ≫ (α_ _ _ _).inv ≫ A.app j' ▷ _ ≫ (evaluation F C).app j' =
      ((α_ _ _ _).inv ≫ A.app j ▷ _ ≫ (evaluation F C).app j) ≫ _
    have e : F.map b ▷ coherentNat F C ≫ (evaluation F C).app j' =
        (evaluation F C).app j ≫ (Canon.InjectiveReplacement.obj C).map b :=
      (evaluation F C).naturality b
    rw [Category.assoc, Category.assoc, ← e, associator_inv_naturality_left_assoc,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
    exact congrArg (fun f ↦ (α_ _ _ _).inv ≫ f ▷ coherentNat F C ≫ (evaluation F C).app j')
      (A.naturality b)

/-- The values of transformations on a family of simplices of their source. -/
def familyValue (A : B ⋙ tensorRight K ⟶ F) :
    K ⊗ coherentNat F C ⟶ Canon.mapSpace B (Canon.InjectiveReplacement.obj C) :=
  Canon.mapSpace.homEquiv.symm (familyEvaluation A)

/-- A value on a family, at a simplex. -/
theorem familyValue_app_apply (A : B ⋙ tensorRight K ⟶ F) (l : SimplexCategoryᵒᵖ) (p : K.obj l)
    (φ : (coherentNat F C).obj l) (j : D) (c : SimplexCategoryᵒᵖ) (x : (B.obj j).obj c)
    (θ : c.unop ⟶ l.unop) :
    (((familyValue A).app l (p, φ)).app j).app c (x, SSet.stdSimplex.objEquiv.symm θ) =
      ((evaluation F C).app j).app c
        ((A.app j).app c (x, K.map θ.op p), (coherentNat F C).map θ.op φ) :=
  rfl

/-- **A translated transformation takes at parameters the value at the parameters moved back**,
for a family commuting with the group. -/
theorem familyValue_smulApp (G : SSet.{u}) [GrpObj G] [∀ d, ModObj G (F.obj d)]
    [∀ (d d' : D) (f : d ⟶ d'), IsModHom G (F.map f)] [ModObj G K]
    (A : B ⋙ tensorRight K ⟶ F)
    (hA : ∀ (j : D) (c : SimplexCategoryᵒᵖ) (g : G.obj c) (x : (B.obj j).obj c) (p : K.obj c),
      (A.app j).app c (x, smulApp G K g p) = smulApp G (F.obj j) g ((A.app j).app c (x, p)))
    (l : SimplexCategoryᵒᵖ) (g : G.obj l) (p : K.obj l) (φ : (coherentNat F C).obj l) :
    letI := coherentNat.modObj G F C
    (familyValue A).app l (p, smulApp G (coherentNat F C) g φ) =
      (familyValue A).app l (smulApp G K (invApp G g) p, φ) := by
  let _ := coherentNat.modObj G F C
  refine NatTrans.ext (funext fun j ↦ SSet.hom_ext fun c ↦ ?_)
  ext ⟨x, s⟩
  obtain ⟨θ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective s
  change ((evaluation F C).app j).app c ((A.app j).app c (x, K.map θ.op p),
      (coherentNat F C).map θ.op (smulApp G (coherentNat F C) g φ)) =
    ((evaluation F C).app j).app c ((A.app j).app c (x, K.map θ.op (smulApp G K (invApp G g) p)),
      (coherentNat F C).map θ.op φ)
  rw [map_smulApp, evaluation_smulApp, map_smulApp, hA, map_invApp]

end FusionFieldTheory.Rotation
