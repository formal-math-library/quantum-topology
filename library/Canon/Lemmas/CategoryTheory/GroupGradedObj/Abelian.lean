import Canon.Lemmas.CategoryTheory.GroupGradedObj.Basic
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Creates
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

/-!
# Limits and colimits of graded objects

The functor that forgets the grading creates limits and colimits: the projections of a limit or
colimit are the induced ones.  So graded objects of an abelian category form an abelian
category, and the grading costs no limit or colimit.

* `CategoryTheory.GroupGradedObj.createsColimitsOfSize`,
  `CategoryTheory.GroupGradedObj.createsLimitsOfSize`: the forgetful functor creates them.
* `CategoryTheory.GroupGradedObj.abelian`: the abelian category of graded objects.
-/

universe w' w'' w v u

namespace CategoryTheory

open Limits

namespace GroupGradedObj

variable {G : Type w} [Fintype G] [DecidableEq G] {V : Type u} [Category.{v} V] [Preadditive V]

instance : (forget G V).ReflectsIsomorphisms where
  reflects {X Y} f _ := by
    let e : X.obj ≅ Y.obj := asIso ((forget G V).map f)
    exact (isoMk e fun g => f.comm g).isIso_hom

variable {J : Type w'} [Category.{w''} J] (K : J ⥤ GroupGradedObj G V)

/-- The projection of degree `g` of the values of a diagram, as a natural transformation. -/
def projNat (g : G) : K ⋙ forget G V ⟶ K ⋙ forget G V where
  app j := (K.obj j).proj g
  naturality _ _ f := ((K.map f).comm g).symm

/-- A colimit of the underlying diagram, with the induced projections. -/
noncomputable abbrev colimitPt (c : Cocone (K ⋙ forget G V)) (t : IsColimit c) :
    GroupGradedObj G V where
  obj := c.pt
  proj g := IsColimit.map t c (projNat K g)
  proj_comp g h := t.hom_ext fun j => by
    have hh := (K.obj j).proj_comp g h
    rw [IsColimit.ι_map_assoc, IsColimit.ι_map]
    simp only [projNat] at *
    rw [← Category.assoc]
    erw [hh]
    by_cases hgh : g = h
    · rw [if_pos hgh, if_pos hgh, IsColimit.ι_map]
    · rw [if_neg hgh, if_neg hgh]
      exact zero_comp.trans comp_zero.symm
  sum_proj := t.hom_ext fun j => by
    rw [Preadditive.comp_sum]
    simp only [IsColimit.ι_map, projNat]
    rw [← Preadditive.sum_comp, (K.obj j).sum_proj]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The forgetful functor creates colimits. -/
@[instance_reducible]
noncomputable def createsColimit : CreatesColimit K (forget G V) :=
  createsColimitOfReflectsIso fun c t =>
    { liftedCocone :=
        { pt := colimitPt K c t
          ι :=
            { app := fun j => homMk (c.ι.app j) fun g => (IsColimit.ι_map t c (projNat K g) j).symm
              naturality := fun _ _ f =>
                hom_ext ((c.w f).trans (Category.comp_id _).symm) } }
      validLift := Cocone.ext (Iso.refl _)
      makesColimit :=
        { desc := fun s => homMk (t.desc ((forget G V).mapCocone s)) fun g => t.hom_ext fun j => by
            rw [IsColimit.ι_map_assoc, t.fac, t.fac_assoc]
            exact (s.ι.app j).comm g
          fac := fun s j => hom_ext (t.fac ((forget G V).mapCocone s) j)
          uniq := fun s m hm => hom_ext (t.uniq ((forget G V).mapCocone s) m.val fun j =>
            congrArg Hom.val (hm j)) } }

/-- A limit of the underlying diagram, with the induced projections. -/
noncomputable abbrev limitPt (c : Cone (K ⋙ forget G V)) (t : IsLimit c) :
    GroupGradedObj G V where
  obj := c.pt
  proj g := IsLimit.map c t (projNat K g)
  proj_comp g h := t.hom_ext fun j => by
    have hh := (K.obj j).proj_comp g h
    rw [Category.assoc, IsLimit.map_π, IsLimit.map_π_assoc]
    simp only [projNat] at *
    erw [hh]
    by_cases hgh : g = h
    · rw [if_pos hgh, if_pos hgh, IsLimit.map_π]
    · rw [if_neg hgh, if_neg hgh]
      exact comp_zero.trans zero_comp.symm
  sum_proj := t.hom_ext fun j => by
    rw [Preadditive.sum_comp]
    simp only [IsLimit.map_π, projNat]
    rw [← Preadditive.comp_sum, (K.obj j).sum_proj]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The forgetful functor creates limits. -/
@[instance_reducible]
noncomputable def createsLimit : CreatesLimit K (forget G V) :=
  createsLimitOfReflectsIso fun c t =>
    { liftedCone :=
        { pt := limitPt K c t
          π :=
            { app := fun j => homMk (c.π.app j) fun g => IsLimit.map_π c t (projNat K g) j
              naturality := fun _ _ f =>
                hom_ext ((Category.id_comp _).trans (c.w f).symm) } }
      validLift := Cone.ext (Iso.refl _)
      makesLimit :=
        { lift := fun s => homMk (t.lift ((forget G V).mapCone s)) fun g => t.hom_ext fun j => by
            rw [Category.assoc, Category.assoc, IsLimit.map_π, t.fac, t.fac_assoc]
            exact (s.π.app j).comm g
          fac := fun s j => hom_ext (t.fac ((forget G V).mapCone s) j)
          uniq := fun s m hm => hom_ext (t.uniq ((forget G V).mapCone s) m.val fun j =>
            congrArg Hom.val (hm j)) } }

noncomputable instance createsColimitsOfSize :
    CreatesColimitsOfSize.{w'', w'} (forget G V) :=
  ⟨fun {_} _ => ⟨fun {K} => createsColimit K⟩⟩

noncomputable instance createsLimitsOfSize :
    CreatesLimitsOfSize.{w'', w'} (forget G V) :=
  ⟨fun {_} _ => ⟨fun {K} => createsLimit K⟩⟩

/-- Graded objects have the colimits of `V`. -/
instance [HasColimitsOfSize.{w'', w'} V] : HasColimitsOfSize.{w'', w'} (GroupGradedObj G V) :=
  hasColimits_of_hasColimits_createsColimits (forget G V)

/-- The forgetful functor preserves the colimits of `V`. -/
instance [HasColimitsOfSize.{w'', w'} V] : PreservesColimitsOfSize.{w'', w'} (forget G V) :=
  ⟨fun {_} _ => ⟨fun {_} => preservesColimit_of_createsColimit_and_hasColimit _ (forget G V)⟩⟩

/-- The graded objects of an abelian category form an abelian category. -/
noncomputable instance abelian {V : Type u} [Category.{v} V] [Abelian V] :
    Abelian (GroupGradedObj G V) where
  has_finite_products :=
    ⟨fun _ => hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (forget G V)⟩
  has_kernels := ⟨fun _ => hasLimit_of_created _ (forget G V)⟩
  has_cokernels := ⟨fun _ => hasColimit_of_created _ (forget G V)⟩
  normalMonoOfMono {X Y} f := by
    intro hf
    have hF : ∀ {A B : GroupGradedObj G V} (h : A ⟶ B),
        PreservesColimit (parallelPair h 0) (forget G V) :=
      fun h => preservesColimit_of_createsColimit_and_hasColimit _ (forget G V)
    have : PreservesLimitsOfShape WalkingCospan (forget G V) :=
      preservesLimitOfShape_of_createsLimitsOfShape_and_hasLimitsOfShape (forget G V)
    have := preservesMonomorphisms_of_preservesLimitsOfShape (forget G V)
    have : Mono ((forget G V).map f) := (forget G V).map_mono f
    have : HasCokernel f := hasColimit_of_created _ (forget G V)
    have hc := isColimitCoforkMapOfIsColimit' (forget G V) (cokernel.condition f)
      (cokernelIsCokernel f)
    have hk := Abelian.monoIsKernelOfCokernel _ hc
    exact ⟨⟨_, cokernel.π f, cokernel.condition f,
      (isLimitMapConeForkEquiv' (forget G V) (cokernel.condition f) |>.symm hk) |>
        isLimitOfReflects (forget G V)⟩⟩
  normalEpiOfEpi {X Y} f := by
    intro hf
    have hF : ∀ {A B : GroupGradedObj G V} (h : A ⟶ B),
        PreservesLimit (parallelPair h 0) (forget G V) :=
      fun h => preservesLimit_of_createsLimit_and_hasLimit _ (forget G V)
    have : PreservesColimitsOfShape WalkingSpan (forget G V) :=
      preservesColimitOfShape_of_createsColimitsOfShape_and_hasColimitsOfShape (forget G V)
    have := preservesEpimorphisms_of_preservesColimitsOfShape (forget G V)
    have : Epi ((forget G V).map f) := (forget G V).map_epi f
    have : HasKernel f := hasLimit_of_created _ (forget G V)
    have hc := isLimitForkMapOfIsLimit' (forget G V) (kernel.condition f)
      (kernelIsKernel f)
    have hk := Abelian.epiIsCokernelOfKernel _ hc
    exact ⟨⟨_, kernel.ι f, kernel.condition f,
      (isColimitMapCoconeCoforkEquiv' (forget G V) (kernel.condition f) |>.symm hk) |>
        isColimitOfReflects (forget G V)⟩⟩

end GroupGradedObj

end CategoryTheory
