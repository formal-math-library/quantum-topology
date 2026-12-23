/-
The tensor product of graded modules preserves small colimits in each variable.
-/
import Canon.Lemmas.CategoryTheory.Linear.GradedModule

/-!
# The tensor product of graded modules is cocontinuous

For a commutative ring `k` and a `k`-module `V` graded by the integers, the functors `V ⊗ -` and
`- ⊗ V` on the graded modules preserve small colimits: colimits of graded modules are formed
degree by degree, and in each degree the tensor product is a coproduct of tensor products of
modules.
-/

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace CategoryTheory.Linear.GradedModule

variable {k : Type w} [CommRing k]

section Colimits

variable {J : Type w} [Category.{w} J] (K : J ⥤ GradedObject ℤ (ModuleCat.{w} k))

/-- The cocone of a diagram of graded modules formed by the colimits of its components. -/
noncomputable def colimitCocone : Cocone K where
  pt n := colimit (K ⋙ GradedObject.eval n)
  ι :=
    { app := fun a n => colimit.ι (K ⋙ GradedObject.eval n) a
      naturality := fun a b f => by
        funext n
        exact (colimit.w (K ⋙ GradedObject.eval n) f).trans (Category.comp_id _).symm }

/-- Colimits of graded modules are formed degree by degree. -/
noncomputable def isColimitColimitCocone : IsColimit (colimitCocone K) where
  desc s n := colimit.desc (K ⋙ GradedObject.eval n) ((GradedObject.eval n).mapCocone s)
  fac s a := by
    funext n
    exact colimit.ι_desc ((GradedObject.eval n).mapCocone s) a
  uniq s m h := by
    funext n
    exact colimit.hom_ext fun a =>
      (congr_fun (h a) n).trans (colimit.ι_desc ((GradedObject.eval n).mapCocone s) a).symm

end Colimits

section Tensor

variable {J : Type w} [Category.{w} J] (K : J ⥤ GradedObject ℤ (ModuleCat.{w} k))
  (V : GradedObject ℤ (ModuleCat.{w} k))

/-- The component at `V i ⊗ (K -) j` of a cocone of the tensor products `V ⊗ K -`, in degree
`n = i + j`. -/
noncomputable def componentCocone (s : Cocone (K ⋙ tensorLeft V)) (i j n : ℤ) (h : i + j = n) :
    Cocone ((K ⋙ GradedObject.eval j) ⋙ tensorLeft (V i)) where
  pt := s.pt n
  ι :=
    { app := fun a => GradedObject.Monoidal.ιTensorObj V (K.obj a) i j n h ≫ s.ι.app a n
      naturality := fun a b f => by
        have h1 : GradedObject.Monoidal.tensorHom (𝟙 V) (K.map f) n ≫ s.ι.app b n = s.ι.app a n :=
          congr_fun (s.w f) n
        have h2 := GradedObject.Monoidal.ι_tensorHom (𝟙 V) (K.map f) i j n h
        rw [GradedObject.categoryOfGradedObjects_id, id_tensorHom] at h2
        calc _ = (V i ◁ K.map f j ≫ GradedObject.Monoidal.ιTensorObj V (K.obj b) i j n h) ≫
              s.ι.app b n := (Category.assoc _ _ _).symm
          _ = _ := by
            rw [← h2, Category.assoc, h1]
            exact (Category.comp_id _).symm }

/-- The inclusion of `V i ⊗ (K a) j` into `(V ⊗ K a) n` followed by the tensor product of `V`
with the inclusion of `K a` into the degreewise colimit. -/
@[reassoc]
lemma ιTensorObj_whiskerLeft_colimitCocone_ι (i j n : ℤ) (h : i + j = n) (a : J) :
    GradedObject.Monoidal.ιTensorObj V (K.obj a) i j n h ≫
        GradedObject.Monoidal.tensorHom (𝟙 V) ((colimitCocone K).ι.app a) n =
      V i ◁ (colimitCocone K).ι.app a j ≫
        GradedObject.Monoidal.ιTensorObj V (colimitCocone K).pt i j n h := by
  have h2 := GradedObject.Monoidal.ι_tensorHom (𝟙 V) ((colimitCocone K).ι.app a) i j n h
  rw [GradedObject.categoryOfGradedObjects_id, id_tensorHom] at h2
  exact h2

/-- The morphism from `V i ⊗ (colim K) j` to the point, in degree `n = i + j`, of a cocone of
the tensor products `V ⊗ K -`. -/
noncomputable def componentDesc (s : Cocone (K ⋙ tensorLeft V)) (i j n : ℤ) (h : i + j = n) :
    V i ⊗ (colimitCocone K).pt j ⟶ s.pt n :=
  (isColimitOfPreserves (tensorLeft (V i)) (colimit.isColimit (K ⋙ GradedObject.eval j))).desc
    (componentCocone K V s i j n h)

/-- The morphism out of `V i ⊗ (colim K) j` induced by a cocone restricts on `V i ⊗ (K a) j` to
the inclusion into `(V ⊗ K a) n` followed by the leg of the cocone. -/
@[reassoc]
lemma whiskerLeft_ι_componentDesc (s : Cocone (K ⋙ tensorLeft V)) (i j n : ℤ) (h : i + j = n)
    (a : J) :
    V i ◁ (colimitCocone K).ι.app a j ≫ componentDesc K V s i j n h =
      GradedObject.Monoidal.ιTensorObj V (K.obj a) i j n h ≫ s.ι.app a n :=
  (isColimitOfPreserves (tensorLeft (V i)) (colimit.isColimit (K ⋙ GradedObject.eval j))).fac
    (componentCocone K V s i j n h) a

/-- Two morphisms out of `V i ⊗ (colim K) j` are equal if they agree on every `V i ⊗ (K a) j`. -/
lemma hom_ext_whiskerLeft_colimitCocone_ι (i j : ℤ) {Z : ModuleCat.{w} k}
    {f g : V i ⊗ (colimitCocone K).pt j ⟶ Z}
    (h : ∀ a, V i ◁ (colimitCocone K).ι.app a j ≫ f =
      V i ◁ (colimitCocone K).ι.app a j ≫ g) : f = g :=
  (isColimitOfPreserves (tensorLeft (V i))
    (colimit.isColimit (K ⋙ GradedObject.eval j))).hom_ext h

/-- Tensoring on the left with a graded module sends the degreewise colimit of a diagram of
graded modules to a colimit. -/
noncomputable def isColimitMapCoconeTensorLeft :
    IsColimit ((tensorLeft V).mapCocone (colimitCocone K)) where
  desc s n := GradedObject.Monoidal.tensorObjDesc fun i j h => componentDesc K V s i j n h
  fac s a := by
    funext n
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun i j h => ?_
    change GradedObject.Monoidal.ιTensorObj V (K.obj a) i j n h ≫
        GradedObject.Monoidal.tensorHom (𝟙 V) ((colimitCocone K).ι.app a) n ≫
          GradedObject.Monoidal.tensorObjDesc (fun i j h => componentDesc K V s i j n h) = _
    rw [ιTensorObj_whiskerLeft_colimitCocone_ι_assoc, GradedObject.Monoidal.ι_tensorObjDesc,
      whiskerLeft_ι_componentDesc]
  uniq s m hm := by
    funext n
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun i j h => ?_
    refine Eq.trans ?_ (GradedObject.Monoidal.ι_tensorObjDesc _ i j h).symm
    refine hom_ext_whiskerLeft_colimitCocone_ι K V i j fun a => ?_
    have h1 : GradedObject.Monoidal.tensorHom (𝟙 V) ((colimitCocone K).ι.app a) n ≫ m n =
        s.ι.app a n := congr_fun (hm a) n
    rw [whiskerLeft_ι_componentDesc, ← ιTensorObj_whiskerLeft_colimitCocone_ι_assoc, h1]

end Tensor

/-- Tensoring on the left with a graded module preserves small colimits. -/
theorem preservesColimits_tensorLeft (V : GradedObject ℤ (ModuleCat.{w} k)) :
    PreservesColimitsOfSize.{w, w} (tensorLeft V) :=
  ⟨fun {_} _ => ⟨fun {K} => preservesColimit_of_preserves_colimit_cocone
    (isColimitColimitCocone K) (isColimitMapCoconeTensorLeft K V)⟩⟩

/-- Tensoring on the right with a graded module preserves small colimits. -/
theorem preservesColimits_tensorRight (V : GradedObject ℤ (ModuleCat.{w} k)) :
    PreservesColimitsOfSize.{w, w} (tensorRight V) :=
  haveI := preservesColimits_tensorLeft V
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight V)

end CategoryTheory.Linear.GradedModule
