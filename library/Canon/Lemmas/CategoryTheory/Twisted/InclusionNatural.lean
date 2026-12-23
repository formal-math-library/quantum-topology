/-
The inclusion in twisted complexes is natural.
-/
import Canon.Lemmas.CategoryTheory.Twisted.ComplexesInclusion

/-!
# The inclusion in twisted complexes is natural

## Main definitions

* `CategoryTheory.TwistedComplexes.inclusionIso`: the functor on twisted complexes that a monoidal
  functor `F` induces agrees with `F` on objects.

## Main results

* `CategoryTheory.TwistedComplexes.map_comp_inclusionIso`,
  `CategoryTheory.TwistedComplexes.μ_inclusionIso`: it agrees with `F` on morphisms and unions.
-/

universe t w v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory.TwistedComplexes

open ChainDGCategory DGSymmetricMonoidalCategory Sums

variable {R : Type w} [CommRing R]
  {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear R A] [ChainDGCategory R A]
  [DGSymmetricMonoidalCategory R A]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear R B] [ChainDGCategory R B]
  [DGSymmetricMonoidalCategory R B] (F : DGSymmetricMonoidalFunctor R A B)

/-- The functor on twisted complexes agrees with `F` on objects. -/
def inclusionIso (X : A) :
    (map F).obj ((inclusion.{t} R A).obj X) ≅ (inclusion R B).obj (F.obj X) where
  hom := 𝟙 ((inclusion.{t} R B).obj (F.obj X)).obj
  inv := 𝟙 ((inclusion.{t} R B).obj (F.obj X)).obj
  hom_inv_id := Category.comp_id (𝟙 ((inclusion.{t} R B).obj (F.obj X)).obj)
  inv_hom_id := Category.comp_id (𝟙 ((inclusion.{t} R B).obj (F.obj X)).obj)

theorem inclusionIso_mem (X : A) : closedDegZero _ (inclusionIso.{t} F X).hom := by
  let G := Sums.map.{t} (Shifted.map F.toFunctor)
  have h : ((map F).obj ((inclusion.{t} R A).obj X)).twist = 0 := G.map_zero _ _
  exact ⟨id_mem ((inclusion.{t} R B).obj (F.obj X)).obj,
    (Twisted.diff_eq_d R (Sums.{t} R (Shifted B)) (X := (map F).obj ((inclusion.{t} R A).obj X))
      (Y := (inclusion R B).obj (F.obj X)) h rfl (𝟙 _)).trans (d_id _)⟩

/-- The functor on twisted complexes agrees with `F` on morphisms. -/
theorem map_comp_inclusionIso {X Y : A} (f : X ⟶ Y) :
    (map F).map ((inclusion.{t} R A).map f) ≫ (inclusionIso F Y).hom =
      (inclusionIso F X).hom ≫ (inclusion R B).map (F.map f) := by
  refine (Category.comp_id (obj := Sums.{t} R (Shifted B)) _).trans
    (Eq.trans ?_ (Category.id_comp (obj := Sums.{t} R (Shifted B)) _).symm)
  exact Subtype.ext (funext fun _ => rowMap_single (Shifted.map F.toFunctor)
    (Y := of (Shifted.mk Y 0)) PUnit.unit ((Shifted.inclusion R A).map f))

variable (R) in
theorem inclusion_μ_eq (X Y : A) : (inclusion.{t} R A).μ X Y =
    (Sums.inclusion.{t} R (Shifted A)).μ ⟨X, 0⟩ ⟨Y, 0⟩ := by
  refine (Category.id_comp (obj := Sums.{t} R (Shifted A)) _).trans ?_
  exact Category.comp_id (obj := Sums.{t} R (Shifted A)) _

theorem sums_μ_inclusion (X Y : A) :
    (fun i => mul (matMap F (ofTensor.{t} R X Y)) (Sums.μ F (of X) (of Y) i)) =
      fun i => mul (ofHom R (F.μ X Y)) (ofTensor R (F.obj X) (F.obj Y) i) := by
  have h₁ : matMap F (ofTensor.{t} R X Y) = _ := matMap_diag F _ _
  rw [h₁, diag_diag, diag_diag]
  refine funext fun _ => congrArg (single (of (F.obj (tensorObj X Y))) PUnit.unit) ?_
  exact (congrArg (F.μ X Y ≫ ·) (F.map_id _)).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The functor on twisted complexes agrees with `F` on unions. -/
theorem μ_inclusionIso (X Y : A) :
    (map F).μ ((inclusion.{t} R A).obj X) ((inclusion R A).obj Y) ≫
        (map F).map ((inclusion R A).μ X Y) ≫ (inclusionIso F (tensorObj X Y)).hom =
      tensorHom (inclusionIso F X).hom (inclusionIso F Y).hom ≫
        (inclusion R B).μ (F.obj X) (F.obj Y) ≫ (inclusion R B).map (F.μ X Y) := by
  let C := Sums.{t} R (Shifted B)
  have h := sums_μ_inclusion.{t} (Shifted.mapMonoidal F) ⟨X, 0⟩ ⟨Y, 0⟩
  have h₁ : (map F).map ((inclusion.{t} R A).μ X Y) ≫ (inclusionIso F (tensorObj X Y)).hom =
      (map F).map ((inclusion R A).μ X Y) := Category.comp_id (obj := C) _
  have h₀ : tensorHom (inclusionIso.{t} F X).hom (inclusionIso F Y).hom =
      𝟙 (tensorObj ((inclusion R B).obj (F.obj X)) ((inclusion R B).obj (F.obj Y))) :=
    tensorHom_id (C := C) (of ⟨F.obj X, 0⟩) (of ⟨F.obj Y, 0⟩)
  let U : C := (of ⟨F.obj X, 0⟩).tensor (of ⟨F.obj Y, 0⟩)
  let V : C := of ⟨tensorObj (F.obj X) (F.obj Y), 0⟩
  let m : U ⟶ V := (inclusion.{t} R B).μ (F.obj X) (F.obj Y)
  have h₂ : tensorHom (inclusionIso.{t} F X).hom (inclusionIso F Y).hom ≫
      (inclusion R B).μ (F.obj X) (F.obj Y) = (inclusion R B).μ (F.obj X) (F.obj Y) :=
    (congrArg (fun f : U ⟶ U => f ≫ m) h₀).trans (Category.id_comp m)
  rw [h₁, ← Category.assoc, h₂, inclusion_μ_eq, inclusion_μ_eq]
  exact Subtype.ext h

end CategoryTheory.TwistedComplexes
