import Canon.Lemmas.CategoryTheory.FibreFunctor.Elements
import Canon.Lemmas.CategoryTheory.FibreFunctor.Recognition
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced

/-!
# Lifting comparisons of vector spaces along a fibre functor

* `CategoryTheory.FibreFunctor.exists_map_eq_of_act_comm`: a linear map between the images of two
  objects that commutes with the functionals on the coend is the image of a morphism.
* `CategoryTheory.FibreFunctor.existsUnique_monoidal_iso`: a monoidal family of linear
  isomorphisms between two monoidal functors followed by `F`, each the image of a morphism, is
  the image of exactly one isomorphism of monoidal functors. This compares two equivalences with
  a category of representations that lie over the same fibre functor.
-/

universe w v u v' u'

open CategoryTheory MonoidalCategory Limits TensorProduct
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.FibreFunctor

section Linear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  (F : C ⥤ ModuleCat.{w} k) [F.Additive] [F.Linear k] [F.Faithful] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] [∀ X, Module.Finite k (F.obj X)]

/-- A linear map commuting with the functionals on the coend is the image of a morphism. -/
theorem exists_map_eq_of_act_comm {X Y : C} (L : F.obj X →ₗ[k] F.obj Y)
    (hL : ∀ (l : CoendCoalgebra F →ₗ[k] k) (x : F.obj X),
      L (FDComod.act l (comoduleObj F X) x) = FDComod.act l (comoduleObj F Y) (L x)) :
    ∃ f : X ⟶ Y, (F.map f).hom = L := by
  have h := FDComod.mem_homSubmodule_of_forall_act_comm (M := comoduleObj F X)
    (N := comoduleObj F Y) L fun l => LinearMap.ext (hL l)
  obtain ⟨f, hf⟩ := (toComodule F).map_surjective (X := X) (Y := Y) ⟨L, h⟩
  exact ⟨f, congrArg FDComod.Hom.toLinearMap hf⟩

end Linear

section Monoidal

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (F : C ⥤ ModuleCat.{w} k) [F.Monoidal] [F.Faithful] [F.ReflectsIsomorphisms]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D]

/-- A monoidal family of linear isomorphisms between the images of two monoidal functors, each
the image of a morphism, is the image of a unique isomorphism of monoidal functors. -/
theorem existsUnique_monoidal_iso (S S' : D ⥤ C) [S.Monoidal] [S'.Monoidal]
    (e : ∀ V, F.obj (S.obj V) ≃ₗ[k] F.obj (S'.obj V))
    (he : ∀ V, ∃ f : S.obj V ⟶ S'.obj V, (F.map f).hom = (e V).toLinearMap)
    (hnat : ∀ (V V' : D) (g : V ⟶ V') (x : F.obj (S.obj V)),
      e V' ((F.map (S.map g)).hom x) = (F.map (S'.map g)).hom (e V x))
    (hμ : ∀ (V V' : D) (a : F.obj (S.obj V)) (b : F.obj (S.obj V')),
      e (V ⊗ V') ((F.map (μ S V V')).hom (tensorImage F _ _ a b)) =
        (F.map (μ S' V V')).hom (tensorImage F _ _ (e V a) (e V' b)))
    (hε : e (𝟙_ D) ((F.map (ε S)).hom (unitVector F)) =
      (F.map (ε S')).hom (unitVector F)) :
    ∃! θ : S ≅ S', θ.hom.IsMonoidal ∧
      ∀ V, (F.map (θ.hom.app V)).hom = (e V).toLinearMap := by
  choose f hf using he
  have : ∀ V, IsIso (f V) := fun V => by
    have : IsIso (F.map (f V)) := (ConcreteCategory.isIso_iff_bijective _).2
      (show Function.Bijective (F.map (f V)).hom by rw [hf]; exact (e V).bijective)
    exact isIso_of_reflects_iso (f V) F
  have hfe : ∀ V x, (F.map (f V)).hom x = e V x := fun V x => LinearMap.congr_fun (hf V) x
  have hcomp : ∀ {X Y Z : C} (g : X ⟶ Y) (h : Y ⟶ Z) (x : F.obj X),
      (F.map (g ≫ h)).hom x = (F.map h).hom ((F.map g).hom x) := fun g h x => by
    rw [F.map_comp]
    rfl
  let θ : S ≅ S' := NatIso.ofComponents (fun V => asIso (f V)) fun {V V'} g =>
    F.map_injective (ModuleCat.hom_ext (LinearMap.ext fun x => by
      simp only [asIso_hom, hcomp, hfe, hnat]))
  have hmon : θ.hom.IsMonoidal := by
    constructor
    · refine F.map_injective (ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
      rw [eq_smul_unitVector F x, map_smul, map_smul]
      congr 1
      change (F.map (ε S ≫ f _)).hom (unitVector F) = _
      rw [hcomp, hfe, hε]
    · intro V V'
      refine hom_ext_tensorImage F fun a b => ?_
      change (F.map (μ S V V' ≫ f _)).hom _ = (F.map ((f V ⊗ₘ f V') ≫ μ S' V V')).hom _
      rw [hcomp, hfe, hμ, hcomp, tensorHom_def, hcomp, map_whiskerRight_tensorImage,
        map_whiskerLeft_tensorImage, hfe, hfe]
  refine ⟨θ, ⟨hmon, fun V => hf V⟩, fun θ' hθ' => ?_⟩
  ext V
  exact F.map_injective (ModuleCat.hom_ext ((hθ'.2 V).trans (hf V).symm))

end Monoidal

end CategoryTheory.FibreFunctor
