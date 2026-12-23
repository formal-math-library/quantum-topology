/-
Copowers of an object of a linear category by modules over a commutative ring.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Products.UnitGenerates
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Copowers by modules

An object `d` of a linear category with small coproducts and cokernels gives a cocontinuous linear
functor from modules over a commutative ring whose value at the ring is `d`: the left adjoint of
`Hom(d, -)`.

## Main results

* `FactorizationHomology.Bridge.exists_copower`.
-/

universe w u

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace FactorizationHomology.Bridge

variable (k : Type w) [CommRing k] {D : Type u} [Category.{w} D] [Preadditive D] [Linear k D]
  [HasCoproducts.{w} D] (d : D)

/-- The functor `Hom(d, -)` with values in modules. -/
abbrev homFrom : D ⥤ ModuleCat.{w} k where
  obj x := ModuleCat.of k (d ⟶ x)
  map f := ModuleCat.ofHom (Linear.rightComp k d f)

/-- At the ring the left adjoint of `Hom(d, -)` is defined, with value `d`. -/
theorem leftAdjointObjIsDefined_ring :
    (homFrom k d).leftAdjointObjIsDefined (ModuleCat.of k k) :=
  Functor.CorepresentableBy.isCorepresentable (X := d)
    { homEquiv := fun {x} =>
        { toFun := fun h => ringPoint ((homFrom k d).obj x) h
          invFun := fun φ => φ.hom (1 : k)
          left_inv := fun h => LinearMap.toSpanSingleton_apply_one k _ h
          right_inv := fun φ => ringPoint_hom_one φ }
      homEquiv_comp := fun {x x'} g h => (ringPoint_comp h ((homFrom k d).map g)).symm }

/-- The left adjoint of `Hom(d, -)` is defined at every module. -/
theorem leftAdjointObjIsDefined_module [HasCokernels D] (V : ModuleCat.{w} k) :
    (homFrom k d).leftAdjointObjIsDefined V := by
  have : HasColimitsOfShape WalkingParallelPair D := Preadditive.hasCoequalizers_of_hasCokernels
  have hS : ∀ W : ModuleCat.{w} k,
      (homFrom k d).leftAdjointObjIsDefined (∐ fun _ : W => ModuleCat.of k k) := fun W =>
    Functor.leftAdjointObjIsDefined_colimit _ fun _ => leftAdjointObjIsDefined_ring k d
  let K : ModuleCat.{w} k := kernel (pointsCover V)
  have : Epi (pointsCover K) := inferInstance
  refine Functor.leftAdjointObjIsDefined_of_isColimit
    (isCokernelEpiComp (Abelian.epiIsCokernelOfKernel (f := pointsCover V) _
      (kernelIsKernel (pointsCover V))) (pointsCover K) rfl) fun j => ?_
  cases j
  · exact hS _
  · exact hS _

/-- **The copower**: a cocontinuous linear functor from modules with value `d` at the
ring. -/
theorem exists_copower [HasCokernels D] :
    ∃ F : ModuleCat.{w} k ⥤ D, F.Additive ∧ F.Linear k ∧ PreservesColimitsOfSize.{w, w} F ∧
      Nonempty (F.obj (ModuleCat.of k k) ≅ d) := by
  have : (homFrom k d).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (funext fun V => eq_true (leftAdjointObjIsDefined_module k d V))
  let F := (homFrom k d).leftAdjoint
  let adj : F ⊣ homFrom k d := Adjunction.ofIsRightAdjoint _
  have hadd : (homFrom k d).Additive := ⟨fun {x y f g} => by
    ext (h : d ⟶ x)
    exact Preadditive.comp_add _ _ _ h f g⟩
  have hR : (homFrom k d).Linear k := ⟨fun {x y} f r => by
    ext (h : d ⟶ x)
    exact Linear.comp_smul _ _ _ h r f⟩
  let u : F.obj (ModuleCat.of k k) ⟶ d := (adj.homEquiv _ d).symm
    (ModuleCat.ofHom (LinearMap.toSpanSingleton k (d ⟶ d) (𝟙 d)))
  let v : d ⟶ F.obj (ModuleCat.of k k) := (adj.homEquiv _ _ (𝟙 _)).hom (1 : k)
  refine ⟨F, adj.left_adjoint_additive, ⟨fun {V W} f r => ?_⟩, adj.leftAdjoint_preservesColimits,
    ⟨⟨u, v, ?_, ?_⟩⟩⟩
  · apply (adj.homEquiv _ _).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, adj.unit_naturality,
      (homFrom k d).map_smul, Linear.comp_smul, adj.unit_naturality, Linear.smul_comp]
  · apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_naturality_right]
    simp only [u, Equiv.apply_symm_apply]
    ext : 1
    refine LinearMap.ext_ring ?_
    show LinearMap.toSpanSingleton k (d ⟶ d) (𝟙 d) 1 ≫ v = v
    rw [LinearMap.toSpanSingleton_apply_one, Category.id_comp]
  · have key : (adj.homEquiv (ModuleCat.of k k) d (𝟙 _ ≫ u)).hom (1 : k) = v ≫ u := by
      rw [adj.homEquiv_naturality_right]
      rfl
    refine key.symm.trans ?_
    rw [Category.id_comp]
    simp only [u, Equiv.apply_symm_apply]
    exact LinearMap.toSpanSingleton_apply_one k (d ⟶ d) (𝟙 d)

end FactorizationHomology.Bridge
