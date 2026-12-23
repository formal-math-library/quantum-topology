import Canon.Lemmas.CobordismGeneral.Localisation.DiagramFunctor
import Canon.Lemmas.HigherCat.HomotopyClass
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.Logic.Small.Basic

/-!
# Small simplicial sets in a larger universe

Lifting a simplicial set of the smallest universe to a larger one commutes with nerves, products
and standard simplices, preserves homotopies and Kan complexes, and reaches every simplicial set
with small sets of simplices.

## Main definitions

* `CobordismGeneral.Localisation.nerveBigIso`: the lifted nerve of a small category is its nerve
  in the larger universe.
* `CobordismGeneral.Localisation.uliftPostcomp c K`: on homotopy classes, lifting followed by a
  map `c` out of a lifted simplicial set.

## Main results

* `CobordismGeneral.Localisation.kanComplex_ulift`.
* `CobordismGeneral.Localisation.exists_iso_ulift`.
-/

universe u v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet HigherCat Limits

noncomputable section

namespace CobordismGeneral.Localisation

/-- The lifted nerve of a small category is its nerve in the larger universe. -/
def nerveBigIso (P : Type) [SmallCategory P] :
    SSet.uliftFunctor.{u + 1, 0}.obj (nerve P) ≅ bigNerve.{u} P :=
  NatIso.ofComponents fun _ => Equiv.toIso
    { toFun := fun s => s.down ⋙ AsSmall.up
      invFun := fun s => ⟨s ⋙ AsSmall.down⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The comparison of the nerves is natural in the small category. -/
theorem nerveBigIso_naturality {P P' : Type} [SmallCategory P] [SmallCategory P'] (G : P ⥤ P') :
    SSet.uliftFunctor.{u + 1, 0}.map (nerveMap G) ≫ (nerveBigIso P').hom =
      (nerveBigIso P).hom ≫ nerveMap (AsSmall.down ⋙ G ⋙ AsSmall.up) :=
  rfl

/-- Lifting commutes with products. -/
def uliftTensorIso (X Y : SSet.{0}) :
    SSet.uliftFunctor.{v, 0}.obj (X ⊗ Y) ≅
      SSet.uliftFunctor.{v, 0}.obj X ⊗ SSet.uliftFunctor.{v, 0}.obj Y :=
  NatIso.ofComponents fun _ => Equiv.toIso
    { toFun := fun z => (⟨z.down.1⟩, ⟨z.down.2⟩)
      invFun := fun z => ⟨(z.1.down, z.2.down)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The lifted standard simplex is the standard simplex of the larger universe. -/
def uliftSimplexIso (m : SimplexCategory) :
    SSet.uliftFunctor.{v, 0}.obj (stdSimplex.obj m) ≅ stdSimplex.obj m :=
  NatIso.ofComponents fun _ => Equiv.toIso
    { toFun := fun z => stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.down)
      invFun := fun z => ⟨stdSimplex.objEquiv.symm (stdSimplex.objEquiv z)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- A homotopy lifts to a homotopy. -/
def uliftHomotopy {K X : SSet.{0}} {f g : K ⟶ X} (H : SSet.Homotopy f g) :
    SSet.Homotopy (SSet.uliftFunctor.{v, 0}.map f) (SSet.uliftFunctor.{v, 0}.map g) where
  h := _ ◁ (uliftSimplexIso ⦋1⦌).inv ≫ (uliftTensorIso K Δ[1]).inv ≫
    SSet.uliftFunctor.{v, 0}.map H.h
  h₀ := by
    ext m x
    exact congrArg ULift.up (ConcreteCategory.congr_hom (NatTrans.congr_app H.h₀ m) x.down)
  h₁ := by
    ext m x
    exact congrArg ULift.up (ConcreteCategory.congr_hom (NatTrans.congr_app H.h₁ m) x.down)
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

variable {X : SSet.{0}} {Y : SSet.{v}}

/-- On homotopy classes, lifting followed by a map out of a lifted simplicial set. -/
def uliftPostcomp (c : SSet.uliftFunctor.{v, 0}.obj X ⟶ Y) (K : SSet.{0}) :
    HomotopyClass K X → HomotopyClass (SSet.uliftFunctor.{v, 0}.obj K) Y :=
  Quot.lift (fun g => HomotopyClass.mk (SSet.uliftFunctor.{v, 0}.map g ≫ c))
    fun _ _ ⟨H⟩ => HomotopyClass.mk_eq_of_homotopy (homotopyPostcomp (uliftHomotopy H) c)

/-- Every map between lifted simplicial sets is lifted. -/
theorem exists_uliftFunctor_map_eq {K : SSet.{0}}
    (g : SSet.uliftFunctor.{v, 0}.obj K ⟶ SSet.uliftFunctor.{v, 0}.obj X) :
    ∃ g₀ : K ⟶ X, SSet.uliftFunctor.{v, 0}.map g₀ = g :=
  ⟨{ app := fun m => ↾fun x => (g.app m ⟨x⟩).down
     naturality := fun _ _ φ => ConcreteCategory.hom_ext _ _ fun x =>
       congrArg ULift.down (NatTrans.naturality_apply g φ ⟨x⟩) }, rfl⟩

/-- A Kan complex stays one in a larger universe. -/
theorem kanComplex_ulift (X : SSet.{0}) [SSet.KanComplex X] :
    SSet.KanComplex (SSet.uliftFunctor.{v, 0}.obj X) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  let g : ∀ (j : Fin (n + 2)) (_ : j ≠ i), Δ[n] ⟶ X := fun j hj =>
    SSet.yonedaEquiv.symm (SSet.yonedaEquiv (f j hj)).down
  have hg : horn.IsCompatible g := by
    cases n with
    | zero => trivial
    | succ n =>
      intro j k hj hk hjk
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      have := congrArg SSet.yonedaEquiv (hf j k hj hk hjk)
      rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at this
      exact congrArg ULift.down this
  obtain ⟨φ, hφ⟩ := SSet.KanComplex.iff.1 inferInstance g hg
  refine ⟨SSet.yonedaEquiv.symm
    (⟨SSet.yonedaEquiv φ⟩ : (SSet.uliftFunctor.{v, 0}.obj X) _⦋n + 1⦌), fun j hj => ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp]
  refine (congrArg _ (Equiv.apply_symm_apply SSet.yonedaEquiv _)).trans ?_
  have := congrArg SSet.yonedaEquiv (hφ j hj)
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] at this
  exact congrArg ULift.up this

/-- A simplicial set with small sets of simplices is a lifted one. -/
theorem exists_iso_ulift (A : SSet.{v}) (hA : ∀ m, Small.{0} (A.obj m)) :
    ∃ K : SSet.{0}, Nonempty (SSet.uliftFunctor.{v, 0}.obj K ≅ A) := by
  let K : SSet.{0} :=
    { obj := fun m => Shrink.{0} (A.obj m)
      map := fun φ => ↾fun x => equivShrink _ (A.map φ ((equivShrink _).symm x))
      map_id := fun m => ConcreteCategory.hom_ext _ _ fun x => by simp
      map_comp := fun φ ψ => ConcreteCategory.hom_ext _ _ fun x => by simp }
  exact ⟨K, ⟨NatIso.ofComponents
    (fun m => (Equiv.ulift.trans (equivShrink (A.obj m)).symm).toIso)
    fun φ => ConcreteCategory.hom_ext _ _ fun x => (equivShrink _).symm_apply_apply _⟩⟩

/-- The standard simplices have small sets of simplices. -/
theorem small_stdSimplex_obj (n : SimplexCategory) (m : SimplexCategoryᵒᵖ) :
    Small.{0} ((stdSimplex.obj n : SSet.{v}).obj m) :=
  small_of_injective stdSimplex.objEquiv.injective

/-- The maps between simplicial sets with small sets of simplices form a small set. -/
theorem small_hom {A B : SSet.{v}} (hA : ∀ m, Small.{0} (A.obj m))
    (hB : ∀ m, Small.{0} (B.obj m)) : Small.{0} (A ⟶ B) :=
  small_of_injective (f := fun (g : A ⟶ B) m (x : A.obj m) => g.app m x) fun _ _ h =>
    SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => congrFun (congrFun h m) x

/-- The complex of maps between simplicial sets with small sets of simplices has small sets of
simplices. -/
theorem small_ihom_obj {A B : SSet.{v}} (hA : ∀ m, Small.{0} (A.obj m))
    (hB : ∀ m, Small.{0} (B.obj m)) (m : SimplexCategoryᵒᵖ) :
    Small.{0} (((ihom A).obj B).obj m) :=
  have := small_hom (A := A ⊗ stdSimplex.obj m.unop) (B := B)
    (fun k => have := hA k; have := small_stdSimplex_obj.{v} m.unop k
      inferInstanceAs (Small.{0} (A.obj k × (stdSimplex.obj m.unop : SSet.{v}).obj k))) hB
  small_of_injective (f := fun x => uncurry (SSet.yonedaEquiv.symm x))
    fun _ _ h => SSet.yonedaEquiv.symm.injective (uncurry_injective h)

/-- A pushout of simplicial sets with small sets of simplices has small sets of simplices. -/
theorem small_pushout_obj {S A B : SSet.{v}} (f : S ⟶ A) (g : S ⟶ B)
    (hA : ∀ m, Small.{0} (A.obj m)) (hB : ∀ m, Small.{0} (B.obj m)) (m : SimplexCategoryᵒᵖ) :
    Small.{0} ((pushout f g).obj m) := by
  have := hA m
  have := hB m
  let e := (IsPushout.of_hasPushout f g).map ((CategoryTheory.evaluation _ _).obj m)
  refine small_of_surjective
    (f := Sum.elim ((pushout.inl f g).app m) ((pushout.inr f g).app m)) fun y => ?_
  obtain ⟨_ | _ | _, x, hx⟩ := Types.jointly_surjective _ e.isColimit y
  · exact ⟨.inl (f.app m x), (ConcreteCategory.congr_hom
      (e.cocone.ι.naturality WalkingSpan.Hom.fst) x).trans hx⟩
  · exact ⟨.inl x, hx⟩
  · exact ⟨.inr x, hx⟩

end CobordismGeneral.Localisation

end
