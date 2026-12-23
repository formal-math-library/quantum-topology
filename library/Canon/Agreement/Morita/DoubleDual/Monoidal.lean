/-
The canonical tensor functor to the double dual.
-/
import Canon.Agreement.Morita.DoubleDual
import Canon.Lemmas.TensorCat.ActionAdjunction

/-!
# The canonical tensor functor

* `RefAgreement.canonicalActionFunctor`: for multitensor `C`, the functor `C ⥤ (C*_M)*_M`
  sending `X` to the functor `X ⊙ₗ -`, with the constraints of each `F` as module structure.
* `RefAgreement.canonicalFunctor`: the canonical monoidal functor `C ⥤ (C*_M)*_M`, sending `X` to
  `X ⊙ₗ -`, with the inverse constraints of the action as comparisons.
-/

namespace RefAgreement

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction TensorCat
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

universe w v₁ u₁ v₂ u₂

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M]
  [IsMultitensor k C]

omit [Preadditive M] [Linear k M] [ActionLinear k C M] in
include k C in
/-- Acting by an object of a multitensor category is right exact. -/
theorem preservesFiniteColimits_actionLeft_of_isMultitensor (X : C) :
    PreservesFiniteColimits (actionLeft M X) := by
  obtain ⟨h⟩ := IsMultitensor.rigid (k := k) (C := C)
  exact TensorCat.preservesFiniteColimits_actionLeft M X

/-- The module structure over `C*_M` of the functor `X ⊙ₗ -`: at a module endofunctor `F` and
an object `m` it is the module constraint `F (X ⊙ₗ m) ≅ X ⊙ₗ F m` of `F`. -/
@[instance_reducible]
def canonicalLeftLinear (X : C) :
    letI := evaluationAction k C M
    (actionLeft M X).LeftLinear (ModuleEnd k C M) :=
  letI := evaluationAction k C M
  { μₗ := fun F m => δₗ F.toFunctor X m
    δₗ := fun F m => μₗ F.toFunctor X m
    μₗ_naturality_left := fun {F G} f m => (ModuleEnd.δₗ_natTrans f X m).symm
    μₗ_naturality_right := fun F {m m'} g => δₗ_naturality_right F.toFunctor X g
    μₗ_associativity := fun F G m => by
      change δₗ (F ⊗ G).toFunctor X m ≫ X ⊴ₗ 𝟙 (F.toFunctor.obj (G.toFunctor.obj m)) =
        𝟙 _ ≫ F.toFunctor.map (δₗ G.toFunctor X m) ≫ δₗ F.toFunctor X (G.toFunctor.obj m)
      erw [actionHomRight_id, Category.comp_id, Category.id_comp]
      rfl
    μₗ_unitality := fun m => by
      change 𝟙 (X ⊙ₗ m) = 𝟙 (X ⊙ₗ m) ≫ X ⊴ₗ 𝟙 m
      rw [actionHomRight_id, Category.comp_id]
    δₗ_naturality_left := fun {F G} f m => ModuleEnd.natTrans_μₗ f X m
    δₗ_naturality_right := fun F {m m'} g => μₗ_naturality_right F.toFunctor X g
    δₗ_associativity := fun F G m => by
      change μₗ (F ⊗ G).toFunctor X m ≫ 𝟙 _ =
        X ⊴ₗ 𝟙 (F.toFunctor.obj (G.toFunctor.obj m)) ≫
          μₗ F.toFunctor X (G.toFunctor.obj m) ≫ F.toFunctor.map (μₗ G.toFunctor X m)
      erw [actionHomRight_id, Category.comp_id, Category.id_comp]
      rfl
    δₗ_unitality_inv := fun m => by
      change 𝟙 (X ⊙ₗ m) = X ⊴ₗ 𝟙 m ≫ 𝟙 (X ⊙ₗ m)
      rw [actionHomRight_id, Category.comp_id]
    μₗ_comp_δₗ := fun F m => δₗ_comp_μₗ F.toFunctor X m
    δₗ_comp_μₗ := fun F m => μₗ_comp_δₗ F.toFunctor X m }

/-- The object `X ⊙ₗ -` of the double dual. -/
def canonicalObj (X : C) : doubleDualCat k C M :=
  letI := evaluationAction k C M
  ({ toFunctor := actionLeft M X
     additive := ⟨fun {_ _} {f g} => ActionLinear.actionHomRight_add (k := k) X f g⟩
     linear := ⟨fun {_ _} f r => ActionLinear.actionHomRight_smul r X f⟩
     preservesFiniteColimits := preservesFiniteColimits_actionLeft_of_isMultitensor k C M X
     leftLinear := canonicalLeftLinear k C M X } : ModuleEnd k (ModuleEnd k C M) M)

/-- The morphism `X ⊙ₗ - ⟶ Y ⊙ₗ -` of the double dual that a morphism `f : X ⟶ Y` gives. -/
def canonicalMap {X Y : C} (f : X ⟶ Y) : canonicalObj k C M X ⟶ canonicalObj k C M Y :=
  ⟨(curriedAction C M).map f, fun F m =>
    (μₗ_naturality_left F.toFunctor f m).symm⟩

/-- The functor underlying the canonical one: `X` goes to `X ⊙ₗ -` with the constraints of the
module endofunctors as structure, and `f` to the transformation with components `f ⊵ₗ m`. -/
def canonicalActionFunctor : C ⥤ doubleDualCat k C M :=
  letI := evaluationAction k C M
  { obj := canonicalObj k C M
    map := fun f => canonicalMap k C M f
    map_id := fun X => ModuleEnd.hom_ext fun m => id_actionHomLeft X m
    map_comp := fun f g => ModuleEnd.hom_ext fun m => comp_actionHomLeft f g m }

/-- The comparison `X ⊙ₗ (Y ⊙ₗ -) ≅ (X ⊗ Y) ⊙ₗ -` in the double dual, by the inverse associator
of the action. -/
def canonicalTensorIso (X Y : C) :
    (canonicalActionFunctor k C M).obj X ⊗ (canonicalActionFunctor k C M).obj Y ≅
      (canonicalActionFunctor k C M).obj (X ⊗ Y) :=
  letI := evaluationAction k C M
  ModuleEnd.isoMk (NatIso.ofComponents (fun m => (αₗ X Y m).symm) (fun {m m'} g => by
      change X ⊴ₗ Y ⊴ₗ g ≫ (αₗ X Y m').inv = (αₗ X Y m).inv ≫ (X ⊗ Y) ⊴ₗ g
      simp))
    (fun F m => by
      change (X ⊴ₗ μₗ F.toFunctor Y m ≫ μₗ F.toFunctor X (Y ⊙ₗ m)) ≫
          F.toFunctor.map (αₗ X Y m).inv =
        (αₗ X Y (F.toFunctor.obj m)).inv ≫ μₗ F.toFunctor (X ⊗ Y) m
      rw [Category.assoc, μₗ_associativity_inv])

/-- The comparison `𝟙 ≅ 𝟙_ C ⊙ₗ -` in the double dual, by the inverse unit constraint of the
action. -/
def canonicalUnitIso :
    𝟙_ (doubleDualCat k C M) ≅ (canonicalActionFunctor k C M).obj (𝟙_ C) :=
  letI := evaluationAction k C M
  ModuleEnd.isoMk (NatIso.ofComponents (fun m => (λₗ m).symm) (fun {m m'} g => by
      change g ≫ (λₗ m').inv = (λₗ m).inv ≫ 𝟙_ C ⊴ₗ g
      simp))
    (fun F m => by
      change 𝟙 (F.toFunctor.obj m) ≫ F.toFunctor.map (λₗ m).inv =
        (λₗ (F.toFunctor.obj m)).inv ≫ μₗ F.toFunctor (𝟙_ C) m
      rw [Category.id_comp, μₗ_unitality_inv])

/-- The monoidal structure of `RefAgreement.canonicalActionFunctor`: `X ⊙ₗ (Y ⊙ₗ -) ≅ (X ⊗ Y) ⊙ₗ -`
is the inverse associativity constraint of the action and `𝟙 ≅ 𝟙_ C ⊙ₗ -` is its inverse unit
constraint. -/
instance canonicalActionFunctorMonoidal : (canonicalActionFunctor k C M).Monoidal :=
  letI := evaluationAction k C M
  Functor.CoreMonoidal.toMonoidal
    { εIso := canonicalUnitIso k C M
      μIso := canonicalTensorIso k C M
      μIso_hom_natural_left := fun {X Y} f Z => ModuleEnd.hom_ext fun m => by
        change f ⊵ₗ (Z ⊙ₗ m) ≫ (αₗ Y Z m).inv = (αₗ X Z m).inv ≫ (f ▷ Z) ⊵ₗ m
        simp
      μIso_hom_natural_right := fun {X Y} Z f => ModuleEnd.hom_ext fun m => by
        change Z ⊴ₗ (f ⊵ₗ m) ≫ (αₗ Z Y m).inv = (αₗ Z X m).inv ≫ (Z ◁ f) ⊵ₗ m
        simp
      associativity := fun X Y Z => ModuleEnd.hom_ext fun m => by
        change (αₗ X Y (Z ⊙ₗ m)).inv ≫ (αₗ (X ⊗ Y) Z m).inv ≫ (α_ X Y Z).hom ⊵ₗ m =
          𝟙 _ ≫ X ⊴ₗ (αₗ Y Z m).inv ≫ (αₗ X (Y ⊗ Z) m).inv
        rw [Iso.inv_comp_eq, Iso.inv_comp_eq,
          ← cancel_mono ((αₗ X (Y ⊗ Z) m).hom ≫ X ⊴ₗ (αₗ Y Z m).hom)]
        simp [← actionHomRight_comp]
      left_unitality := fun X => ModuleEnd.hom_ext fun m => by
        change 𝟙 (X ⊙ₗ m) = (λₗ (X ⊙ₗ m)).inv ≫ (αₗ (𝟙_ C) X m).inv ≫ (λ_ X).hom ⊵ₗ m
        simp
      right_unitality := fun X => ModuleEnd.hom_ext fun m => by
        change 𝟙 (X ⊙ₗ m) = X ⊴ₗ (λₗ m).inv ≫ (αₗ X (𝟙_ C) m).inv ≫ (ρ_ X).hom ⊵ₗ m
        simp }

/-- The canonical tensor functor `can : C ⥤ (C*_M)*_M`, a functor together with its monoidal
structure. It sends `X` to the functor `X ⊙ₗ -` on `M`, whose module structure over `C*_M` is, at
`F` and `m`, the constraint `F (X ⊙ₗ m) ≅ X ⊙ₗ F m` of `F`, and a morphism `f` to the natural
transformation with components `f ⊵ₗ m`. Its comparisons `X ⊙ₗ (Y ⊙ₗ -) ≅ (X ⊗ Y) ⊙ₗ -` and
`𝟙 ≅ 𝟙_ C ⊙ₗ -` are the inverse constraints of the action.

Convention: the data are the functor and its monoidal structure; it is linear for every `M` (proved as a property), exact and faithful under the double dual theorem's hypotheses; `C` is multitensor, so `X ⊙ₗ -` is right exact; `M` is any linear category with a bilinear action, not assumed exact or faithful.

See more: egno-tensor-categories p.173 -/
def canonicalFunctor : Σ F : C ⥤ doubleDualCat k C M, F.Monoidal :=
  ⟨canonicalActionFunctor k C M, canonicalActionFunctorMonoidal k C M⟩

/-- The canonical functor is monoidal, with the structure it carries. -/
instance monoidalCanonicalFunctor : (canonicalFunctor k C M).1.Monoidal :=
  (canonicalFunctor k C M).2

end RefAgreement
