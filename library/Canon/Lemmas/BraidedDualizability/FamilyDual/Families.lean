/-
Families of vector spaces indexed by a type, as a tensor category in the presentable setting.
-/
import Canon.Lemmas.PrTensor.Family
import Canon.Lemmas.PrTensor.FamilyTensor
import Canon.Lemmas.PrTensor.DeligneKellyGenerators
import Canon.Lemmas.PrTensor.Tensor
import Canon.PrTensor.Cells
import Mathlib.CategoryTheory.Pi.Monoidal

/-!
# Families of vector spaces

For a type `S` in the universe of the field `k`, `BraidedDualizability.FamilyDual.Fam k S` is
the category of functions from `S` to vector spaces, a product of copies of `Vect`. Its tensor
product is pointwise, so that restriction along a map of index types is strictly monoidal.

* `FamilyDual.Fam k S`, `FamilyDual.famTens k S`: the category and the tensor category.
* `FamilyDual.isCocontinuousLinear_of_eval`: a functor into families is cocontinuous linear
  when all its components are.
-/

namespace BraidedDualizability.FamilyDual

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

universe u

/-- The families of vector spaces indexed by `S`. -/
abbrev Fam (k : Type u) [Field k] (S : Type u) : Type (u + 1) :=
  S → ModuleCat.{u} k

variable {k : Type u} [Field k] {S T : Type u}

/-- The pointwise sum of morphisms of families; an instance where it is needed. -/
@[instance_reducible]
noncomputable def famPreadditive (k : Type u) [Field k] (S : Type u) :
    Preadditive (Fam k S) where
  homGroup _ _ := Pi.addCommGroup
  add_comp _ _ _ f f' g := funext fun s => Preadditive.add_comp _ _ _ (f s) (f' s) (g s)
  comp_add _ _ _ f g g' := funext fun s => Preadditive.comp_add _ _ _ (f s) (g s) (g' s)

attribute [local instance] famPreadditive

/-- The pointwise multiples of morphisms of families; an instance where it is needed. -/
@[instance_reducible]
noncomputable def famLinear (k : Type u) [Field k] (S : Type u) : Linear k (Fam k S) where
  homModule _ _ := Pi.module _ _ _
  smul_comp _ _ _ r f g := funext fun s => Linear.smul_comp _ _ _ r (f s) (g s)
  comp_smul _ _ _ f r g := funext fun s => Linear.comp_smul _ _ _ (f s) r (g s)

attribute [local instance] famLinear

/-- An isomorphism of families from isomorphisms in every degree. -/
abbrev isoMk {X Y : Fam k S} (e : ∀ s, X s ≅ Y s) : X ≅ Y :=
  Pi.isoMk e

/-- The member of a given degree. -/
abbrev eval (s : S) : Fam k S ⥤ ModuleCat.{u} k :=
  Pi.eval (fun _ : S => ModuleCat.{u} k) s

instance eval_additive (s : S) : (eval (k := k) s).Additive where
  map_add {_ _ _ _} := rfl

instance eval_linear (s : S) : (eval (k := k) s).Linear k where
  map_smul _ _ := rfl

/-- Restriction of families along a map of index types. -/
abbrev pullback (f : S → T) : Fam k T ⥤ Fam k S :=
  Functor.pi' fun s => eval (f s)

variable (k S) in
/-- The families as the functors on the discrete category. -/
def toFunctors : Fam k S ≌ (Discrete S ⥤ ModuleCat.{u} k) :=
  piEquivalenceFunctorDiscrete S (ModuleCat.{u} k)

instance toFunctors_additive : (toFunctors k S).functor.Additive where
  map_add {_ _ _ _} := rfl

instance toFunctors_linear : (toFunctors k S).functor.Linear k where
  map_smul _ _ := rfl

instance isLocallyPresentable_fam : IsLocallyPresentable.{u} (Fam k S) := by
  have := (isPrTensor_moduleCat k).locallyPresentable
  have := PrTensorLemmas.isLocallyPresentable_discrete_functor S (ModuleCat.{u} k)
  exact (toFunctors k S).symm.isLocallyPresentable

instance preservesColimits_eval (s : S) :
    PreservesColimitsOfSize.{u, u} (eval (k := k) s) :=
  preservesColimits_of_natIso
    (NatIso.ofComponents (fun _ => Iso.refl _) :
      (toFunctors k S).functor ⋙ (evaluation _ _).obj ⟨s⟩ ≅ eval s)

/-- The evaluations are cocontinuous linear. -/
theorem isCocontinuousLinear_eval (s : S) : IsCocontinuousLinear k (eval (k := k) s) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]

/-- A functor into families is cocontinuous linear when each component is. -/
theorem isCocontinuousLinear_of_eval {F : M ⥤ Fam k S}
    (h : ∀ s, IsCocontinuousLinear k (F ⋙ eval s)) : IsCocontinuousLinear k F := by
  refine ⟨⟨fun {X Y f g} => funext fun s => ?_⟩, ⟨fun {X Y} f r => funext fun s => ?_⟩, ?_⟩
  · have := (h s).1
    exact (F ⋙ eval s).map_add
  · have := (h s).1
    have := (h s).2.1
    exact (F ⋙ eval s).map_smul r f
  · have : PreservesColimitsOfSize.{u, u} (F ⋙ (toFunctors k S).functor) := by
      refine preservesColimits_of_evaluation _ fun s => ?_
      have := (h s.as).2.2
      exact preservesColimits_of_natIso
        (NatIso.ofComponents (fun _ => Iso.refl _) :
          F ⋙ eval s.as ≅ (F ⋙ (toFunctors k S).functor) ⋙ (evaluation _ _).obj s)
    exact preservesColimits_of_natIso
      (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F (toFunctors k S).unitIso.symm ≪≫
        F.rightUnitor : (F ⋙ (toFunctors k S).functor) ⋙ (toFunctors k S).inverse ≅ F)

/-- A functor given by its components is cocontinuous linear when they are. -/
theorem isCocontinuousLinear_pi' {G : S → M ⥤ ModuleCat.{u} k}
    (h : ∀ s, IsCocontinuousLinear k (G s)) : IsCocontinuousLinear k (Functor.pi' G) :=
  isCocontinuousLinear_of_eval fun s =>
    (h s).of_iso (NatIso.ofComponents (fun _ => Iso.refl _))

/-- Restriction along a map of index types is cocontinuous linear. -/
theorem isCocontinuousLinear_pullback (f : S → T) :
    IsCocontinuousLinear k (pullback (k := k) f) :=
  isCocontinuousLinear_pi' fun s => isCocontinuousLinear_eval (f s)

/-- Tensoring a cocontinuous linear functor on the left with a fixed vector space. -/
theorem isCocontinuousLinear_comp_tensorLeft {F : M ⥤ ModuleCat.{u} k}
    (hF : IsCocontinuousLinear k F) (V : ModuleCat.{u} k) :
    IsCocontinuousLinear k (F ⋙ tensorLeft V) :=
  hF.comp k ⟨inferInstance, inferInstance, inferInstance⟩

/-- Tensoring a cocontinuous linear functor on the right with a fixed vector space. -/
theorem isCocontinuousLinear_comp_tensorRight {F : M ⥤ ModuleCat.{u} k}
    (hF : IsCocontinuousLinear k F) (V : ModuleCat.{u} k) :
    IsCocontinuousLinear k (F ⋙ tensorRight V) :=
  hF.comp k ⟨inferInstance, inferInstance,
    (isPrTensor_moduleCat k).preservesColimits_tensorRight V⟩

/-- The pointwise tensor product is additive in each variable. -/
theorem monoidalPreadditive_fam : MonoidalPreadditive (Fam k S) :=
  ⟨fun {X Y Z} => funext fun s =>
      MonoidalPreadditive.whiskerLeft_zero (X := X s) (Y := Y s) (Z := Z s),
    fun {X Y Z} => funext fun s =>
      MonoidalPreadditive.zero_whiskerRight (X := X s) (Y := Y s) (Z := Z s),
    fun {X _ _} f g => funext fun s =>
      MonoidalPreadditive.whiskerLeft_add (X := X s) (f s) (g s),
    fun {X _ _} f g => funext fun s =>
      MonoidalPreadditive.add_whiskerRight (X := X s) (f s) (g s)⟩

/-- The families of vector spaces form a tensor category in the presentable setting. -/
theorem isPrTensor_fam : IsPrTensor k (Fam k S) where
  locallyPresentable := inferInstance
  monoidalPreadditiveB := monoidalPreadditive_fam
  monoidalLinear :=
    have := monoidalPreadditive_fam (k := k) (S := S)
    ⟨fun X {Y Z} r f => funext fun s => MonoidalLinear.whiskerLeft_smul (X s) r (f s),
      fun r {Y Z} f X => funext fun s => MonoidalLinear.smul_whiskerRight r (f s) (X s)⟩
  preservesColimits_tensorLeft X := (isCocontinuousLinear_of_eval fun s =>
    (isCocontinuousLinear_comp_tensorLeft (isCocontinuousLinear_eval s) (X s)).of_iso
      (G := tensorLeft X ⋙ eval s) (NatIso.ofComponents (fun _ => Iso.refl _))).2.2
  preservesColimits_tensorRight X := (isCocontinuousLinear_of_eval fun s =>
    (isCocontinuousLinear_comp_tensorRight (isCocontinuousLinear_eval s) (X s)).of_iso
      (G := tensorRight X ⋙ eval s) (NatIso.ofComponents (fun _ => Iso.refl _))).2.2

variable (k S) in
/-- The tensor category of families of vector spaces indexed by `S`. -/
noncomputable def famTens : TensCat k where
  carrier := Fam k S
  isPrTensor := isPrTensor_fam

end BraidedDualizability.FamilyDual
