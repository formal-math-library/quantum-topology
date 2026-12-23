import Canon.AlgebraicTopology.FactorizationHomology.QuantumModule
import Canon.Lemmas.PrTensor.LinearFunctorExamples
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.LinearAlgebra.Basis.VectorSpace

universe w v u t

namespace CategoryTheory

open Opposite Limits MonoidalCategory MonObj ComonObj

attribute [local instance] Cardinal.fact_isRegular_aleph0

namespace QuantumModuleSanity

/-- A cocone over a diagram of zero objects whose point is zero is a colimit. -/
noncomputable def isColimitOfIsZero {C : Type u} [Category.{v} C] {J : Type*} [Category J]
    {K : J ⥤ C} (c : Cocone K) (hK : ∀ j, IsZero (K.obj j)) (hc : IsZero c.pt) : IsColimit c where
  desc s := hc.to_ s.pt
  fac _ j := (hK j).eq_of_src _ _
  uniq _ _ _ := hc.eq_of_src _ _

/-- A functor all of whose values are zero preserves all colimits. -/
lemma preservesColimitsOfSize_of_isZero {C : Type u} [Category.{v} C] {D : Type*} [Category D]
    (G : C ⥤ D) (h : ∀ X, IsZero (G.obj X)) : PreservesColimitsOfSize.{t, t} G := by
  constructor; intro J _; constructor; intro K; constructor; intro c _
  exact ⟨isColimitOfIsZero _ (fun _ => h _) (h _)⟩

/-- A functor to types all of whose values are singletons preserves connected colimits. -/
lemma preservesColimitsOfShape_of_unique {C : Type u} [Category.{v} C] (G : C ⥤ Type t)
    (hG : ∀ X, Unique (G.obj X)) (J : Type*) [Category J] [IsConnected J] :
    PreservesColimitsOfShape J G := by
  have : PreservesColimitsOfShape J ((Functor.const C).obj PUnit.{t + 1}) := by
    constructor; intro K; constructor; intro c _
    exact ⟨isColimitConstCocone J PUnit.{t + 1}⟩
  exact preservesColimitsOfShape_of_natIso (NatIso.ofComponents
    (G := G) (F := (Functor.const C).obj PUnit.{t + 1})
    (fun X => (@Equiv.ofUnique PUnit.{t + 1} (G.obj X) _ (hG X)).toIso)
    (by intro _ Y _; ext; exact (hG Y).uniq _ |>.trans ((hG Y).uniq _).symm))

/-- A category with an object, all of whose objects are zero, is locally finitely
presentable. -/
lemma isLocallyFinitelyPresentable_of_isZero (C : Type u) [Category.{v} C] (Z : C)
    (h : ∀ X : C, IsZero X) : IsLocallyFinitelyPresentable.{v} C := by
  have : HasColimitsOfSize.{v, v} C := ⟨fun J _ => ⟨fun K => HasColimit.mk
    { cocone := ⟨Z, { app := fun j => (h _).to_ Z, naturality := fun _ _ _ =>
        (h _).eq_of_src _ _ }⟩
      isColimit := isColimitOfIsZero _ (fun _ => h _) (h Z) }⟩⟩
  have hZ : IsCardinalPresentable Z Cardinal.aleph0.{v} := ⟨fun J _ hJ =>
    have := (isCardinalFiltered_aleph0_iff J).1 hJ
    have := IsFiltered.isConnected J
    preservesColimitsOfShape_of_unique _ (fun Y => ((h Z).unique_to Y).some) J⟩
  have : ObjectProperty.EssentiallySmall.{v} (ObjectProperty.singleton Z) :=
    ⟨_, inferInstance, (ObjectProperty.singleton Z).le_isoClosure⟩
  have hP : (ObjectProperty.singleton Z).IsCardinalFilteredGenerator Cardinal.aleph0.{v} :=
    { le_isCardinalPresentable := by rintro _ ⟨⟩; exact hZ
      exists_colimitsOfShape := fun X => ⟨Discrete PUnit.{v + 1}, inferInstance,
        (isCardinalFiltered_aleph0_iff _).2 inferInstance,
        ⟨{ diag := (Functor.const _).obj Z
           ι := { app := fun _ => (h Z).to_ X, naturality := fun _ _ _ =>
             (h Z).eq_of_src _ _ }
           isColimit := isColimitOfIsZero _ (fun _ => h Z) (h X)
           prop_diag_obj := fun _ => ⟨()⟩ }⟩⟩ }
  have := hP.hasCardinalFilteredGenerator
  exact { }

/-- The category with one object and one morphism. -/
def ZeroCat.{a, b} : Type a := ULift.{a} (PLift (PUnit.{b + 1} = PUnit.{b + 1}))

namespace ZeroCat

instance : Inhabited ZeroCat.{u, v} := ⟨⟨⟨rfl⟩⟩⟩

instance : Category.{v} ZeroCat.{u, v} where
  Hom _ _ := PUnit.{v + 1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance : Preadditive ZeroCat.{u, v} where
  homGroup _ _ := inferInstanceAs (AddCommGroup PUnit)
  add_comp _ _ _ _ _ _ := rfl
  comp_add _ _ _ _ _ _ := rfl

instance (k : Type w) [CommRing k] : Linear k ZeroCat.{u, v} where
  homModule _ _ := inferInstanceAs (Module k PUnit)
  smul_comp _ _ _ _ _ _ := rfl
  comp_smul _ _ _ _ _ _ := rfl

/-- Every object of `ZeroCat` is zero. -/
lemma isZero (X : ZeroCat.{u, v}) : IsZero X :=
  ⟨fun _ => ⟨inferInstanceAs (Unique PUnit)⟩, fun _ => ⟨inferInstanceAs (Unique PUnit)⟩⟩

end ZeroCat

end QuantumModuleSanity

open QuantumModuleSanity

namespace Pr

variable {k : Type w} [CommRing k]

variable (k) in
/-- The zero object of `LFP_k`, the `k`-linear category with one object and one
morphism. -/
def zeroLFP : Pr.{w, v, u} k where
  carrier := ZeroCat.{u, v}
  isLocallyPresentable := { exists_cardinal := ⟨_, Cardinal.fact_isRegular_aleph0,
    isLocallyFinitelyPresentable_of_isZero _ default ZeroCat.isZero⟩ }

instance : IsLocallyFinitelyPresentable.{v} (zeroLFP.{w, v, u} k) :=
  isLocallyFinitelyPresentable_of_isZero _ (default : ZeroCat.{u, v}) ZeroCat.isZero

/-- Every functor into `zeroLFP k` is additive, `k`-linear and cocontinuous. -/
lemma toZeroLFP {A : Pr.{w, v, u} k} (G : A ⥤ zeroLFP.{w, v, u} k) :
    ∃ _ : G.Additive, G.Linear k ∧ PreservesColimitsOfSize.{v, v} G :=
  ⟨⟨fun {_ _ _ _} => rfl⟩, ⟨fun {_ _} _ _ => rfl⟩,
    preservesColimitsOfSize_of_isZero _ fun _ => ZeroCat.isZero _⟩

variable {C D : Pr.{w, v, u} k} [IsLocallyFinitelyPresentable.{v} C]
  [IsLocallyFinitelyPresentable.{v} D]

/-- A 2-morphism out of a Kelly–Deligne tensor product whose restriction along the universal
functor is invertible is invertible (`precomp ι E` is conservative): the inverse of the
restriction comes from a 2-morphism, by fullness, which is inverse to the given one, by
faithfulness.

Catalogue: qt-def-kelly-deligne-tensor-product-of-locally-presentable-categori. -/
theorem KellyDeligneTensor.isIso_of_isIso_precomp_map (T : KellyDeligneTensor C D)
    (E : Pr.{w, v, u} k) [IsLocallyFinitelyPresentable.{v} E] {F G : T.pt ⟶ E} (θ : F ⟶ G)
    [IsIso ((precomp T.ι E).map θ)] : IsIso θ := by
  have := T.full E
  have := T.faithful E
  exact isIso_of_fully_faithful (precomp T.ι E) θ

/-- The tensor product is again locally finitely presentable: it has a small family of
`ℵ₀`-presentable objects of which every object is an `ℵ₀`-filtered colimit.

Catalogue: qt-def-kelly-deligne-tensor-product-of-locally-presentable-categori. -/
theorem KellyDeligneTensor.exists_filteredGenerator (T : KellyDeligneTensor C D) :
    ∃ P : ObjectProperty T.pt, P.IsCardinalFilteredGenerator Cardinal.aleph0.{v} := by
  obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_generator T.pt Cardinal.aleph0.{v}
  exact ⟨P, hP⟩

/-- Every value of a 1-morphism out of `zeroLFP k` is a zero object. -/
lemma isZero_obj_of_zeroLFP {E : Pr.{w, v, u} k} (F : zeroLFP.{w, v, u} k ⟶ E)
    (X : zeroLFP.{w, v, u} k) : IsZero (F.functor.obj X) :=
  F.functor.map_isZero (ZeroCat.isZero X)

/-- The zero category with the constant functor, as a Kelly–Deligne tensor product
`0 ⊠ D` (degenerate case). -/
noncomputable def KellyDeligneTensor.zeroLeft (D : Pr.{w, v, u} k)
    [IsLocallyFinitelyPresentable.{v} D] : KellyDeligneTensor (zeroLFP k) D where
  pt := zeroLFP k
  ι := (Functor.const (zeroLFP.{w, v, u} k)).obj
    ((Functor.const D).obj (default : ZeroCat.{u, v}))
  isBilinearCocontinuous := ⟨fun _ => toZeroLFP _, fun _ => toZeroLFP _⟩
  full := fun E _ => ⟨fun {F G} _ => ⟨(show F.functor ⟶ G.functor from
    { app := fun X => (isZero_obj_of_zeroLFP F X).to_ _
      naturality := fun _ _ _ => (isZero_obj_of_zeroLFP F _).eq_of_src _ _ }),
    NatTrans.ext (funext fun X => NatTrans.ext (funext fun Y =>
      (isZero_obj_of_zeroLFP F _).eq_of_src _ _))⟩⟩
  faithful := fun E _ => ⟨fun {F G} a b _ => NatTrans.ext
    (funext fun X => (isZero_obj_of_zeroLFP F X).eq_of_src _ _)⟩
  exists_iso := fun E _ G hG => by
    obtain ⟨-, h₂⟩ := hG
    obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} D
    obtain ⟨_, _, _⟩ := h₂ (colimit (Functor.empty.{v} D))
    refine ⟨{ functor := G.flip.obj (colimit (Functor.empty.{v} D)) }, ⟨IsZero.iso ?_ ?_⟩⟩
    · exact Functor.isZero _ fun X => Functor.isZero _ fun Y =>
        (G.flip.obj _).map_isZero (ZeroCat.isZero _)
    · exact Functor.isZero _ fun X => Functor.isZero _ fun Y => by
        obtain ⟨_, _, _⟩ := h₂ Y
        exact (G.flip.obj Y).map_isZero (ZeroCat.isZero X)

/-- The zero category with the constant functor is a Kelly–Deligne tensor product `0 ⊠ D` for
every `D ∈ LFP_k` (degenerate case). Would fail if the fields were jointly unsatisfiable, or if a
bilinear cocontinuous functor out of `0 × D` were not forced to vanish.

Catalogue: qt-def-kelly-deligne-tensor-product-of-locally-presentable-categori. -/
theorem KellyDeligneTensor.exists_zero_left (D : Pr.{w, v, u} k)
    [IsLocallyFinitelyPresentable.{v} D] :
    ∃ T : KellyDeligneTensor (zeroLFP k) D, T.pt = zeroLFP k := by
  refine ⟨{ pt := zeroLFP k
            ι := (Functor.const (zeroLFP.{w, v, u} k)).obj
              ((Functor.const D).obj (default : ZeroCat.{u, v}))
            isBilinearCocontinuous := ⟨fun _ => toZeroLFP _, fun _ => toZeroLFP _⟩
            full := fun E _ => ⟨fun {F G} _ => ⟨(show F.functor ⟶ G.functor from
              { app := fun X => (isZero_obj_of_zeroLFP F X).to_ _
                naturality := fun _ _ _ => (isZero_obj_of_zeroLFP F _).eq_of_src _ _ }),
              NatTrans.ext (funext fun X => NatTrans.ext (funext fun Y =>
                (isZero_obj_of_zeroLFP F _).eq_of_src _ _))⟩⟩
            faithful := fun E _ => ⟨fun {F G} a b _ => NatTrans.ext
              (funext fun X => (isZero_obj_of_zeroLFP F X).eq_of_src _ _)⟩
            exists_iso := fun E _ G hG => ?_ }, rfl⟩
  obtain ⟨-, h₂⟩ := hG
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} D
  obtain ⟨_, _, _⟩ := h₂ (colimit (Functor.empty.{v} D))
  refine ⟨{ functor := G.flip.obj (colimit (Functor.empty.{v} D)) }, ⟨IsZero.iso ?_ ?_⟩⟩
  · exact Functor.isZero _ fun X => Functor.isZero _ fun Y =>
      (G.flip.obj _).map_isZero (ZeroCat.isZero _)
  · exact Functor.isZero _ fun X => Functor.isZero _ fun Y => by
      obtain ⟨_, _, _⟩ := h₂ Y
      exact (G.flip.obj Y).map_isZero (ZeroCat.isZero X)

/-- The zero category with the constant functor is a Kelly–Deligne tensor product `C ⊠ 0` for
every `C ∈ LFP_k` (degenerate case, second variable). Would fail if the fields were jointly
unsatisfiable, if a functor out of `C × 0` linear and cocontinuous in the first variable only were
not forced to vanish (the flip half of `IsBilinearCocontinuous` dropped), or if `exists_iso` were
demanded for every functor `C ⥤ 0 ⥤ E`, a constant one at a nonzero object included.

Catalogue: qt-def-kelly-deligne-tensor-product-of-locally-presentable-categori. -/
theorem KellyDeligneTensor.exists_zero_right (C : Pr.{w, v, u} k)
    [IsLocallyFinitelyPresentable.{v} C] :
    ∃ T : KellyDeligneTensor C (zeroLFP k), T.pt = zeroLFP k := by
  refine ⟨{ pt := zeroLFP k
            ι := (Functor.const C).obj
              ((Functor.const (zeroLFP.{w, v, u} k)).obj (default : ZeroCat.{u, v}))
            isBilinearCocontinuous := ⟨fun _ => toZeroLFP _, fun _ => toZeroLFP _⟩
            full := fun E _ => ⟨fun {F G} _ => ⟨(show F.functor ⟶ G.functor from
              { app := fun X => (isZero_obj_of_zeroLFP F X).to_ _
                naturality := fun _ _ _ => (isZero_obj_of_zeroLFP F _).eq_of_src _ _ }),
              NatTrans.ext (funext fun X => NatTrans.ext (funext fun Y =>
                (isZero_obj_of_zeroLFP F _).eq_of_src _ _))⟩⟩
            faithful := fun E _ => ⟨fun {F G} a b _ => NatTrans.ext
              (funext fun X => (isZero_obj_of_zeroLFP F X).eq_of_src _ _)⟩
            exists_iso := fun E _ G hG => ?_ }, rfl⟩
  obtain ⟨h₁, -⟩ := hG
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} C
  obtain ⟨_, _, _⟩ := h₁ (colimit (Functor.empty.{v} C))
  refine ⟨{ functor := G.obj (colimit (Functor.empty.{v} C)) }, ⟨IsZero.iso ?_ ?_⟩⟩
  · exact Functor.isZero _ fun X => Functor.isZero _ fun Y =>
      (G.obj _).map_isZero (ZeroCat.isZero _)
  · exact Functor.isZero _ fun X => Functor.isZero _ fun Y => by
      obtain ⟨_, _, _⟩ := h₁ X
      exact (G.obj X).map_isZero (ZeroCat.isZero Y)

/-- Degenerate example: `0 ⊠ 0 = 0` in `LFP_ℤ`, the zero category with the constant functor.
This is not one of the standard examples (Cooke's Definition 3.7 gives none). -/
noncomputable def KellyDeligneTensor.zeroZero :
    KellyDeligneTensor (zeroLFP.{0, 0, 0} ℤ) (zeroLFP.{0, 0, 0} ℤ) :=
  KellyDeligneTensor.zeroLeft _

end Pr

section Frobenius

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- An S¹-equivariant symmetric Frobenius object is symmetric: `β ≫ μ ≫ ε = μ ≫ ε`. Would fail if
the cyclic bar construction coequalized `μ` with itself (`X ⊗_{X ⊗ X} X`, the reversed algebra
`Xʳᵉᵛ` replaced by `X`), or if `ε` were not required to factor through it.

Catalogue: qt-def-s-equivariant-symmetric-frobenius-algebra-variant-notion. -/
theorem IsCircleEquivariantSymmetricFrobeniusObj.isSymmetricFrobeniusObj (X : C)
    [FrobeniusObj X] (h : IsCircleEquivariantSymmetricFrobeniusObj X) :
    IsSymmetricFrobeniusObj X := by
  obtain ⟨c, -, t, ht⟩ := h
  have hc := c.condition
  refine ⟨?_⟩
  calc (β_ X X).hom ≫ μ[X] ≫ ε[X] = ((β_ X X).hom ≫ μ[X]) ≫ c.π ≫ t := by
        rw [ht, Category.assoc]
    _ = (μ[X] ≫ c.π) ≫ t := by rw [← Category.assoc, ← hc]
    _ = μ[X] ≫ ε[X] := by rw [Category.assoc, ht]

/-- Conversely, a symmetric Frobenius object whose cyclic bar construction exists is
S¹-equivariant symmetric: the trace is the map out of the coequalizer induced by `ε`. Would fail if
the trace were also required to be invertible, or to factor through a construction not
coequalizing the symmetric pairing.

Catalogue: qt-def-s-equivariant-symmetric-frobenius-algebra-variant-notion. -/
theorem isCircleEquivariantSymmetricFrobeniusObj_of_isSymmetric (X : C) [FrobeniusObj X]
    [IsSymmetricFrobeniusObj X] [HasCoequalizer μ[X] ((β_ X X).hom ≫ μ[X])] :
    IsCircleEquivariantSymmetricFrobeniusObj X := by
  refine ⟨_, coequalizerIsCoequalizer _ _, coequalizer.desc ε[X] ?_, ?_⟩
  · rw [Category.assoc, IsSymmetricFrobeniusObj.braiding_mul_counit X]
  · exact coequalizer.π_desc _ _

/-- The unit object `(𝟙, λ, 𝟙, λ⁻¹, 𝟙)` is an S¹-equivariant symmetric Frobenius object in every
symmetric monoidal category (degenerate case): `μ = β ≫ μ`, so its cyclic bar construction is
`𝟙` itself and the trace is `ε = 𝟙`. Would fail if the cyclic bar construction were required to
be anything but this coequalizer, or the trace were not the counit.

Catalogue: qt-def-s-equivariant-symmetric-frobenius-algebra-variant-notion. -/
theorem isCircleEquivariantSymmetricFrobeniusObj_unit :
    letI := FrobeniusObj.instTensorUnit (C := C)
    IsCircleEquivariantSymmetricFrobeniusObj (𝟙_ C) := by
  let _ := FrobeniusObj.instTensorUnit (C := C)
  have hμ : (β_ (𝟙_ C) (𝟙_ C)).hom ≫ μ[𝟙_ C] = μ[𝟙_ C] := IsCommMonObj.mul_comm (𝟙_ C)
  refine ⟨Cofork.ofπ (𝟙 (𝟙_ C)) (by rw [hμ]), Cofork.IsColimit.mk _ (fun s => s.π)
    (fun s => Category.id_comp _) (fun s m hm => ?_), ε[𝟙_ C], Category.id_comp _⟩
  rw [← hm]
  exact (Category.id_comp m).symm

end Frobenius

namespace QuantumModuleSanity.VectWitness

open Cardinal Module

section Presentable

/-- `Hom(ℚ, -)` is the forgetful functor of `ModuleCat ℚ`. -/
def coyonedaSelfIsoForget :
    coyoneda.obj (op (ModuleCat.of ℚ ℚ)) ≅ forget (ModuleCat.{0} ℚ) :=
  NatIso.ofComponents fun M => Equiv.toIso
    { toFun := fun f => f.hom 1
      invFun := fun x => ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ M x)
      left_inv := fun f => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext_ring
        simp
      right_inv := fun x => by simp }

/-- `ℚ` is a finitely presentable object of `ModuleCat ℚ`. -/
theorem isFinitelyPresentable_self : IsFinitelyPresentable.{0} (ModuleCat.of ℚ ℚ) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  exact ⟨fun J _ _ => preservesColimitsOfShape_of_natIso coyonedaSelfIsoForget.symm⟩

/-- `ℚ` is a strong generator of `ModuleCat ℚ`. -/
theorem isStrongGenerator_self :
    (ObjectProperty.ofObj fun _ : Unit => ModuleCat.of ℚ ℚ).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  refine ⟨fun X Y f g h => ?_, fun X Y i _ hi => ?_⟩
  · apply ModuleCat.hom_ext
    apply LinearMap.ext fun x => ?_
    have := h _ ⟨()⟩ (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ X x))
    simpa using congrArg (fun φ => φ.hom 1) this
  · have hinj : Function.Injective i.hom := (ModuleCat.mono_iff_injective i).1 inferInstance
    have hsurj : Function.Surjective i.hom := fun y => by
      obtain ⟨f, hf⟩ := hi _ ⟨()⟩ (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ Y y))
      exact ⟨f.hom 1, by simpa using congrArg (fun φ => φ.hom 1) hf⟩
    exact (ConcreteCategory.isIso_iff_bijective i).2 ⟨hinj, hsurj⟩

/-- `Vect_ℚ` is locally finitely presentable. -/
theorem isLocallyFinitelyPresentable_vect : IsLocallyFinitelyPresentable.{0} (ModuleCat.{0} ℚ) := by
  rw [IsLocallyFinitelyPresentable, IsCardinalLocallyPresentable.iff_exists_isStrongGenerator]
  refine ⟨_, inferInstance, isStrongGenerator_self, ?_⟩
  rintro _ ⟨⟨⟩⟩
  exact isFinitelyPresentable_self

/-- `Vect_ℚ` is locally presentable. -/
theorem isLocallyPresentable_vect : IsLocallyPresentable.{0} (ModuleCat.{0} ℚ) :=
  ⟨ℵ₀, inferInstance, isLocallyFinitelyPresentable_vect⟩

end Presentable

/-- `Vect_ℚ` as an object of `Pr ℚ`. -/
noncomputable def vectPr : Pr.{0, 0, 1} ℚ :=
  @Pr.mk _ _ (ModuleCat.{0} ℚ) _ _ _ isLocallyPresentable_vect

/-- `vectPr` is locally finitely presentable. -/
instance : IsLocallyFinitelyPresentable.{0} vectPr := isLocallyFinitelyPresentable_vect

/-- The monoidal structure of `vectPr`, that of `ModuleCat ℚ`. -/
noncomputable instance : MonoidalCategory vectPr := inferInstanceAs (MonoidalCategory (ModuleCat ℚ))

section EilenbergWatts

/-- The morphism `ℚ ⟶ X`, `1 ↦ x`. -/
noncomputable def elt {X : ModuleCat.{0} ℚ} (x : X) : 𝟙_ (ModuleCat.{0} ℚ) ⟶ X :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ X x)

/-- `elt x ≫ f = elt (f x)`. -/
@[reassoc]
theorem elt_comp {X Y : ModuleCat.{0} ℚ} (x : X) (f : X ⟶ Y) : elt x ≫ f = elt (f x) := by
  ext : 1
  apply LinearMap.ext_ring
  simp [elt]

/-- `elt 1 = 𝟙 ℚ`. -/
theorem elt_one : elt (X := 𝟙_ (ModuleCat.{0} ℚ)) (1 : ℚ) = 𝟙 _ := by
  ext : 1
  apply LinearMap.ext_ring
  simp [elt]

/-- A basis of `X` exhibits `X` as a coproduct of copies of `ℚ`. -/
noncomputable def basisCofan (X : ModuleCat.{0} ℚ) :
    Cofan fun _ : Module.Free.ChooseBasisIndex ℚ X => 𝟙_ (ModuleCat.{0} ℚ) :=
  Cofan.mk X fun i => elt (Module.Free.chooseBasis ℚ X i)

/-- `basisCofan X` is a coproduct. -/
noncomputable def basisCofanIsColimit (X : ModuleCat.{0} ℚ) : IsColimit (basisCofan X) :=
  Cofan.IsColimit.mk _
    (fun s => ModuleCat.ofHom ((Module.Free.chooseBasis ℚ X).constr ℚ fun i => (s.inj i).hom 1))
    (fun s _ => by
      ext : 1
      apply LinearMap.ext_ring
      simp [basisCofan, elt])
    (fun s m hm => by
      refine ModuleCat.hom_ext (Eq.symm (Basis.constr_eq _ ℚ fun i => ?_))
      have h1 : ((basisCofan X).inj i ≫ m).hom 1 = m.hom (Module.Free.chooseBasis ℚ X i) := by
        change m.hom (LinearMap.toSpanSingleton ℚ X _ 1) = _
        simp
      exact (congrArg (fun φ => φ.hom (1 : ℚ)) (hm i)).symm.trans h1)

/-- `elt x` is the linear combination of the `elt` of the basis vectors. -/
theorem elt_eq_sum {X : ModuleCat.{0} ℚ} (x : X) :
    elt x = ∑ i ∈ ((Module.Free.chooseBasis ℚ X).repr x).support,
      (Module.Free.chooseBasis ℚ X).repr x i • elt (Module.Free.chooseBasis ℚ X i) := by
  ext : 1
  apply LinearMap.ext_ring
  have := (Module.Free.chooseBasis ℚ X).linearCombination_repr x
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at this
  simpa [elt] using this.symm

variable {E : Type u} [Category.{0} E]

/-- Morphisms out of `F X`, `F` cocontinuous, agreeing on every `F (elt x)` are equal. -/
theorem hom_ext_elt (F : ModuleCat.{0} ℚ ⥤ E) [PreservesColimitsOfSize.{0, 0} F]
    {X : ModuleCat.{0} ℚ} {Z : E} {g h : F.obj X ⟶ Z}
    (w : ∀ x : X, F.map (elt x) ≫ g = F.map (elt x) ≫ h) : g = h :=
  Cofan.IsColimit.hom_ext (isColimitCofanMkObjOfIsColimit F _ _ (basisCofanIsColimit X)) _ _
    fun _ => w _

/-- Natural transformations out of a functor `Vect_ℚ ⥤ Vect_ℚ ⥤ E` cocontinuous in each
variable are equal as soon as their components at `(ℚ, ℚ)` are. -/
theorem natTrans_ext₂ {H K : ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℚ ⥤ E}
    (hH₁ : PreservesColimitsOfSize.{0, 0} (H.obj (𝟙_ _)))
    (hH₂ : ∀ Y, PreservesColimitsOfSize.{0, 0} (H.flip.obj Y)) {α β : H ⟶ K}
    (h : (α.app (𝟙_ _)).app (𝟙_ _) = (β.app (𝟙_ _)).app (𝟙_ _)) : α = β := by
  have h₁ : α.app (𝟙_ _) = β.app (𝟙_ _) := by
    ext Y
    exact hom_ext_elt (H.obj (𝟙_ _)) fun y => by rw [NatTrans.naturality, NatTrans.naturality, h]
  ext X Y
  have := hH₂ Y
  exact hom_ext_elt (H.flip.obj Y) fun x => by
    simp only [Functor.flip_obj_map]
    rw [NatTrans.naturality_app, NatTrans.naturality_app, h₁]

variable [Preadditive E] [Linear ℚ E] (F G : ModuleCat.{0} ℚ ⥤ E) [F.Additive] [G.Additive]
  [PreservesColimitsOfSize.{0, 0} F]

/-- The extension of `e : F ℚ ⟶ G ℚ` to `F X ⟶ G X`, along a basis of `X`. -/
noncomputable def extendApp (e : F.obj (𝟙_ _) ⟶ G.obj (𝟙_ _)) (X : ModuleCat.{0} ℚ) :
    F.obj X ⟶ G.obj X :=
  Cofan.IsColimit.desc (isColimitCofanMkObjOfIsColimit F _ _ (basisCofanIsColimit X))
    fun i => e ≫ G.map (elt (Module.Free.chooseBasis ℚ X i))

/-- `extendApp e` restricts to `e` along every `elt x`. -/
@[reassoc]
theorem map_elt_extendApp (e : F.obj (𝟙_ _) ⟶ G.obj (𝟙_ _)) {X : ModuleCat.{0} ℚ} (x : X) :
    F.map (elt x) ≫ extendApp F G e X = e ≫ G.map (elt x) := by
  rw [elt_eq_sum x, F.map_sum, G.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Functor.map_smul, Linear.smul_comp, Linear.comp_smul]
  congr 1
  exact Cofan.IsColimit.fac (isColimitCofanMkObjOfIsColimit F _ _ (basisCofanIsColimit X)) _ i

/-- The natural transformation `F ⟶ G` extending `e : F ℚ ⟶ G ℚ` (Eilenberg–Watts). -/
noncomputable def extend (e : F.obj (𝟙_ _) ⟶ G.obj (𝟙_ _)) : F ⟶ G where
  app := extendApp F G e
  naturality X Y f := hom_ext_elt F fun x => by
    rw [← F.map_comp_assoc, elt_comp, map_elt_extendApp, map_elt_extendApp_assoc, ← G.map_comp,
      elt_comp]

/-- The component of `extend e` at `ℚ` is `e`. -/
theorem extend_app_unit (e : F.obj (𝟙_ _) ⟶ G.obj (𝟙_ _)) : (extend F G e).app (𝟙_ _) = e := by
  have := map_elt_extendApp F G e (X := 𝟙_ (ModuleCat.{0} ℚ)) (1 : ℚ)
  rwa [elt_one, F.map_id, G.map_id, Category.id_comp, Category.comp_id] at this

/-- `extend` composes. -/
theorem extend_comp [PreservesColimitsOfSize.{0, 0} G] (H : ModuleCat.{0} ℚ ⥤ E) [H.Additive]
    (e : F.obj (𝟙_ _) ⟶ G.obj (𝟙_ _))
    (e' : G.obj (𝟙_ _) ⟶ H.obj (𝟙_ _)) : extend F G e ≫ extend G H e' = extend F H (e ≫ e') := by
  ext X
  refine hom_ext_elt F fun x => ?_
  change F.map (elt x) ≫ extendApp F G e X ≫ extendApp G H e' X =
    F.map (elt x) ≫ extendApp F H (e ≫ e') X
  rw [map_elt_extendApp_assoc, map_elt_extendApp, map_elt_extendApp, Category.assoc]

/-- `extend` of the identity. -/
theorem extend_id : extend F F (𝟙 _) = 𝟙 F := by
  ext X
  refine hom_ext_elt F fun x => ?_
  change F.map (elt x) ≫ extendApp F F (𝟙 _) X = F.map (elt x) ≫ 𝟙 _
  rw [map_elt_extendApp, Category.id_comp, Category.comp_id]

/-- The natural isomorphism `F ≅ G` of cocontinuous functors out of `Vect_ℚ` extending
`e : F ℚ ≅ G ℚ` (Eilenberg–Watts). -/
noncomputable def extendIso [PreservesColimitsOfSize.{0, 0} G] (e : F.obj (𝟙_ _) ≅ G.obj (𝟙_ _)) :
    F ≅ G where
  hom := extend F G e.hom
  inv := extend G F e.inv
  hom_inv_id := by rw [extend_comp, e.hom_inv_id, extend_id]
  inv_hom_id := by rw [extend_comp, e.inv_hom_id, extend_id]

end EilenbergWatts

section Square

/-- `tensorRight Y` is cocontinuous on `Vect_ℚ`. -/
instance preservesColimits_tensorRight (Y : ModuleCat.{0} ℚ) :
    PreservesColimitsOfSize.{0, 0} (tensorRight Y) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight Y)

/-- `X ⊗ -` is cocontinuous on `vectPr`. -/
instance (X : vectPr) : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  (inferInstance : PreservesColimitsOfSize.{0, 0} (tensorLeft (show ModuleCat.{0} ℚ from X)))

/-- `- ⊗ Y` is cocontinuous on `vectPr`. -/
instance (Y : vectPr) : PreservesColimitsOfSize.{0, 0} (tensorRight Y) :=
  (inferInstance : PreservesColimitsOfSize.{0, 0} (tensorRight (show ModuleCat.{0} ℚ from Y)))

/-- `X ⊗ -` is additive on `vectPr`. -/
instance (X : vectPr) : (tensorLeft X).Additive :=
  (inferInstance : (tensorLeft (show ModuleCat.{0} ℚ from X)).Additive)

/-- `- ⊗ Y` is additive on `vectPr`. -/
instance (Y : vectPr) : (tensorRight Y).Additive :=
  (inferInstance : (tensorRight (show ModuleCat.{0} ℚ from Y)).Additive)

/-- `⊗ : Vect_ℚ × Vect_ℚ → Vect_ℚ` is linear and cocontinuous in each variable. -/
theorem isBilinearCocontinuous_tensor :
    Pr.IsBilinearCocontinuous ℚ (C := vectPr) (D := vectPr) (E := vectPr) (curriedTensor vectPr) :=
  ⟨fun X => ⟨(inferInstance : (tensorLeft (show ModuleCat.{0} ℚ from X)).Additive),
      (inferInstance : (tensorLeft (show ModuleCat.{0} ℚ from X)).Linear ℚ),
      (inferInstance : PreservesColimitsOfSize.{0, 0} (tensorLeft (show ModuleCat.{0} ℚ from X)))⟩,
    fun Y => ⟨(inferInstance : (tensorRight (show ModuleCat.{0} ℚ from Y)).Additive),
      (inferInstance : (tensorRight (show ModuleCat.{0} ℚ from Y)).Linear ℚ),
      (inferInstance :
        PreservesColimitsOfSize.{0, 0} (tensorRight (show ModuleCat.{0} ℚ from Y)))⟩⟩

variable {E : Pr.{0, 0, 1} ℚ}

/-- Precomposition with `⊗`, `F ↦ ((X, Y) ↦ F (X ⊗ Y))`. -/
noncomputable abbrev precompTensor (E : Pr.{0, 0, 1} ℚ) :=
  Pr.precomp (C := vectPr) (D := vectPr) (T := vectPr) (curriedTensor vectPr) E

/-- `Y ↦ F (ℚ ⊗ Y)` is cocontinuous. -/
theorem precompTensor_cocont₁ (F : vectPr ⟶ E) :
    PreservesColimitsOfSize.{0, 0} (((precompTensor E).obj F).obj (𝟙_ _)) :=
  preservesColimits_of_natIso (F := tensorLeft (𝟙_ vectPr) ⋙ F.functor) (Iso.refl _)

/-- `X ↦ F (X ⊗ Y)` is cocontinuous. -/
theorem precompTensor_cocont₂ (F : vectPr ⟶ E) (Y : vectPr) :
    PreservesColimitsOfSize.{0, 0} (((precompTensor E).obj F).flip.obj Y) :=
  preservesColimits_of_natIso (F := tensorRight Y ⋙ F.functor) (Iso.refl _)

/-- `precompTensor` is faithful. -/
theorem precompTensor_map_injective {F G : vectPr ⟶ E} {ψ ψ' : F ⟶ G}
    (h : (precompTensor E).map ψ = (precompTensor E).map ψ') : ψ = ψ' := by
  refine NatTrans.ext (funext fun Y => ?_)
  rw [← cancel_epi (F.functor.map (λ_ Y).hom)]
  have h₁ := (show F.functor ⟶ G.functor from ψ).naturality (λ_ Y).hom
  have h₂ := (show F.functor ⟶ G.functor from ψ').naturality (λ_ Y).hom
  dsimp at h₁ h₂
  rw [h₁, h₂]
  congr 1
  exact congrArg (fun θ => NatTrans.app (NatTrans.app θ (𝟙_ vectPr)) Y) h

/-- A 1-morphism out of `vectPr`, as a functor out of `ModuleCat ℚ`, is additive. -/
instance (F : vectPr ⟶ E) :
    @Functor.Additive (ModuleCat.{0} ℚ) E (ModuleCat.moduleCategory ℚ) _ ModuleCat.instPreadditive _
      F.functor :=
  F.additive

/-- A 1-morphism out of `vectPr`, as a functor out of `ModuleCat ℚ`, is cocontinuous. -/
instance (F : vectPr ⟶ E) :
    @PreservesColimitsOfSize.{0, 0} (ModuleCat.{0} ℚ) (ModuleCat.moduleCategory ℚ) E _ F.functor :=
  F.preservesColimits

/-- `precompTensor` is full: every natural transformation
`(X, Y) ↦ F (X ⊗ Y) ⟶ G (X ⊗ Y)`, invertible or not, comes from one `F ⟶ G`. -/
theorem precompTensor_map_surj {F G : vectPr ⟶ E}
    (φ : (precompTensor E).obj F ⟶ (precompTensor E).obj G) :
    ∃ ψ : F ⟶ G, (precompTensor E).map ψ = φ := by
  let e : F.functor.obj (𝟙_ vectPr) ⟶ G.functor.obj (𝟙_ vectPr) :=
    F.functor.map (λ_ _).inv ≫ (φ.app (𝟙_ _)).app (𝟙_ _) ≫ G.functor.map (λ_ _).hom
  let ψ : F.functor ⟶ G.functor := extend F.functor G.functor e
  refine ⟨ψ, natTrans_ext₂ (precompTensor_cocont₁ F) (precompTensor_cocont₂ F) ?_⟩
  have h := ψ.naturality (λ_ (𝟙_ vectPr)).hom
  have h1 : ψ.app (𝟙_ vectPr) = e := extend_app_unit _ _ _
  rw [h1] at h
  change ψ.app ((𝟙_ vectPr) ⊗ 𝟙_ vectPr) = (φ.app (𝟙_ vectPr)).app (𝟙_ vectPr)
  apply (cancel_mono (G.functor.map (λ_ (𝟙_ vectPr)).hom)).1
  refine h.symm.trans ?_
  exact (F.functor.mapIso (λ_ (𝟙_ vectPr))).hom_inv_id_assoc _

section Unit

variable (G : vectPr ⥤ vectPr ⥤ E)
  (hG : Pr.IsBilinearCocontinuous ℚ (C := vectPr) (D := vectPr) (E := E) G)

/-- The 1-morphism `Y ↦ G(ℚ, Y)`. -/
noncomputable def unitHom : vectPr ⟶ E where
  functor := G.obj (𝟙_ _)
  additive := (hG.1 _).fst
  linear := (hG.1 _).snd.1
  preservesColimits := (hG.1 _).snd.2

/-- The 1-morphism `X ↦ G(ℚ, X ⊗ Y)`. -/
noncomputable def rowHom (Y : vectPr) : vectPr ⟶ E where
  functor := tensorRight Y ⋙ G.obj (𝟙_ _)
  additive := by have := (hG.1 (𝟙_ vectPr)).fst; infer_instance
  linear := by have := (hG.1 (𝟙_ vectPr)).fst; infer_instance
  preservesColimits := by have := (hG.1 (𝟙_ vectPr)).snd.2; infer_instance

/-- The 1-morphism `X ↦ G(X, Y)`. -/
noncomputable def colHom (Y : vectPr) : vectPr ⟶ E where
  functor := G.flip.obj Y
  additive := (hG.2 Y).fst
  linear := (hG.2 Y).snd.1
  preservesColimits := (hG.2 Y).snd.2

/-- `G(ℚ, X ⊗ Y) ≅ G(X, Y)`, natural in `X`, extending `G(ℚ, λ_Y)`. -/
noncomputable def rowColIso (Y : vectPr) : (rowHom G hG Y).functor ≅ (colHom G hG Y).functor :=
  extendIso _ _ ((G.obj (𝟙_ vectPr)).mapIso (λ_ Y))

/-- `rowColIso` is natural in `Y`. -/
theorem rowColIso_naturality (X : vectPr) {Y Y' : vectPr} (f : Y ⟶ Y') :
    (G.obj (𝟙_ vectPr)).map (X ◁ f) ≫ (rowColIso G hG Y').hom.app X =
      (rowColIso G hG Y).hom.app X ≫ (G.obj X).map f := by
  refine hom_ext_elt (rowHom G hG Y).functor fun x => ?_
  let u : 𝟙_ vectPr ⟶ X := elt x
  have h₁ : (G.obj (𝟙_ vectPr)).map (u ▷ Y) ≫ (rowColIso G hG Y).hom.app X =
      (G.obj (𝟙_ vectPr)).map (λ_ Y).hom ≫ (G.map u).app Y :=
    map_elt_extendApp (rowHom G hG Y).functor (colHom G hG Y).functor _ x
  have h₂ : (G.obj (𝟙_ vectPr)).map (u ▷ Y') ≫ (rowColIso G hG Y').hom.app X =
      (G.obj (𝟙_ vectPr)).map (λ_ Y').hom ≫ (G.map u).app Y' :=
    map_elt_extendApp (rowHom G hG Y').functor (colHom G hG Y').functor _ x
  change (G.obj (𝟙_ vectPr)).map (u ▷ Y) ≫ ((G.obj (𝟙_ vectPr)).map (X ◁ f) ≫
      (rowColIso G hG Y').hom.app X) =
    (G.obj (𝟙_ vectPr)).map (u ▷ Y) ≫ ((rowColIso G hG Y).hom.app X ≫ (G.obj X).map f)
  have hx : (G.obj (𝟙_ vectPr)).map (u ▷ Y) ≫ (G.obj (𝟙_ vectPr)).map (X ◁ f) =
      (G.obj (𝟙_ vectPr)).map (𝟙_ _ ◁ f) ≫ (G.obj (𝟙_ vectPr)).map (u ▷ Y') := by
    rw [← Functor.map_comp, ← Functor.map_comp, whisker_exchange]
  have hy : (G.obj (𝟙_ vectPr)).map (𝟙_ _ ◁ f) ≫ (G.obj (𝟙_ vectPr)).map (λ_ Y').hom =
      (G.obj (𝟙_ vectPr)).map (λ_ Y).hom ≫ (G.obj (𝟙_ vectPr)).map f := by
    rw [← Functor.map_comp, ← Functor.map_comp, leftUnitor_naturality]
  refine ((reassoc_of% hx) _).trans ?_
  refine (congrArg (_ ≫ ·) h₂).trans ?_
  refine ((reassoc_of% hy) _).trans ?_
  refine (congrArg (_ ≫ ·) ((G.map u).naturality f)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ _) h₁.symm).trans (Category.assoc _ _ _)

/-- `G(ℚ, X ⊗ Y) ≅ G(X, Y)`, natural in `X` and `Y`. -/
noncomputable def unitHomIso : (precompTensor E).obj (unitHom G hG) ≅ G :=
  NatIso.ofComponents
    (fun X => NatIso.ofComponents (fun Y => (rowColIso G hG Y).app X)
      fun f => rowColIso_naturality G hG X f)
    fun f => NatTrans.ext (funext fun Y => (rowColIso G hG Y).hom.naturality f)

end Unit

end Square

end QuantumModuleSanity.VectWitness

namespace Pr

open QuantumModuleSanity.VectWitness

/-- `Vect_ℚ ⊠ Vect_ℚ = Vect_ℚ` in `LFP_ℚ` (Cooke's Kelly–Deligne tensor product), with universal
functor `ι(X, Y) = X ⊗ Y`: `Vect_ℚ` is locally finitely presentable, and for every locally
finitely presentable `E`, precomposition with `⊗` is an equivalence of categories
`Cocont(Vect_ℚ, E) ≃ Cocont(Vect_ℚ, Vect_ℚ; E)` — full and faithful on all natural
transformations, essentially surjective by Eilenberg–Watts (`extendIso`). The unit object of
`(LFP_ℚ, ⊠)` tensored with itself.

See more: Cooke, Excision of skein categories and factorisation homology, Definition 3.7.
Catalogue: qt-def-kelly-deligne-tensor-product-of-locally-presentable-categori. -/
noncomputable def vectSquare_prepWitness : Pr.KellyDeligneTensor vectPr vectPr where
  pt := vectPr
  ι := curriedTensor vectPr
  isBilinearCocontinuous := isBilinearCocontinuous_tensor
  full _ _ := ⟨fun {_ _} φ => precompTensor_map_surj φ⟩
  faithful _ _ := ⟨fun {_ _} {_ _} h => precompTensor_map_injective h⟩
  exists_iso _ _ G hG := ⟨unitHom G hG, ⟨unitHomIso G hG⟩⟩

end Pr

end CategoryTheory

namespace CategoryTheory.Pr

open Limits MonoidalCategory QuantumModuleSanity.VectWitness

section KellyDeligneExcluding

variable {k : Type w} [CommRing k] {C D : Pr.{w, v, u} k} [IsLocallyFinitelyPresentable.{v} C]
  [IsLocallyFinitelyPresentable.{v} D]

/-- If the universal functor `ι` of a Kelly–Deligne tensor product `C ⊠ D` takes only zero values,
then so does every functor `C ⥤ D ⥤ E`, `E` locally finitely presentable, that is linear and
cocontinuous in each variable: such a functor is isomorphic to `ι ⋙ F` for a 1-morphism `F`, and
`F`, being additive, keeps zero objects. Would fail if precomposition with `ι` were only required
to be full and faithful (an embedding onto a full subcategory of `Cocont(C, D; E)`), without every
functor linear and cocontinuous in each variable being isomorphic to some `ι ⋙ F`.

Catalogue: qt-def-kelly-deligne-tensor-product-of-locally-presentable-categori. -/
theorem KellyDeligneTensor.isZero_of_forall_isZero_ι (T : KellyDeligneTensor C D)
    (hT : ∀ (X : C) (Y : D), IsZero ((T.ι.obj X).obj Y)) (E : Pr.{w, v, u} k)
    [IsLocallyFinitelyPresentable.{v} E] (G : C ⥤ D ⥤ E) (hG : IsBilinearCocontinuous k G)
    (X : C) (Y : D) : IsZero ((G.obj X).obj Y) := by
  obtain ⟨F, ⟨e⟩⟩ := T.exists_iso E G hG
  exact (F.functor.map_isZero (hT X Y)).of_iso ((e.app X).app Y).symm

/-- If every object of `C` is zero, then so is every object of a Kelly–Deligne tensor product
`C ⊠ D`: the universal functor `ι`, additive in the first variable, takes only zero values, so
the zero and the identity 2-morphisms of the identity of `C ⊠ D` have the same restriction
along `ι`, and they are equal as that restriction is faithful. Would fail if `ι` were not
required to be linear and cocontinuous in each variable (vector spaces, with the functor constant
at the ground field, would be a product `0 ⊠ 0`), or if precomposition with `ι` were not required
to be faithful (vector spaces with the zero functor would be one).

Catalogue: qt-def-kelly-deligne-tensor-product-of-locally-presentable-categori. -/
theorem KellyDeligneTensor.isZero_of_isZero_left (T : KellyDeligneTensor C D)
    (hC : ∀ X : C, IsZero X) (Z : T.pt) : IsZero Z := by
  have hι : ∀ (X : C) (Y : D), IsZero ((T.ι.obj X).obj Y) := fun X Y => by
    obtain ⟨_, -, -⟩ := T.isBilinearCocontinuous.2 Y
    exact (T.ι.flip.obj Y).map_isZero (hC X)
  have := T.faithful T.pt
  have h : (precomp T.ι T.pt).map (show (𝟙 T.pt : T.pt ⟶ T.pt) ⟶ 𝟙 T.pt from
      (0 : 𝟭 T.pt ⟶ 𝟭 T.pt)) = (precomp T.ι T.pt).map (𝟙 _) :=
    NatTrans.ext (funext fun X => NatTrans.ext (funext fun Y => (hι X Y).eq_of_src _ _))
  have h' := (precomp T.ι T.pt).map_injective h
  rw [IsZero.iff_id_eq_zero]
  exact (congrArg (fun α : 𝟭 T.pt ⟶ 𝟭 T.pt => α.app Z) h').symm

/-- If every object of `C` is zero, a Kelly–Deligne tensor product `C ⊠ D` exists for every `D`:
the category `C` itself, with a constant functor (degenerate case). Would fail if `exists_iso`
were demanded for every functor `C ⥤ D ⥤ E`: no tensor product would then exist, since a functor
of two variables into vector spaces that is constant at the ground field is not zero at a pair of
zero objects, as every `ι ⋙ F` is.

Catalogue: qt-def-kelly-deligne-tensor-product-of-locally-presentable-categori. -/
theorem KellyDeligneTensor.nonempty_of_isZero_left (hC : ∀ X : C, IsZero X) :
    Nonempty (KellyDeligneTensor C D) := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} C
  obtain ⟨κ', _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} D
  have hF : ∀ {E : Pr.{w, v, u} k} (F : C ⟶ E) (X : C), IsZero (F.functor.obj X) :=
    fun F X => F.functor.map_isZero (hC X)
  refine ⟨{ pt := C
            ι := (Functor.const C).obj ((Functor.const D).obj (colimit (Functor.empty.{v} C)))
            isBilinearCocontinuous :=
              ⟨fun _ => ⟨PrTensorLemmas.additive_of_isZero_obj _ fun _ => hC _,
                PrTensorLemmas.linear_of_isZero_obj k _ fun _ => hC _,
                PrTensorLemmas.preservesColimitsOfSize_of_isZero_obj _ fun _ => hC _⟩,
              fun _ => ⟨PrTensorLemmas.additive_of_isZero_obj _ fun _ => hC _,
                PrTensorLemmas.linear_of_isZero_obj k _ fun _ => hC _,
                PrTensorLemmas.preservesColimitsOfSize_of_isZero_obj _ fun _ => hC _⟩⟩
            full := fun E _ => ⟨fun {F G} _ => ⟨(show F.functor ⟶ G.functor from
              { app := fun X => (hF F X).to_ _
                naturality := fun _ _ _ => (hF F _).eq_of_src _ _ }),
              NatTrans.ext (funext fun X => NatTrans.ext (funext fun Y =>
                (hF F _).eq_of_src _ _))⟩⟩
            faithful := fun E _ => ⟨fun {F G} a b _ => NatTrans.ext
              (funext fun X => (hF F X).eq_of_src _ _)⟩
            exists_iso := fun E _ G hG => ?_ }⟩
  obtain ⟨-, h₂⟩ := hG
  obtain ⟨_, _, _⟩ := h₂ (colimit (Functor.empty.{v} D))
  refine ⟨{ functor := G.flip.obj (colimit (Functor.empty.{v} D)) }, ⟨IsZero.iso ?_ ?_⟩⟩
  · exact Functor.isZero _ fun X => Functor.isZero _ fun Y =>
      (G.flip.obj _).map_isZero (hC _)
  · exact Functor.isZero _ fun X => Functor.isZero _ fun Y => by
      obtain ⟨_, _, _⟩ := h₂ Y
      exact (G.flip.obj Y).map_isZero (hC X)

/-- A Kelly–Deligne tensor product is unique up to equivalence: for two tensor products `T` and
`T'` of `C` and `D` there are 1-morphisms `F : T.pt ⟶ T'.pt` and `G : T'.pt ⟶ T.pt`, inverse to
each other up to isomorphism, with `ι ⋙ F ≅ ι'`. Each universal functor factors through the
other, and the two composites restrict to `ι` and to `ι'` up to isomorphism, as the identities
do; a full and faithful restriction functor reflects such isomorphisms.

Catalogue: qt-def-kelly-deligne-tensor-product-of-locally-presentable-categori. -/
theorem KellyDeligneTensor.exists_equivalence (T T' : KellyDeligneTensor C D) :
    ∃ (F : T.pt ⟶ T'.pt) (G : T'.pt ⟶ T.pt), Nonempty (F ≫ G ≅ 𝟙 T.pt) ∧
      Nonempty (G ≫ F ≅ 𝟙 T'.pt) ∧ Nonempty ((precomp T.ι T'.pt).obj F ≅ T'.ι) := by
  obtain ⟨F, ⟨e⟩⟩ := T.exists_iso T'.pt T'.ι T'.isBilinearCocontinuous
  obtain ⟨G, ⟨e'⟩⟩ := T'.exists_iso T.pt T.ι T.isBilinearCocontinuous
  have := T.full T.pt
  have := T.faithful T.pt
  have := T'.full T'.pt
  have := T'.faithful T'.pt
  have i₁ : (precomp T.ι T.pt).obj (F ≫ G) ≅ (precomp T.ι T.pt).obj (𝟙 T.pt) :=
    show (precomp T.ι T'.pt).obj F ⋙ (Functor.whiskeringRight D T'.pt T.pt).obj G.functor ≅ T.ι
      from Functor.isoWhiskerRight e _ ≪≫ e'
  have i₂ : (precomp T'.ι T'.pt).obj (G ≫ F) ≅ (precomp T'.ι T'.pt).obj (𝟙 T'.pt) :=
    show (precomp T'.ι T.pt).obj G ⋙ (Functor.whiskeringRight D T.pt T'.pt).obj F.functor ≅ T'.ι
      from Functor.isoWhiskerRight e' _ ≪≫ e
  exact ⟨F, G, ⟨(precomp T.ι T.pt).preimageIso i₁⟩, ⟨(precomp T'.ι T'.pt).preimageIso i₂⟩, ⟨e⟩⟩

/-- Currying. A functor of two variables `G`, from `C` and `D` to `E`, is linear and
cocontinuous in each variable if and only if `X ↦ G(X, -)` is an additive, linear and
cocontinuous functor from `C` to the category of functors `D ⥤ E` whose values are additive,
linear and cocontinuous: `Cocont(C, D; E)` is `Cocont(C, Cocont(D, E))`. -/
theorem isBilinearCocontinuous_iff_curried {C D E : Pr.{w, v, u} k} (G : C ⥤ D ⥤ E) :
    IsBilinearCocontinuous k G ↔
      (∃ _ : G.Additive, G.Linear k ∧ PreservesColimitsOfSize.{v, v} G) ∧
        ∀ X : C, ∃ _ : (G.obj X).Additive,
          (G.obj X).Linear k ∧ PreservesColimitsOfSize.{v, v} (G.obj X) := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} E
  refine ⟨fun hG => ⟨⟨⟨fun {X X' f g} => ?_⟩, ⟨fun {X X'} f r => ?_⟩, ⟨fun {J} _ => ?_⟩⟩, hG.1⟩,
    fun hG => ⟨hG.2, fun Y => ?_⟩⟩
  · ext Y
    obtain ⟨_, -, -⟩ := hG.2 Y
    exact (G.flip.obj Y).map_add
  · ext Y
    obtain ⟨_, _, -⟩ := hG.2 Y
    exact (G.flip.obj Y).map_smul r f
  · refine preservesColimitsOfShape_of_evaluation G J fun Y => ?_
    obtain ⟨-, -, _⟩ := hG.2 Y
    exact (inferInstance : PreservesColimitsOfShape J (G.flip.obj Y))
  · obtain ⟨⟨_, _, _⟩, -⟩ := hG
    refine ⟨⟨fun {X X' f g} => ?_⟩, ⟨fun {X X'} f r => ?_⟩, ?_⟩
    · exact congrArg (fun α : G.obj X ⟶ G.obj X' => α.app Y) (G.map_add (f := f) (g := g))
    · exact congrArg (fun α : G.obj X ⟶ G.obj X' => α.app Y) (G.map_smul r f)
    · exact (inferInstance : PreservesColimitsOfSize.{v, v} (G ⋙ (evaluation D E).obj Y))

/-- The universal functor in curried form: `X ↦ ι(X, -)` is an additive, `k`-linear and
cocontinuous functor from `C` to the category of functors `D ⥤ C ⊠ D`, and each `ι(X, -)` is
additive, `k`-linear and cocontinuous. So `S` lies in `Cocont(C, Cocont(D, C ⊠ D))`, the curried
form of `Cocont(C, D; C ⊠ D)`.

Catalogue: qt-def-kelly-deligne-tensor-product-of-locally-presentable-categori. -/
theorem KellyDeligneTensor.curried_ι (T : KellyDeligneTensor C D) :
    (∃ _ : T.ι.Additive, T.ι.Linear k ∧ PreservesColimitsOfSize.{v, v} T.ι) ∧
      ∀ X : C, ∃ _ : (T.ι.obj X).Additive,
        (T.ι.obj X).Linear k ∧ PreservesColimitsOfSize.{v, v} (T.ι.obj X) :=
  (isBilinearCocontinuous_iff_curried T.ι).1 T.isBilinearCocontinuous

/-- The universal property in curried form: every additive, `k`-linear and cocontinuous functor
from `C` to the category of functors `D ⥤ E`, `E` locally finitely presentable, whose values are
additive, `k`-linear and cocontinuous (an object of `Cocont(C, Cocont(D, E))`) is isomorphic to
`ι ⋙ F` for a 1-morphism `F` out of `C ⊠ D`.

Catalogue: qt-def-kelly-deligne-tensor-product-of-locally-presentable-categori. -/
theorem KellyDeligneTensor.exists_iso_of_curried (T : KellyDeligneTensor C D)
    (E : Pr.{w, v, u} k) [IsLocallyFinitelyPresentable.{v} E] (G : C ⥤ D ⥤ E)
    (h₁ : ∃ _ : G.Additive, G.Linear k ∧ PreservesColimitsOfSize.{v, v} G)
    (h₂ : ∀ X : C, ∃ _ : (G.obj X).Additive,
      (G.obj X).Linear k ∧ PreservesColimitsOfSize.{v, v} (G.obj X)) :
    ∃ F : T.pt ⟶ E, Nonempty ((precomp T.ι E).obj F ≅ G) :=
  T.exists_iso E G ((isBilinearCocontinuous_iff_curried G).2 ⟨h₁, h₂⟩)

end KellyDeligneExcluding

/-- In every Kelly–Deligne tensor product `Vect_ℚ ⊠ Vect_ℚ` the universal functor is nonzero at
`(ℚ, ℚ)`: the tensor product of `Vect_ℚ` is linear and cocontinuous in each variable, so it is
isomorphic to `ι ⋙ F` for some 1-morphism `F`, and `ℚ ⊗ ℚ ≅ ℚ` is not zero. Would fail if
precomposition with `ι` were only required to be full and faithful: the zero category with the
constant functor then has every other field of a tensor product `Vect_ℚ ⊠ Vect_ℚ`.

Catalogue: qt-def-kelly-deligne-tensor-product-of-locally-presentable-categori. -/
theorem KellyDeligneTensor.not_isZero_ι_vect (T : KellyDeligneTensor vectPr vectPr) :
    ¬ IsZero ((T.ι.obj (𝟙_ vectPr)).obj (𝟙_ vectPr)) := by
  intro h
  obtain ⟨F, ⟨e⟩⟩ := T.exists_iso vectPr (curriedTensor vectPr) isBilinearCocontinuous_tensor
  have h₁ : IsZero ((𝟙_ vectPr) ⊗ (𝟙_ vectPr)) :=
    (F.functor.map_isZero h).of_iso ((e.app (𝟙_ vectPr)).app (𝟙_ vectPr)).symm
  have h₂ : IsZero (𝟙_ (ModuleCat.{0} ℚ)) := h₁.of_iso (λ_ (𝟙_ vectPr)).symm
  exact not_subsingleton ℚ ((ModuleCat.isZero_iff_subsingleton).1 h₂)

/-- A Kelly–Deligne tensor product `Vect_ℚ ⊠ Vect_ℚ` exists: `Vect_ℚ` itself, with the tensor
product of vector spaces as universal functor (`vectSquare_prepWitness`).

Catalogue: qt-def-kelly-deligne-tensor-product-of-locally-presentable-categori. -/
theorem KellyDeligneTensor.exists_vect :
    ∃ T : KellyDeligneTensor vectPr vectPr, T.pt = vectPr ∧ HEq T.ι (curriedTensor vectPr) :=
  ⟨vectSquare_prepWitness, rfl, HEq.rfl⟩

/-- Every Kelly–Deligne tensor product `Vect_ℚ ⊠ Vect_ℚ` is equivalent to `Vect_ℚ`, by an
equivalence that carries its universal functor to the tensor product of vector spaces: the value
of `⊠` at the unit object `Vect_ℚ` of `LFP_ℚ`.

Catalogue: qt-def-kelly-deligne-tensor-product-of-locally-presentable-categori. -/
theorem KellyDeligneTensor.exists_equivalence_vect (T : KellyDeligneTensor vectPr vectPr) :
    ∃ (F : T.pt ⟶ vectPr) (G : vectPr ⟶ T.pt), Nonempty (F ≫ G ≅ 𝟙 T.pt) ∧
      Nonempty (G ≫ F ≅ 𝟙 vectPr) ∧
      Nonempty ((precomp T.ι vectPr).obj F ≅ curriedTensor vectPr) :=
  KellyDeligneTensor.exists_equivalence T vectSquare_prepWitness

end CategoryTheory.Pr
