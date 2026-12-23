/-
Pairings of a module with a bimodule.
-/
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.DerivedFree
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.FreeValues

/-!
# Pairings of a module with a bimodule

A balanced pairing of a right module `N` and a bimodule `K` with values in `L` gives a map
`N ⊗_C K ⟶ L`.  It is an isomorphism if it has sections at every object to which the summands are
congruent modulo the relations.  When the bar complex of `N` is exact away from degree zero the
derived tensor product with `K` is then `L` in degree zero.

## Main definitions and results

* `CategoryTheory.Linear.RightModule.Pairing`, `Pairing.descTensor`
* `CategoryTheory.Linear.RightModule.Pairing.isIso_descTensor`
* `CategoryTheory.Linear.RightModule.derivedSingleTensorIso`
-/

universe v w w'

open CategoryTheory Limits TensorProduct DirectSum ComplexShape

noncomputable section

namespace CategoryTheory.Linear.RightModule

variable {k : Type v} [CommRing k] {C : Type v} [SmallCategory C] [Preadditive C] [Linear k C]
  {D : Type v} [SmallCategory D] [Preadditive D] [Linear k D] (K : PreBimodule k C D)

/-- A balanced pairing of a module with a bimodule. -/
structure Pairing (N : RightModule k C) (L : RightModule k D) where
  /-- The pairing at an object of each category. -/
  app : ∀ A B, N.obj.obj A →ₗ[k] (K.obj (Opposite.op A)).obj.obj B →ₗ[k] L.obj.obj B
  naturality : ∀ (A : C) {B B' : D} (g : B ⟶ B') (x : N.obj.obj A)
    (y : (K.obj (Opposite.op A)).obj.obj B),
    app A B' x ((K.obj (Opposite.op A)).obj.map g y) = L.obj.map g (app A B x y)
  balanced : ∀ {A' A : C} (f : A' ⟶ A) (B : D) (x : N.obj.obj A')
    (y : (K.obj (Opposite.op A)).obj.obj B),
    app A B (N.obj.map f x) y = app A' B x ((K.map f.op).hom.app B y)

namespace Pairing

variable {K} {N N' : RightModule k C} {L L' : RightModule k D} (P : Pairing K N L)

open scoped Classical in
/-- The map out of the sum of the tensor products at an object. -/
def descAt (B : D) : ((bimoduleSum K).obj N).obj.obj B →ₗ[k] L.obj.obj B :=
  DirectSum.toModule k C _ fun A => TensorProduct.lift (P.app A B)

theorem descAt_incl (A : C) (B : D) (x : N.obj.obj A)
    (y : (K.obj (Opposite.op A)).obj.obj B) :
    P.descAt B (incl _ N A B (x ⊗ₜ y)) = P.app A B x y := by
  classical
  unfold descAt incl
  erw [DirectSum.toModule_lof]
  rfl

/-- The map out of the sum of the tensor products. -/
def desc : (bimoduleSum K).obj N ⟶ L :=
  ObjectProperty.homMk
    { app := fun B => ModuleCat.ofHom (P.descAt B)
      naturality := fun B B' g => ModuleCat.hom_ext <| by
        classical
        refine DirectSum.linearMap_ext k fun A => TensorProduct.ext' fun x y => ?_
        show P.descAt B' (((bimoduleSum K).obj N).obj.map g (incl _ N A B (x ⊗ₜ y))) =
          L.obj.map g (P.descAt B (incl _ N A B (x ⊗ₜ y)))
        erw [familySum_map_incl, descAt_incl, descAt_incl]
        exact P.naturality A g x y }

theorem desc_app_incl (A : C) (B : D) (x : N.obj.obj A)
    (y : (K.obj (Opposite.op A)).obj.obj B) :
    P.desc.hom.app B (incl _ N A B (x ⊗ₜ y)) = P.app A B x y :=
  P.descAt_incl A B x y

variable [IsLinearBimodule K]

theorem tensorRel_comp_desc : tensorRel K N ≫ P.desc = 0 := by
  refine (Preadditive.sub_comp _ _ _).trans (sub_eq_zero.2 (freeCover_hom_ext K
    fun A' A B x f y => ?_))
  show P.descAt B (((bimoduleAct K).app N).hom.app B
      (incl _ _ A B (incl (corep k) N A' A (x ⊗ₜ f) ⊗ₜ y))) =
    P.descAt B (((bimoduleSum K).map ((freeCounit k C).app N)).hom.app B
      (incl _ _ A B (incl (corep k) N A' A (x ⊗ₜ f) ⊗ₜ y)))
  refine ((congrArg (P.descAt B) (bimoduleAct_app_incl K N A' A B x f y)).trans
    ((P.descAt_incl A' B x _).trans (P.balanced f B x y).symm)).trans ?_
  exact ((congrArg (P.descAt B) ((familySum_map_app_incl _ ((freeCounit k C).app N) A B _ y).trans
    (congrArg (fun z : N.obj.obj A => incl (fun A => K.obj (Opposite.op A)) N A B (z ⊗ₜ[k] y))
      (freeCounit_app_incl N A' A x f)))).trans (P.descAt_incl A B _ y)).symm

/-- The map out of the tensor product. -/
def descTensor : (tensorWith K).obj N ⟶ L :=
  cokernel.desc _ P.desc P.tensorRel_comp_desc

theorem tensorProj_descTensor : (tensorProj K).app N ≫ P.descTensor = P.desc :=
  cokernel.π_desc _ _ _

/-- The pairings commute with maps as soon as their values do. -/
theorem map_comp_descTensor (P' : Pairing K N' L') (φ : N ⟶ N') (ψ : L ⟶ L')
    (h : ∀ A B x y, P'.app A B (φ.hom.app A x) y = ψ.hom.app B (P.app A B x y)) :
    (tensorWith K).map φ ≫ P'.descTensor = P.descTensor ≫ ψ := by
  refine (cancel_epi ((tensorProj K).app N)).1 ?_
  rw [reassoc_of% P.tensorProj_descTensor]
  erw [← (tensorProj K).naturality_assoc, P'.tensorProj_descTensor]
  refine familySum_hom_ext fun A B x y => ?_
  show P'.descAt B (((bimoduleSum K).map φ).hom.app B (incl _ N A B (x ⊗ₜ y))) =
    ψ.hom.app B (P.descAt B (incl _ N A B (x ⊗ₜ y)))
  erw [familySum_map_app_incl, descAt_incl, descAt_incl]
  exact h A B x y

end Pairing

variable [IsLinearBimodule K]

/-- A morphism acts equally on both factors of the tensor product. -/
theorem tensorProj_incl_map (N : RightModule k C) {A' A : C} (f : A' ⟶ A) (B : D)
    (x : N.obj.obj A') (y : (K.obj (Opposite.op A)).obj.obj B) :
    ((tensorProj K).app N).hom.app B (incl _ N A B (N.obj.map f x ⊗ₜ y)) =
      ((tensorProj K).app N).hom.app B (incl _ N A' B (x ⊗ₜ (K.map f.op).hom.app B y)) := by
  let p : ((bimoduleSum K).obj N).obj.obj B →ₗ[k] ((tensorWith K).obj N).obj.obj B :=
    (((tensorProj K).app N).hom.app B).hom
  have h : p (actAt K N B (incl _ _ A B (incl (corep k) N A' A (x ⊗ₜ f) ⊗ₜ y)) -
      (((bimoduleSum K).map (AugmentedResolution.aug (freeCounit k C) N)).hom.app B).hom
        (incl _ _ A B (incl (corep k) N A' A (x ⊗ₜ f) ⊗ₜ y))) = 0 :=
    congr($(tensorRel_comp_tensorProj K N).hom.app B
      (incl _ _ A B (incl (corep k) N A' A (x ⊗ₜ f) ⊗ₜ y)))
  have e := (familySum_map_app_incl (fun A => K.obj (Opposite.op A)) ((freeCounit k C).app N) A B
    (incl (corep k) N A' A (x ⊗ₜ f)) y).trans
      (congrArg (fun z : N.obj.obj A => incl (fun A => K.obj (Opposite.op A)) N A B (z ⊗ₜ[k] y))
        (freeCounit_app_incl N A' A x f))
  rw [map_sub, sub_eq_zero] at h
  exact ((congrArg p e).symm.trans h.symm).trans (congrArg p (actAt_incl K N A' A B x f y))

namespace Pairing

variable {K} {N : RightModule k C} {L : RightModule k D} (P : Pairing K N L)

/-- **A pairing with sections to which the summands are congruent is the tensor product.** -/
theorem isIso_descTensor
    (s : ∀ B, L.obj.obj B →ₗ[k] ((bimoduleSum K).obj N).obj.obj B)
    (hs : ∀ B z, P.desc.hom.app B (s B z) = z)
    (hr : ∀ A B x y, ((tensorProj K).app N).hom.app B (incl _ N A B (x ⊗ₜ y)) =
      ((tensorProj K).app N).hom.app B (s B (P.app A B x y))) : IsIso P.descTensor := by
  have hd (B : D) (z : ((bimoduleSum K).obj N).obj.obj B) :
      P.descTensor.hom.app B (((tensorProj K).app N).hom.app B z) = P.desc.hom.app B z :=
    congr($(P.tensorProj_descTensor).hom.app B z)
  have : ∀ B, IsIso ((valueAt k B).map P.descTensor) := fun B => by
    classical
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, fun z => ?_⟩
    · have key : (((tensorProj K).app N).hom.app B).hom =
          (((tensorProj K).app N).hom.app B).hom ∘ₗ s B ∘ₗ P.descAt B :=
        DirectSum.linearMap_ext k fun A => TensorProduct.ext' fun x y =>
          (hr A B x y).trans (congrArg (fun z => ((tensorProj K).app N).hom.app B (s B z))
            (P.descAt_incl A B x y).symm)
      refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
      have hp : Epi ((valueAt k B).map ((tensorProj K).app N)) := inferInstance
      obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective _).1 hp t
      have hz : P.descAt B z = 0 := (hd B z).symm.trans ht
      refine (LinearMap.congr_fun key z).trans ?_
      show ((tensorProj K).app N).hom.app B (s B (P.descAt B z)) = 0
      rw [hz, map_zero, map_zero]
    · exact ⟨((tensorProj K).app N).hom.app B (s B z), (hd B _).trans (hs B z)⟩
  have : ∀ B, IsIso (P.descTensor.hom.app B) := this
  have : IsIso P.descTensor.hom := NatIso.isIso_of_isIso_app _
  have : IsIso ((IsLinearCopresheaf k D).ι.map P.descTensor) := ‹IsIso P.descTensor.hom›
  exact isIso_of_reflects_iso P.descTensor (IsLinearCopresheaf k D).ι

end Pairing

end CategoryTheory.Linear.RightModule

namespace CategoryTheory.Linear.RightModule

variable {k : Type v} [Field k] {C : Type v} [SmallCategory C] [Preadditive C] [Linear k C]
  {D : Type v} [SmallCategory D] [Preadditive D] [Linear k D] (K : PreBimodule k C D)
  [IsLinearBimodule K] [HasDerivedCategory.{w} (RightModule k C)]
  [HasDerivedCategory.{w'} (RightModule k D)]

/-- Where the bar complex is exact away from degree zero the derived tensor product is the tensor
product. -/
def derivedSingleTensorIso (M : RightModule k C) (h : ∀ i ≠ 0, ((bar K).obj M).ExactAt i) :
    (derivedBar K).obj ((DerivedCategory.singleFunctor (RightModule k C) 0).obj M) ≅
      (DerivedCategory.singleFunctor (RightModule k D) 0).obj ((tensorWith K).obj M) :=
  have := quasiIso_barToTensor_of_exactAt K h
  have : IsIso (DerivedCategory.Q.map ((barToTensor K).app M)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (C := RightModule k D) _).2 inferInstance
  (derivedSingleIso K).app M ≪≫ asIso (DerivedCategory.Q.map ((barToTensor K).app M)) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ (RightModule k D) 0).app _).symm

end CategoryTheory.Linear.RightModule

end
