/-
The two-sided bar construction over a linear category.
-/
import Canon.CategoryTheory.Linear.RightModules.Abelian
import Canon.CategoryTheory.Linear.RightModules.LinearBimodule
import Canon.Lemmas.Homology.AugmentedResolution
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.DirectSum.Module
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# The two-sided bar construction over a linear category

For a right module `M` over a linear category `C` and a bimodule `K`, that is a linear functor
from `Cᵒᵖ` to right modules over `D`, the bar complex has in degree `-p` the sum over all
sequences `A₀, …, A_p` of the tensor products `M A₀ ⊗ C(A₀, A₁) ⊗ ⋯ ⊗ K A_p`.  It is natural in
`M`, computes the derived tensor product `M ⊗^L_C K`, and is obtained from the powers of the
endofunctor `M ↦ ⨁ A, M A ⊗ C(A, -)` of the resolution of `M` by free modules.

## Main definitions

* `CategoryTheory.Linear.RightModule.familySum`: `M ↦ ⨁ A, M A ⊗ K A`.
* `CategoryTheory.Linear.RightModule.freeCover`, `freeCounit`: the free cover of a module.
* `CategoryTheory.Linear.RightModule.bar`: the bar complex.
-/

universe v

open CategoryTheory Limits TensorProduct DirectSum ZeroObject

noncomputable section

namespace CategoryTheory.Linear.RightModule

variable {k : Type v} [CommRing k] {C : Type v} [SmallCategory C] [Preadditive C] [Linear k C]
  {D : Type v} [SmallCategory D] [Preadditive D] [Linear k D]

/-- The action of a sum of morphisms. -/
theorem map_smul_add_apply (M : RightModule k C) {A B : C} (r : k) (f g : A ⟶ B)
    (x : M.obj.obj A) :
    M.obj.map (r • f + g) x = r • M.obj.map f x + M.obj.map g x := by
  rw [M.property r f g]
  rfl

/-- The sum over the objects `A` of `C` of the tensor products of the value at `A` with a given
right module. -/
def familySum (K : C → RightModule k D) : RightModule k C ⥤ RightModule k D where
  obj M :=
    { obj :=
        { obj := fun B => ModuleCat.of k (⨁ A : C, M.obj.obj A ⊗[k] (K A).obj.obj B)
          map := fun g => ModuleCat.ofHom
            (DirectSum.lmap fun A => ((K A).obj.map g).hom.lTensor (M.obj.obj A))
          map_id := fun B => ModuleCat.hom_ext <| by
            classical
            refine DirectSum.linearMap_ext k fun A => TensorProduct.ext' fun x y => ?_
            simp
          map_comp := fun f g => ModuleCat.hom_ext <| by
            classical
            refine DirectSum.linearMap_ext k fun A => TensorProduct.ext' fun x y => ?_
            simp }
      property := fun B B' r f g => ModuleCat.hom_ext <| by
        classical
        refine DirectSum.linearMap_ext k fun A => TensorProduct.ext' fun x y => ?_
        simp [map_smul_add_apply (K A) r f g, TensorProduct.tmul_add, TensorProduct.tmul_smul] }
  map φ := ObjectProperty.homMk
    { app := fun B => ModuleCat.ofHom
        (DirectSum.lmap fun A => (φ.hom.app A).hom.rTensor ((K A).obj.obj B))
      naturality := fun B B' g => ModuleCat.hom_ext <| by
        classical
        refine DirectSum.linearMap_ext k fun A => TensorProduct.ext' fun x y => ?_
        simp }
  map_id M := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun B => ModuleCat.hom_ext ?_))
    classical
    refine DirectSum.linearMap_ext k fun A => TensorProduct.ext' fun x y => ?_
    simp
  map_comp φ ψ := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun B => ModuleCat.hom_ext ?_))
    classical
    refine DirectSum.linearMap_ext k fun A => TensorProduct.ext' fun x y => ?_
    simp

instance (K : C → RightModule k D) : (familySum K).Additive where
  map_add {M N φ ψ} := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun B => ModuleCat.hom_ext ?_))
    classical
    refine DirectSum.linearMap_ext k fun A => TensorProduct.ext' fun x y => ?_
    show DirectSum.lmap (fun A => ((φ + ψ).hom.app A).hom.rTensor ((K A).obj.obj B))
        (DirectSum.lof k C _ A (x ⊗ₜ y)) =
      DirectSum.lmap (fun A => (φ.hom.app A).hom.rTensor ((K A).obj.obj B))
          (DirectSum.lof k C _ A (x ⊗ₜ y)) +
        DirectSum.lmap (fun A => (ψ.hom.app A).hom.rTensor ((K A).obj.obj B))
          (DirectSum.lof k C _ A (x ⊗ₜ y))
    rw [DirectSum.lmap_lof, DirectSum.lmap_lof, DirectSum.lmap_lof, ← map_add]
    exact congrArg _ (TensorProduct.add_tmul _ _ _)

open scoped Classical in
/-- A summand of `familySum K`. -/
def incl (K : C → RightModule k D) (M : RightModule k C) (A : C) (B : D) :
    M.obj.obj A ⊗[k] (K A).obj.obj B →ₗ[k] ((familySum K).obj M).obj.obj B :=
  DirectSum.lof k C (fun A => M.obj.obj A ⊗[k] (K A).obj.obj B) A

theorem familySum_map_incl (K : C → RightModule k D) (M : RightModule k C) (A : C) {B B' : D}
    (g : B ⟶ B') (x : M.obj.obj A) (y : (K A).obj.obj B) :
    ((familySum K).obj M).obj.map g (incl K M A B (x ⊗ₜ y)) =
      incl K M A B' (x ⊗ₜ (K A).obj.map g y) := by
  classical
  exact DirectSum.lmap_lof (R := k) (fun A => ((K A).obj.map g).hom.lTensor (M.obj.obj A)) A _

theorem familySum_map_app_incl (K : C → RightModule k D) {M N : RightModule k C} (φ : M ⟶ N)
    (A : C) (B : D) (x : M.obj.obj A) (y : (K A).obj.obj B) :
    ((familySum K).map φ).hom.app B (incl K M A B (x ⊗ₜ y)) =
      incl K N A B (φ.hom.app A x ⊗ₜ y) := by
  classical
  exact DirectSum.lmap_lof (R := k) (fun A => (φ.hom.app A).hom.rTensor ((K A).obj.obj B)) A _

/-- Maps out of `familySum K` agree if they do on the summands. -/
theorem familySum_hom_ext {K : C → RightModule k D} {M : RightModule k C} {N : RightModule k D}
    {φ ψ : (familySum K).obj M ⟶ N}
    (h : ∀ (A : C) (B : D) (x : M.obj.obj A) (y : (K A).obj.obj B),
      φ.hom.app B (incl K M A B (x ⊗ₜ y)) = ψ.hom.app B (incl K M A B (x ⊗ₜ y))) : φ = ψ := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun B => ModuleCat.hom_ext ?_))
  classical
  exact DirectSum.linearMap_ext k fun A => TensorProduct.ext' (h A B)

variable (k) in
/-- The free right module on one generator at `A`. -/
def corep (A : C) : RightModule k C :=
  ⟨(linearCoyoneda k C).obj (Opposite.op A), fun X Y r f g => ModuleCat.hom_ext <|
    LinearMap.ext fun (h : A ⟶ X) => by
      show h ≫ (r • f + g) = r • (h ≫ f) + h ≫ g
      rw [Preadditive.comp_add, Linear.comp_smul]⟩

variable (k C) in
/-- The free cover `M ↦ ⨁ A, M A ⊗ C(A, -)`. -/
def freeCover : RightModule k C ⥤ RightModule k C :=
  familySum (corep k)

instance : (freeCover k C).Additive :=
  inferInstanceAs (familySum (corep k)).Additive

/-- The action, as a map from the summand at `A`. -/
def actLin (M : RightModule k C) (A B : C) : M.obj.obj A ⊗[k] (A ⟶ B) →ₗ[k] M.obj.obj B :=
  TensorProduct.lift (LinearMap.mk₂ k (fun x f => M.obj.map f x)
    (fun x x' f => map_add _ x x') (fun r x f => map_smul _ r x)
    (fun x f g => by simpa using map_smul_add_apply M (1 : k) f g x)
    (fun r x f => by
      have h0 : M.obj.map (0 : A ⟶ B) x = 0 := by
        simpa using map_smul_add_apply M (1 : k) (0 : A ⟶ B) 0 x
      simpa [h0] using map_smul_add_apply M r f 0 x))

variable (k C) in
/-- The counit of the free cover: the action. -/
def freeCounit : freeCover k C ⟶ 𝟭 (RightModule k C) where
  app M := ObjectProperty.homMk
    { app := fun B => by
        classical exact ModuleCat.ofHom (DirectSum.toModule k C _ fun A => actLin M A B)
      naturality := fun B B' g => ModuleCat.hom_ext <| by
        classical
        refine DirectSum.linearMap_ext k fun A => TensorProduct.ext' fun x f => ?_
        show DirectSum.toModule k C _ (fun A => actLin M A B')
            (DirectSum.lmap (fun A => (Linear.rightComp k A g).lTensor (M.obj.obj A))
              (DirectSum.lof k C _ A (x ⊗ₜ f))) =
          M.obj.map g (DirectSum.toModule k C _ (fun A => actLin M A B)
            (DirectSum.lof k C _ A (x ⊗ₜ f)))
        rw [DirectSum.lmap_lof, DirectSum.toModule_lof, DirectSum.toModule_lof]
        exact ConcreteCategory.congr_hom (M.obj.map_comp f g) x }
  naturality {M N} φ := familySum_hom_ext fun A B x f => by
    classical
    show DirectSum.toModule k C _ (fun A => actLin N A B)
        (((familySum (corep k)).map φ).hom.app B (incl _ M A B (x ⊗ₜ f))) =
      φ.hom.app B (DirectSum.toModule k C _ (fun A => actLin M A B) (incl _ M A B (x ⊗ₜ f)))
    rw [familySum_map_app_incl]
    unfold incl
    erw [DirectSum.toModule_lof, DirectSum.toModule_lof]
    exact (ConcreteCategory.congr_hom (φ.hom.naturality f) x).symm

theorem freeCounit_app_incl (M : RightModule k C) (A B : C) (x : M.obj.obj A) (f : A ⟶ B) :
    ((freeCounit k C).app M).hom.app B (incl (corep k) M A B (x ⊗ₜ f)) = M.obj.map f x := by
  classical
  unfold incl
  erw [DirectSum.toModule_lof]
  rfl

variable (K : PreBimodule k C D)

/-- `M ↦ ⨁ A, M A ⊗ K A`. -/
def bimoduleSum : RightModule k C ⥤ RightModule k D :=
  familySum fun A => K.obj (Opposite.op A)

instance : (bimoduleSum K).Additive :=
  inferInstanceAs (familySum fun A => K.obj (Opposite.op A)).Additive

variable [IsLinearBimodule K]

theorem bimodule_map_apply {A' A : C} (r : k) (f g : A' ⟶ A) {B : D}
    (y : (K.obj (Opposite.op A)).obj.obj B) :
    (K.map (r • f + g).op).hom.app B y =
      r • (K.map f.op).hom.app B y + (K.map g.op).hom.app B y :=
  ConcreteCategory.congr_hom
    (congrArg (fun φ => φ.hom.app B) (IsLinearBimodule.map_linear (K := K) r f g)) y

/-- The action of `C` on the bimodule, as a map from the summand at `A', A`. -/
def leftActLin (A' A : C) (B : D) :
    (A' ⟶ A) ⊗[k] (K.obj (Opposite.op A)).obj.obj B →ₗ[k]
      (K.obj (Opposite.op A')).obj.obj B :=
  TensorProduct.lift (LinearMap.mk₂ k (fun f y => (K.map f.op).hom.app B y)
    (fun f g y => by simpa using bimodule_map_apply K (1 : k) f g y)
    (fun r f y => by
      have h0 : (K.map (0 : A' ⟶ A).op).hom.app B y = 0 := by
        simpa using bimodule_map_apply K (1 : k) (0 : A' ⟶ A) 0 y
      simpa using (bimodule_map_apply K r f 0 y).trans (congrArg (_ + ·) h0))
    (fun f y y' => map_add _ y y') (fun r f y => map_smul _ r y))

/-- Multiplication of two neighbouring factors on the summand at `A', A`. -/
def pairActLin (M : RightModule k C) (A' A : C) (B : D) :
    (M.obj.obj A' ⊗[k] (A' ⟶ A)) ⊗[k] (K.obj (Opposite.op A)).obj.obj B →ₗ[k]
      ((bimoduleSum K).obj M).obj.obj B :=
  incl (fun A => K.obj (Opposite.op A)) M A' B ∘ₗ (leftActLin K A' A B).lTensor (M.obj.obj A') ∘ₗ
    (TensorProduct.assoc k _ _ _).toLinearMap

open scoped Classical in
/-- Multiplication of two neighbouring factors at an object of `D`. -/
def actAt (M : RightModule k C) (B : D) :
    ((bimoduleSum K).obj ((freeCover k C).obj M)).obj.obj B →ₗ[k]
      ((bimoduleSum K).obj M).obj.obj B :=
  DirectSum.toModule k C _ fun A => TensorProduct.lift
    (DirectSum.toModule k C _ fun A' => TensorProduct.curry (pairActLin K M A' A B))

theorem actAt_incl (M : RightModule k C) (A' A : C) (B : D) (x : M.obj.obj A')
    (f : A' ⟶ A) (y : (K.obj (Opposite.op A)).obj.obj B) :
    actAt K M B (incl _ ((freeCover k C).obj M) A B (incl (corep k) M A' A (x ⊗ₜ f) ⊗ₜ y)) =
      incl _ M A' B (x ⊗ₜ (K.map f.op).hom.app B y) := by
  classical
  unfold actAt incl
  erw [DirectSum.toModule_lof, TensorProduct.lift.tmul, DirectSum.toModule_lof]
  rfl

omit [IsLinearBimodule K] in
/-- Maps out of two nested sums agree if they do on the summands. -/
theorem freeCover_hom_ext {M : RightModule k C} {N : RightModule k D}
    {φ ψ : (bimoduleSum K).obj ((freeCover k C).obj M) ⟶ N}
    (h : ∀ (A' A : C) (B : D) (x : M.obj.obj A') (f : A' ⟶ A)
      (y : (K.obj (Opposite.op A)).obj.obj B),
      φ.hom.app B (incl _ ((freeCover k C).obj M) A B (incl (corep k) M A' A (x ⊗ₜ f) ⊗ₜ y)) =
        ψ.hom.app B (incl _ ((freeCover k C).obj M) A B (incl (corep k) M A' A (x ⊗ₜ f) ⊗ₜ y))) :
    φ = ψ := by
  refine familySum_hom_ext fun A B z y => ?_
  classical
  have key : ((φ.hom.app B).hom ∘ₗ incl _ ((freeCover k C).obj M) A B) ∘ₗ
      (TensorProduct.mk k _ _).flip y =
      ((ψ.hom.app B).hom ∘ₗ incl _ ((freeCover k C).obj M) A B) ∘ₗ
        (TensorProduct.mk k _ _).flip y :=
    DirectSum.linearMap_ext k fun A' => TensorProduct.ext' fun x f => h A' A B x f y
  exact LinearMap.congr_fun key z

/-- Two neighbouring factors multiplied: `⨁ A' A, (M A' ⊗ C(A', A)) ⊗ K A ⟶ ⨁ A', M A' ⊗ K A'`. -/
def bimoduleAct : freeCover k C ⋙ bimoduleSum K ⟶ bimoduleSum K where
  app M := ObjectProperty.homMk
    { app := fun B => ModuleCat.ofHom (actAt K M B)
      naturality := fun B B' g => ModuleCat.hom_ext <| by
        classical
        refine DirectSum.linearMap_ext k fun A => TensorProduct.ext ?_
        refine DirectSum.linearMap_ext k fun A' => TensorProduct.ext' fun x f =>
          LinearMap.ext fun y => ?_
        show actAt K M B' (((bimoduleSum K).obj ((freeCover k C).obj M)).obj.map g
            (incl _ _ A B (incl (corep k) M A' A (x ⊗ₜ f) ⊗ₜ y))) =
          ((bimoduleSum K).obj M).obj.map g (actAt K M B
            (incl _ _ A B (incl (corep k) M A' A (x ⊗ₜ f) ⊗ₜ y)))
        erw [familySum_map_incl, actAt_incl, actAt_incl, familySum_map_incl]
        exact congrArg (fun z => incl _ M A' B' (x ⊗ₜ z))
          (ConcreteCategory.congr_hom ((K.map f.op).hom.naturality g) y) }
  naturality {M N} φ := freeCover_hom_ext K fun A' A B x f y => by
    show actAt K N B (((bimoduleSum K).map ((freeCover k C).map φ)).hom.app B
        (incl _ _ A B (incl (corep k) M A' A (x ⊗ₜ f) ⊗ₜ y))) =
      ((bimoduleSum K).map φ).hom.app B (actAt K M B
        (incl _ _ A B (incl (corep k) M A' A (x ⊗ₜ f) ⊗ₜ y)))
    rw [actAt_incl]
    erw [familySum_map_app_incl, familySum_map_app_incl, familySum_map_app_incl]
    exact actAt_incl K N A' A B _ f y

theorem bimoduleAct_app_incl (M : RightModule k C) (A' A : C) (B : D) (x : M.obj.obj A')
    (f : A' ⟶ A) (y : (K.obj (Opposite.op A)).obj.obj B) :
    ((bimoduleAct K).app M).hom.app B
        (incl _ ((freeCover k C).obj M) A B (incl (corep k) M A' A (x ⊗ₜ f) ⊗ₜ y)) =
      incl _ M A' B (x ⊗ₜ (K.map f.op).hom.app B y) :=
  actAt_incl K M A' A B x f y

/-- Multiplying three neighbouring factors in either order gives the same. -/
theorem bimoduleAct_assoc (M : RightModule k C) :
    (bimoduleAct K).app ((freeCover k C).obj M) ≫ (bimoduleAct K).app M =
      (bimoduleSum K).map ((freeCounit k C).app ((freeCover k C).obj M)) ≫
        (bimoduleAct K).app M :=
  freeCover_hom_ext K fun A₁ A B z f y => by
    classical
    show actAt K M B (actAt K ((freeCover k C).obj M) B
        (incl _ _ A B (incl (corep k) _ A₁ A (z ⊗ₜ f) ⊗ₜ y))) =
      actAt K M B (((bimoduleSum K).map ((freeCounit k C).app ((freeCover k C).obj M))).hom.app B
        (incl _ _ A B (incl (corep k) _ A₁ A (z ⊗ₜ f) ⊗ₜ y)))
    rw [actAt_incl]
    refine Eq.trans ?_ (congrArg (actAt K M B) ((familySum_map_app_incl _
      ((freeCounit k C).app ((freeCover k C).obj M)) A B _ y).trans
        (congrArg (fun z : ((freeCover k C).obj M).obj.obj A =>
            incl (fun A => K.obj (Opposite.op A)) ((freeCover k C).obj M) A B (z ⊗ₜ[k] y))
          (freeCounit_app_incl ((freeCover k C).obj M) A₁ A z f)))).symm
    have key : (actAt K M B ∘ₗ incl _ ((freeCover k C).obj M) A₁ B) ∘ₗ
        (TensorProduct.mk k _ _).flip ((K.map f.op).hom.app B y) =
      (actAt K M B ∘ₗ incl _ ((freeCover k C).obj M) A B) ∘ₗ
        (TensorProduct.mk k _ _).flip y ∘ₗ (((freeCover k C).obj M).obj.map f).hom := by
      refine DirectSum.linearMap_ext k fun A₂ => TensorProduct.ext' fun x g => ?_
      show actAt K M B (incl _ _ A₁ B (incl (corep k) M A₂ A₁ (x ⊗ₜ g) ⊗ₜ _)) =
        actAt K M B (incl _ _ A B
          (((freeCover k C).obj M).obj.map f (incl (corep k) M A₂ A₁ (x ⊗ₜ g)) ⊗ₜ y))
      refine (actAt_incl K M A₂ A₁ B x g _).trans ?_
      refine Eq.trans ?_ (congrArg (actAt K M B) (congrArg
        (fun z : ((freeCover k C).obj M).obj.obj A =>
          incl (fun A => K.obj (Opposite.op A)) ((freeCover k C).obj M) A B (z ⊗ₜ[k] y))
          (familySum_map_incl (corep k) M A₂ f x g))).symm
      refine Eq.trans ?_ (actAt_incl K M A₂ A B x (g ≫ f) y).symm
      refine congrArg (fun z => incl _ M A₂ B (x ⊗ₜ z)) ?_
      exact (ConcreteCategory.congr_hom
        (congrArg (fun φ => φ.hom.app B) (K.map_comp f.op g.op)) y).symm
    exact LinearMap.congr_fun key z

open AugmentedResolution (power diff)

variable {K}

/-- The powers of the free cover are functorial. -/
def powerMap {M N : RightModule k C} (φ : M ⟶ N) :
    ∀ n, power (freeCover k C) M n ⟶ power (freeCover k C) N n
  | 0 => φ
  | n + 1 => (freeCover k C).map (powerMap φ n)

theorem powerMap_id (M : RightModule k C) : ∀ n, powerMap (𝟙 M) n = 𝟙 _
  | 0 => rfl
  | n + 1 => (congrArg (freeCover k C).map (powerMap_id M n)).trans ((freeCover k C).map_id _)

theorem powerMap_comp {M N L : RightModule k C} (φ : M ⟶ N) (ψ : N ⟶ L) :
    ∀ n, powerMap (φ ≫ ψ) n = powerMap φ n ≫ powerMap ψ n
  | 0 => rfl
  | n + 1 => (congrArg (freeCover k C).map (powerMap_comp φ ψ n)).trans
      ((freeCover k C).map_comp _ _)

theorem powerMap_comp_diff {M N : RightModule k C} (φ : M ⟶ N) :
    ∀ n, powerMap φ (n + 1) ≫ diff N (freeCounit k C) n =
      diff M (freeCounit k C) n ≫ powerMap φ n
  | 0 => (freeCounit k C).naturality φ
  | n + 1 => by
    have h := congrArg (freeCover k C).map (powerMap_comp_diff φ n)
    rw [Functor.map_comp, Functor.map_comp] at h
    show (freeCover k C).map ((freeCover k C).map (powerMap φ n)) ≫
        (AugmentedResolution.aug (freeCounit k C) _ - (freeCover k C).map _) =
      (AugmentedResolution.aug (freeCounit k C) _ - (freeCover k C).map _) ≫
        (freeCover k C).map (powerMap φ n)
    rw [Preadditive.comp_sub, Preadditive.sub_comp, AugmentedResolution.map_comp_aug]
    exact congrArg (_ - ·) h

variable (K)

/-- The action at an object, with its source written as a composite. -/
abbrev actMap (X : RightModule k C) :
    (bimoduleSum K).obj ((freeCover k C).obj X) ⟶ (bimoduleSum K).obj X :=
  (bimoduleAct K).app X

/-- The differential of the resolution, with its source written as a cover. -/
abbrev coverDiff (M : RightModule k C) (n : ℕ) :
    (freeCover k C).obj (power (freeCover k C) M n) ⟶ power (freeCover k C) M n :=
  diff M (freeCounit k C) n

/-- The differential of the bar complex from degree `-(n + 1)`. -/
def barDiff (M : RightModule k C) (n : ℕ) :
    (bimoduleSum K).obj ((freeCover k C).obj (power (freeCover k C) M n)) ⟶
      (bimoduleSum K).obj (power (freeCover k C) M n) :=
  actMap K (power (freeCover k C) M n) - (bimoduleSum K).map (coverDiff M n)

theorem actMap_sub_comp {X : RightModule k C} (d : (freeCover k C).obj X ⟶ X)
    (hd : AugmentedResolution.step (freeCounit k C) d ≫ d = 0) :
    (actMap K ((freeCover k C).obj X) -
        (bimoduleSum K).map (AugmentedResolution.step (freeCounit k C) d)) ≫
      (actMap K X - (bimoduleSum K).map d) = 0 := by
  have h1 : actMap K ((freeCover k C).obj X) ≫ actMap K X =
      (bimoduleSum K).map (AugmentedResolution.aug (freeCounit k C) ((freeCover k C).obj X)) ≫
        actMap K X := bimoduleAct_assoc K X
  have h2 : (bimoduleSum K).map ((freeCover k C).map d) ≫ actMap K X =
      actMap K ((freeCover k C).obj X) ≫ (bimoduleSum K).map d :=
    (bimoduleAct K).naturality d
  have h3 : (bimoduleSum K).map (AugmentedResolution.step (freeCounit k C) d) ≫
      (bimoduleSum K).map d = 0 := by
    rw [← Functor.map_comp, hd, Functor.map_zero]
  rw [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub, h3, h1]
  simp only [AugmentedResolution.step, Functor.map_sub, Preadditive.sub_comp, h2]
  abel

theorem barDiff_comp (M : RightModule k C) (n : ℕ) :
    barDiff K M (n + 1) ≫ barDiff K M n = 0 :=
  actMap_sub_comp K (coverDiff M n) (AugmentedResolution.diff_comp_diff M (freeCounit k C) n)

section NegDegrees

variable {V : Type*} [Category V] [HasZeroMorphisms V] [HasZeroObject V] (X : ℕ → V)
  (f : ∀ n, X (n + 1) ⟶ X n)

/-- The sequence `X n` placed in the degrees `-n`. -/
def negObj : ℤ → V
  | Int.negSucc n => X (n + 1)
  | Int.ofNat 0 => X 0
  | Int.ofNat (_ + 1) => 0

/-- The maps of the sequence by degrees. -/
def negD : ∀ p, negObj X p ⟶ negObj X (p + 1)
  | Int.negSucc (n + 1) => f (n + 1)
  | Int.negSucc 0 => f 0
  | Int.ofNat _ => 0

theorem negD_comp (h : ∀ n, f (n + 1) ≫ f n = 0) : ∀ p, negD X f p ≫ negD X f (p + 1) = 0
  | Int.negSucc (n + 2) => h (n + 1)
  | Int.negSucc 1 => h 0
  | Int.negSucc 0 => comp_zero
  | Int.ofNat _ => zero_comp

end NegDegrees

/-- The terms of the bar complex. -/
abbrev barObj (M : RightModule k C) : ℤ → RightModule k D :=
  negObj fun n => (bimoduleSum K).obj (power (freeCover k C) M n)

/-- The differentials by degrees. -/
def barD (M : RightModule k C) : ∀ p, barObj K M p ⟶ barObj K M (p + 1) :=
  negD (fun n => (bimoduleSum K).obj (power (freeCover k C) M n)) fun n => barDiff K M n

/-- The components of a map of bar complexes. -/
def barHom {M N : RightModule k C} (φ : M ⟶ N) : ∀ p, barObj K M p ⟶ barObj K N p
  | Int.negSucc n => (bimoduleSum K).map (powerMap φ (n + 1))
  | Int.ofNat 0 => (bimoduleSum K).map (powerMap φ 0)
  | Int.ofNat (_ + 1) => 0

theorem map_comp_actMap_sub {X Y : RightModule k C} (g : X ⟶ Y)
    {d : (freeCover k C).obj X ⟶ X} {d' : (freeCover k C).obj Y ⟶ Y}
    (h : (freeCover k C).map g ≫ d' = d ≫ g) :
    (bimoduleSum K).map ((freeCover k C).map g) ≫ (actMap K Y - (bimoduleSum K).map d') =
      (actMap K X - (bimoduleSum K).map d) ≫ (bimoduleSum K).map g := by
  have h1 : (bimoduleSum K).map ((freeCover k C).map g) ≫ actMap K Y =
      actMap K X ≫ (bimoduleSum K).map g := (bimoduleAct K).naturality g
  rw [Preadditive.sub_comp, Preadditive.comp_sub, h1, ← Functor.map_comp, h, Functor.map_comp]

theorem barDiff_naturality {M N : RightModule k C} (φ : M ⟶ N) (n : ℕ) :
    (bimoduleSum K).map (powerMap φ (n + 1)) ≫ barDiff K N n =
      barDiff K M n ≫ (bimoduleSum K).map (powerMap φ n) :=
  map_comp_actMap_sub K (powerMap φ n) (powerMap_comp_diff φ n)

theorem barD_comp (M : RightModule k C) (p : ℤ) : barD K M p ≫ barD K M (p + 1) = 0 :=
  negD_comp (fun n => (bimoduleSum K).obj (power (freeCover k C) M n)) (fun n => barDiff K M n)
    (fun n => barDiff_comp K M n) p

theorem barHom_comp_barD {M N : RightModule k C} (φ : M ⟶ N) :
    ∀ p, barHom K φ p ≫ barD K N p = barD K M p ≫ barHom K φ (p + 1)
  | Int.negSucc (n + 1) => barDiff_naturality K φ (n + 1)
  | Int.negSucc 0 => barDiff_naturality K φ 0
  | Int.ofNat _ => comp_zero.trans zero_comp.symm

omit [IsLinearBimodule K] in
theorem barHom_id (M : RightModule k C) : ∀ p, barHom K (𝟙 M) p = 𝟙 _
  | Int.negSucc n =>
    (congrArg (bimoduleSum K).map (powerMap_id M (n + 1))).trans ((bimoduleSum K).map_id _)
  | Int.ofNat 0 => (bimoduleSum K).map_id M
  | Int.ofNat (_ + 1) => (isZero_zero _).eq_of_src _ _

omit [IsLinearBimodule K] in
theorem barHom_comp {M N L : RightModule k C} (φ : M ⟶ N) (ψ : N ⟶ L) :
    ∀ p, barHom K (φ ≫ ψ) p = barHom K φ p ≫ barHom K ψ p
  | Int.negSucc n =>
    (congrArg (bimoduleSum K).map (powerMap_comp φ ψ (n + 1))).trans
      ((bimoduleSum K).map_comp _ _)
  | Int.ofNat 0 => (bimoduleSum K).map_comp φ ψ
  | Int.ofNat (_ + 1) => (isZero_zero _).eq_of_src _ _

/-- **The bar complex**, natural in the module. -/
def bar : RightModule k C ⥤ CochainComplex (RightModule k D) ℤ where
  obj M := CochainComplex.of (barObj K M) (barD K M) (barD_comp K M)
  map {M N} φ := CochainComplex.ofHom (barHom K φ) fun p => by
    simp only [CochainComplex.of_d]
    exact barHom_comp_barD K φ p
  map_id M := HomologicalComplex.hom_ext _ _ (barHom_id K M)
  map_comp φ ψ := HomologicalComplex.hom_ext _ _ (barHom_comp K φ ψ)

end CategoryTheory.Linear.RightModule
