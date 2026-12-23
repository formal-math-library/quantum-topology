import Canon.CategoryTheory.Bicategory.Basic
import Canon.CategoryTheory.Bicategory.Morita.Algebra
import Canon.CategoryTheory.Monoidal.Fusion.Morita
import Canon.CategoryTheory.Monoidal.Module.Finite
import Mathlib.LinearAlgebra.Dual.Defs

universe w u v u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ u₅ v₅

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction
  Functor.LaxLeftLinear Functor.LaxRightLinear

namespace CategoryTheory

namespace MoritaAlg

variable {K : Type u} [Field K]

/-- The embedding `Alg_K ↪ Cat_K` on objects: an algebra `A` goes to the category of left
`A`-modules (an object of `MoritaAlg K` is an `A : AlgCat K`).
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
abbrev leftModuleCat (A : AlgCat.{u} K) : Type (u + 1) :=
  ModuleCat.{u} A

/-- The category of left `A`-modules is `K`-linear, through `algebraMap K A`.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
instance leftModuleCat.linear (A : AlgCat.{u} K) : Linear K (leftModuleCat A) :=
  ModuleCat.Algebra.instLinear

variable (K) in
/-- Algebras `A`, `B` are *Morita equivalent* if they are equivalent objects of the Morita
2-category `Alg_K`: there are bimodules `M : A ⟶ B`, `N : B ⟶ A` with `A ≅ M ⊗_B N` and
`N ⊗_A M ≅ B` as bimodules.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §7.3.2, footnote 19.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §3.8.4, prose.
Catalogue: qt-def-morita-equivalence-2. -/
def MoritaEquivalent (A B : MoritaAlg K) : Prop :=
  Bicategory.Equivalent (MoritaAlg K) A B

end MoritaAlg

section Embedding

open TensorProduct
open scoped ModuleCat.Algebra

attribute [local instance] Bimod.monBicategory

noncomputable section

namespace MoritaAlg

variable {K : Type u} [Field K] {A B : AlgCat.{u} K}

/-- The balancing submodule of `M ⊗_K N`, spanned by `(m · b) ⊗ n - m ⊗ (b • n)`, for a 1-cell
`f : A ⟶ B` (an `(A, B)`-bimodule `M`) and a left `B`-module `N`.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
def balancingSubmodule (f : of A ⟶ of B) (N : leftModuleCat B) :
    Submodule K (f.hom.X ⊗[K] N) :=
  Submodule.span K {t | ∃ (x : f.hom.X) (b : B) (n : N),
    t = f.hom.actRight.hom (x ⊗ₜ[K] b) ⊗ₜ[K] n - x ⊗ₜ[K] (b • n)}

/-- `M ⊗_B N`, the quotient of `M ⊗_K N` by the balancing submodule.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
def RelTensor (f : of A ⟶ of B) (N : leftModuleCat B) : Type u :=
  (f.hom.X ⊗[K] N) ⧸ balancingSubmodule f N

/-- The additive group of `M ⊗_B N`.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
instance (f : of A ⟶ of B) (N : leftModuleCat B) : AddCommGroup (RelTensor f N) :=
  inferInstanceAs (AddCommGroup ((f.hom.X ⊗[K] N) ⧸ balancingSubmodule f N))

/-- The `K`-module `M ⊗_B N`.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
instance (f : of A ⟶ of B) (N : leftModuleCat B) : Module K (RelTensor f N) :=
  inferInstanceAs (Module K ((f.hom.X ⊗[K] N) ⧸ balancingSubmodule f N))

/-- The projection `M ⊗_K N → M ⊗_B N`.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
def RelTensor.mk (f : of A ⟶ of B) (N : leftModuleCat B) : f.hom.X ⊗[K] N →ₗ[K] RelTensor f N :=
  Submodule.mkQ _

/-- The left action `(a, x) ↦ a · x` of `A` on the bimodule `M`, as a `K`-bilinear map.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
def actLeftBil (f : of A ⟶ of B) : A →ₗ[K] f.hom.X →ₗ[K] f.hom.X :=
  (TensorProduct.mk K A f.hom.X).compr₂ f.hom.actLeft.hom

/-- The action `a ⊗ id` of `a ∈ A` on `M ⊗_K N`.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
def leftActTensor (f : of A ⟶ of B) (N : leftModuleCat B) (a : A) :
    f.hom.X ⊗[K] N →ₗ[K] f.hom.X ⊗[K] N :=
  TensorProduct.map (actLeftBil f a) LinearMap.id

/-- The action of `A` on `M ⊗_B N` through `M`, as a ring map to `K`-linear endomorphisms.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
def actionHom (f : of A ⟶ of B) (N : leftModuleCat B) :
    A →+* Module.End K (RelTensor f N) where
  toFun a := Submodule.mapQ _ _ (leftActTensor f N a) (by
    have hcomm : ∀ (x : f.hom.X) (b : B), f.hom.actRight.hom (actLeftBil f a x ⊗ₜ[K] b) =
        actLeftBil f a (f.hom.actRight.hom (x ⊗ₜ[K] b)) := fun x b =>
      congrArg (fun φ => φ.hom ((a ⊗ₜ[K] x) ⊗ₜ[K] b)) f.hom.middle_assoc
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, b, n, rfl⟩
    refine Submodule.subset_span ⟨actLeftBil f a x, b, n, ?_⟩
    simp only [leftActTensor, map_sub, TensorProduct.map_tmul, LinearMap.id_apply, hcomm])
  map_one' := by
    have hone : actLeftBil f 1 = LinearMap.id := by
      refine LinearMap.ext fun x => ?_
      have h := congrArg (fun φ => φ.hom ((1 : K) ⊗ₜ[K] x)) f.hom.one_actLeft
      change f.hom.actLeft.hom (algebraMap K A 1 ⊗ₜ[K] x) = (1 : K) • x at h
      rw [map_one, one_smul] at h
      exact h
    refine Submodule.linearMap_qext _ (TensorProduct.ext' fun x n => ?_)
    change Submodule.Quotient.mk (leftActTensor f N 1 (x ⊗ₜ[K] n)) =
      (Submodule.Quotient.mk (x ⊗ₜ[K] n) : RelTensor f N)
    simp only [leftActTensor, hone, TensorProduct.map_tmul, LinearMap.id_apply]
  map_mul' a a' := by
    have hmul : actLeftBil f (a * a') = actLeftBil f a ∘ₗ actLeftBil f a' :=
      LinearMap.ext fun x => congrArg (fun φ => φ.hom ((a ⊗ₜ[K] a') ⊗ₜ[K] x)) f.hom.left_assoc
    refine Submodule.linearMap_qext _ (TensorProduct.ext' fun x n => ?_)
    change Submodule.Quotient.mk (leftActTensor f N (a * a') (x ⊗ₜ[K] n)) =
      (Submodule.Quotient.mk (leftActTensor f N a (leftActTensor f N a' (x ⊗ₜ[K] n))) :
        RelTensor f N)
    simp only [leftActTensor, hmul, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.comp_apply]
  map_zero' := by
    refine Submodule.linearMap_qext _ (TensorProduct.ext' fun x n => ?_)
    change Submodule.Quotient.mk (leftActTensor f N 0 (x ⊗ₜ[K] n)) = (0 : RelTensor f N)
    simp only [leftActTensor, map_zero, TensorProduct.map_tmul, LinearMap.zero_apply,
      TensorProduct.zero_tmul, Submodule.Quotient.mk_zero]
    rfl
  map_add' a a' := by
    refine Submodule.linearMap_qext _ (TensorProduct.ext' fun x n => ?_)
    change Submodule.Quotient.mk (leftActTensor f N (a + a') (x ⊗ₜ[K] n)) =
      (Submodule.Quotient.mk (leftActTensor f N a (x ⊗ₜ[K] n)) +
        Submodule.Quotient.mk (leftActTensor f N a' (x ⊗ₜ[K] n)) : RelTensor f N)
    simp only [leftActTensor, map_add, TensorProduct.map_tmul, LinearMap.add_apply,
      LinearMap.id_apply, TensorProduct.add_tmul, Submodule.Quotient.mk_add]
    rfl

/-- The left `A`-module `M ⊗_B N`.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
noncomputable instance (f : of A ⟶ of B) (N : leftModuleCat B) : Module A (RelTensor f N) :=
  Module.compHom _ (actionHom f N)

/-- An `A`-linear map out of `M ⊗_B N` from a `K`-linear map commuting with the actions.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
def mkALinear {f f' : of A ⟶ of B} {N N' : leftModuleCat B}
    (φ : RelTensor f N →ₗ[K] RelTensor f' N')
    (hφ : ∀ a x n, φ (RelTensor.mk f N (actLeftBil f a x ⊗ₜ[K] n)) =
      a • φ (RelTensor.mk f N (x ⊗ₜ[K] n))) : RelTensor f N →ₗ[A] RelTensor f' N' where
  toFun := φ
  map_add' := φ.map_add
  map_smul' a q := by
    have : φ ∘ₗ actionHom f N a = actionHom f' N' a ∘ₗ φ :=
      Submodule.linearMap_qext _ (TensorProduct.ext' fun x n => hφ a x n)
    exact LinearMap.congr_fun this q

/-- `id ⊗ g : M ⊗_B N → M ⊗_B N'` for a `B`-linear `g`.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
noncomputable def relTensorMap (f : of A ⟶ of B) {N N' : leftModuleCat B} (g : N ⟶ N') :
    RelTensor f N →ₗ[K] RelTensor f N' :=
  Submodule.mapQ _ _ (TensorProduct.map LinearMap.id (g.hom.restrictScalars K)) (by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, b, n, rfl⟩
    refine Submodule.subset_span ⟨x, b, g n, ?_⟩
    simp only [map_sub, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.restrictScalars_apply, map_smul])

/-- `η ⊗ id : M ⊗_B N → M' ⊗_B N` for a bimodule map `η : M ⟶ M'`.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
def relTensorMap₂ {f f' : of A ⟶ of B} (η : f ⟶ f') (N : leftModuleCat B) :
    RelTensor f N →ₗ[K] RelTensor f' N :=
  Submodule.mapQ _ _ (TensorProduct.map η.hom.hom.hom LinearMap.id) (by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, b, n, rfl⟩
    refine Submodule.subset_span ⟨η.hom.hom x, b, n, ?_⟩
    have h : η.hom.hom (f.hom.actRight.hom (x ⊗ₜ[K] b)) =
        f'.hom.actRight.hom (η.hom.hom x ⊗ₜ[K] b) :=
      congrArg (fun φ => φ.hom (x ⊗ₜ[K] b)) η.hom.right_act_hom
    simp only [map_sub, TensorProduct.map_tmul, LinearMap.id_apply]
    rw [← h])

end MoritaAlg

end

end Embedding

section FunctorDual

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N]

/-- The category `Fun_C(M, N)` of right exact left `C`-module functors and left `C`-module
transformations; for `N = C` it is the functor dual `Fun_C(M, C)` of `_C M_D`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
instance LeftModuleFunctor.category [MonoidalLeftAction C M] [MonoidalLeftAction C N] :
    Category (LeftModuleFunctor k C M N) where
  Hom F G := {η : F.functor ⟶ G.functor // NatTrans.IsLeftLinear C η}
  id F := ⟨𝟙 F.functor, fun c m => by
    simp only [NatTrans.id_app, MonoidalLeftAction.actionHomRight_id, Category.id_comp,
      Category.comp_id]⟩
  comp α β := ⟨α.1 ≫ β.1, fun c m => by
    rw [NatTrans.comp_app, NatTrans.comp_app, MonoidalLeftAction.actionHomRight_comp,
      Category.assoc, β.2 c m, reassoc_of% (α.2 c m)]⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

/-- The category `Fun_D(M, N)` of right exact right `D`-module functors and right `D`-module
transformations; for `N = D` it is the functor dual `Fun_D(M, D)` of `_C M_D`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
instance RightModuleFunctor.category [MonoidalRightAction C M] [MonoidalRightAction C N] :
    Category (RightModuleFunctor k C M N) where
  Hom F G := {η : F.functor ⟶ G.functor // NatTrans.IsRightLinear C η}
  id F := ⟨𝟙 F.functor, fun m c => by
    simp only [NatTrans.id_app, MonoidalRightAction.id_actionHomLeft, Category.id_comp,
      Category.comp_id]⟩
  comp α β := ⟨α.1 ≫ β.1, fun m c => by
    rw [NatTrans.comp_app, NatTrans.comp_app, MonoidalRightAction.comp_actionHomLeft,
      Category.assoc, β.2 m c, reassoc_of% (α.2 m c)]⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

/-- The evaluation `(m, f) ↦ f m`, `M ⥤ Fun_C(M, N) ⥤ N`; for `N = C` it is the `D`-balanced
functor inducing the counit `ε₁ : M ⊠_D Fun_C(M, C) → C`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
@[simps]
def LeftModuleFunctor.evaluation [MonoidalLeftAction C M] [MonoidalLeftAction C N] :
    M ⥤ LeftModuleFunctor k C M N ⥤ N where
  obj m :=
    { obj F := F.functor.obj m
      map α := α.1.app m }
  map f := { app F := F.functor.map f, naturality _ _ α := (α.1.naturality f).symm }
  map_id m := by ext F; exact F.functor.map_id m
  map_comp f g := by ext F; exact F.functor.map_comp f g

end FunctorDual

section EmbeddingPlumbing

open TensorProduct
open scoped ModuleCat.Algebra

attribute [local instance] Bimod.monBicategory

namespace MoritaAlg

variable {K : Type u} [Field K] {A B : AlgCat.{u} K}

/-- `actLeftBil f a x = a · x`.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
theorem actLeftBil_apply (f : of A ⟶ of B) (a : A) (x : f.hom.X) :
    actLeftBil f a x = f.hom.actLeft.hom (a ⊗ₜ[K] x) :=
  rfl

/-- `a • [x ⊗ n] = [(a · x) ⊗ n]` in `M ⊗_B N`.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
theorem smul_mk (f : of A ⟶ of B) (N : leftModuleCat B) (a : A) (x : f.hom.X) (n : N) :
    a • RelTensor.mk f N (x ⊗ₜ[K] n) =
      RelTensor.mk f N (actLeftBil f a x ⊗ₜ[K] n) :=
  rfl

/-- `K`-linear maps out of `M ⊗_B N` agree if they agree on the classes `[x ⊗ n]`.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
theorem RelTensor.hom_ext {f : of A ⟶ of B} {N : leftModuleCat B} {P : Type*} [AddCommGroup P]
    [Module K P] {φ ψ : RelTensor f N →ₗ[K] P}
    (h : ∀ x n, φ (RelTensor.mk f N (x ⊗ₜ[K] n)) = ψ (RelTensor.mk f N (x ⊗ₜ[K] n))) : φ = ψ :=
  Submodule.linearMap_qext _ (TensorProduct.ext' h)

/-- `(id ⊗ g) [x ⊗ n] = [x ⊗ g n]`.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
theorem relTensorMap_mk (f : of A ⟶ of B) {N N' : leftModuleCat B} (g : N ⟶ N') (x : f.hom.X)
    (n : N) : relTensorMap f g (RelTensor.mk f N (x ⊗ₜ[K] n)) = RelTensor.mk f N' (x ⊗ₜ[K] g n) :=
  rfl

/-- `(η ⊗ id) [x ⊗ n] = [η x ⊗ n]`.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
theorem relTensorMap₂_mk {f f' : of A ⟶ of B} (η : f ⟶ f') (N : leftModuleCat B) (x : f.hom.X)
    (n : N) : relTensorMap₂ η N (RelTensor.mk f N (x ⊗ₜ[K] n)) =
      RelTensor.mk f' N (η.hom.hom x ⊗ₜ[K] n) :=
  rfl

end MoritaAlg

end EmbeddingPlumbing

section FunctorDualPlumbing

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N]

/-- Morphisms of `Fun_C(M, N)` are determined by their underlying natural transformations.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
@[ext]
theorem LeftModuleFunctor.hom_ext [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    {F G : LeftModuleFunctor k C M N} {α β : F ⟶ G} (h : α.1 = β.1) : α = β :=
  Subtype.ext h

/-- Morphisms of `Fun_D(M, N)` are determined by their underlying natural transformations.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
@[ext]
theorem RightModuleFunctor.hom_ext [MonoidalRightAction C M] [MonoidalRightAction C N]
    {F G : RightModuleFunctor k C M N} {α β : F ⟶ G} (h : α.1 = β.1) : α = β :=
  Subtype.ext h

end FunctorDualPlumbing

section EmbeddingFunctor

open TensorProduct
open scoped ModuleCat.Algebra

attribute [local instance] Bimod.monBicategory

noncomputable section

namespace MoritaAlg

variable {K : Type u} [Field K] {A B : AlgCat.{u} K}

/-- The embedding `Alg_K ↪ Cat_K` on 1-cells: an `(A, B)`-bimodule `M` goes to
`M ⊗_B − : B-Mod ⥤ A-Mod`. Direction against Freed: his 1-morphism `A₀ → A₁` is an
`(A₁, A₀)`-bimodule, so the 1-cell `M : A ⟶ B` of `MoritaAlg K` is his 1-morphism `B → A`, and
the functor `A₀-Mod → A₁-Mod` of his convention (he prints the embedding on objects only) is here
`B-Mod ⥤ A-Mod`: read on `MoritaAlg K` the assignment reverses 1-cells. Not claimed here: the
compositor `M ⊗_B (N ⊗_C −) ≅ (M ⊗_B N) ⊗_C −`.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
def leftModuleCatMap (f : of A ⟶ of B) : leftModuleCat B ⥤ leftModuleCat A where
  obj N := ModuleCat.of A (RelTensor f N)
  map g := ModuleCat.ofHom (mkALinear (relTensorMap f g) fun _ _ _ => rfl)
  map_id N := ModuleCat.hom_ext (LinearMap.ext fun q => LinearMap.congr_fun
    (RelTensor.hom_ext (φ := relTensorMap f (𝟙 N)) (ψ := LinearMap.id) fun _ _ => rfl) q)
  map_comp g g' := ModuleCat.hom_ext (LinearMap.ext fun q => LinearMap.congr_fun
    (RelTensor.hom_ext (φ := relTensorMap f (g ≫ g'))
      (ψ := relTensorMap f g' ∘ₗ relTensorMap f g) fun _ _ => rfl) q)

/-- `M ⊗_B −` is additive.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
instance (f : of A ⟶ of B) : (leftModuleCatMap f).Additive where
  map_add {N N' g g'} := ModuleCat.hom_ext (LinearMap.ext fun q => LinearMap.congr_fun
    (RelTensor.hom_ext (φ := relTensorMap f (g + g'))
      (ψ := relTensorMap f g + relTensorMap f g') fun x n => by
        simp only [relTensorMap_mk, LinearMap.add_apply, ModuleCat.hom_add,
          TensorProduct.tmul_add, map_add]) q)

/-- `M ⊗_B −` is `K`-linear.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
instance (f : of A ⟶ of B) : (leftModuleCatMap f).Linear K where
  map_smul {N N'} g r := by
    have hone : actLeftBil f 1 = LinearMap.id := by
      refine LinearMap.ext fun x => ?_
      have h := congrArg (fun φ => φ.hom ((1 : K) ⊗ₜ[K] x)) f.hom.one_actLeft
      change f.hom.actLeft.hom (algebraMap K A 1 ⊗ₜ[K] x) = (1 : K) • x at h
      rw [map_one, one_smul] at h
      exact h
    have halg : actLeftBil f (algebraMap K A r) = r • LinearMap.id := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, hone]
    exact ModuleCat.hom_ext (LinearMap.ext fun q => LinearMap.congr_fun
      (RelTensor.hom_ext (φ := relTensorMap f (r • g))
        (ψ := actionHom f N' (algebraMap K A r) ∘ₗ relTensorMap f g) fun x n => by
          change RelTensor.mk f N' (x ⊗ₜ[K] (r • g n)) =
            RelTensor.mk f N' (actLeftBil f (algebraMap K A r) x ⊗ₜ[K] g n)
          rw [halg, LinearMap.smul_apply, LinearMap.id_apply,
            TensorProduct.tmul_smul, TensorProduct.smul_tmul']) q)

/-- The embedding `Alg_K ↪ Cat_K` on 2-cells: a bimodule map `η : M ⟶ M'` goes to the natural
transformation `η ⊗_B − : M ⊗_B − ⟶ M' ⊗_B −`.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
def leftModuleCatMap₂ {f f' : of A ⟶ of B} (η : f ⟶ f') : leftModuleCatMap f ⟶ leftModuleCatMap f'
    where
  app N := ModuleCat.ofHom (mkALinear (relTensorMap₂ η N) fun a x n => by
    have h : η.hom.hom (actLeftBil f a x) = actLeftBil f' a (η.hom.hom x) :=
      congrArg (fun φ => φ.hom (a ⊗ₜ[K] x)) η.hom.left_act_hom
    change RelTensor.mk f' N (η.hom.hom (actLeftBil f a x) ⊗ₜ[K] n) =
      RelTensor.mk f' N (actLeftBil f' a (η.hom.hom x) ⊗ₜ[K] n)
    rw [h])
  naturality N N' g := ModuleCat.hom_ext (LinearMap.ext fun q => LinearMap.congr_fun
    (RelTensor.hom_ext (φ := relTensorMap₂ η N' ∘ₗ relTensorMap f g)
      (ψ := relTensorMap f' g ∘ₗ relTensorMap₂ η N) fun _ _ => rfl) q)

end MoritaAlg

end

end EmbeddingFunctor

section FunctorDualActions

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N]

namespace LeftModuleFunctor

/-- An isomorphism of `Fun_C(M, N)` from a left `C`-module natural isomorphism of the underlying
functors (the inverse is then a left `C`-module transformation).
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
@[simps]
def isoMk [MonoidalLeftAction C M] [MonoidalLeftAction C N] {F G : LeftModuleFunctor k C M N}
    (e : F.functor ≅ G.functor) (he : NatTrans.IsLeftLinear C e.hom) : F ≅ G where
  hom := ⟨e.hom, he⟩
  inv := ⟨e.inv, fun c n => by
    rw [← cancel_epi (c ⊴ₗ e.hom.app n), ← MonoidalLeftAction.actionHomRight_comp_assoc,
      Iso.hom_inv_id_app, MonoidalLeftAction.actionHomRight_id, Category.id_comp,
      reassoc_of% (he c n), Iso.hom_inv_id_app, Category.comp_id]⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

variable (D : Type u₄) [Category.{v₄} D] [MonoidalCategory D]

section RightAction

variable [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleAction C D M]
  [MonoidalLeftAction C N]
  [∀ d : D, (MonoidalRightAction.actionRight M d).Additive]
  [∀ d : D, (MonoidalRightAction.actionRight M d).Linear k]
  [∀ d : D, Limits.PreservesFiniteColimits (MonoidalRightAction.actionRight M d)]

/-- The object `F ⊙ᵣ d = F ⋙ (− ⊙ᵣ d)` of `Fun_C(N, M)`, for a `C`-`D`-bimodule category `M` with
`− ⊙ᵣ d` additive, `k`-linear and right exact; its lineator is built from the middle associator
of `M`. For `M = C` (`d = c`, `− ⊗ c`) this is the right `C`-action on `Fun_C(N, C)`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
@[simps functor]
abbrev actionRightObj (F : LeftModuleFunctor k C N M) (d : D) : LeftModuleFunctor k C N M
    where
  functor := F.functor ⋙ MonoidalRightAction.actionRight M d
  isRightExactLinear := by
    obtain ⟨_, _, _⟩ := F.isRightExactLinear
    exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- The right `D`-action on `Fun_C(N, M)` by post-composition, `F ⊙ᵣ d = F ⋙ (− ⊙ᵣ d)`, for a
`C`-`D`-bimodule category `M` on which each `− ⊙ᵣ d` is additive, `k`-linear and right exact. For
`M = C` it is the right `C`-action `F ↦ F(−) ⊗ c` on the functor dual `Fun_C(N, C)`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
instance rightAction : MonoidalRightAction D (LeftModuleFunctor k C N M) where
  actionObj F d := actionRightObj D F d
  actionHomLeft η d := ⟨Functor.whiskerRight η.1 (MonoidalRightAction.actionRight M d),
    fun c n => by
      have hη := η.2 c n
      simp only [Functor.whiskerRight_app, Functor.LeftLinear.comp_μₗ, Functor.comp_obj,
        μₗ_naturality_right_assoc, ← Functor.map_comp, hη, Category.assoc]⟩
  actionHomRight F _ _ g := ⟨Functor.whiskerLeft F.functor
      ((MonoidalRightAction.curriedAction D M).map g),
    fun c n => by
      have hg : NatTrans.IsLeftLinear C ((MonoidalRightAction.curriedAction D M).map g) :=
        ((BimoduleAction.rightMul C D M).map g).2
      simp only [Functor.whiskerLeft_app, Functor.LeftLinear.comp_μₗ, Functor.comp_obj,
        reassoc_of% (hg c (F.functor.obj n)), Category.assoc, NatTrans.naturality]⟩
  actionAssocIso F d d' := isoMk
    (NatIso.ofComponents (fun n => αᵣ (F.functor.obj n) d d') (fun f => by
      show F.functor.map f ⊵ᵣ (d ⊗ d') ≫ _ = _ ≫ (F.functor.map f ⊵ᵣ d) ⊵ᵣ d'
      simp only [MonoidalRightAction.actionHomLeft_tensor, actionRightObj_functor,
        Functor.comp_obj, Category.assoc, Iso.inv_hom_id, Category.comp_id])) (fun c n => by
      show c ⊴ₗ (αᵣ (F.functor.obj n) d d').hom ≫
          (BimoduleAction.middleAssoc c (F.functor.obj n ⊙ᵣ d) d').inv ≫
            ((BimoduleAction.middleAssoc c (F.functor.obj n) d).inv ≫ μₗ F.functor c n ⊵ᵣ d) ⊵ᵣ d' =
        ((BimoduleAction.middleAssoc c (F.functor.obj n) (d ⊗ d')).inv ≫
          μₗ F.functor c n ⊵ᵣ (d ⊗ d')) ≫ (αᵣ (F.functor.obj (c ⊙ₗ n)) d d').hom
      simp only [MonoidalRightAction.comp_actionHomLeft, MonoidalRightAction.actionHomLeft_tensor,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have hp : c ⊴ₗ (αᵣ (F.functor.obj n) d d').hom ≫
          (BimoduleAction.middleAssoc c (F.functor.obj n ⊙ᵣ d) d').inv ≫
            (BimoduleAction.middleAssoc c (F.functor.obj n) d).inv ⊵ᵣ d' =
          (BimoduleAction.middleAssoc c (F.functor.obj n) (d ⊗ d')).inv ≫
            (αᵣ (c ⊙ₗ F.functor.obj n) d d').hom := by
        rw [← cancel_epi (BimoduleAction.middleAssoc c (F.functor.obj n) (d ⊗ d')).hom,
          reassoc_of% (BimoduleAction.pentagon_right c (F.functor.obj n) d d'),
          Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, MonoidalRightAction.hom_inv_actionHomLeft,
          Category.comp_id]
      rw [reassoc_of% hp])
  actionUnitIso F := isoMk
    (NatIso.ofComponents (fun n => ρᵣ (F.functor.obj n)) (fun f => by
      show F.functor.map f ⊵ᵣ 𝟙_ D ≫ _ = _ ≫ F.functor.map f
      simp only [MonoidalRightAction.unit_actionHomRight, actionRightObj_functor,
        Functor.comp_obj, Category.assoc, Iso.inv_hom_id, Category.comp_id])) (fun c n => by
      show c ⊴ₗ (ρᵣ (F.functor.obj n)).hom ≫ μₗ F.functor c n =
        ((BimoduleAction.middleAssoc c (F.functor.obj n) (𝟙_ D)).inv ≫
          μₗ F.functor c n ⊵ᵣ 𝟙_ D) ≫ (ρᵣ (F.functor.obj (c ⊙ₗ n))).hom
      simp only [MonoidalRightAction.unit_actionHomRight, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
      rw [← BimoduleAction.triangle_right (B := D)]
      simp only [Category.assoc, Iso.inv_hom_id_assoc])
  actionHom_def _ _ := rfl
  actionHomRight_id c F := by
    ext n
    exact MonoidalRightAction.actionHomRight_id c (F.functor.obj n)
  id_actionHomLeft c F := by
    ext n
    exact MonoidalRightAction.id_actionHomLeft c (F.functor.obj n)
  actionHom_comp f₁ f₂ g₁ g₂ := by
    ext n
    have h := MonoidalRightAction.actionHom_comp (f₁.1.app n) (f₂.1.app n) g₁ g₂
    simp only [MonoidalRightAction.actionHom_def] at h
    exact h
  actionAssocIso_hom_naturality f g h := by
    ext n
    have h' := MonoidalRightAction.actionAssocIso_hom_naturality (f.1.app n) g h
    simp only [MonoidalRightAction.actionHom_def] at h'
    exact h'
  actionUnitIso_hom_naturality f := by
    ext n
    exact MonoidalRightAction.actionUnitIso_hom_naturality (f.1.app n)
  actionHomRight_whiskerRight f c F := by
    ext n
    exact MonoidalRightAction.actionHomRight_whiskerRight f c (F.functor.obj n)
  whiskerRight_actionHomLeft c _ _ f F := by
    ext n
    exact MonoidalRightAction.whiskerRight_actionHomLeft c f (F.functor.obj n)
  actionHom_associator c₁ c₂ c₃ F := by
    ext n
    exact MonoidalRightAction.actionHom_associator c₁ c₂ c₃ (F.functor.obj n)
  actionHom_leftUnitor c F := by
    ext n
    exact MonoidalRightAction.actionHom_leftUnitor c (F.functor.obj n)
  actionHom_rightUnitor c F := by
    ext n
    exact MonoidalRightAction.actionHom_rightUnitor c (F.functor.obj n)

end RightAction

section LeftAction

variable (E : Type u₅) [Category.{v₅} E] [MonoidalCategory E]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N] [MonoidalRightAction E N]
  [BimoduleAction C E N]
  [∀ e : E, (MonoidalRightAction.actionRight N e).Additive]
  [∀ e : E, (MonoidalRightAction.actionRight N e).Linear k]
  [∀ e : E, Limits.PreservesFiniteColimits (MonoidalRightAction.actionRight N e)]

/-- The object `e ⊙ₗ F = (− ⊙ᵣ e) ⋙ F` of `Fun_C(N, M)`, for a `C`-`E`-bimodule category `N` with
`− ⊙ᵣ e` additive, `k`-linear and right exact; its lineator is built from the middle associator
of `N`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
@[simps functor]
abbrev actionLeftObj (e : E) (F : LeftModuleFunctor k C N M) : LeftModuleFunctor k C N M
    where
  functor := MonoidalRightAction.actionRight N e ⋙ F.functor
  isRightExactLinear := by
    obtain ⟨_, _, _⟩ := F.isRightExactLinear
    exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- The left `E`-action on `Fun_C(N, M)` by pre-composition, `e ⊙ₗ F = (− ⊙ᵣ e) ⋙ F`, for a
`C`-`E`-bimodule category `N` on which each `− ⊙ᵣ e` is additive, `k`-linear and right exact. For
`_C N_D` and `M = C` it is the left `D`-action `F ↦ F(− ⊙ᵣ d)` on the functor dual `Fun_C(N, C)`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
instance leftAction : MonoidalLeftAction E (LeftModuleFunctor k C N M) where
  actionObj e F := actionLeftObj E e F
  actionHomLeft g F := ⟨Functor.whiskerRight ((MonoidalRightAction.curriedAction E N).map g)
      F.functor,
    fun c n => by
      have hg : NatTrans.IsLeftLinear C ((MonoidalRightAction.curriedAction E N).map g) :=
        ((BimoduleAction.rightMul C E N).map g).2
      simp only [Functor.whiskerRight_app, Functor.LeftLinear.comp_μₗ, Functor.comp_obj,
        μₗ_naturality_right_assoc, ← Functor.map_comp, hg c n, Category.assoc]⟩
  actionHomRight e _ _ η := ⟨Functor.whiskerLeft (MonoidalRightAction.actionRight N e)
      η.1,
    fun c n => by
      have hη := η.2 c ((MonoidalRightAction.actionRight N e).obj n)
      simp only [Functor.whiskerLeft_app, Functor.LeftLinear.comp_μₗ, Functor.comp_obj,
        reassoc_of% hη, Category.assoc, NatTrans.naturality]⟩
  actionAssocIso e e' F := isoMk
    (NatIso.ofComponents (fun n => F.functor.mapIso (αᵣ n e e')) (fun {X Y} f => by
      show F.functor.map (f ⊵ᵣ (e ⊗ e')) ≫ F.functor.map (αᵣ Y e e').hom =
        F.functor.map (αᵣ X e e').hom ≫ F.functor.map ((f ⊵ᵣ e) ⊵ᵣ e')
      rw [← F.functor.map_comp, ← F.functor.map_comp]
      congr 1
      simp only [MonoidalRightAction.actionHomLeft_tensor, Category.assoc, Iso.inv_hom_id,
        Category.comp_id])) (fun c n => by
      show c ⊴ₗ F.functor.map (αᵣ n e e').hom ≫
          (μₗ F.functor c ((n ⊙ᵣ e) ⊙ᵣ e') ≫
            F.functor.map (BimoduleAction.middleAssoc c (n ⊙ᵣ e) e').inv) ≫
              F.functor.map ((BimoduleAction.middleAssoc c n e).inv ⊵ᵣ e') =
        (μₗ F.functor c (n ⊙ᵣ (e ⊗ e')) ≫
          F.functor.map (BimoduleAction.middleAssoc c n (e ⊗ e')).inv) ≫
            F.functor.map (αᵣ (c ⊙ₗ n) e e').hom
      simp only [Category.assoc, μₗ_naturality_right_assoc, ← F.functor.map_comp]
      have hp : c ⊴ₗ (αᵣ n e e').hom ≫ (BimoduleAction.middleAssoc c (n ⊙ᵣ e) e').inv ≫
            (BimoduleAction.middleAssoc c n e).inv ⊵ᵣ e' =
          (BimoduleAction.middleAssoc c n (e ⊗ e')).inv ≫ (αᵣ (c ⊙ₗ n) e e').hom := by
        rw [← cancel_epi (BimoduleAction.middleAssoc c n (e ⊗ e')).hom,
          reassoc_of% (BimoduleAction.pentagon_right c n e e'), Iso.hom_inv_id_assoc,
          Iso.hom_inv_id_assoc, MonoidalRightAction.hom_inv_actionHomLeft, Category.comp_id]
      rw [hp])
  actionUnitIso F := isoMk
    (NatIso.ofComponents (fun n => F.functor.mapIso (ρᵣ n)) (fun {X Y} f => by
      show F.functor.map (f ⊵ᵣ 𝟙_ E) ≫ F.functor.map (ρᵣ Y).hom =
        F.functor.map (ρᵣ X).hom ≫ F.functor.map f
      rw [← F.functor.map_comp, ← F.functor.map_comp]
      congr 1
      simp only [MonoidalRightAction.unit_actionHomRight, Category.assoc, Iso.inv_hom_id,
        Category.comp_id])) (fun c n => by
      show c ⊴ₗ F.functor.map (ρᵣ n).hom ≫ μₗ F.functor c n =
        (μₗ F.functor c (n ⊙ᵣ 𝟙_ E) ≫
          F.functor.map (BimoduleAction.middleAssoc c n (𝟙_ E)).inv) ≫
            F.functor.map (ρᵣ (c ⊙ₗ n)).hom
      simp only [Category.assoc, μₗ_naturality_right, ← F.functor.map_comp]
      rw [← BimoduleAction.triangle_right (B := E), Iso.inv_hom_id_assoc])
  actionHom_def _ _ := rfl
  actionHomRight_id _ _ := by
    ext n
    rfl
  id_actionHomLeft e F := by
    ext n
    exact (congrArg F.functor.map (MonoidalRightAction.actionHomRight_id e n)).trans
      (F.functor.map_id _)
  actionHom_comp {c c' c''} {F F' F''} f₁ f₂ g₁ g₂ := by
    ext n
    show F.functor.map (n ⊴ᵣ (f₁ ≫ f₂)) ≫ g₁.1.app (n ⊙ᵣ c'') ≫
        g₂.1.app (n ⊙ᵣ c'') =
      (F.functor.map (n ⊴ᵣ f₁) ≫ g₁.1.app (n ⊙ᵣ c')) ≫
        F'.functor.map (n ⊴ᵣ f₂) ≫ g₂.1.app (n ⊙ᵣ c'')
    simp only [MonoidalRightAction.actionHomRight_comp, Functor.map_comp, Category.assoc,
      NatTrans.naturality_assoc]
  actionAssocIso_hom_naturality {c₁ c₂ c₃ c₄} {F₁ F₂} f g h := by
    ext n
    show (F₁.functor.map (n ⊴ᵣ (f ⊗ₘ g)) ≫ h.1.app (n ⊙ᵣ (c₂ ⊗ c₄))) ≫
        F₂.functor.map (αᵣ n c₂ c₄).hom =
      F₁.functor.map (αᵣ n c₁ c₃).hom ≫ F₁.functor.map ((n ⊴ᵣ f) ⊵ᵣ c₃) ≫
        F₁.functor.map ((n ⊙ᵣ c₂) ⊴ᵣ g) ≫ h.1.app ((n ⊙ᵣ c₂) ⊙ᵣ c₄)
    have hN := MonoidalRightAction.actionAssocIso_hom_naturality (𝟙 n) f g
    simp only [MonoidalRightAction.actionHom_def, MonoidalRightAction.id_actionHomLeft,
      Category.id_comp] at hN
    rw [Category.assoc, ← h.1.naturality, ← F₁.functor.map_comp_assoc, hN]
    simp only [Functor.map_comp, Category.assoc]
  actionUnitIso_hom_naturality f := by
    ext n
    exact f.1.naturality (ρᵣ n).hom
  whiskerLeft_actionHomLeft c _ _ f F := by
    ext n
    have h := congrArg F.functor.map (MonoidalRightAction.whiskerRight_actionHomLeft c f n)
    simp only [Functor.map_comp] at h
    exact h
  whiskerRight_actionHomLeft c f F := by
    ext n
    have h := congrArg F.functor.map (MonoidalRightAction.actionHomRight_whiskerRight f c n)
    simp only [Functor.map_comp] at h
    exact h
  associator_actionHom c₁ c₂ c₃ F := by
    ext n
    have h := congrArg F.functor.map (MonoidalRightAction.actionHom_associator c₁ c₂ c₃ n)
    simp only [Functor.map_comp] at h
    exact h
  leftUnitor_actionHom c F := by
    ext n
    have h := congrArg F.functor.map (MonoidalRightAction.actionHom_leftUnitor c n)
    simp only [Functor.map_comp] at h
    exact h
  rightUnitor_actionHom c F := by
    ext n
    have h := congrArg F.functor.map (MonoidalRightAction.actionHom_rightUnitor c n)
    simp only [Functor.map_comp] at h
    exact h

end LeftAction

section Bimodule

variable (E : Type u₅) [Category.{v₅} E] [MonoidalCategory E]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleAction C D M]
  [∀ d : D, (MonoidalRightAction.actionRight M d).Additive]
  [∀ d : D, (MonoidalRightAction.actionRight M d).Linear k]
  [∀ d : D, Limits.PreservesFiniteColimits (MonoidalRightAction.actionRight M d)]
  [MonoidalLeftAction C N] [MonoidalRightAction E N] [BimoduleAction C E N]
  [∀ e : E, (MonoidalRightAction.actionRight N e).Additive]
  [∀ e : E, (MonoidalRightAction.actionRight N e).Linear k]
  [∀ e : E, Limits.PreservesFiniteColimits (MonoidalRightAction.actionRight N e)]

/-- The bimodule structure of `Fun_C(N, M)`, for bimodule categories `_C M_D` and `_C N_E` on
which each `− ⊙ᵣ d` and `− ⊙ᵣ e` is additive, `k`-linear and right exact: the left `E`-action
`leftAction` and the right `D`-action `rightAction`, with middle associator the identity of the
common underlying functor `(e ⊙ₗ F) ⊙ᵣ d = (− ⊙ᵣ e) ⋙ F ⋙ (− ⊙ᵣ d) = e ⊙ₗ (F ⊙ᵣ d)`. For `_C N_D`
and `M = C` it makes the functor dual `Fun_C(N, C)` a `D`-`C`-bimodule category.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
instance bimoduleAction : BimoduleAction E D (LeftModuleFunctor k C N M) where
  middleAssoc e F d := isoMk (Iso.refl _) (fun c n => by
    show c ⊴ₗ 𝟙 _ ≫ μₗ (MonoidalRightAction.actionRight N e ⋙ F.functor ⋙
        MonoidalRightAction.actionRight M d) c n =
      μₗ ((MonoidalRightAction.actionRight N e ⋙ F.functor) ⋙
        MonoidalRightAction.actionRight M d) c n ≫ 𝟙 _
    simp only [Functor.comp_obj, MonoidalLeftAction.actionHomRight_id,
      Functor.LeftLinear.comp_μₗ, MonoidalRightAction.curriedAction_obj_map, Functor.comp_map,
      Category.id_comp, MonoidalRightAction.comp_actionHomLeft, Category.comp_id]
    exact Category.assoc _ _ _)
  middleAssoc_naturality_left f F d := by
    ext n
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  middleAssoc_naturality_mid e _ _ η d := by
    ext n
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  middleAssoc_naturality_right e F _ _ h := by
    ext n
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  pentagon_left e e' F d := by
    ext n
    show 𝟙 _ ≫ _ = _ ≫ 𝟙 _ ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    rfl
  pentagon_right e F d d' := by
    ext n
    show 𝟙 _ ≫ _ = _ ≫ 𝟙 _ ⊵ᵣ d' ≫ 𝟙 _
    simp only [MonoidalRightAction.id_actionHomLeft, Category.comp_id]
    exact (Category.id_comp (obj := M) _).trans (Category.comp_id (obj := M) _).symm
  triangle_left F d := by
    ext n
    exact Category.id_comp _
  triangle_right e F := by
    ext n
    exact Category.id_comp _

end Bimodule

end LeftModuleFunctor

end FunctorDualActions

section FunctorDualRight

variable {k : Type w} [Field k] {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N]

namespace RightModuleFunctor

/-- An isomorphism of `Fun_D(M, N)` from a right `D`-module natural isomorphism of the underlying
functors (the inverse is then a right `D`-module transformation).
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
@[simps]
def isoMk [MonoidalRightAction D M] [MonoidalRightAction D N] {F G : RightModuleFunctor k D M N}
    (e : F.functor ≅ G.functor) (he : NatTrans.IsRightLinear D e.hom) : F ≅ G where
  hom := ⟨e.hom, he⟩
  inv := ⟨e.inv, fun m d => by
    rw [← cancel_epi (e.hom.app m ⊵ᵣ d), ← MonoidalRightAction.comp_actionHomLeft_assoc,
      Iso.hom_inv_id_app, MonoidalRightAction.id_actionHomLeft, Category.id_comp,
      reassoc_of% (he m d), Iso.hom_inv_id_app, Category.comp_id]⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

section LeftAction

variable (E : Type u₄) [Category.{v₄} E] [MonoidalCategory E]
  [MonoidalRightAction D M] [MonoidalRightAction D N] [MonoidalLeftAction E N]
  [BimoduleAction E D N]
  [∀ e : E, (MonoidalLeftAction.actionLeft N e).Additive]
  [∀ e : E, (MonoidalLeftAction.actionLeft N e).Linear k]
  [∀ e : E, Limits.PreservesFiniteColimits (MonoidalLeftAction.actionLeft N e)]

/-- The object `e ⊙ₗ F = F ⋙ (e ⊙ₗ −)` of `Fun_D(M, N)`, for an `E`-`D`-bimodule category `N`
with `e ⊙ₗ −` additive, `k`-linear and right exact; its lineator is built from the middle
associator of `N`. For `N = D` (`e = d`, `d ⊗ −`) this is the left `D`-action on `Fun_D(M, D)`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
@[simps functor]
abbrev actionLeftObj (e : E) (F : RightModuleFunctor k D M N) : RightModuleFunctor k D M N
    where
  functor := F.functor ⋙ MonoidalLeftAction.actionLeft N e
  isRightExactLinear := by
    obtain ⟨_, _, _⟩ := F.isRightExactLinear
    exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- The left `E`-action on `Fun_D(M, N)` by post-composition, `e ⊙ₗ F = F ⋙ (e ⊙ₗ −)`, for an
`E`-`D`-bimodule category `N` on which each `e ⊙ₗ −` is additive, `k`-linear and right exact. For
`N = D` it is the left `D`-action `F ↦ d ⊗ F(−)` on the functor dual `Fun_D(M, D)`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
instance leftAction : MonoidalLeftAction E (RightModuleFunctor k D M N) where
  actionObj e F := actionLeftObj E e F
  actionHomLeft g F := ⟨Functor.whiskerLeft F.functor
      ((MonoidalLeftAction.curriedAction E N).map g),
    fun m d => by
      have hg : NatTrans.IsRightLinear D ((MonoidalLeftAction.curriedAction E N).map g) :=
        ((BimoduleAction.leftMul E D N).map g).2
      simp only [Functor.whiskerLeft_app, Functor.RightLinear.comp_μᵣ, Functor.comp_obj,
        reassoc_of% (hg (F.functor.obj m) d), Category.assoc, NatTrans.naturality]⟩
  actionHomRight e _ _ η := ⟨Functor.whiskerRight η.1 (MonoidalLeftAction.actionLeft N e),
    fun m d => by
      have hη := η.2 m d
      simp only [Functor.whiskerRight_app, Functor.RightLinear.comp_μᵣ, Functor.comp_obj,
        μᵣ_naturality_left_assoc, ← Functor.map_comp, hη, Category.assoc]⟩
  actionAssocIso e e' F := isoMk
    (NatIso.ofComponents (fun m => αₗ e e' (F.functor.obj m)) (fun f => by
      show (e ⊗ e') ⊴ₗ F.functor.map f ≫ _ = _ ≫ e ⊴ₗ e' ⊴ₗ F.functor.map f
      simp only [MonoidalLeftAction.tensor_actionHomRight, actionLeftObj_functor,
        Functor.comp_obj, Category.assoc, Iso.inv_hom_id, Category.comp_id])) (fun m d => by
      show (αₗ e e' (F.functor.obj m)).hom ⊵ᵣ d ≫
          (BimoduleAction.middleAssoc e (e' ⊙ₗ F.functor.obj m) d).hom ≫
            e ⊴ₗ ((BimoduleAction.middleAssoc e' (F.functor.obj m) d).hom ≫
              e' ⊴ₗ μᵣ F.functor m d) =
        ((BimoduleAction.middleAssoc (e ⊗ e') (F.functor.obj m) d).hom ≫
          (e ⊗ e') ⊴ₗ μᵣ F.functor m d) ≫ (αₗ e e' (F.functor.obj (m ⊙ᵣ d))).hom
      simp only [MonoidalLeftAction.actionHomRight_comp, MonoidalLeftAction.tensor_actionHomRight,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [reassoc_of% (BimoduleAction.pentagon_left e e' (F.functor.obj m) d)])
  actionUnitIso F := isoMk
    (NatIso.ofComponents (fun m => λₗ (F.functor.obj m)) (fun f => by
      show 𝟙_ E ⊴ₗ F.functor.map f ≫ _ = _ ≫ F.functor.map f
      simp only [MonoidalLeftAction.unit_actionHomRight, actionLeftObj_functor,
        Functor.comp_obj, Category.assoc, Iso.inv_hom_id, Category.comp_id])) (fun m d => by
      show (λₗ (F.functor.obj m)).hom ⊵ᵣ d ≫ μᵣ F.functor m d =
        ((BimoduleAction.middleAssoc (𝟙_ E) (F.functor.obj m) d).hom ≫
          𝟙_ E ⊴ₗ μᵣ F.functor m d) ≫ (λₗ (F.functor.obj (m ⊙ᵣ d))).hom
      simp only [MonoidalLeftAction.unit_actionHomRight, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
      rw [reassoc_of% (BimoduleAction.triangle_left (A := E) (F.functor.obj m) d)])
  actionHom_def _ _ := rfl
  actionHomRight_id e F := by
    ext m
    exact MonoidalLeftAction.actionHomRight_id e (F.functor.obj m)
  id_actionHomLeft e F := by
    ext m
    exact MonoidalLeftAction.id_actionHomLeft e (F.functor.obj m)
  actionHom_comp f₁ f₂ g₁ g₂ := by
    ext m
    have h := MonoidalLeftAction.actionHom_comp f₁ f₂ (g₁.1.app m) (g₂.1.app m)
    simp only [MonoidalLeftAction.actionHom_def] at h
    exact h
  actionAssocIso_hom_naturality f g h := by
    ext m
    have h' := MonoidalLeftAction.actionAssocIso_hom_naturality f g (h.1.app m)
    simp only [MonoidalLeftAction.actionHom_def] at h'
    exact h'
  actionUnitIso_hom_naturality f := by
    ext m
    exact MonoidalLeftAction.actionUnitIso_hom_naturality (f.1.app m)
  whiskerLeft_actionHomLeft c _ _ f F := by
    ext m
    exact MonoidalLeftAction.whiskerLeft_actionHomLeft c f (F.functor.obj m)
  whiskerRight_actionHomLeft c f F := by
    ext m
    exact MonoidalLeftAction.whiskerRight_actionHomLeft c f (F.functor.obj m)
  associator_actionHom c₁ c₂ c₃ F := by
    ext m
    exact MonoidalLeftAction.associator_actionHom c₁ c₂ c₃ (F.functor.obj m)
  leftUnitor_actionHom c F := by
    ext m
    exact MonoidalLeftAction.leftUnitor_actionHom c (F.functor.obj m)
  rightUnitor_actionHom c F := by
    ext m
    exact MonoidalLeftAction.rightUnitor_actionHom c (F.functor.obj m)

end LeftAction

section RightAction

variable (C : Type u₅) [Category.{v₅} C] [MonoidalCategory C]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleAction C D M]
  [MonoidalRightAction D N]
  [∀ c : C, (MonoidalLeftAction.actionLeft M c).Additive]
  [∀ c : C, (MonoidalLeftAction.actionLeft M c).Linear k]
  [∀ c : C, Limits.PreservesFiniteColimits (MonoidalLeftAction.actionLeft M c)]

/-- The object `F ⊙ᵣ c = (c ⊙ₗ −) ⋙ F` of `Fun_D(M, N)`, for a `C`-`D`-bimodule category `M` with
`c ⊙ₗ −` additive, `k`-linear and right exact; its lineator is built from the middle associator
of `M`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
@[simps functor]
abbrev actionRightObj (F : RightModuleFunctor k D M N) (c : C) : RightModuleFunctor k D M N
    where
  functor := MonoidalLeftAction.actionLeft M c ⋙ F.functor
  isRightExactLinear := by
    obtain ⟨_, _, _⟩ := F.isRightExactLinear
    exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- The right `C`-action on `Fun_D(M, N)` by pre-composition, `F ⊙ᵣ c = (c ⊙ₗ −) ⋙ F`, for a
`C`-`D`-bimodule category `M` on which each `c ⊙ₗ −` is additive, `k`-linear and right exact. For
`N = D` it is the right `C`-action `F ↦ F(c ⊙ₗ −)` on the functor dual `Fun_D(M, D)`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
instance rightAction : MonoidalRightAction C (RightModuleFunctor k D M N) where
  actionObj F c := actionRightObj C F c
  actionHomLeft η c := ⟨Functor.whiskerLeft (MonoidalLeftAction.actionLeft M c) η.1,
    fun m d => by
      have hη := η.2 ((MonoidalLeftAction.actionLeft M c).obj m) d
      simp only [Functor.whiskerLeft_app, Functor.RightLinear.comp_μᵣ, Functor.comp_obj,
        reassoc_of% hη, Category.assoc, NatTrans.naturality]⟩
  actionHomRight F _ _ g := ⟨Functor.whiskerRight ((MonoidalLeftAction.curriedAction C M).map g)
      F.functor,
    fun m d => by
      have hg : NatTrans.IsRightLinear D ((MonoidalLeftAction.curriedAction C M).map g) :=
        ((BimoduleAction.leftMul C D M).map g).2
      simp only [Functor.whiskerRight_app, Functor.RightLinear.comp_μᵣ, Functor.comp_obj,
        μᵣ_naturality_left_assoc, ← Functor.map_comp, hg m d, Category.assoc]⟩
  actionAssocIso F c c' := isoMk
    (NatIso.ofComponents (fun m => F.functor.mapIso (αₗ c c' m)) (fun {X Y} f => by
      show F.functor.map ((c ⊗ c') ⊴ₗ f) ≫ F.functor.map (αₗ c c' Y).hom =
        F.functor.map (αₗ c c' X).hom ≫ F.functor.map (c ⊴ₗ c' ⊴ₗ f)
      rw [← F.functor.map_comp, ← F.functor.map_comp]
      congr 1
      simp only [MonoidalLeftAction.tensor_actionHomRight, Category.assoc, Iso.inv_hom_id,
        Category.comp_id])) (fun m d => by
      show F.functor.map (αₗ c c' m).hom ⊵ᵣ d ≫
          (μᵣ F.functor (c ⊙ₗ c' ⊙ₗ m) d ≫
            F.functor.map (BimoduleAction.middleAssoc c (c' ⊙ₗ m) d).hom) ≫
              F.functor.map (c ⊴ₗ (BimoduleAction.middleAssoc c' m d).hom) =
        (μᵣ F.functor ((c ⊗ c') ⊙ₗ m) d ≫
          F.functor.map (BimoduleAction.middleAssoc (c ⊗ c') m d).hom) ≫
            F.functor.map (αₗ c c' (m ⊙ᵣ d)).hom
      simp only [Category.assoc, μᵣ_naturality_left_assoc, ← F.functor.map_comp]
      rw [← BimoduleAction.pentagon_left])
  actionUnitIso F := isoMk
    (NatIso.ofComponents (fun m => F.functor.mapIso (λₗ m)) (fun {X Y} f => by
      show F.functor.map (𝟙_ C ⊴ₗ f) ≫ F.functor.map (λₗ Y).hom =
        F.functor.map (λₗ X).hom ≫ F.functor.map f
      rw [← F.functor.map_comp, ← F.functor.map_comp]
      congr 1
      simp only [MonoidalLeftAction.unit_actionHomRight, Category.assoc, Iso.inv_hom_id,
        Category.comp_id])) (fun m d => by
      show F.functor.map (λₗ m).hom ⊵ᵣ d ≫ μᵣ F.functor m d =
        (μᵣ F.functor (𝟙_ C ⊙ₗ m) d ≫
          F.functor.map (BimoduleAction.middleAssoc (𝟙_ C) m d).hom) ≫
            F.functor.map (λₗ (m ⊙ᵣ d)).hom
      simp only [Category.assoc, μᵣ_naturality_left, ← F.functor.map_comp,
        BimoduleAction.triangle_left])
  actionHom_def _ _ := rfl
  actionHomRight_id c F := by
    ext m
    exact (congrArg F.functor.map (MonoidalLeftAction.id_actionHomLeft c m)).trans
      (F.functor.map_id _)
  id_actionHomLeft _ _ := by
    ext m
    rfl
  actionHom_comp {c c' c''} {F F' F''} f₁ f₂ g₁ g₂ := by
    ext m
    show (f₁.1.app (c ⊙ₗ m) ≫ f₂.1.app (c ⊙ₗ m)) ≫ F''.functor.map ((g₁ ≫ g₂) ⊵ₗ m) =
      (f₁.1.app (c ⊙ₗ m) ≫ F'.functor.map (g₁ ⊵ₗ m)) ≫
        f₂.1.app (c' ⊙ₗ m) ≫ F''.functor.map (g₂ ⊵ₗ m)
    simp only [MonoidalLeftAction.comp_actionHomLeft, Functor.map_comp, Category.assoc,
      NatTrans.naturality_assoc]
  actionAssocIso_hom_naturality {F₁ F₂} {c₁ c₂ c₃ c₄} f g h := by
    ext m
    show (f.1.app ((c₁ ⊗ c₃) ⊙ₗ m) ≫ F₂.functor.map ((g ⊗ₘ h) ⊵ₗ m)) ≫
        F₂.functor.map (αₗ c₂ c₄ m).hom =
      F₁.functor.map (αₗ c₁ c₃ m).hom ≫ (f.1.app (c₁ ⊙ₗ c₃ ⊙ₗ m) ≫
        F₂.functor.map (g ⊵ₗ (c₃ ⊙ₗ m))) ≫ F₂.functor.map (c₂ ⊴ₗ h ⊵ₗ m)
    have hM := MonoidalLeftAction.actionAssocIso_hom_naturality g h (𝟙 m)
    simp only [MonoidalLeftAction.actionHom_def, MonoidalLeftAction.actionHomRight_id,
      Category.comp_id] at hM
    rw [Category.assoc, ← F₂.functor.map_comp, hM]
    simp only [Functor.map_comp, Category.assoc, NatTrans.naturality_assoc]
  actionUnitIso_hom_naturality f := by
    ext m
    exact f.1.naturality (λₗ m).hom
  actionHomRight_whiskerRight f c F := by
    ext m
    have h := congrArg F.functor.map (MonoidalLeftAction.whiskerRight_actionHomLeft c f m)
    simp only [Functor.map_comp] at h
    exact h
  whiskerRight_actionHomLeft c _ _ f F := by
    ext m
    have h := congrArg F.functor.map (MonoidalLeftAction.whiskerLeft_actionHomLeft c f m)
    simp only [Functor.map_comp] at h
    exact h
  actionHom_associator c₁ c₂ c₃ F := by
    ext m
    have h := congrArg F.functor.map (MonoidalLeftAction.associator_actionHom c₁ c₂ c₃ m)
    simp only [Functor.map_comp] at h
    exact h
  actionHom_leftUnitor c F := by
    ext m
    have h := congrArg F.functor.map (MonoidalLeftAction.leftUnitor_actionHom c m)
    simp only [Functor.map_comp] at h
    exact h
  actionHom_rightUnitor c F := by
    ext m
    have h := congrArg F.functor.map (MonoidalLeftAction.rightUnitor_actionHom c m)
    simp only [Functor.map_comp] at h
    exact h

end RightAction

section Bimodule

variable (C : Type u₅) [Category.{v₅} C] [MonoidalCategory C]
  (E : Type u₄) [Category.{v₄} E] [MonoidalCategory E]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleAction C D M]
  [∀ c : C, (MonoidalLeftAction.actionLeft M c).Additive]
  [∀ c : C, (MonoidalLeftAction.actionLeft M c).Linear k]
  [∀ c : C, Limits.PreservesFiniteColimits (MonoidalLeftAction.actionLeft M c)]
  [MonoidalLeftAction E N] [MonoidalRightAction D N] [BimoduleAction E D N]
  [∀ e : E, (MonoidalLeftAction.actionLeft N e).Additive]
  [∀ e : E, (MonoidalLeftAction.actionLeft N e).Linear k]
  [∀ e : E, Limits.PreservesFiniteColimits (MonoidalLeftAction.actionLeft N e)]

/-- The bimodule structure of `Fun_D(M, N)`, for bimodule categories `_C M_D` and `_E N_D` on
which each `c ⊙ₗ −` and `e ⊙ₗ −` is additive, `k`-linear and right exact: the left `E`-action
`leftAction` and the right `C`-action `rightAction`, with middle associator the identity of the
common underlying functor `(e ⊙ₗ F) ⊙ᵣ c = (c ⊙ₗ −) ⋙ F ⋙ (e ⊙ₗ −) = e ⊙ₗ (F ⊙ᵣ c)`. For
`N = D` it makes the functor dual `Fun_D(M, D)` a `D`-`C`-bimodule category.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
instance bimoduleAction : BimoduleAction E C (RightModuleFunctor k D M N) where
  middleAssoc e F c := isoMk (Iso.refl _) (fun m d => by
    show 𝟙 _ ⊵ᵣ d ≫ μᵣ ((MonoidalLeftAction.actionLeft M c ⋙ F.functor) ⋙
        MonoidalLeftAction.actionLeft N e) m d =
      μᵣ (MonoidalLeftAction.actionLeft M c ⋙ F.functor ⋙
        MonoidalLeftAction.actionLeft N e) m d ≫ 𝟙 _
    simp only [Functor.comp_obj, MonoidalRightAction.id_actionHomLeft,
      Functor.RightLinear.comp_μᵣ, Functor.comp_map, Category.id_comp, Functor.map_comp,
      Category.comp_id]
    exact (Category.assoc _ _ _).symm)
  middleAssoc_naturality_left f F c := by
    ext m
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  middleAssoc_naturality_mid e _ _ η c := by
    ext m
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  middleAssoc_naturality_right e F _ _ h := by
    ext m
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  pentagon_left e e' F c := by
    ext m
    show 𝟙 _ ≫ _ = _ ≫ 𝟙 _ ≫ e ⊴ₗ 𝟙 _
    simp only [MonoidalLeftAction.actionHomRight_id, Category.comp_id]
    exact (Category.id_comp (obj := N) _).trans (Category.comp_id (obj := N) _).symm
  pentagon_right e F c c' := by
    ext m
    show 𝟙 _ ≫ _ = _ ≫ 𝟙 _ ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    rfl
  triangle_left F c := by
    ext m
    exact Category.id_comp _
  triangle_right e F := by
    ext m
    exact Category.id_comp _

end Bimodule

end RightModuleFunctor

end FunctorDualRight

/-- `m : ι → M` is an *irredundant complete family of simple objects*: each `m i` is simple,
distinct indices give non-isomorphic objects, and every simple object is isomorphic to some `m i`
(that is, the `m i` represent each isomorphism class of simple objects exactly once).
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Remark 3.4.2.
Catalogue: qt-con-the-transpose-dual-functor-computing-adjoints-of-semisimple. -/
structure IsSimpleRepresentativeFamily {M : Type u₁} [Category.{v₁} M] [Preadditive M] {ι : Type*}
    (m : ι → M) : Prop where
  simple (i : ι) : Simple (m i)
  injective (i i' : ι) : Nonempty (m i ≅ m i') → i = i'
  complete (X : M) : Simple X → ∃ i, Nonempty (X ≅ m i)

/-- A *transpose-dual* of `F : M ⥤ N` relative to representatives `m i`, `n j` of the simple
objects of `M` and `N` (`IsSimpleRepresentativeFamily`): an additive `K`-linear functor `G : N ⥤ M`
with
`Hom(m i, G (n j)) ≅ F_ij*`, `F_ij = Hom(n j, F (m i))` the multiplicity space, balanced for the
actions of `End(m i)` and `End(n j)` (`multiplicityEquiv_comp`): so
`Hom(m i, G (n j)) ≅ F_ij*` as `End`-bimodules.
Regime: the source has finite semisimple bimodule categories; here `M`, `N` are any `K`-linear
categories, so this definition differs from the source, which works only in that regime.
Catalogue: qt-con-the-transpose-dual-functor-computing-adjoints-of-semisimple. -/
structure TransposeDual (K : Type w) [Field K] {M : Type u₁} [Category.{v₁} M] [Preadditive M]
    [Linear K M] {N : Type u₂} [Category.{v₂} N] [Preadditive N] [Linear K N] {ι κ : Type*}
    (m : ι → M) (n : κ → N) (F : M ⥤ N) where
  /-- The transpose-dual functor `G : N ⥤ M`. -/
  functor : N ⥤ M
  [additive : functor.Additive]
  [linear : functor.Linear K]
  /-- `m` represents the simple objects of `M`. -/
  isSimpleRepresentatives_left : IsSimpleRepresentativeFamily m
  /-- `n` represents the simple objects of `N`. -/
  isSimpleRepresentatives_right : IsSimpleRepresentativeFamily n
  /-- The multiplicity spaces of `G` are the duals of the transposed ones of `F`. -/
  multiplicityEquiv (i : ι) (j : κ) :
    (m i ⟶ functor.obj (n j)) ≃ₗ[K] Module.Dual K (n j ⟶ F.obj (m i))
  /-- Not printed: the multiplicity pairing is balanced for the actions of `End(m i)` and
  `End(n j)`. -/
  multiplicityEquiv_comp (i : ι) (j : κ) (ψ : m i ⟶ m i) (φ : n j ⟶ n j)
      (x : m i ⟶ functor.obj (n j)) (y : n j ⟶ F.obj (m i)) :
    multiplicityEquiv i j (ψ ≫ x ≫ functor.map φ) y = multiplicityEquiv i j x (φ ≫ y ≫ F.map ψ)

attribute [instance] TransposeDual.additive TransposeDual.linear

section Serre

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A *trivialization of the Serre automorphism* `C_{**}` of `C` in `TC`, equivalently an
`ΩS²`-homotopy fixed point structure on `C`: an invertible bimodule functor `C_{**} → C`, i.e. an
object `X` of the Drinfeld cocenter (`X ⊗ U ≅ U** ⊗ X`) with an inverse `X⁻¹`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.5.1, p. 75, prose.
Catalogue: qt-con-s-homotopy-fixed-point-structure-on-tc-from-a-trivialization. -/
structure SerreTrivialization where
  /-- The bimodule functor `C_{**} → C`, as its value `X` with twisted half-braiding. -/
  obj : DrinfeldCocenter C
  /-- The inverse object `X⁻¹`. -/
  inv : C
  /-- `X ⊗ X⁻¹ ≅ 𝟙`. -/
  unitIso : obj.1 ⊗ inv ≅ 𝟙_ C
  /-- `X⁻¹ ⊗ X ≅ 𝟙`. -/
  counitIso : inv ⊗ obj.1 ≅ 𝟙_ C

variable {C}

/-- An *`ΩΣRP²`-homotopy fixed point structure* extending the `ΩS²` one `T`, for the Radford
equivalence `R` (an object of the `(**)²`-twisted centre): an isomorphism `T ⊠_C T ≅ R`, i.e.
`X ⊗ X ≅ R` carrying the composite twisted half-braiding of `X ⊗ X` to that of `R`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.5.2, p. 76, prose.
Catalogue: qt-con-rp-homotopy-fixed-point-structure-on-tc-from-the-radford-equ. -/
structure SerreTrivialization.RadfordLift (T : SerreTrivialization C)
    (R : TwistedCenter ((rightDoubleDual C).monoidalPow 2)) where
  /-- The isomorphism `T ⊠_C T ≅ R_C` on underlying objects. -/
  iso : T.obj.1 ⊗ T.obj.1 ≅ R.1
  /-- `iso` intertwines `(X ⊗ X) ⊗ U ≅ U**** ⊗ (X ⊗ X)` with the half-braiding of `R`. -/
  comm (U : C) : iso.hom ▷ U ≫ (R.2.β U).hom =
    (α_ _ _ _).hom ≫ T.obj.1 ◁ (T.obj.2.β U).hom ≫ (α_ _ _ _).inv ≫
      (T.obj.2.β ((rightDoubleDual C).obj U)).hom ▷ T.obj.1 ≫ (α_ _ _ _).hom ≫
        (rightDoubleDual C).obj ((rightDoubleDual C).obj U) ◁ iso.hom

end Serre

end CategoryTheory
