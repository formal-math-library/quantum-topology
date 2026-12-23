import Canon.CategoryTheory.Monoidal.Fusion.Autoequivalence
import Canon.CategoryTheory.Monoidal.Fusion.Dualizable
import Canon.Lemmas.ComplementaryLemmas.CharacterFunctor
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Ideal.Prod
import Mathlib.Algebra.Group.Int.Units
import Mathlib.LinearAlgebra.Complex.Module

universe w u v u₁ v₁ u₂ v₂ u₃ v₃

open CategoryTheory MonoidalCategory Limits TensorProduct MonoidalLeftAction MonoidalRightAction

attribute [local instance] Bimod.monBicategory

namespace CategoryTheory.DualizableSanity

section Morita

variable (K : Type u) [Field K]

/-- The zero algebra `0` over `K`. -/
abbrev zeroAlg : AlgCat.{u} K := AlgCat.of K PUnit.{u + 1}

/-- Every left module over the zero algebra is zero: `A ↦ A-Mod` sends `0` to the zero category. -/
theorem leftModuleCat_zeroAlg_subsingleton (X : MoritaAlg.leftModuleCat (zeroAlg K)) :
    Subsingleton X :=
  haveI : Subsingleton (zeroAlg K) := inferInstanceAs (Subsingleton PUnit)
  Module.subsingleton (zeroAlg K) X

/-- `K-Mod` has a nonzero object, the regular module. -/
theorem leftModuleCat_self_nontrivial :
    ∃ X : MoritaAlg.leftModuleCat (AlgCat.of K K), Nontrivial X :=
  ⟨ModuleCat.of (AlgCat.of K K) (AlgCat.of K K), inferInstanceAs (Nontrivial K)⟩

/-- Morita equivalence is reflexive: the identity bimodule is invertible. -/
theorem moritaEquivalent_refl (A : MoritaAlg K) : MoritaAlg.MoritaEquivalent K A A :=
  ⟨𝟙 A, 𝟙 A, ⟨(λ_ (𝟙 A)).symm⟩, ⟨λ_ (𝟙 A)⟩⟩

variable {K} in
/-- A bimodule into the zero algebra is zero (its unit law forces `x = x · 1 = x · 0 = 0`). -/
theorem subsingleton_of_hom_zeroAlg {A : MoritaAlg K} (f : A ⟶ MoritaAlg.of (zeroAlg K)) :
    Subsingleton f.hom.X := by
  suffices h : ∀ z : f.hom.X, z = 0 from ⟨fun x y => (h x).trans (h y).symm⟩
  intro z
  have h := congrArg (fun φ => φ (z ⊗ₜ[K] (1 : K))) f.hom.actRight_one
  simp only [CategoryTheory.comp_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply,
    ModuleCat.MonoidalCategory.rightUnitor_hom_apply, one_smul] at h
  rw [← h]
  convert map_zero (ConcreteCategory.hom f.hom.actRight)
  convert TensorProduct.tmul_zero _ z
  all_goals rfl

/-- `K` is not Morita equivalent to the zero algebra. -/
theorem not_moritaEquivalent_zeroAlg :
    ¬ MoritaAlg.MoritaEquivalent K (MoritaAlg.of (AlgCat.of K K)) (MoritaAlg.of (zeroAlg K)) := by
  rintro ⟨f, g, ⟨η⟩, -⟩
  have hf := subsingleton_of_hom_zeroAlg f
  have ht : ∀ t : TensorProduct K f.hom.X g.hom.X, t = 0 := fun t =>
    TensorProduct.induction_on t rfl
      (fun x y => by rw [Subsingleton.elim x 0, TensorProduct.zero_tmul])
      (fun a b ha hb => by rw [ha, hb, add_zero])
  have hc : Subsingleton (f ≫ g).hom.X := by
    have hπ := (ModuleCat.epi_iff_surjective (coequalizer.π (f.hom.actRight ▷ g.hom.X)
      ((α_ _ _ _).hom ≫ f.hom.X ◁ g.hom.actLeft))).1 inferInstance
    refine ⟨fun a b => ?_⟩
    obtain ⟨a', rfl⟩ := hπ a
    obtain ⟨b', rfl⟩ := hπ b
    rw [ht a', ht b']
  have h1 : η.hom.hom.hom ≫ η.inv.hom.hom = 𝟙 _ := congrArg (fun t => t.hom.hom) η.hom_inv_id
  have h2 : ∀ x, η.inv.hom.hom (η.hom.hom.hom x) = x := fun x => by
    rw [← CategoryTheory.comp_apply, h1, CategoryTheory.id_apply]
  have key : (1 : K) = 0 := by
    have e := congrArg (ConcreteCategory.hom η.inv.hom.hom)
      (@Subsingleton.elim _ hc (η.hom.hom.hom (1 : K)) (η.hom.hom.hom (0 : K)))
    exact (h2 _).symm.trans (e.trans (h2 _))
  exact one_ne_zero key

end Morita

section Embedding

open MoritaAlg
open scoped ModuleCat.Algebra

variable {K : Type u} [Field K] (B : AlgCat.{u} K) (N : MoritaAlg.leftModuleCat B)

/-- The identity bimodule `B` acts on the right by multiplication. -/
theorem actRight_id (x b : B) : (𝟙 (of B) : of B ⟶ of B).hom.actRight.hom (x ⊗ₜ[K] b) = x * b :=
  rfl

/-- The `K`-bilinear action `(b, n) ↦ b • n` of `B` on `N`. -/
def smulBil : B →ₗ[K] N →ₗ[K] N :=
  LinearMap.mk₂ K (fun (b : B) (n : N) => b • n) add_smul
    (fun c b n => by
      change (c • b) • n = algebraMap K B c • (b • n)
      rw [Algebra.smul_def, mul_smul])
    smul_add
    (fun c b n => by
      change b • (algebraMap K B c • n) = algebraMap K B c • (b • n)
      rw [← mul_smul, ← mul_smul, Algebra.commutes])

/-- `smulBil B N b n = b • n`. -/
theorem smulBil_apply (b : B) (n : N) : smulBil B N b n = b • n :=
  rfl

/-- `B ⊗_B N → N`, `b ⊗ n ↦ b • n`. -/
noncomputable def unitRelTensorHom : RelTensor (𝟙 (of B)) N →ₗ[K] N :=
  (balancingSubmodule (𝟙 (of B)) N).liftQ
    (TensorProduct.lift (M := (𝟙 (of B) : of B ⟶ of B).hom.X) (smulBil B N))
    (by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, b, n, rfl⟩
      refine LinearMap.mem_ker.2 ?_
      rw [map_sub]
      change ((id x : B) * b) • n - (id x : B) • (b • n) = (0 : N)
      rw [mul_smul, sub_self])

/-- `unitRelTensorHom` sends the class `[x ⊗ n]` to `x • n`. -/
theorem unitRelTensorHom_mk (x : B) (n : N) :
    unitRelTensorHom B N (RelTensor.mk _ N (x ⊗ₜ[K] n)) = x • n :=
  rfl

/-- `B ⊗_B N ≅ N` as left `B`-modules. -/
noncomputable def unitRelTensorEquiv : RelTensor (𝟙 (of B)) N ≃ₗ[B] N where
  toFun := unitRelTensorHom B N
  map_add' := map_add _
  map_smul' b q := by
    have : unitRelTensorHom B N ∘ₗ actionHom (𝟙 (of B)) N b =
        smulBil B N b ∘ₗ unitRelTensorHom B N := RelTensor.hom_ext fun x n => by
      change (b * (id x : B)) • n = b • ((id x : B) • n)
      rw [mul_smul]
    exact LinearMap.congr_fun this q
  invFun n := RelTensor.mk _ N ((1 : B) ⊗ₜ[K] n)
  left_inv q := by
    have : (RelTensor.mk _ N ∘ₗ (TensorProduct.mk K B N 1)) ∘ₗ unitRelTensorHom B N =
        LinearMap.id := RelTensor.hom_ext fun x n => by
      change RelTensor.mk _ N ((1 : B) ⊗ₜ[K] ((id x : B) • n)) = RelTensor.mk _ N (x ⊗ₜ[K] n)
      refine (Submodule.Quotient.eq _).2 ?_
      have h : (1 : B) ⊗ₜ[K] ((id x : B) • n) - (id x : B) ⊗ₜ[K] n =
          -(((1 : B) * (id x : B)) ⊗ₜ[K] n - (1 : B) ⊗ₜ[K] ((id x : B) • n)) := by
        rw [one_mul, neg_sub]
      refine h ▸ Submodule.neg_mem _ (Submodule.subset_span ⟨id (1 : B), x, n, rfl⟩)
    exact LinearMap.congr_fun this q
  right_inv n := by
    exact one_smul B n

/-- The identity bimodule `B` acts on `B`-modules by a functor isomorphic to the identity:
`B ⊗_B N ≅ N`, naturally in `N`. -/
theorem nonempty_leftModuleCatMap_id_iso :
    Nonempty (leftModuleCatMap (𝟙 (of B)) ≅ 𝟭 (leftModuleCat B)) :=
  ⟨NatIso.ofComponents (fun N => (unitRelTensorEquiv B N).toModuleIso) fun {N N'} g =>
    ModuleCat.hom_ext (LinearMap.ext fun q => LinearMap.congr_fun
      (RelTensor.hom_ext (φ := unitRelTensorHom B N' ∘ₗ relTensorMap _ g)
        (ψ := (g.hom.restrictScalars K) ∘ₗ unitRelTensorHom B N) fun x n => by
          change (id x : B) • g n = g ((id x : B) • n)
          rw [map_smul]) q)⟩

end Embedding

section EmbeddingDirection

open MoritaAlg
open scoped ModuleCat.Algebra

variable {K : Type u} [Field K] {A B : AlgCat.{u} K}

/-- Direction of the embedding on a 1-cell `f : A ⟶ B` (an `(A, B)`-bimodule `M`, Freed's
1-morphism `B → A`): in the value `M ⊗_B N` of `leftModuleCatMap f` at a left `B`-module `N`, the
right `B`-action of `M` is balanced against `N`: `[(x · b) ⊗ n] = [x ⊗ (b • n)]`. -/
theorem relTensor_mk_actRight_tmul (f : of A ⟶ of B) (N : leftModuleCat B) (x : f.hom.X) (b : B)
    (n : N) : RelTensor.mk f N (f.hom.actRight.hom (x ⊗ₜ[K] b) ⊗ₜ[K] n) =
      RelTensor.mk f N (x ⊗ₜ[K] (b • n)) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨x, b, n, rfl⟩)

/-- The embedding on 2-cells preserves identities: `𝟙_M ⊗_B − = 𝟙`. -/
theorem leftModuleCatMap₂_id (f : of A ⟶ of B) :
    leftModuleCatMap₂ (𝟙 f) = 𝟙 (leftModuleCatMap f) := by
  ext N : 2
  exact ModuleCat.hom_ext (LinearMap.ext fun q => LinearMap.congr_fun
    (RelTensor.hom_ext (φ := relTensorMap₂ (𝟙 f) N) (ψ := LinearMap.id) fun _ _ => rfl) q)

/-- The embedding on 2-cells preserves vertical composition: `(θ ∘ η) ⊗_B − = (θ ⊗_B −) ∘
(η ⊗_B −)`; 2-cells keep their direction. -/
theorem leftModuleCatMap₂_comp {f f' f'' : of A ⟶ of B} (η : f ⟶ f') (θ : f' ⟶ f'') :
    leftModuleCatMap₂ (η ≫ θ) = leftModuleCatMap₂ η ≫ leftModuleCatMap₂ θ := by
  ext N : 2
  exact ModuleCat.hom_ext (LinearMap.ext fun q => LinearMap.congr_fun
    (RelTensor.hom_ext (φ := relTensorMap₂ (η ≫ θ) N)
      (ψ := relTensorMap₂ θ N ∘ₗ relTensorMap₂ η N) fun _ _ => rfl) q)

end EmbeddingDirection

section FunctorDual

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N]

/-- `Fun_C(M, N)` over a zero category `M`: all right exact module functors `M → N` are
isomorphic (each vanishes), so the functor category is trivial up to isomorphism. -/
theorem leftModuleFunctor_nonempty_iso_of_isZero [MonoidalLeftAction C M]
    [MonoidalLeftAction C N] (hM : ∀ m : M, IsZero m) (F G : LeftModuleFunctor k C M N) :
    Nonempty (F ≅ G) := by
  obtain ⟨_, -, -⟩ := F.isRightExactLinear
  obtain ⟨_, -, -⟩ := G.isRightExactLinear
  have hF : ∀ m, IsZero (F.functor.obj m) := fun m => F.functor.map_isZero (hM m)
  have hG : ∀ m, IsZero (G.functor.obj m) := fun m => G.functor.map_isZero (hM m)
  exact ⟨LeftModuleFunctor.isoMk (NatIso.ofComponents (fun m => (hF m).iso (hG m))
    fun _ => (hG _).eq_of_tgt _ _) fun _ _ => (hG _).eq_of_tgt _ _⟩

variable (D : Type u) [Category.{v} D] [MonoidalCategory D]

/-- Side check: `D` acts on the functor dual `Fun_C(M, N)` of `_C M_D` on the left by
pre-composition, `d ⊙ₗ F = F(− ⊙ᵣ d)`, not by post-composition. -/
theorem leftModuleFunctor_leftAction_functor [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [BimoduleAction C D M] [MonoidalLeftAction C N]
    [∀ d : D, (MonoidalRightAction.actionRight M d).Additive]
    [∀ d : D, (MonoidalRightAction.actionRight M d).Linear k]
    [∀ d : D, PreservesFiniteColimits (MonoidalRightAction.actionRight M d)]
    (d : D) (F : LeftModuleFunctor k C M N) :
    (d ⊙ₗ F).functor = MonoidalRightAction.actionRight M d ⋙ F.functor :=
  rfl

/-- Side check: for a `C`-`D`-bimodule target `N` (for instance `N = C`, `D = C`) the action on
`Fun_C(M, N)` is on the right, by post-composition `F ⊙ᵣ d = F(−) ⊙ᵣ d`. -/
theorem leftModuleFunctor_rightAction_functor [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    [MonoidalRightAction D N] [BimoduleAction C D N]
    [∀ d : D, (MonoidalRightAction.actionRight N d).Additive]
    [∀ d : D, (MonoidalRightAction.actionRight N d).Linear k]
    [∀ d : D, PreservesFiniteColimits (MonoidalRightAction.actionRight N d)]
    (F : LeftModuleFunctor k C M N) (d : D) :
    (F ⊙ᵣ d).functor = F.functor ⋙ MonoidalRightAction.actionRight N d :=
  rfl

/-- The source's case: on the functor dual `Fun_C(M, C)` (target `C`, with `C` acting on itself on
the right through `BimoduleAction.regular`) the right `C`-action is `F ⊙ᵣ c = F(−) ⊗ c`. -/
theorem leftModuleFunctor_rightAction_functor_self [Preadditive C] [Linear k C]
    [MonoidalLeftAction C M]
    [∀ c : C, (MonoidalRightAction.actionRight C c).Additive]
    [∀ c : C, (MonoidalRightAction.actionRight C c).Linear k]
    [∀ c : C, PreservesFiniteColimits (MonoidalRightAction.actionRight C c)]
    (F : LeftModuleFunctor k C M C) (c : C) :
    (F ⊙ᵣ c).functor = F.functor ⋙ tensorRight c :=
  rfl

/-- Side check: `C` acts on `Fun_D(M, N)` of `_C M_D` on the right by pre-composition,
`F ⊙ᵣ c = F(c ⊙ₗ −)`, not by post-composition. -/
theorem rightModuleFunctor_rightAction_functor [MonoidalLeftAction C M]
    [MonoidalRightAction D M] [BimoduleAction C D M] [MonoidalRightAction D N]
    [∀ c : C, (MonoidalLeftAction.actionLeft M c).Additive]
    [∀ c : C, (MonoidalLeftAction.actionLeft M c).Linear k]
    [∀ c : C, PreservesFiniteColimits (MonoidalLeftAction.actionLeft M c)]
    (F : RightModuleFunctor k D M N) (c : C) :
    (F ⊙ᵣ c).functor = MonoidalLeftAction.actionLeft M c ⋙ F.functor :=
  rfl

/-- Side check: for a `C`-`D`-bimodule target `N` the action of `C` on `Fun_D(M, N)` is on the left,
by post-composition `c ⊙ₗ F = c ⊙ₗ F(−)`. -/
theorem rightModuleFunctor_leftAction_functor [MonoidalRightAction D M]
    [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleAction C D N]
    [∀ c : C, (MonoidalLeftAction.actionLeft N c).Additive]
    [∀ c : C, (MonoidalLeftAction.actionLeft N c).Linear k]
    [∀ c : C, PreservesFiniteColimits (MonoidalLeftAction.actionLeft N c)]
    (c : C) (F : RightModuleFunctor k D M N) :
    (c ⊙ₗ F).functor = F.functor ⋙ MonoidalLeftAction.actionLeft N c :=
  rfl

/-- The source's case for `Fun_D(M, D)` (target `D`, acting on itself on the left): the left
`D`-action is `d ⊙ₗ F = d ⊗ F(−)`. -/
theorem rightModuleFunctor_leftAction_functor_self [Preadditive D] [Linear k D]
    [MonoidalRightAction D M]
    [∀ d : D, (MonoidalLeftAction.actionLeft D d).Additive]
    [∀ d : D, (MonoidalLeftAction.actionLeft D d).Linear k]
    [∀ d : D, PreservesFiniteColimits (MonoidalLeftAction.actionLeft D d)]
    (d : D) (F : RightModuleFunctor k D M D) :
    (d ⊙ₗ F).functor = F.functor ⋙ tensorLeft d :=
  rfl

end FunctorDual

section TransposeDual

variable (K : Type u) [Field K]

/-- The one-element family `{K}` of simple objects of `Vect_K`. -/
abbrev unitFamily : Unit → ModuleCat.{u} K := fun _ => ModuleCat.of K K

/-- `End(K) ≃ K`. -/
noncomputable def endEquiv : (ModuleCat.of K K ⟶ ModuleCat.of K K) ≃ₗ[K] K :=
  ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf K K K)

/-- `End(K)* ≃ K`. -/
noncomputable def dualEndEquiv : Module.Dual K (ModuleCat.of K K ⟶ ModuleCat.of K K) ≃ₗ[K] K :=
  (endEquiv K).symm.dualMap.trans (LinearMap.ringLmapEquivSelf K K K)

/-- `K` is a simple object of `Vect_K`. -/
theorem simple_self : Simple (ModuleCat.of K K) :=
  (simple_iff_isSimpleModule).2 inferInstance

/-- `{K}` represents the simple objects of `Vect_K`: every simple `K`-module is `≅ K`. -/
theorem unitFamily_isSimpleRepresentatives : IsSimpleRepresentativeFamily (unitFamily K) where
  simple _ := simple_self K
  injective _ _ _ := rfl
  complete X hX := by
    have : IsSimpleModule K X := (simple_iff_isSimpleModule' X).1 hX
    have : Nontrivial X := IsSimpleModule.nontrivial K X
    obtain ⟨v, hv⟩ := exists_ne (0 : X)
    exact ⟨(), ⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton K X v)
      ⟨smul_left_injective K hv, IsSimpleModule.toSpanSingleton_surjective K hv⟩).toModuleIso.symm⟩⟩

/-- The identity of `Vect_K` is its own transpose-dual (`F_11 = K`, `F_11* = K`). -/
theorem nonempty_transposeDual_id :
    Nonempty (TransposeDual K (unitFamily K) (unitFamily K) (𝟭 (ModuleCat.{u} K))) :=
  ⟨{ functor := 𝟭 _
     isSimpleRepresentatives_left := unitFamily_isSimpleRepresentatives K
     isSimpleRepresentatives_right := unitFamily_isSimpleRepresentatives K
     multiplicityEquiv := fun _ _ => (endEquiv K).trans (dualEndEquiv K).symm
     multiplicityEquiv_comp := fun _ _ ψ φ x y => by
       obtain ⟨a, rfl⟩ : ∃ a : K, ψ = a • 𝟙 (unitFamily K ()) :=
         ⟨ψ.hom 1, ModuleCat.hom_ext (LinearMap.ext_ring (by simp))⟩
       obtain ⟨b, rfl⟩ : ∃ b : K, φ = b • 𝟙 (unitFamily K ()) :=
         ⟨φ.hom 1, ModuleCat.hom_ext (LinearMap.ext_ring (by simp))⟩
       have key : ∀ (E : (ModuleCat.of K K ⟶ ModuleCat.of K K) ≃ₗ[K]
           Module.Dual K (ModuleCat.of K K ⟶ ModuleCat.of K K))
           (x y : ModuleCat.of K K ⟶ ModuleCat.of K K),
           E ((a • 𝟙 _) ≫ x ≫ (b • 𝟙 _)) y = E x ((b • 𝟙 _) ≫ y ≫ (a • 𝟙 _)) := by
         intro E x y
         simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id,
           smul_smul]
         rw [map_smul, LinearMap.smul_apply, map_smul, mul_comm]
       exact key _ x y }⟩

/-- The constant functor at `K` (which has the right multiplicity space `Hom(K, K) ≅ End(K)*`
but is not additive, sending `0` to `K`) is not the functor of any transpose-dual of the identity
of `Vect_K`. -/
theorem transposeDual_functor_not_iso_const
    (T : TransposeDual K (unitFamily K) (unitFamily K) (𝟭 (ModuleCat.{u} K))) :
    ¬ Nonempty (T.functor ≅ (Functor.const (ModuleCat.{u} K)).obj (ModuleCat.of K K)) := by
  rintro ⟨e⟩
  have hZ : IsZero (ModuleCat.of K PUnit.{u + 1}) := ModuleCat.isZero_of_subsingleton _
  have hK : IsZero (ModuleCat.of K K) := (T.functor.map_isZero hZ).of_iso (e.app _).symm
  have h := congrArg (fun g : ModuleCat.of K K ⟶ ModuleCat.of K K => g.hom (1 : K))
    (hK.eq_of_src (𝟙 _) 0)
  exact one_ne_zero h

/-- The empty family is not admissible on `Vect_K`: it misses the simple object `K`, so there is
no transpose-dual relative to it, whatever `n` and `F`. -/
theorem isEmpty_transposeDual_empty {κ : Type*} (n : κ → ModuleCat.{u} K)
    (F : ModuleCat.{u} K ⥤ ModuleCat.{u} K) :
    IsEmpty (TransposeDual K (Empty.elim : Empty → ModuleCat.{u} K) n F) :=
  ⟨fun T => (T.isSimpleRepresentatives_left.complete _ (simple_self K)).choose.elim⟩

/-- A transpose-dual of the identity of `Vect_K` does not vanish on `K` (the zero functor is not
one, although it receives a linear map from every multiplicity space). -/
theorem transposeDual_id_obj_not_isZero
    (T : TransposeDual K (unitFamily K) (unitFamily K) (𝟭 (ModuleCat.{u} K))) :
    ¬ IsZero (T.functor.obj (ModuleCat.of K K)) := by
  intro h
  have hs : Subsingleton (ModuleCat.of K K ⟶ T.functor.obj (ModuleCat.of K K)) :=
    ⟨fun a b => h.eq_of_tgt a b⟩
  let e : K ≃ (ModuleCat.of K K ⟶ T.functor.obj (ModuleCat.of K K)) :=
    ((dualEndEquiv K).symm.trans (T.multiplicityEquiv () ()).symm).toEquiv
  exact one_ne_zero (e.injective (@Subsingleton.elim _ hs _ _) : (1 : K) = 0)

end TransposeDual

section Serre

/-- `Discrete PUnit` (the trivial monoidal category) is right rigid, each object its own dual. -/
@[instance_reducible]
def discretePUnitRigid : RightRigidCategory (Discrete PUnit.{u + 1}) where
  rightDual X :=
    { rightDual := X
      exact :=
        { coevaluation' := eqToHom (Subsingleton.elim _ _)
          evaluation' := eqToHom (Subsingleton.elim _ _)
          coevaluation_evaluation' := Subsingleton.elim _ _
          evaluation_coevaluation' := Subsingleton.elim _ _ } }

attribute [local instance] discretePUnitRigid

/-- The unique twisted half-braiding in `Discrete PUnit`. -/
def unitTwistedHalfBraiding (Φ : Discrete PUnit.{u + 1} ⥤ Discrete PUnit.{u + 1}) [Φ.Monoidal]
    (X : Discrete PUnit.{u + 1}) : TwistedHalfBraiding Φ X where
  β _ := eqToIso (Subsingleton.elim _ _)
  monoidal _ _ := Subsingleton.elim _ _
  naturality _ := Subsingleton.elim _ _

/-- The trivial tensor category has a Serre trivialization. -/
theorem nonempty_serreTrivialization_discretePUnit :
    Nonempty (SerreTrivialization (Discrete PUnit.{u + 1})) :=
  ⟨{ obj := (⟨𝟙_ _, unitTwistedHalfBraiding _ _⟩ :
        Σ X, TwistedHalfBraiding (rightDoubleDual (Discrete PUnit.{u + 1})) X)
     inv := 𝟙_ _
     unitIso := eqToIso (Subsingleton.elim _ _)
     counitIso := eqToIso (Subsingleton.elim _ _) }⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- In a linear tensor category with nonzero unit, a Serre trivialization is never carried by a
zero object (the zero object of the cocenter is not invertible). -/
theorem serreTrivialization_obj_not_isZero [Preadditive C] [MonoidalPreadditive C]
    (h : ¬ IsZero (𝟙_ C)) (T : SerreTrivialization C) : ¬ IsZero T.obj.1 := by
  intro hX
  refine h (IsZero.of_iso ?_ T.counitIso.symm)
  rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.whiskerLeft_id, hX.eq_of_src (𝟙 _) 0,
    MonoidalPreadditive.whiskerLeft_zero]

/-- A Radford lift of `T` to `R` forces `R` to be nonzero (`R ≅ X ⊗ X` with `X` invertible). -/
theorem radfordLift_obj_not_isZero [Preadditive C] [MonoidalPreadditive C]
    (h : ¬ IsZero (𝟙_ C)) (T : SerreTrivialization C)
    (R : TwistedCenter ((rightDoubleDual C).monoidalPow 2)) (L : T.RadfordLift R) :
    ¬ IsZero R.1 := by
  intro hR
  have hXX : IsZero (T.obj.1 ⊗ T.obj.1) := hR.of_iso L.iso
  refine serreTrivialization_obj_not_isZero h T (IsZero.of_iso ?_
    ((ρ_ _).symm ≪≫ whiskerLeftIso _ T.unitIso.symm ≪≫ (α_ _ _ _).symm))
  rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.id_whiskerRight, hXX.eq_of_src (𝟙 _) 0,
    MonoidalPreadditive.zero_whiskerRight]

/-- The twisted half-braiding of `R` is that of `T ⊠_C T`, transported along `L.iso`. -/
theorem radfordLift_β_eq {T : SerreTrivialization C}
    {R : TwistedCenter ((rightDoubleDual C).monoidalPow 2)} (L : T.RadfordLift R) (U : C) :
    (R.2.β U).hom = L.iso.inv ▷ U ≫ (α_ _ _ _).hom ≫ T.obj.1 ◁ (T.obj.2.β U).hom ≫
      (α_ _ _ _).inv ≫ (T.obj.2.β ((rightDoubleDual C).obj U)).hom ▷ T.obj.1 ≫
        (α_ _ _ _).hom ≫ (rightDoubleDual C).obj ((rightDoubleDual C).obj U) ◁ L.iso.hom := by
  rw [← L.comm U]
  simp only [cancelIso]

/-- In the trivial tensor category every Serre trivialization lifts to every Radford datum. -/
theorem nonempty_radfordLift_discretePUnit (T : SerreTrivialization (Discrete PUnit.{u + 1}))
    (R : TwistedCenter ((rightDoubleDual (Discrete PUnit.{u + 1})).monoidalPow 2)) :
    Nonempty (T.RadfordLift R) :=
  ⟨⟨eqToIso (Subsingleton.elim _ _), fun _ => Subsingleton.elim _ _⟩⟩

end Serre

section TransposeDualModel

/-- `ℚ²` as an object of `Vect_ℚ`. -/
abbrev sqQ : ModuleCat.{0} ℚ := ModuleCat.of ℚ (Fin 2 → ℚ)

/-- `(ℚ²)*` as an object of `Vect_ℚ`. -/
abbrev dualSqQ : ModuleCat.{0} ℚ := ModuleCat.of ℚ (Module.Dual ℚ (Fin 2 → ℚ))

/-- `Hom(ℚ, W) ≃ W` for every `W : Vect_ℚ`. -/
noncomputable def homFromUnitEquiv (W : ModuleCat.{0} ℚ) : (ModuleCat.of ℚ ℚ ⟶ W) ≃ₗ[ℚ] W :=
  ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf ℚ ℚ W)

/-- `Hom(ℚ, ℚ ⊗ W) ≃ W`, through the left unitor. -/
noncomputable def homUnitTensorEquiv (W : ModuleCat.{0} ℚ) :
    (ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ ⊗ W) ≃ₗ[ℚ] W :=
  (homFromUnitEquiv (ModuleCat.of ℚ ℚ ⊗ W)).trans (λ_ W).toLinearEquiv

/-- The multiplicity space `F_11 = Hom(ℚ, ℚ ⊗ ℚ²)` of `− ⊗ ℚ²` is two-dimensional: the model
is not the identity's (`F_11 = ℚ`). -/
theorem finrank_multiplicity_tensorSq :
    Module.finrank ℚ (ModuleCat.of ℚ ℚ ⟶ (tensorRight sqQ).obj (ModuleCat.of ℚ ℚ)) = 2 :=
  (homUnitTensorEquiv sqQ).finrank_eq.trans (Module.finrank_fin_fun ℚ)

/-- The transpose-dual of `F = − ⊗ ℚ²` on `Vect_ℚ` (simple representatives `{ℚ}` on both sides)
is `G = − ⊗ (ℚ²)*`: `Hom(ℚ, G ℚ) ≅ (ℚ²)* = F_11*` with `F_11 = Hom(ℚ, ℚ ⊗ ℚ²) ≅ ℚ²` — the
source's formula `G(n_j) = ⊕ᵢ F_ij* ⊗ m_i`, which here is the adjoint `− ⊗ (ℚ²)*` of `− ⊗ ℚ²`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Remark 3.4.2.
Catalogue: qt-con-the-transpose-dual-functor-computing-adjoints-of-semisimple. -/
noncomputable def transposeDualTensorSq :
    TransposeDual ℚ (unitFamily ℚ) (unitFamily ℚ) (tensorRight sqQ) where
  functor := tensorRight dualSqQ
  isSimpleRepresentatives_left := unitFamily_isSimpleRepresentatives ℚ
  isSimpleRepresentatives_right := unitFamily_isSimpleRepresentatives ℚ
  multiplicityEquiv _ _ := (homUnitTensorEquiv dualSqQ).trans (homUnitTensorEquiv sqQ).dualMap
  multiplicityEquiv_comp _ _ ψ φ x y := by
    obtain ⟨a, rfl⟩ : ∃ a : ℚ, ψ = a • 𝟙 (unitFamily ℚ ()) :=
      ⟨ψ.hom 1, ModuleCat.hom_ext (LinearMap.ext_ring (by simp))⟩
    obtain ⟨b, rfl⟩ : ∃ b : ℚ, φ = b • 𝟙 (unitFamily ℚ ()) :=
      ⟨φ.hom 1, ModuleCat.hom_ext (LinearMap.ext_ring (by simp))⟩
    simp [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm]

/-- The transpose-dual functor of the model is `− ⊗ (ℚ²)*`, not the identity. -/
theorem transposeDualTensorSq_functor : transposeDualTensorSq.functor = tensorRight dualSqQ :=
  rfl

/-- `{ℚ}` represents the simple objects of `Vect_ℚ` (the family of the source's `Vect`, closed at
`K = ℚ`; one simple object, as `Vect` has). -/
theorem ratUnitFamily_isSimpleRepresentatives : IsSimpleRepresentativeFamily (unitFamily ℚ) :=
  unitFamily_isSimpleRepresentatives ℚ

end TransposeDualModel

section PairFamily

/-- The two maximal ideals `0 × ℚ` and `ℚ × 0` of the semisimple algebra `ℚ × ℚ`. -/
def pairIdeal : Bool → Ideal (ℚ × ℚ)
  | false => Ideal.prod ⊥ ⊤
  | true => Ideal.prod ⊤ ⊥

/-- The two simple `ℚ × ℚ`-modules `(ℚ × ℚ) ⧸ (0 × ℚ)` and `(ℚ × ℚ) ⧸ (ℚ × 0)` (each `≅ ℚ`
with `ℚ × ℚ` acting through one projection): a rank-2 semisimple category `Vect_ℚ × Vect_ℚ`. -/
abbrev pairFamily (b : Bool) : ModuleCat.{0} (ℚ × ℚ) :=
  ModuleCat.of (ℚ × ℚ) ((ℚ × ℚ) ⧸ pairIdeal b)

/-- `0 × ℚ` and `ℚ × 0` are maximal ideals of `ℚ × ℚ`. -/
theorem pairIdeal_isMaximal (b : Bool) : (pairIdeal b).IsMaximal := by
  refine Ideal.isMaximal_iff.2 ⟨?_, fun J x hIJ hx hxJ => ?_⟩
  · cases b <;> simp [pairIdeal, Ideal.mem_prod]
  · cases b
    · have h1 : x.1 ≠ 0 := fun h => hx ((Ideal.mem_prod _ _).2 ⟨by simpa using h, trivial⟩)
      have hu : ((x.1⁻¹, 0) : ℚ × ℚ) * x ∈ J := J.mul_mem_left _ hxJ
      have hv : ((0, 1) : ℚ × ℚ) ∈ J := hIJ ((Ideal.mem_prod _ _).2 ⟨by simp, trivial⟩)
      have h11 : (1 : ℚ × ℚ) = (x.1⁻¹, 0) * x + (0, 1) := by ext <;> simp [h1]
      rw [h11]
      exact J.add_mem hu hv
    · have h2 : x.2 ≠ 0 := fun h => hx ((Ideal.mem_prod _ _).2 ⟨trivial, by simpa using h⟩)
      have hu : ((0, x.2⁻¹) : ℚ × ℚ) * x ∈ J := J.mul_mem_left _ hxJ
      have hv : ((1, 0) : ℚ × ℚ) ∈ J := hIJ ((Ideal.mem_prod _ _).2 ⟨trivial, by simp⟩)
      have h11 : (1 : ℚ × ℚ) = (0, x.2⁻¹) * x + (1, 0) := by ext <;> simp [h2]
      rw [h11]
      exact J.add_mem hu hv

/-- Both members of the family are simple. -/
theorem pairFamily_simple (b : Bool) : Simple (pairFamily b) :=
  simple_iff_isSimpleModule.2 (isSimpleModule_iff_quot_maximal.2
    ⟨pairIdeal b, pairIdeal_isMaximal b, ⟨LinearEquiv.refl _ _⟩⟩)

/-- The idempotent `(1, 0)` acts as the identity on `(ℚ × ℚ) ⧸ (0 × ℚ)`. -/
theorem smul_e₁_false (q : (ℚ × ℚ) ⧸ pairIdeal false) : ((1, 0) : ℚ × ℚ) • q = q := by
  induction q using Submodule.Quotient.induction_on with
  | H x =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    exact (Ideal.mem_prod _ _).2 ⟨by simp, trivial⟩

/-- The idempotent `(1, 0)` acts as zero on `(ℚ × ℚ) ⧸ (ℚ × 0)`. -/
theorem smul_e₁_true (q : (ℚ × ℚ) ⧸ pairIdeal true) : ((1, 0) : ℚ × ℚ) • q = 0 := by
  induction q using Submodule.Quotient.induction_on with
  | H x =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact (Ideal.mem_prod _ _).2 ⟨trivial, by simp⟩

/-- The two simple modules are not isomorphic (`(1, 0)` acts by `1` on one and by `0` on the
other). -/
theorem pairFamily_injective (b b' : Bool) (h : Nonempty (pairFamily b ≅ pairFamily b')) :
    b = b' := by
  obtain ⟨e⟩ := h
  have hf := e.toLinearEquiv.injective
  have hs := e.toLinearEquiv.map_smul ((1, 0) : ℚ × ℚ) (Submodule.Quotient.mk 1)
  cases b <;> cases b'
  · rfl
  · exfalso
    rw [smul_e₁_false, smul_e₁_true] at hs
    have h0 := hf (hs.trans (map_zero _).symm)
    rw [Submodule.Quotient.mk_eq_zero] at h0
    simp [pairIdeal, Ideal.mem_prod] at h0
  · exfalso
    rw [smul_e₁_true, smul_e₁_false, map_zero] at hs
    have h0 := hf (hs.symm.trans (map_zero _).symm)
    rw [Submodule.Quotient.mk_eq_zero] at h0
    simp [pairIdeal, Ideal.mem_prod] at h0
  · rfl

/-- Every simple `ℚ × ℚ`-module is isomorphic to a member of the family: a simple module is
`R ⧸ 𝔪` for a maximal (hence prime) ideal `𝔪`, and the primes of `ℚ × ℚ` are `0 × ℚ`, `ℚ × 0`. -/
theorem pairFamily_complete (X : ModuleCat.{0} (ℚ × ℚ)) (hX : Simple X) :
    ∃ b, Nonempty (X ≅ pairFamily b) := by
  have hs : IsSimpleModule (ℚ × ℚ) X := (simple_iff_isSimpleModule' X).1 hX
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 hs
  rcases (Ideal.ideal_prod_prime I).1 hI.isPrime with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · obtain rfl : p = ⊥ := @Ideal.eq_bot_of_prime ℚ _ p hp
    exact ⟨false, ⟨e.toModuleIso⟩⟩
  · obtain rfl : p = ⊥ := @Ideal.eq_bot_of_prime ℚ _ p hp
    exact ⟨true, ⟨e.toModuleIso⟩⟩

/-- `{(ℚ × ℚ) ⧸ (0 × ℚ), (ℚ × ℚ) ⧸ (ℚ × 0)}` is an irredundant complete family of simple objects of
the rank-2 semisimple category of `ℚ × ℚ`-modules.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Remark 3.4.2.
Catalogue: qt-con-the-transpose-dual-functor-computing-adjoints-of-semisimple. -/
theorem pairFamily_isSimpleRepresentatives : IsSimpleRepresentativeFamily pairFamily where
  simple := pairFamily_simple
  injective := pairFamily_injective
  complete := pairFamily_complete

end PairFamily

section SerreDegenerate

attribute [local instance] discretePUnitRigid

/-- The Serre trivialization of the trivial tensor category by its unit. -/
def serreTrivPUnit : SerreTrivialization (Discrete PUnit.{u + 1}) where
  obj := (⟨𝟙_ _, unitTwistedHalfBraiding _ _⟩ :
    Σ X, TwistedHalfBraiding (rightDoubleDual (Discrete PUnit.{u + 1})) X)
  inv := 𝟙_ _
  unitIso := eqToIso (Subsingleton.elim _ _)
  counitIso := eqToIso (Subsingleton.elim _ _)

/-- The trivial Radford datum of the trivial tensor category: the unit with its unique
`(**)²`-twisted half-braiding. -/
def radfordDatumPUnit :
    TwistedCenter ((rightDoubleDual (Discrete PUnit.{u + 1})).monoidalPow 2) :=
  (⟨𝟙_ _, unitTwistedHalfBraiding _ _⟩ :
    Σ X, TwistedHalfBraiding ((rightDoubleDual (Discrete PUnit.{u + 1})).monoidalPow 2) X)

/-- It lifts to the trivial Radford datum. -/
def radfordLiftPUnit : serreTrivPUnit.{u}.RadfordLift radfordDatumPUnit.{u} :=
  ⟨eqToIso (Subsingleton.elim _ _), fun _ => Subsingleton.elim _ _⟩

end SerreDegenerate

/-- `{(ℚ × ℚ) ⧸ (0 × ℚ), (ℚ × ℚ) ⧸ (ℚ × 0)}` represents the simple objects of the rank-2
semisimple category of `ℚ × ℚ`-modules (`pairFamily_isSimpleRepresentatives`).
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Remark 3.4.2.
Catalogue: qt-con-the-transpose-dual-functor-computing-adjoints-of-semisimple. -/
theorem pair_reps : IsSimpleRepresentativeFamily pairFamily :=
  pairFamily_isSimpleRepresentatives

noncomputable section

namespace GradedLines

/-- The objects of `Ln k G`. -/
structure Ln (k : Type) [Field k] (G : Type) [Group G] : Type where
  /-- The degree. -/ as : G

variable {k : Type} [Field k] {G : Type} [Group G]

/-- The scalars allowed from degree `g` to degree `h`. -/
def diag (k : Type) [Field k] {G : Type} (g h : G) : Submodule k k where
  carrier := {x | g ≠ h → x = 0}
  add_mem' {a b} ha hb hne := by rw [ha hne, hb hne, add_zero]
  zero_mem' _ := rfl
  smul_mem' c x hx hne := by rw [hx hne, smul_zero]

/-- The category structure of `Ln k G`. -/
instance : Category (Ln k G) where
  Hom X Y := ↥(diag k X.as Y.as)
  id _ := ⟨1, fun h => (h rfl).elim⟩
  comp {X Y Z} f g := ⟨f.1 * g.1, fun h => by
    by_cases hXY : X.as = Y.as
    · rw [g.2 (fun hYZ => h (hXY.trans hYZ)), mul_zero]
    · rw [f.2 hXY, zero_mul]⟩
  id_comp f := Subtype.ext (one_mul f.1)
  comp_id f := Subtype.ext (mul_one f.1)
  assoc f g h := Subtype.ext (mul_assoc f.1 g.1 h.1)

/-- The scalar of a morphism. -/
def v {X Y : Ln k G} (f : X ⟶ Y) : k := f.1

lemma hom_ext {X Y : Ln k G} {f g : X ⟶ Y} (h : v f = v g) : f = g := Subtype.ext h

/-- The morphism with scalar `x` between objects of equal degree. -/
def ofEq {A B : Ln k G} (h : A.as = B.as) (x : k) : A ⟶ B := ⟨x, fun h' => (h' h).elim⟩

/-- The isomorphism with scalar `u` between objects of equal degree. -/
def isoOfEq {A B : Ln k G} (h : A.as = B.as) (u : kˣ) : A ≅ B where
  hom := ofEq h u
  inv := ofEq h.symm ↑u⁻¹
  hom_inv_id := Subtype.ext (u.mul_inv)
  inv_hom_id := Subtype.ext (u.inv_mul)

@[simp] lemma v_comp {X Y Z : Ln k G} (f : X ⟶ Y) (g : Y ⟶ Z) : v (f ≫ g) = v f * v g := rfl
@[simp] lemma v_id (X : Ln k G) : v (𝟙 X) = 1 := rfl
@[simp] lemma v_ofEq {A B : Ln k G} (h : A.as = B.as) (x : k) : v (ofEq h x) = x := rfl
@[simp] lemma v_isoOfEq_hom {A B : Ln k G} (h : A.as = B.as) (u : kˣ) :
    v (isoOfEq h u).hom = u := rfl
@[simp] lemma v_isoOfEq_inv {A B : Ln k G} (h : A.as = B.as) (u : kˣ) :
    v (isoOfEq h u).inv = ↑u⁻¹ := rfl

/-- The monoidal structure `g ⊗ h = g h` with identity coherence maps. -/
instance lnMonoidalStruct : MonoidalCategoryStruct (Ln k G) where
  tensorObj X Y := ⟨X.as * Y.as⟩
  whiskerLeft X _ _ f := ⟨f.1, fun h => f.2 fun e => h (congrArg (X.as * ·) e)⟩
  whiskerRight f Y := ⟨f.1, fun h => f.2 fun e => h (congrArg (· * Y.as) e)⟩
  tensorHom {X₁ Y₁ X₂ Y₂} f g := ⟨f.1 * g.1, fun h => by
    by_cases e : X₁.as = Y₁.as
    · rw [g.2 (fun e' => h (congrArg₂ (· * ·) e e')), mul_zero]
    · rw [f.2 e, zero_mul]⟩
  tensorUnit := ⟨1⟩
  associator X Y Z := isoOfEq (mul_assoc X.as Y.as Z.as) 1
  leftUnitor X := isoOfEq (one_mul X.as) 1
  rightUnitor X := isoOfEq (mul_one X.as) 1

@[simp] lemma tensor_as (X Y : Ln k G) : (X ⊗ Y).as = X.as * Y.as := rfl
@[simp] lemma unit_as : (𝟙_ (Ln k G)).as = 1 := rfl
@[simp] lemma v_whiskerLeft (X : Ln k G) {Y Z : Ln k G} (f : Y ⟶ Z) : v (X ◁ f) = v f := rfl
@[simp] lemma v_whiskerRight {X Y : Ln k G} (f : X ⟶ Y) (Z : Ln k G) : v (f ▷ Z) = v f := rfl
@[simp] lemma v_tensorHom {X₁ Y₁ X₂ Y₂ : Ln k G} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    v (f ⊗ₘ g) = v f * v g := rfl
@[simp] lemma v_associator_hom (X Y Z : Ln k G) : v (α_ X Y Z).hom = 1 := rfl
@[simp] lemma v_associator_inv (X Y Z : Ln k G) : v (α_ X Y Z).inv = 1 := by simp [v]; rfl
@[simp] lemma v_leftUnitor_hom (X : Ln k G) : v (λ_ X).hom = 1 := rfl
@[simp] lemma v_leftUnitor_inv (X : Ln k G) : v (λ_ X).inv = 1 := by simp [v]; rfl
@[simp] lemma v_rightUnitor_hom (X : Ln k G) : v (ρ_ X).hom = 1 := rfl
@[simp] lemma v_rightUnitor_inv (X : Ln k G) : v (ρ_ X).inv = 1 := by simp [v]; rfl

/-- The monoidal category `Ln k G`. -/
instance : MonoidalCategory (Ln k G) where
  tensorHom_def _ _ := hom_ext (by simp)
  id_tensorHom_id _ _ := hom_ext (by simp)
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext (by simp; ring)
  whiskerLeft_id _ _ := hom_ext (by simp)
  id_whiskerRight _ _ := hom_ext (by simp)
  associator_naturality _ _ _ := hom_ext (by simp; ring)
  leftUnitor_naturality _ := hom_ext (by simp)
  rightUnitor_naturality _ := hom_ext (by simp)
  pentagon _ _ _ _ := hom_ext (by simp)
  triangle _ _ := hom_ext (by simp)

/-- `gᘁ = g⁻¹`, with unit and counit `1`. -/
instance : RightRigidCategory (Ln k G) where
  rightDual X :=
    { rightDual := ⟨X.as⁻¹⟩
      exact :=
        { coevaluation' := ofEq (by exact (mul_inv_cancel X.as).symm) 1
          evaluation' := ofEq (by exact inv_mul_cancel X.as) 1
          coevaluation_evaluation' := hom_ext (by simp)
          evaluation_coevaluation' := hom_ext (by simp) } }

@[simp] lemma rightDual_as (X : Ln k G) : (Xᘁ).as = X.as⁻¹ := rfl
@[simp] lemma v_coev (X : Ln k G) : v (η_ X Xᘁ) = 1 := rfl
@[simp] lemma v_ev (X : Ln k G) : v (ε_ X Xᘁ) = 1 := rfl
@[simp] lemma v_rightAdjointMate {X Y : Ln k G} (f : X ⟶ Y) : v (fᘁ) = v f := by
  simp [rightAdjointMate]

@[simp] lemma rightDoubleDual_obj_as (U : Ln k G) :
    ((rightDoubleDual (Ln k G)).obj U).as = U.as :=
  inv_inv U.as

@[simp] lemma v_rightDoubleDual_map {U U' : Ln k G} (f : U ⟶ U') :
    v ((rightDoubleDual (Ln k G)).map f) = v f := by
  change v ((fᘁ)ᘁ) = v f
  simp

@[simp] lemma v_rightDoubleDual_μ (U U' : Ln k G) :
    v (Functor.LaxMonoidal.μ (rightDoubleDual (Ln k G)) U U') = 1 := by
  change v ((rightDualTensorIso U'ᘁ Uᘁ).inv ≫ (rightDualTensorIso U U').homᘁ) = 1
  simp [rightDualTensorIso, rightDualIso, rightAdjointMate, ExactPairing.tensor_coevaluation,
    ExactPairing.tensor_evaluation, monoidalComp]

/-- The `(**)²`-twisting functor of `Ln k G`. -/
abbrev dd2 (k : Type) [Field k] (G : Type) [Group G] : Ln k G ⥤ Ln k G :=
  (rightDoubleDual (Ln k G)).monoidalPow 2

@[simp] lemma dd2_obj_as (U : Ln k G) : ((dd2 k G).obj U).as = U.as := by
  change ((rightDoubleDual (Ln k G)).obj ((rightDoubleDual (Ln k G)).obj U)).as = U.as
  simp

@[simp] lemma v_dd2_map {U U' : Ln k G} (f : U ⟶ U') : v ((dd2 k G).map f) = v f := by
  change v ((rightDoubleDual (Ln k G)).map ((rightDoubleDual (Ln k G)).map f)) = v f
  simp

@[simp] lemma v_dd2_μ (U U' : Ln k G) : v (Functor.LaxMonoidal.μ (dd2 k G) U U') = 1 := by
  change v (Functor.LaxMonoidal.μ
    (((rightDoubleDual (Ln k G)).monoidalPow 0 ⋙ rightDoubleDual (Ln k G)) ⋙
      rightDoubleDual (Ln k G)) U U') = 1
  rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ]
  change v (Functor.LaxMonoidal.μ (rightDoubleDual (Ln k G)) _ _ ≫
    (rightDoubleDual (Ln k G)).map (Functor.LaxMonoidal.μ (rightDoubleDual (Ln k G)) _ _ ≫
      (rightDoubleDual (Ln k G)).map (𝟙 _))) = 1
  simp only [v_comp, v_rightDoubleDual_map, v_rightDoubleDual_μ, v_id, mul_one]

/-- The sign character of `ℤ/2 = ℤˣ = {±1}`: the inclusion `ℤˣ → ℚˣ`. -/
def signChar : ℤˣ →* ℚˣ := Units.map (Int.castRingHom ℚ)

lemma signChar_mul_self (g : ℤˣ) : signChar g * signChar g = 1 := by
  rw [← map_mul, Int.units_mul_self, map_one]

/-- The twisted half-braiding `𝟙 ⊗ U ≅ U** ⊗ 𝟙` of scalar `χ U` on the unit: the pivotal
structure `U ≅ U**` of the character `χ`. -/
def pivotalHalfBraiding (χ : G →* kˣ) :
    TwistedHalfBraiding (rightDoubleDual (Ln k G)) (𝟙_ (Ln k G)) where
  β U := isoOfEq (by simp) (χ U.as)
  monoidal U U' := hom_ext (by
    simp only [v_comp, v_whiskerLeft, v_whiskerRight, v_isoOfEq_hom, v_associator_hom,
      v_associator_inv, v_rightDoubleDual_μ, tensor_as, map_mul, Units.val_mul, mul_one, one_mul])
  naturality {U U'} f := hom_ext (by
    simp only [v_comp, v_whiskerLeft, v_isoOfEq_hom, v_whiskerRight, v_rightDoubleDual_map]
    by_cases h : U.as = U'.as
    · rw [h, mul_comm]
    · rw [show v f = 0 from f.2 h, zero_mul, mul_zero])

/-- The Serre trivialization of `Ln k G` given by the pivotal character `χ`: the unit object
with the twisted half-braiding `pivotalHalfBraiding χ`, its own inverse.
Catalogue: qt-con-s-homotopy-fixed-point-structure-on-tc-from-a-trivialization. -/
def serreTrivializationOfChar (χ : G →* kˣ) : SerreTrivialization (Ln k G) where
  obj := ⟨𝟙_ _, pivotalHalfBraiding χ⟩
  inv := 𝟙_ _
  unitIso := λ_ _
  counitIso := λ_ _

/-- The canonical `(**)²`-twisted half-braiding on the unit (scalar `1`): the Radford datum of
the unimodular category `Vec_G`. -/
def radfordDatum (k : Type) [Field k] (G : Type) [Group G] : TwistedCenter (dd2 k G) :=
  ⟨𝟙_ _,
    { β := fun U => isoOfEq (by simp) 1
      monoidal := fun U U' => hom_ext (by
        simp only [v_comp, v_whiskerLeft, v_whiskerRight, v_isoOfEq_hom, v_associator_hom,
          v_associator_inv, v_dd2_μ, Units.val_one, mul_one])
      naturality := fun {U U'} f => hom_ext (by
        simp only [v_comp, v_whiskerLeft, v_isoOfEq_hom, v_whiskerRight, v_dd2_map,
          Units.val_one, mul_one, one_mul]) }⟩

/-- When `χ² = 1`, the Serre trivialization of `χ` lifts to the Radford datum:
`𝟙 ⊗ 𝟙 ≅ 𝟙`, with `χ(U) χ(U**) = χ(U)² = 1`.
Catalogue: qt-con-rp-homotopy-fixed-point-structure-on-tc-from-the-radford-equ. -/
def radfordLiftOfChar (χ : G →* kˣ) (hχ : ∀ g, χ g * χ g = 1) :
    (serreTrivializationOfChar χ).RadfordLift (radfordDatum k G) where
  iso := λ_ _
  comm U := hom_ext (by
    have h := congrArg (fun u : kˣ => (u : k)) (hχ U.as)
    simp only [Units.val_mul, Units.val_one] at h
    change 1 * 1 = 1 * ((χ U.as : k) * (1 * ((χ ((U.as⁻¹)⁻¹) : k) * (1 * 1))))
    rw [inv_inv]
    simp only [one_mul, mul_one]
    exact h.symm)

end GradedLines

/-- The Serre trivialization of the graded lines of `Vec_{ℤ/2}` over `ℚ` from the sign pivotal
structure: the unit object with `𝟙 ⊗ U ≅ U** ⊗ 𝟙` of scalar `+1` in degree `1` and `-1` in
degree `-1` (a non-identity half-braiding on a two-object `ℚ`-linear category).
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.5.1, p. 75.
Catalogue: qt-con-s-homotopy-fixed-point-structure-on-tc-from-a-trivialization. -/
def serreZ2_prepWitness : SerreTrivialization (GradedLines.Ln ℚ ℤˣ) :=
  GradedLines.serreTrivializationOfChar GradedLines.signChar

/-- The Radford lift of `serreZ2_prepWitness` to the canonical Radford datum of the unimodular
`Vec_{ℤ/2}` (the sign squares to `1`).
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.5.2, p. 76.
Catalogue: qt-con-rp-homotopy-fixed-point-structure-on-tc-from-the-radford-equ. -/
def radfordZ2_prepWitness :
    serreZ2_prepWitness.RadfordLift (GradedLines.radfordDatum ℚ ℤˣ) :=
  GradedLines.radfordLiftOfChar GradedLines.signChar GradedLines.signChar_mul_self

end

section MutantChecks

/-- The sign half-braiding of `serreZ2_prepWitness` is not the identity: on the object of degree
`-1` its scalar is `-1`. -/
theorem serreZ2_prepWitness_β_neg :
    GradedLines.v (serreZ2_prepWitness.obj.2.β ⟨-1⟩).hom = -1 := by
  change ((GradedLines.signChar (-1) : ℚˣ) : ℚ) = -1
  simp [GradedLines.signChar]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The inverse `X⁻¹` of a Serre trivialization is nonzero when `𝟙` is (`X⁻¹ ⊗ X ≅ 𝟙`). Catches a
`SerreTrivialization` that drops the invertibility of `X` (no inverse object `inv`).
Catalogue: qt-con-s-homotopy-fixed-point-structure-on-tc-from-a-trivialization. -/
theorem serreTrivialization_inv_not_isZero [Preadditive C] [MonoidalPreadditive C]
    (h : ¬ IsZero (𝟙_ C)) (T : SerreTrivialization C) : ¬ IsZero T.inv := by
  intro hX
  refine h (IsZero.of_iso ?_ T.counitIso.symm)
  rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.id_whiskerRight, hX.eq_of_src (𝟙 _) 0,
    MonoidalPreadditive.zero_whiskerRight]

variable (K : Type u) [Field K]

/-- For a transpose-dual of the identity of `Vect_K`, the functional `F_11 → K` attached to
`φ : K ⟶ G K` vanishes on `𝟙` only when `φ = 0`: the multiplicity space of `G` is the DUAL
`End(K)*`, paired with `End(K) = K · 𝟙`. Catches a `TransposeDual` whose multiplicity space is
`F_ij` itself rather than `F_ij*` (then `multiplicityEquiv φ` is a morphism, not a functional).
Catalogue: qt-con-the-transpose-dual-functor-computing-adjoints-of-semisimple. -/
theorem transposeDual_id_multiplicity_one_eq_zero_iff
    (T : TransposeDual K (unitFamily K) (unitFamily K) (𝟭 (ModuleCat.{u} K)))
    (φ : ModuleCat.of K K ⟶ T.functor.obj (ModuleCat.of K K)) :
    T.multiplicityEquiv () () φ (𝟙 _) = 0 ↔ φ = 0 := by
  constructor
  · intro h
    refine (LinearEquiv.map_eq_zero_iff (T.multiplicityEquiv () ())).1
      (LinearMap.ext fun g => ?_)
    obtain ⟨c, hc⟩ : ∃ c : K, g = c • 𝟙 (unitFamily K ()) :=
      ⟨g.hom 1, ModuleCat.hom_ext (LinearMap.ext_ring (by simp))⟩
    rw [LinearMap.zero_apply, hc, map_smul, h, smul_zero]
  · intro h
    rw [h, map_zero, LinearMap.zero_apply]

end MutantChecks

end CategoryTheory.DualizableSanity

namespace CategoryTheory.DualizableSanity

/-- `End(ℂ) ≃ₗ[ℝ] ℂ`, `x ↦ x 1`, for `ℂ` as an object of `ModuleCat ℂ`. -/
noncomputable def cplxLineCoordR : (ModuleCat.of ℂ ℂ ⟶ ModuleCat.of ℂ ℂ) ≃ₗ[ℝ] ℂ where
  toFun x := x.hom 1
  invFun z := ModuleCat.ofHom (LinearMap.mulRight ℂ z)
  map_add' _ _ := rfl
  map_smul' r x := by
    change (algebraMap ℝ ℂ r) * x.hom 1 = r • x.hom 1
    rw [Algebra.smul_def]
  left_inv x := ModuleCat.hom_ext (LinearMap.ext_ring (by simp))
  right_inv z := by simp

/-- The trace pairing `ℂ ≃ₗ[ℝ] ℂ*`, `a ↦ (b ↦ Re (a b))`. -/
noncomputable def cplxTraceDualR : ℂ ≃ₗ[ℝ] Module.Dual ℝ ℂ where
  toFun a := Complex.reLm ∘ₗ LinearMap.mulLeft ℝ a
  invFun f := ⟨f 1, - f Complex.I⟩
  map_add' a b := by ext z; simp [add_mul]
  map_smul' r a := by ext z; simp
  left_inv a := by apply Complex.ext <;> simp
  right_inv f := by
    apply LinearMap.ext
    intro z
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      apply Complex.ext <;> simp
    have hf : f z = z.re * f 1 + z.im * f Complex.I := by
      conv_lhs => rw [hz]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp
    rw [hf]
    ring

/-- On `End(ℂ)` in `ModuleCat ℂ`, composition is the product of the values at `1`. -/
theorem cplxLine_comp_hom_one (f g : ModuleCat.of ℂ ℂ ⟶ ModuleCat.of ℂ ℂ) :
    (f ≫ g).hom 1 = f.hom 1 * g.hom 1 := by
  rw [ModuleCat.hom_comp, LinearMap.comp_apply]
  conv_lhs => rw [← mul_one (f.hom 1)]
  rw [← smul_eq_mul, map_smul, smul_eq_mul]

/-- The double dual `V ↦ V**` as an endofunctor of `ModuleCat K`. -/
noncomputable def dblDualModuleFunctor (K : Type u) [Field K] :
    ModuleCat.{u} K ⥤ ModuleCat.{u} K where
  obj V := ModuleCat.of K (Module.Dual K (Module.Dual K V))
  map f := ModuleCat.ofHom f.hom.dualMap.dualMap
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ => LinearMap.ext fun _ => rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => LinearMap.ext fun _ => rfl)

/-- The double dual functor is additive. -/
instance dblDualModuleFunctor_additive (K : Type u) [Field K] :
    (dblDualModuleFunctor K).Additive where
  map_add {X Y f g} := by
    change ModuleCat.ofHom (f + g).hom.dualMap.dualMap =
      ModuleCat.ofHom f.hom.dualMap.dualMap + ModuleCat.ofHom g.hom.dualMap.dualMap
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro ψ
    change φ (ψ ∘ₗ (f + g).hom) = φ (ψ ∘ₗ f.hom) + φ (ψ ∘ₗ g.hom)
    rw [ModuleCat.hom_add, LinearMap.comp_add, map_add]

/-- The double dual functor is `K`-linear. -/
instance dblDualModuleFunctor_linear (K : Type u) [Field K] :
    (dblDualModuleFunctor K).Linear K where
  map_smul {X Y} f c := by
    change ModuleCat.ofHom (c • f).hom.dualMap.dualMap = c • ModuleCat.ofHom f.hom.dualMap.dualMap
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro ψ
    change φ (ψ ∘ₗ (c • f).hom) = c • φ (ψ ∘ₗ f.hom)
    rw [ModuleCat.hom_smul, LinearMap.comp_smul, map_smul]

/-- The identity of the `ℝ`-linear category `ModuleCat ℂ` (one simple object `ℂ`, with
`End(ℂ) = ℂ`, not split over `ℝ`) is its own transpose-dual with the trace pairing
`x ↦ (y ↦ Re (x 1 · y 1))`, which is balanced for the `End(ℂ)`-actions.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Remark 3.4.2.
Catalogue: qt-con-the-transpose-dual-functor-computing-adjoints-of-semisimple. -/
noncomputable def cplxTraceTransposeDual :
    TransposeDual ℝ (fun _ : Unit => ModuleCat.of ℂ ℂ) (fun _ : Unit => ModuleCat.of ℂ ℂ)
      (𝟭 (ModuleCat.{0} ℂ)) where
  functor := 𝟭 _
  isSimpleRepresentatives_left := unitFamily_isSimpleRepresentatives ℂ
  isSimpleRepresentatives_right := unitFamily_isSimpleRepresentatives ℂ
  multiplicityEquiv _ _ := cplxLineCoordR.trans (cplxTraceDualR.trans cplxLineCoordR.dualMap)
  multiplicityEquiv_comp _ _ ψ φ x y := by
    have key : ∀ ψ' x' φ' y' : ModuleCat.of ℂ ℂ ⟶ ModuleCat.of ℂ ℂ,
        (cplxLineCoordR.trans (cplxTraceDualR.trans cplxLineCoordR.dualMap)) (ψ' ≫ x' ≫ φ') y' =
          (cplxLineCoordR.trans (cplxTraceDualR.trans cplxLineCoordR.dualMap)) x'
            (φ' ≫ y' ≫ ψ') := by
      intro ψ' x' φ' y'
      change Complex.re ((ψ' ≫ x' ≫ φ').hom 1 * y'.hom 1) =
        Complex.re (x'.hom 1 * (φ' ≫ y' ≫ ψ').hom 1)
      rw [cplxLine_comp_hom_one, cplxLine_comp_hom_one, cplxLine_comp_hom_one,
        cplxLine_comp_hom_one]
      ring_nf
    exact key ψ x φ y

/-- Every transpose-dual of the identity of the `ℝ`-linear category `ModuleCat ℂ` has a
multiplicity pairing `e` with `e (i • x) (i • 𝟙) = - e x 𝟙`: the balance for `End(ℂ) = ℂ`. The
conjugation-twisted pairing `x ↦ (y ↦ Re (conj (x 1) · y 1))` breaks it (`1 ≠ -1` at `x = 𝟙`), so
it is no transpose-dual, although it is an `ℝ`-linear isomorphism onto the dual.
Catalogue: qt-con-the-transpose-dual-functor-computing-adjoints-of-semisimple. -/
theorem transposeDual_cplx_multiplicity_I :
    ∀ (T : TransposeDual ℝ (fun _ : Unit => ModuleCat.of ℂ ℂ)
        (fun _ : Unit => ModuleCat.of ℂ ℂ) (𝟭 (ModuleCat.{0} ℂ)))
      (x : ModuleCat.of ℂ ℂ ⟶ T.functor.obj (ModuleCat.of ℂ ℂ)),
      T.multiplicityEquiv () () (Complex.I • x) (Complex.I • 𝟙 (ModuleCat.of ℂ ℂ)) =
        - T.multiplicityEquiv () () x (𝟙 (ModuleCat.of ℂ ℂ)) := by
  intro T x
  have h := T.multiplicityEquiv_comp () () (Complex.I • 𝟙 _) (𝟙 _) x (Complex.I • 𝟙 _)
  have h1 : (Complex.I • 𝟙 (ModuleCat.of ℂ ℂ)) ≫ x ≫ T.functor.map (𝟙 _) = Complex.I • x := by
    rw [Functor.map_id, Category.comp_id, Linear.smul_comp, Category.id_comp]
  have h2 : 𝟙 (ModuleCat.of ℂ ℂ) ≫ (Complex.I • 𝟙 (ModuleCat.of ℂ ℂ)) ≫
      (𝟭 (ModuleCat.{0} ℂ)).map (Complex.I • 𝟙 (ModuleCat.of ℂ ℂ)) =
        -𝟙 (ModuleCat.of ℂ ℂ) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    simp [smul_smul]
  rw [h1, h2, map_neg] at h
  exact h

/-- For every transpose-dual `T` of the identity of the `ℝ`-linear category `ModuleCat ℂ`, a
morphism `x : ℂ ⟶ T.functor ℂ` that is conjugate-linear for the `End(ℂ)`-actions
(`i • 𝟙 ≫ x = - (x ≫ T.functor.map (i • 𝟙))`) is zero. Not proved here (the functor is not built): complex
conjugation `V ↦ V̄`, for which every morphism `ℂ ⟶ ℂ̄` is such, is the functor of no
transpose-dual of the identity,
although with any `ℝ`-linear isomorphism onto the dual it meets every other clause.
Catalogue: qt-con-the-transpose-dual-functor-computing-adjoints-of-semisimple. -/
theorem transposeDual_cplx_conjLinear_eq_zero :
    ∀ (T : TransposeDual ℝ (fun _ : Unit => ModuleCat.of ℂ ℂ)
        (fun _ : Unit => ModuleCat.of ℂ ℂ) (𝟭 (ModuleCat.{0} ℂ)))
      (x : ModuleCat.of ℂ ℂ ⟶ T.functor.obj (ModuleCat.of ℂ ℂ)),
      (Complex.I • 𝟙 (ModuleCat.of ℂ ℂ)) ≫ x =
          -(x ≫ T.functor.map (Complex.I • 𝟙 (ModuleCat.of ℂ ℂ))) → x = 0 := by
  intro T x hx
  have hw0 : T.multiplicityEquiv () () (x ≫ T.functor.map (Complex.I • 𝟙 _)) = 0 := by
    apply LinearMap.ext
    intro y
    change ModuleCat.of ℂ ℂ ⟶ ModuleCat.of ℂ ℂ at y
    have a := T.multiplicityEquiv_comp () () (Complex.I • 𝟙 _) (𝟙 _) x y
    have b := T.multiplicityEquiv_comp () () (𝟙 _) (Complex.I • 𝟙 _) x y
    simp only [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp,
      Functor.id_map] at a b
    rw [hx, map_neg, LinearMap.neg_apply] at a
    have hc : y ≫ (Complex.I • 𝟙 (ModuleCat.of ℂ ℂ)) = (Complex.I • 𝟙 (ModuleCat.of ℂ ℂ)) ≫ y := by
      rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
    have b' : T.multiplicityEquiv () () (x ≫ T.functor.map (Complex.I • 𝟙 _)) y =
        T.multiplicityEquiv () () x ((Complex.I • 𝟙 (ModuleCat.of ℂ ℂ)) ≫ y) := b
    rw [hc, ← b'] at a
    rw [LinearMap.zero_apply]
    linarith
  have hw : x ≫ T.functor.map (Complex.I • 𝟙 (ModuleCat.of ℂ ℂ)) = 0 :=
    (T.multiplicityEquiv () ()).map_eq_zero_iff.1 hw0
  rw [hw, neg_zero, Linear.smul_comp, Category.id_comp] at hx
  exact (smul_eq_zero.1 hx).resolve_left Complex.I_ne_zero

/-- The trace pairing on `ℂ` over `ℝ` is a transpose-dual of the identity of `ModuleCat ℂ` with
the balance, with value `1` at `(𝟙, 𝟙)`: the balance leaves a non-split simple its transpose-dual.
Catalogue: qt-con-the-transpose-dual-functor-computing-adjoints-of-semisimple. -/
theorem exists_transposeDual_cplx_trace :
    ∃ (T : TransposeDual ℝ (fun _ : Unit => ModuleCat.of ℂ ℂ)
        (fun _ : Unit => ModuleCat.of ℂ ℂ) (𝟭 (ModuleCat.{0} ℂ)))
      (x : ModuleCat.of ℂ ℂ ⟶ T.functor.obj (ModuleCat.of ℂ ℂ)),
      T.multiplicityEquiv () () x (𝟙 (ModuleCat.of ℂ ℂ)) = 1 :=
  ⟨cplxTraceTransposeDual, 𝟙 _, by
    change Complex.re (ModuleCat.Hom.hom (𝟙 (ModuleCat.of ℂ ℂ)) 1 *
      ModuleCat.Hom.hom (𝟙 (ModuleCat.of ℂ ℂ)) 1) = 1
    simp⟩

/-- The double dual `V ↦ V**` is a transpose-dual of the identity of `Vect_K = ModuleCat K`
(`F_11 = End(K) = K`, `Hom(K, K**) ≅ K** ≅ K ≅ End(K)*`), balance included. `ModuleCat K` is not
finite semisimple: this is the edge of the regime that the docstring of
`TransposeDual` declares.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Remark 3.4.2.
Catalogue: qt-con-the-transpose-dual-functor-computing-adjoints-of-semisimple. -/
noncomputable def dblDualTransposeDual (K : Type u) [Field K] :
    TransposeDual K (unitFamily K) (unitFamily K) (𝟭 (ModuleCat.{u} K)) where
  functor := dblDualModuleFunctor K
  isSimpleRepresentatives_left := unitFamily_isSimpleRepresentatives K
  isSimpleRepresentatives_right := unitFamily_isSimpleRepresentatives K
  multiplicityEquiv _ _ :=
    ((ModuleCat.homLinearEquiv.trans
        (LinearMap.ringLmapEquivSelf K K (Module.Dual K (Module.Dual K K))) :
      (ModuleCat.of K K ⟶ (dblDualModuleFunctor K).obj (ModuleCat.of K K)) ≃ₗ[K]
        Module.Dual K (Module.Dual K K))).trans
      ((Module.evalEquiv K K).symm.trans (dualEndEquiv K).symm)
  multiplicityEquiv_comp _ _ ψ φ x y := by
    obtain ⟨a, rfl⟩ : ∃ a : K, ψ = a • 𝟙 (ModuleCat.of K K) :=
      ⟨ψ.hom 1, ModuleCat.hom_ext (LinearMap.ext_ring (by simp))⟩
    obtain ⟨b, rfl⟩ : ∃ b : K, φ = b • 𝟙 (ModuleCat.of K K) :=
      ⟨φ.hom 1, ModuleCat.hom_ext (LinearMap.ext_ring (by simp))⟩
    rw [Functor.map_smul, CategoryTheory.Functor.map_id]
    have key : ∀ (W : ModuleCat.{u} K) (E : (ModuleCat.of K K ⟶ W) ≃ₗ[K]
        Module.Dual K (ModuleCat.of K K ⟶ ModuleCat.of K K)) (x : ModuleCat.of K K ⟶ W)
        (y : ModuleCat.of K K ⟶ ModuleCat.of K K),
        E ((a • 𝟙 _) ≫ x ≫ (b • 𝟙 W)) y = E x ((b • 𝟙 _) ≫ y ≫ (a • 𝟙 _)) := by
      intro W E x y
      simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id,
        smul_smul]
      rw [map_smul, LinearMap.smul_apply, map_smul, mul_comm]
    exact key _ _ x y

/-- Edge of the regime: on `Vect_K = ModuleCat K`, which is not finite semisimple,
the identity
has a transpose-dual (balance included) whose functor is NOT isomorphic to the identity: the
double dual, since `rank (ℕ →₀ K)** > rank (ℕ →₀ K)` (Erdős–Kaplansky). So off the finite
semisimple regime the multiplicity data do not determine `G` up to isomorphism.
Catalogue: qt-con-the-transpose-dual-functor-computing-adjoints-of-semisimple. -/
theorem exists_transposeDual_id_not_iso_id (K : Type u) [Field K] :
    ∃ T : TransposeDual K (unitFamily K) (unitFamily K) (𝟭 (ModuleCat.{u} K)),
      ¬ Nonempty (T.functor ≅ 𝟭 _) := by
  refine ⟨dblDualTransposeDual K, ?_⟩
  rintro ⟨e⟩
  have hV : Cardinal.aleph0 ≤ Module.rank K (ℕ →₀ K) := by
    rw [rank_finsupp_self]
    simp
  have h1 := rank_lt_rank_dual hV
  have h2 := rank_lt_rank_dual (hV.trans h1.le)
  have h3 : Module.rank K (Module.Dual K (Module.Dual K (ℕ →₀ K))) =
      Module.rank K (ℕ →₀ K) :=
    (e.app (ModuleCat.of K (ℕ →₀ K))).toLinearEquiv.rank_eq
  rw [h3] at h2
  exact lt_irrefl _ (h1.trans h2)

end CategoryTheory.DualizableSanity

namespace ComplementaryLemmas.RightModuleFunctors

open Functor.LaxRightLinear CharacterFunctor

section Characters

attribute [local instance] trivialRightAction

variable {G : Type u} [Group G] {k : Type v} [Field k]

/-- The identity functor of vector spaces as a right module functor for a group, by a character. -/
def ofCharacter (χ : G →* kˣ) :
    RightModuleFunctor k (Discrete G) (ModuleCat.{v} k) (ModuleCat.{v} k) :=
  letI := rightLinear χ
  { functor := 𝟭 _
    isRightExactLinear := ⟨inferInstance, inferInstance, inferInstance⟩ }

/-- Morphisms of module functors respect the module structures: the identity functor of vector
spaces, made a module functor for a group by two characters, gives isomorphic module functors only
if the characters agree. -/
theorem nonempty_ofCharacter_iso_iff (χ χ' : G →* kˣ) :
    Nonempty ((ofCharacter χ :
      RightModuleFunctor k (Discrete G) (ModuleCat.{v} k) (ModuleCat.{v} k)) ≅ ofCharacter χ') ↔
        χ = χ' := by
  refine ⟨fun ⟨e⟩ => ?_, fun h => h ▸ ⟨Iso.refl _⟩⟩
  exact eq_of_comp_eq_id (t := e.hom.1.app (ModuleCat.of k k))
    (congrArg (fun α : ofCharacter χ ⟶ ofCharacter χ => α.1.app (ModuleCat.of k k)) e.hom_inv_id)
    fun g => e.hom.2 (ModuleCat.of k k) ⟨g⟩

end Characters

section Regular

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [Linear k C] {N : Type u₁} [Category.{v₁} N] [Preadditive N] [Linear k N]
  [MonoidalRightAction C N]

/-- A module transformation between module functors on the regular module category is one morphism
between their values at the unit object, and every such morphism occurs. -/
theorem bijective_app_unit (F G : RightModuleFunctor k C C N) :
    Function.Bijective fun α : F ⟶ G => α.1.app (𝟙_ C) := by
  let U (F : RightModuleFunctor k C C N) (c : C) :
      F.functor.obj (𝟙_ C) ⊙ᵣ c ≅ F.functor.obj c :=
    Functor.RightLinear.μᵣIso F.functor (𝟙_ C) c ≪≫ F.functor.mapIso (λ_ c)
  have hU (F : RightModuleFunctor k C C N) (c : C) :
      (U F c).hom = μᵣ F.functor (𝟙_ C) c ≫ F.functor.map (λ_ c).hom := rfl
  have hnat (F : RightModuleFunctor k C C N) {c c' : C} (f : c ⟶ c') :
      F.functor.obj (𝟙_ C) ⊴ᵣ f ≫ (U F c').hom = (U F c).hom ≫ F.functor.map f := by
    have h := μᵣ_naturality_right F.functor (𝟙_ C) f
    change _ = μᵣ F.functor (𝟙_ C) c ≫ F.functor.map (𝟙_ C ◁ f) at h
    rw [hU, hU, reassoc_of% h, Category.assoc, ← F.functor.map_comp, ← F.functor.map_comp,
      leftUnitor_naturality]
  have hact (F : RightModuleFunctor k C C N) (m c : C) :
      (αᵣ (F.functor.obj (𝟙_ C)) m c).hom ≫ (U F m).hom ⊵ᵣ c ≫ μᵣ F.functor m c =
        (U F (m ⊗ c)).hom := by
    have h := μᵣ_associativity F.functor (𝟙_ C) m c
    have hr := μᵣ_naturality_left F.functor (λ_ m).hom c
    change μᵣ F.functor (𝟙_ C) (m ⊗ c) ≫ F.functor.map (α_ (𝟙_ C) m c).inv =
      (αᵣ (F.functor.obj (𝟙_ C)) m c).hom ≫ μᵣ F.functor (𝟙_ C) m ⊵ᵣ c ≫
        μᵣ F.functor (𝟙_ C ⊗ m) c at h
    change F.functor.map (λ_ m).hom ⊵ᵣ c ≫ μᵣ F.functor m c =
      μᵣ F.functor (𝟙_ C ⊗ m) c ≫ F.functor.map ((λ_ m).hom ▷ c) at hr
    rw [hU, hU, MonoidalRightAction.comp_actionHomLeft, Category.assoc, hr, ← reassoc_of% h,
      leftUnitor_tensor_hom, F.functor.map_comp]
  have hunit (F : RightModuleFunctor k C C N) : (U F (𝟙_ C)).hom = (ρᵣ _).hom := by
    rw [hU, unitors_equal]
    exact (μᵣ_unitality F.functor (𝟙_ C)).symm
  have key {F G : RightModuleFunctor k C C N} (α : F ⟶ G) (c : C) :
      (U F c).hom ≫ α.1.app c = α.1.app (𝟙_ C) ⊵ᵣ c ≫ (U G c).hom := by
    have h := α.2 (𝟙_ C) c
    change α.1.app (𝟙_ C) ⊵ᵣ c ≫ μᵣ G.functor (𝟙_ C) c =
      μᵣ F.functor (𝟙_ C) c ≫ α.1.app (𝟙_ C ⊗ c) at h
    rw [hU, hU, reassoc_of% h, Category.assoc, α.1.naturality]
    rfl
  refine ⟨fun α β h => ?_, fun f => ?_⟩
  · refine RightModuleFunctor.hom_ext (NatTrans.ext (funext fun c => ?_))
    rw [← cancel_epi (U F c).hom, key, key]
    exact congrArg (fun f => f ⊵ᵣ c ≫ (U G c).hom) h
  · refine ⟨⟨{ app c := (U F c).inv ≫ f ⊵ᵣ c ≫ (U G c).hom
               naturality c c' g := ?_ }, fun m c => ?_⟩, ?_⟩
    · rw [← cancel_epi (U F c).hom, ← reassoc_of% (hnat F g), Iso.hom_inv_id_assoc]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [← hnat G g, ← reassoc_of% (MonoidalRightAction.action_exchange f g)]
    · change ((U F m).inv ≫ f ⊵ᵣ m ≫ (U G m).hom) ⊵ᵣ c ≫ μᵣ G.functor m c =
        μᵣ F.functor m c ≫ (U F (m ⊗ c)).inv ≫ f ⊵ᵣ (m ⊗ c) ≫ (U G (m ⊗ c)).hom
      rw [← cancel_epi ((U F m).hom ⊵ᵣ c), ← cancel_epi (αᵣ (F.functor.obj (𝟙_ C)) m c).hom,
        reassoc_of% (hact F m c), Iso.hom_inv_id_assoc, ← hact G m c,
        MonoidalRightAction.actionHomLeft_tensor]
      simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc,
        MonoidalRightAction.hom_inv_actionHomLeft_assoc, Iso.inv_hom_id_assoc]
    · change (U F (𝟙_ C)).inv ≫ f ⊵ᵣ (𝟙_ C) ≫ (U G (𝟙_ C)).hom = f
      rw [Iso.inv_comp_eq, hunit, hunit, MonoidalRightAction.actionUnitIso_hom_naturality]

end Regular

end ComplementaryLemmas.RightModuleFunctors

namespace ComplementaryLemmas.TransposeDuals

/-- The second family must represent the simple objects as well: between vector spaces no functor
has a transpose-dual relative to the empty family on the side of its values. -/
theorem isEmpty_of_empty_right (K : Type u) [Field K] {ι : Type v} (m : ι → ModuleCat.{u} K)
    (F : ModuleCat.{u} K ⥤ ModuleCat.{u} K) :
    IsEmpty (TransposeDual K m (Empty.elim : Empty → ModuleCat.{u} K) F) :=
  ⟨fun T =>
    (T.isSimpleRepresentatives_right.complete _ (DualizableSanity.simple_self K)).choose.elim⟩

end ComplementaryLemmas.TransposeDuals
