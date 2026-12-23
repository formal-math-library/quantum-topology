/-
Tensor products over two dg categories joined by a functor.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.Pushforward
import Canon.Lemmas.StatementNotions.OpenModuli.QuasiEquivalence

/-!
# Base change for tensor products over a dg category

Let `f : A ⟶ B` be a monoidal dg functor with invertible comparison maps.  The tensor product over
`B` with a push-forward is the tensor product over `A`, so push-forwards of flat modules are flat.
If `f` is onto on objects and a quasi-isomorphism on complexes of morphisms, quasi-isomorphisms
`X ⟶ f^* Y` of contravariant functors and `M ⟶ f^* N` of flat modules give a quasi-isomorphism
`X ⊗_A M ⟶ Y ⊗_B N`.

## Main definitions

* `ChainFactorization.DerivedExtension.precomp`: a contravariant dg functor after a functor.
* `ChainFactorization.DerivedExtension.coendChange`: the map of tensor products.

## Main results

* `ChainFactorization.DerivedExtension.isFlat_inducedModule`.
* `ChainFactorization.DerivedExtension.isHomologyIso_coendChange`.
-/

universe u

noncomputable section

namespace ChainFactorization.DerivedExtension

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory GComplex
open scoped TensorProduct

variable {R : Type u} [CommRing R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {B : Type u} [Category.{u} B]
  [Preadditive B] [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]
  (f : DGSymmetricMonoidalFunctor R A B)

/-- The contravariant dg functor `a ↦ Y (f a)`. -/
@[reducible]
def precomp (Y : ContravariantFunctor.{u, u, u, u} R B) :
    ContravariantFunctor.{u, u, u, u} R A where
  obj a := Y.obj (f.obj a)
  deg a := Y.deg (f.obj a)
  decomposition a := Y.decomposition (f.obj a)
  d a := Y.d (f.obj a)
  d_mem h := Y.d_mem h
  d_d := Y.d_d
  act {a a'} := Y.act ∘ₗ mapLinear f a a'
  act_mem hφ hx := Y.act_mem (f.map_mem hφ) hx
  d_act {a a' q} φ x hx := by
    show Y.d _ (Y.act (f.map φ) x) = Y.act (f.map φ) (Y.d _ x) +
      q.negOnePow • Y.act (f.map (d a a' φ)) x
    rw [Y.d_act _ hx, f.map_d]
  act_id {a} x := by
    show Y.act (f.map (𝟙 a)) x = x
    rw [f.map_id, Y.act_id]
  act_comp φ ψ x := by
    show Y.act (f.map (φ ≫ ψ)) x = Y.act (f.map φ) (Y.act (f.map ψ) x)
    rw [f.map_comp, Y.act_comp]

/-- A transformation after a functor. -/
def precompHom {Y Y' : ContravariantFunctor.{u, u, u, u} R B} (g : ContravariantFunctor.Hom Y Y') :
    ContravariantFunctor.Hom (precomp f Y) (precomp f Y') where
  app a := g.app (f.obj a)
  app_mem h := g.app_mem h
  d_app x := g.d_app x
  app_act φ x := g.app_act (f.map φ) x

variable {f} {X : ContravariantFunctor.{u, u, u, u} R A}
  {Y : ContravariantFunctor.{u, u, u, u} R B} {M : LeftModule.{u, u, u, u} R A}
  {N : LeftModule.{u, u, u, u} R B}

/-- The components of a morphism into a restricted module. -/
def underApp (φ : M ⟶ (restrict f).obj N) (a : A) : M.obj a →ₗ[R] N.obj (f.obj a) :=
  LeftModule.Hom.app φ a

theorem underApp_mem (φ : M ⟶ (restrict f).obj N) {a : A} {p : ℤ} {x : M.obj a}
    (hx : x ∈ M.deg a p) : underApp φ a x ∈ N.deg (f.obj a) p :=
  φ.app_mem hx

theorem underApp_d (φ : M ⟶ (restrict f).obj N) {a : A} (x : M.obj a) :
    underApp φ a (M.d a x) = N.d (f.obj a) (underApp φ a x) :=
  φ.d_app x

theorem underApp_act (φ : M ⟶ (restrict f).obj N) {a a' : A} (ψ : a ⟶ a') (x : M.obj a) :
    underApp φ a' (M.act ψ x) = N.act (f.map ψ) (underApp φ a x) :=
  φ.app_act ψ x

theorem underApp_μ (φ : M ⟶ (restrict f).obj N) {a a' : A} (x : M.obj a) (y : M.obj a') :
    underApp φ _ (M.μ a a' (x ⊗ₜ y)) =
      N.act (f.μ a a') (N.μ _ _ (underApp φ a x ⊗ₜ underApp φ a' y)) :=
  φ.app_μ x y

/-- The map `X ⊗_A M ⟶ Y ⊗_B N` given by maps `X ⟶ f^* Y` and `M ⟶ f^* N`. -/
def coendChange (r : ContravariantFunctor.Hom X (precomp f Y)) (φ : M ⟶ (restrict f).obj N) :
    coendModule X M →ₗ[R] coendModule Y N :=
  coendDesc (fun a => (coendClass Y N (f.obj a)).compl₁₂ (r.app a) (underApp φ a))
    fun ψ x y => by
      simp only [LinearMap.compl₁₂_apply, underApp_act, r.app_act]
      exact coendClass_act Y N (f.map ψ) _ _

theorem coendChange_coendClass (r : ContravariantFunctor.Hom X (precomp f Y))
    (φ : M ⟶ (restrict f).obj N) (a : A) (x : X.obj a) (y : M.obj a) :
    coendChange r φ (coendClass X M a x y) =
      coendClass Y N (f.obj a) (r.app a x) (underApp φ a y) :=
  coendDesc_coendClass _ (fun ψ x y => by
    simp only [LinearMap.compl₁₂_apply, underApp_act, r.app_act]
    exact coendClass_act Y N (f.map ψ) _ _) a x y

/-- The map of tensor products keeps degrees. -/
theorem coendChange_mem (r : ContravariantFunctor.Hom X (precomp f Y))
    (φ : M ⟶ (restrict f).obj N) {n : ℤ} {z : coendModule X M} (hz : z ∈ coendDeg X M n) :
    coendChange r φ z ∈ coendDeg Y N n := by
  refine (Submodule.span_le.2 ?_ : coendDeg X M n ≤ (coendDeg Y N n).comap (coendChange r φ)) hz
  rintro _ ⟨a, p, q, x, y, hx, hy, hn, rfl⟩
  exact Submodule.subset_span ⟨f.obj a, p, q, _, _, r.app_mem hx, underApp_mem φ hy, hn,
    coendChange_coendClass r φ a x y⟩

/-- The map of tensor products commutes with the differentials. -/
theorem coendD_coendChange (r : ContravariantFunctor.Hom X (precomp f Y))
    (φ : M ⟶ (restrict f).obj N) (z : coendModule X M) :
    coendD Y N (coendChange r φ z) = coendChange r φ (coendD X M z) := by
  refine LinearMap.congr_fun (coend_hom_ext (f := coendD Y N ∘ₗ coendChange r φ)
    (g := coendChange r φ ∘ₗ coendD X M) fun a p x hx y => ?_) z
  simp only [LinearMap.comp_apply, coendChange_coendClass, coendD_coendClass X M hx,
    coendD_coendClass Y N (r.app_mem hx), map_add, negOnePow_smul (R := R), map_smul, underApp_d,
    r.d_app]

section BaseChange

variable (s : Splitting f)

variable (M) in
/-- The class of a pair in the value of a push-forward. -/
def pushClass (b : B) (a : A) :
    (f.obj a ⟶ b) →ₗ[R] M.obj a →ₗ[R] (inducedModule s (RelMorphisms.top R A) M).obj b :=
  inducedClass f (RelMorphisms.top R A) M b a

/-- Linear maps out of the value of a push-forward that agree on classes agree. -/
theorem pushClass_ext {b : B} {T : Type*} [AddCommMonoid T] [Module R T]
    {F G : (inducedModule s (RelMorphisms.top R A) M).obj b →ₗ[R] T}
    (h : ∀ a g x, F (pushClass M s b a g x) = G (pushClass M s b a g x)) : F = G :=
  inducedClass_ext (RelMorphisms.top R A) M h

theorem act_pushClass {b b' : B} (ψ : b ⟶ b') (a : A) (g : f.obj a ⟶ b) (x : M.obj a) :
    (inducedModule s (RelMorphisms.top R A) M).act ψ (pushClass M s b a g x) =
      pushClass M s b' a (g ≫ ψ) x :=
  inducedAct_class (RelMorphisms.top R A) M ψ a g x

theorem act_inducedEta {b : B} (a : A) (g : f.obj a ⟶ b) (x : M.obj a) :
    (inducedModule s (RelMorphisms.top R A) M).act g (underApp (inducedEta s M) a x) =
      pushClass M s b a g x :=
  (inducedClass_eq_act_unit (RelMorphisms.top R A) M g x).symm

/-- A family of bilinear maps that respects the relations gives a map out of the value of a
push-forward. -/
def pushDesc {b : B} {T : Type u} [AddCommGroup T] [Module R T]
    (F : ∀ a, (f.obj a ⟶ b) →ₗ[R] M.obj a →ₗ[R] T)
    (hF : ∀ {a a' : A} (φ : a ⟶ a') g x, F a (f.map φ ≫ g) x = F a' g (M.act φ x)) :
    (inducedModule s (RelMorphisms.top R A) M).obj b →ₗ[R] T :=
  inducedDesc (f := f) (RelMorphisms.top R A) M F fun φ _ => hF φ

theorem pushDesc_pushClass {b : B} {T : Type u} [AddCommGroup T] [Module R T]
    (F : ∀ a, (f.obj a ⟶ b) →ₗ[R] M.obj a →ₗ[R] T)
    (hF : ∀ {a a' : A} (φ : a ⟶ a') g x, F a (f.map φ ≫ g) x = F a' g (M.act φ x)) (a : A)
    (g : f.obj a ⟶ b) (x : M.obj a) : pushDesc s F hF (pushClass M s b a g x) = F a g x :=
  inducedDesc_class (f := f) (RelMorphisms.top R A) M F (fun φ _ => hF φ) a g x

variable (Y) (M)

/-- The pairing of `Y b` with a class of the push-forward. -/
def baseChangeClass (b : B) (a : A) :
    (f.obj a ⟶ b) →ₗ[R] M.obj a →ₗ[R] Y.obj b →ₗ[R] coendModule (precomp f Y) M :=
  LinearMap.mk₂ R (fun g x => (coendClass (precomp f Y) M a).flip x ∘ₗ Y.act g)
    (fun g g' x => by rw [map_add, LinearMap.comp_add])
    (fun c g x => by rw [map_smul, LinearMap.comp_smul])
    (fun g x x' => by rw [map_add, LinearMap.add_comp])
    (fun c g x => by rw [map_smul, LinearMap.smul_comp])

theorem baseChangeClass_apply {b : B} {a : A} (g : f.obj a ⟶ b) (x : M.obj a) (y : Y.obj b) :
    baseChangeClass Y M b a g x y = coendClass (precomp f Y) M a (Y.act g y) x :=
  rfl

theorem baseChangeClass_rel {b : B} {a a' : A} (φ : a ⟶ a') (g : f.obj a' ⟶ b) (x : M.obj a) :
    baseChangeClass Y M b a (f.map φ ≫ g) x = baseChangeClass Y M b a' g (M.act φ x) :=
  LinearMap.ext fun y => by
    rw [baseChangeClass_apply, baseChangeClass_apply, Y.act_comp]
    exact coendClass_act (precomp f Y) M φ (Y.act g y) x

/-- The pairing of `Y b` with the value at `b` of the push-forward. -/
def baseChangeValue (b : B) : (inducedModule s (RelMorphisms.top R A) M).obj b →ₗ[R]
    Y.obj b →ₗ[R] coendModule (precomp f Y) M :=
  pushDesc s (baseChangeClass Y M b) (baseChangeClass_rel Y M)

theorem baseChangeValue_pushClass {b : B} {a : A} (g : f.obj a ⟶ b) (x : M.obj a) (y : Y.obj b) :
    baseChangeValue Y M s b (pushClass M s b a g x) y =
      coendClass (precomp f Y) M a (Y.act g y) x :=
  LinearMap.congr_fun (pushDesc_pushClass s _ (baseChangeClass_rel Y M) a g x) y

theorem baseChangeValue_act {b b' : B} (ψ : b ⟶ b') (y : Y.obj b')
    (z : (inducedModule s (RelMorphisms.top R A) M).obj b) :
    baseChangeValue Y M s b z (Y.act ψ y) =
      baseChangeValue Y M s b' ((inducedModule s (RelMorphisms.top R A) M).act ψ z) y := by
  refine LinearMap.congr_fun (f := (baseChangeValue Y M s b).flip (Y.act ψ y))
    (g := (baseChangeValue Y M s b').flip y ∘ₗ (inducedModule s (RelMorphisms.top R A) M).act ψ)
    (pushClass_ext s fun a g x => ?_) z
  rw [LinearMap.comp_apply, act_pushClass, LinearMap.flip_apply, LinearMap.flip_apply,
    baseChangeValue_pushClass, baseChangeValue_pushClass, Y.act_comp]

/-- From the tensor product over `B` with a push-forward to the tensor product over `A`. -/
def baseChangeInv :
    coendModule Y (inducedModule s (RelMorphisms.top R A) M) →ₗ[R] coendModule (precomp f Y) M :=
  coendDesc (fun b => (baseChangeValue Y M s b).flip) fun ψ y z => baseChangeValue_act Y M s ψ y z

theorem baseChangeInv_coendClass (b : B) (y : Y.obj b)
    (z : (inducedModule s (RelMorphisms.top R A) M).obj b) :
    baseChangeInv Y M s (coendClass Y _ b y z) = baseChangeValue Y M s b z y :=
  coendDesc_coendClass _ (fun ψ y z => baseChangeValue_act Y M s ψ y z) b y z

/-- The identity of a contravariant dg functor. -/
def contravariantId (X : ContravariantFunctor.{u, u, u, u} R A) : ContravariantFunctor.Hom X X where
  app _ := LinearMap.id
  app_mem h := h
  d_app _ := rfl
  app_act _ _ := rfl

/-- **Base change**: the tensor product over `A` with a module is the tensor product over `B` with
its push-forward. -/
theorem bijective_coendChange_inducedEta :
    Function.Bijective (coendChange (contravariantId (precomp f Y)) (inducedEta s M)) := by
  refine Function.bijective_iff_has_inverse.2 ⟨baseChangeInv Y M s, fun z => ?_, fun z => ?_⟩
  · refine LinearMap.congr_fun (coend_hom_ext
      (f := baseChangeInv Y M s ∘ₗ coendChange (contravariantId (precomp f Y)) (inducedEta s M))
      (g := LinearMap.id) fun a p y _ x => ?_) z
    rw [LinearMap.comp_apply, coendChange_coendClass, baseChangeInv_coendClass]
    refine (baseChangeValue_pushClass Y M s (𝟙 (f.obj a)) x y).trans ?_
    rw [Y.act_id]
    rfl
  · refine LinearMap.congr_fun (coend_hom_ext
      (f := coendChange (contravariantId (precomp f Y)) (inducedEta s M) ∘ₗ baseChangeInv Y M s)
      (g := LinearMap.id) fun b p y _ w => ?_) z
    rw [LinearMap.comp_apply, baseChangeInv_coendClass]
    refine LinearMap.congr_fun (f := coendChange (contravariantId (precomp f Y)) (inducedEta s M) ∘ₗ
      (baseChangeValue Y M s b).flip y) (g := coendClass Y _ b y)
      (pushClass_ext s fun a g x => ?_) w
    rw [LinearMap.comp_apply, LinearMap.flip_apply, baseChangeValue_pushClass,
      coendChange_coendClass, ← act_inducedEta]
    exact coendClass_act Y (inducedModule s (RelMorphisms.top R A) M) g y _

/-- Base change as a quasi-isomorphism. -/
theorem isHomologyIso_coendChange_inducedEta :
    IsHomologyIso (coendD (precomp f Y) M) (coendD Y (inducedModule s (RelMorphisms.top R A) M))
      (coendChange (contravariantId (precomp f Y)) (inducedEta s M)) :=
  .of_bijective (LinearMap.ext fun z => (coendD_coendChange _ _ z).symm)
    (bijective_coendChange_inducedEta Y M s)

variable {M} in
/-- **Push-forwards of flat modules are flat.** -/
theorem isFlat_inducedModule (hM : IsFlat M) :
    IsFlat (inducedModule s (RelMorphisms.top R A) M) := fun Y Y' g hg => by
  refine IsHomologyIso.of_comp_right (LinearMap.ext fun z => (coendD_coendMap g z).symm)
    (isHomologyIso_coendChange_inducedEta Y M s) ?_
  convert (hM _ _ (precompHom f g) fun a => hg (f.obj a)).comp
    (isHomologyIso_coendChange_inducedEta Y' M s) using 1
  refine coend_hom_ext fun a p y _ x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, coendChange_coendClass, coendMap_coendClass,
    coendMap_coendClass, coendChange_coendClass]
  rfl

end BaseChange

/-- The map of tensor products through the push-forward. -/
theorem coendChange_eq (s : Splitting f) (r : ContravariantFunctor.Hom X (precomp f Y))
    (φ : M ⟶ (restrict f).obj N) {g : inducedModule s (RelMorphisms.top R A) M ⟶ N}
    (hg : inducedEta s M ≫ (restrict f).map g = φ) :
    coendChange r φ = coendMapRight Y g ∘ₗ
      coendChange (contravariantId (precomp f Y)) (inducedEta s M) ∘ₗ coendMap M r := by
  refine coend_hom_ext fun a p x _ y => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, coendChange_coendClass, coendMap_coendClass,
    coendChange_coendClass, coendMapRight_coendClass, ← hg]
  rfl

end ChainFactorization.DerivedExtension

namespace ChainFactorization.DerivedExtension

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory
open StatementNotions.OpenModuli (IsQuasiFullyFaithful)

variable {R : Type u} [Field R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {B : Type u} [Category.{u} B]
  [Preadditive B] [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]
  {f : DGSymmetricMonoidalFunctor R A B} {X : ContravariantFunctor.{u, u, u, u} R A}
  {Y : ContravariantFunctor.{u, u, u, u} R B} {M : LeftModule.{u, u, u, u} R A}
  {N : LeftModule.{u, u, u, u} R B}

/-- **Tensor products over quasi-isomorphic categories.** Let `f` be onto on objects and a
quasi-isomorphism on complexes of morphisms. Quasi-isomorphisms `X ⟶ f^* Y` and `M ⟶ f^* N`, the
modules `M` and `N` being flat, give a quasi-isomorphism of tensor products. -/
theorem isHomologyIso_coendChange (s : Splitting f) (hobj : Function.Surjective f.obj)
    (hf : IsQuasiFullyFaithful f) (hM : IsFlat M) (hN : IsFlat N)
    {r : ContravariantFunctor.Hom X (precomp f Y)}
    (hr : ∀ a, IsHomologyIso (X.d a) (Y.d (f.obj a)) (r.app a)) {φ : M ⟶ (restrict f).obj N}
    (hφ : quasiIso φ) : IsHomologyIso (coendD X M) (coendD Y N) (coendChange r φ) := by
  obtain ⟨g, hg⟩ := (isPushforward_inducedModule s M N).2 φ
  have hg' : quasiIso g := fun b => by
    obtain ⟨a, rfl⟩ := hobj b
    refine IsHomologyIso.of_comp_right (LinearMap.ext fun z => g.d_app z)
      (StatementNotions.OpenModuli.quasiIso_inducedEta s hf hM a) ?_
    have h := hφ a
    rwa [← hg] at h
  rw [coendChange_eq s r φ hg]
  exact ((hM _ _ r hr).comp (isHomologyIso_coendChange_inducedEta Y M s)).comp
    (isHomologyIso_coendMapRight g (isFlat_inducedModule s hM) hN hg' Y)

end ChainFactorization.DerivedExtension
