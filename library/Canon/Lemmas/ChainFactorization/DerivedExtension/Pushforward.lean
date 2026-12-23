/-
Homotopical properties of the push-forward of modules.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.Induced
import Canon.Lemmas.ChainFactorization.DerivedExtension.Preserves

/-!
# The push-forward on flat modules

For a monoidal dg functor `f` with invertible comparison maps, the push-forward is the coend with
`a ↦ B(f a, b)`.

* `pushforwardMap`: its functoriality.
* `quasiIso_pushforwardMap`: over a field it keeps quasi-isomorphisms between flat modules.
* `quasiIso_inducedEta`: for a fully faithful `f` the unit is a quasi-isomorphism.
* `pushforwardIso`: any push-forward is isomorphic to it, compatibly with the units.
-/

universe u

noncomputable section

namespace ChainFactorization.DerivedExtension

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory GComplex
open scoped TensorProduct DirectSum

variable {R : Type u} [CommRing R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {B : Type u} [Category.{u} B]
  [Preadditive B] [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]
  {f : DGSymmetricMonoidalFunctor R A B} (s : Splitting f)

variable (f) in
/-- The contravariant dg functor `a ↦ B(f a, b)`. -/
@[reducible]
def homFunctor (b : B) : ContravariantFunctor.{u, u, u, u} R A where
  obj a := (GComplex.hom (f.obj a) b).carrier
  deg a := homDeg (f.obj a) b
  decomposition a := ChainDGCategory.decomposition (f.obj a) b
  d a := ChainDGCategory.d (f.obj a) b
  d_mem h := ChainDGCategory.d_mem h
  d_d := ChainDGCategory.d_d
  act {a a'} := (Linear.comp (f.obj a) (f.obj a') b) ∘ₗ mapLinear f a a'
  act_mem hφ hx := comp_mem (f.map_mem hφ) hx
  d_act {a a' q} φ x hx := by
    show d _ _ (f.map φ ≫ x) = f.map φ ≫ d _ _ x + q.negOnePow • (f.map (d a a' φ) ≫ x)
    rw [d_comp _ hx, f.map_d]
  act_id {a} x := by
    show f.map (𝟙 a) ≫ x = x
    rw [f.map_id, Category.id_comp]
  act_comp φ ψ x := by
    show f.map (φ ≫ ψ) ≫ x = f.map φ ≫ (f.map ψ ≫ x)
    rw [f.map_comp, Category.assoc]

variable (M : LeftModule.{u, u, u, u} R A)

variable (f) in
/-- From the coend with `a ↦ B(f a, b)` to the complex of the push-forward. -/
def coendToInduced (b : B) : coendModule (homFunctor f b) M →ₗ[R]
    (inducedComplex f (RelMorphisms.top R A) M b).carrier :=
  coendDesc (P := homFunctor f b) (fun a => inducedClass f (RelMorphisms.top R A) M b a)
    fun φ g x => inducedClass_rel f M b (by rw [RelMorphisms.span_top]; exact Submodule.mem_top) g x

theorem coendToInduced_class (b : B) (a : A) (g : f.obj a ⟶ b) (x : M.obj a) :
    coendToInduced f M b (coendClass (homFunctor f b) M a g x) =
      inducedClass f (RelMorphisms.top R A) M b a g x :=
  coendDesc_coendClass (P := homFunctor f b) _
    (fun φ g x => inducedClass_rel f M b (by rw [RelMorphisms.span_top]; exact Submodule.mem_top) g x)
    a g x

theorem bijective_coendToInduced (b : B) : Function.Bijective (coendToInduced f M b) := by
  have hF : ∀ {a a' : A}, ∀ φ ∈ (RelMorphisms.top R A).gen a a', ∀ g x,
      coendClass (homFunctor f b) M a (f.map φ ≫ g) x =
        coendClass (homFunctor f b) M a' g (M.act φ x) :=
    fun φ _ g x => coendClass_act (homFunctor f b) M φ g x
  let k := inducedDesc (f := f) (RelMorphisms.top R A) M
    (fun a => coendClass (homFunctor f b) M a) hF
  refine Function.bijective_iff_has_inverse.2 ⟨k, fun z => ?_, fun z => ?_⟩
  · exact LinearMap.congr_fun (coend_hom_ext (f := k ∘ₗ coendToInduced f M b) (g := LinearMap.id)
      fun a p g _ x => by
        rw [LinearMap.comp_apply, coendToInduced_class]
        exact inducedDesc_class _ M _ hF a g x) z
  · exact LinearMap.congr_fun (inducedClass_ext (f := f) (RelMorphisms.top R A) M
      (F := coendToInduced f M b ∘ₗ k) (G := LinearMap.id) fun a g x => by
        rw [LinearMap.comp_apply, show k (inducedClass f _ M b a g x) = _ from
          inducedDesc_class _ M _ hF a g x, coendToInduced_class]
        rfl) z

theorem coendToInduced_coendD (b : B) (z : coendModule (homFunctor f b) M) :
    coendToInduced f M b (coendD (homFunctor f b) M z) =
      (inducedComplex f (RelMorphisms.top R A) M b).d (coendToInduced f M b z) :=
  LinearMap.congr_fun (coend_hom_ext (f := coendToInduced f M b ∘ₗ coendD (homFunctor f b) M)
    (g := (inducedComplex f (RelMorphisms.top R A) M b).d ∘ₗ coendToInduced f M b)
    fun a p g hg x => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, coendToInduced_class,
        d_inducedClass f _ M b hg, coendD_coendClass (homFunctor f b) M hg]
      rw [map_add, negOnePow_smul (R := R), map_smul]
      exact congrArg₂ (· + ·) (coendToInduced_class M b a _ x)
        (congrArg _ (coendToInduced_class M b a g _))) z

variable {M} {M' : LeftModule.{u, u, u, u} R A}

/-- The push-forward of a morphism of modules. -/
def pushforwardMap (φ : M ⟶ M') :
    inducedModule s (RelMorphisms.top R A) M ⟶ inducedModule s (RelMorphisms.top R A) M' :=
  inducedLift s _ M
    { app := fun a => LeftModule.Hom.app (φ ≫ inducedEta s M') a
      app_mem := (φ ≫ inducedEta s M').app_mem
      d_app := (φ ≫ inducedEta s M').d_app
      app_act := fun ψ _ x => (φ ≫ inducedEta s M').app_act ψ x
      app_μ := (φ ≫ inducedEta s M').app_μ }

theorem inducedEta_pushforwardMap (φ : M ⟶ M') :
    inducedEta s M ≫ (restrict f).map (pushforwardMap s φ) = φ ≫ inducedEta s M' :=
  LeftModule.Hom.ext (funext fun a => LinearMap.ext fun x => inducedLift_unit s _ M _ a x)

theorem pushforwardMap_class (φ : M ⟶ M') (b : B) (a : A) (g : f.obj a ⟶ b) (x : M.obj a) :
    LeftModule.Hom.app (pushforwardMap s φ) b (inducedClass f (RelMorphisms.top R A) M b a g x) =
      inducedClass f (RelMorphisms.top R A) M' b a g (φ.app a x) :=
  (inducedLiftApp_class _ M _ b a g x).trans
    ((inducedClass_eq_act_unit (RelMorphisms.top R A) M' g (φ.app a x)).symm)

theorem pushforwardMap_id :
    pushforwardMap s (𝟙 M) = 𝟙 (inducedModule s (RelMorphisms.top R A) M) :=
  (isPushforward_inducedModule s M _).1 (by
    show inducedEta s M ≫ (restrict f).map _ = inducedEta s M ≫ (restrict f).map _
    rw [inducedEta_pushforwardMap, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.comp_id])

theorem pushforwardMap_comp {M'' : LeftModule.{u, u, u, u} R A} (φ : M ⟶ M') (ψ : M' ⟶ M'') :
    pushforwardMap s (φ ≫ ψ) = pushforwardMap s φ ≫ pushforwardMap s ψ :=
  (isPushforward_inducedModule s M _).1 (by
    show inducedEta s M ≫ (restrict f).map _ = inducedEta s M ≫ (restrict f).map _
    rw [inducedEta_pushforwardMap, Functor.map_comp, ← Category.assoc (inducedEta s M),
      inducedEta_pushforwardMap, Category.assoc, Category.assoc, inducedEta_pushforwardMap])

variable (M) in
/-- For a fully faithful functor the unit is a quasi-isomorphism. -/
theorem quasiIso_inducedEta (hf : ∀ a a' : A, Function.Bijective (f.map : (a ⟶ a') → _)) :
    quasiIso (inducedEta s M) := fun a => by
  let e (a' : A) : (a' ⟶ a) ≃ₗ[R] (f.obj a' ⟶ f.obj a) :=
    LinearEquiv.ofBijective (mapLinear f a' a) (hf a' a)
  have he : ∀ (a' : A) (φ : a' ⟶ a), f.map φ = e a' φ := fun _ _ => rfl
  have hF : ∀ {a' a'' : A}, ∀ φ ∈ (RelMorphisms.top R A).gen a' a'', ∀ g x,
      (M.act ∘ₗ (e a').symm.toLinearMap) (f.map φ ≫ g) x =
        (M.act ∘ₗ (e a'').symm.toLinearMap) g (M.act φ x) := by
    intro a' a'' φ _ g x
    have : (e a').symm (f.map φ ≫ g) = φ ≫ (e a'').symm g := (e a').injective (by
      rw [LinearEquiv.apply_symm_apply, ← he, f.map_comp, he _ ((e a'').symm g),
        LinearEquiv.apply_symm_apply])
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, this, M.act_comp]
  let k := inducedDesc (f := f) (b := f.obj a) (RelMorphisms.top R A) M
    (fun a' => M.act ∘ₗ (e a').symm.toLinearMap) hF
  refine IsHomologyIso.of_bijective (LinearMap.ext fun x => (inducedEta s M).d_app x)
    (Function.bijective_iff_has_inverse.2 ⟨k, fun x => ?_, fun z => ?_⟩)
  · refine (inducedDesc_class _ M _ hF a (𝟙 _) x).trans ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [show (e a).symm (𝟙 (f.obj a)) = 𝟙 a from
      (e a).injective (by rw [LinearEquiv.apply_symm_apply, ← he, f.map_id]), M.act_id]
  · refine LinearMap.congr_fun (f := (inducedUnit (RelMorphisms.top R A) M a) ∘ₗ k)
      (g := LinearMap.id) (inducedClass_ext (RelMorphisms.top R A) M fun a' g x => ?_) z
    rw [LinearMap.comp_apply, show k (inducedClass f _ M _ a' g x) = _ from
      inducedDesc_class _ M _ hF a' g x]
    show inducedClass f _ M (f.obj a) a (𝟙 _) (M.act ((e a').symm g) x) =
      inducedClass f _ M (f.obj a) a' g x
    rw [← inducedClass_rel f M (f.obj a) (by rw [RelMorphisms.span_top]; exact Submodule.mem_top),
      Category.comp_id, he, LinearEquiv.apply_symm_apply]

/-- Any push-forward is isomorphic to the induced module. -/
def pushforwardIso {E : LeftModule.{u, u, u, u} R B} {η : M ⟶ (restrict f).obj E}
    (h : IsPushforward f E η) : inducedModule s (RelMorphisms.top R A) M ≅ E where
  hom := ((isPushforward_inducedModule s M E).2 η).choose
  inv := ((h _).2 (inducedEta s M)).choose
  hom_inv_id := (isPushforward_inducedModule s M _).1 (by
    simp only [Functor.map_comp, CategoryTheory.Functor.map_id, Category.comp_id]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) ((isPushforward_inducedModule s M E).2 η).choose_spec).trans
        ((h _).2 (inducedEta s M)).choose_spec))
  inv_hom_id := (h E).1 (by
    simp only [Functor.map_comp, CategoryTheory.Functor.map_id, Category.comp_id]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) ((h _).2 (inducedEta s M)).choose_spec).trans
        ((isPushforward_inducedModule s M E).2 η).choose_spec))

theorem inducedEta_pushforwardIso {E : LeftModule.{u, u, u, u} R B}
    {η : M ⟶ (restrict f).obj E} (h : IsPushforward f E η) :
    inducedEta s M ≫ (restrict f).map (pushforwardIso s h).hom = η :=
  ((isPushforward_inducedModule s M E).2 η).choose_spec

/-- Isomorphisms of modules are quasi-isomorphisms. -/
theorem quasiIso_of_isIso {C : Type u} [Category.{u} C] [Preadditive C] [Linear R C]
    [ChainDGCategory R C] [DGSymmetricMonoidalCategory R C] {X Y : LeftModule.{u, u, u, u} R C}
    (α : X ⟶ Y) [IsIso α] : quasiIso α := fun c => by
  refine IsHomologyIso.of_bijective (LinearMap.ext fun x => α.d_app x)
    (Function.bijective_iff_has_inverse.2 ⟨LeftModule.Hom.app (inv α) c, fun x => ?_, fun y => ?_⟩)
  · exact LinearMap.congr_fun (congrFun (congrArg LeftModule.Hom.app (IsIso.hom_inv_id α)) c) x
  · exact LinearMap.congr_fun (congrFun (congrArg LeftModule.Hom.app (IsIso.inv_hom_id α)) c) y

omit s in
/-- A composite of quasi-isomorphisms of modules is one. -/
theorem quasiIso_comp {X Y Z : LeftModule.{u, u, u, u} R A} {α : X ⟶ Y} {β : Y ⟶ Z}
    (hα : quasiIso α) (hβ : quasiIso β) : quasiIso (α ≫ β) :=
  fun a => (hα a).comp (hβ a)

end ChainFactorization.DerivedExtension

namespace ChainFactorization.DerivedExtension

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory

variable {R : Type u} [Field R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {B : Type u} [Category.{u} B]
  [Preadditive B] [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]
  {f : DGSymmetricMonoidalFunctor R A B} (s : Splitting f)
  {M M' : LeftModule.{u, u, u, u} R A}

/-- **The push-forward keeps quasi-isomorphisms between flat modules.** -/
theorem quasiIso_pushforwardMap (hM : IsFlat M) (hM' : IsFlat M') {φ : M ⟶ M'}
    (hφ : quasiIso φ) : quasiIso (pushforwardMap s φ) := fun b => by
  have hT : ∀ N : LeftModule.{u, u, u, u} R A, IsHomologyIso (coendD (homFunctor f b) N)
      ((inducedModule s (RelMorphisms.top R A) N).d b) (coendToInduced f N b) := fun N =>
    IsHomologyIso.of_bijective (LinearMap.ext (coendToInduced_coendD N b))
      (bijective_coendToInduced N b)
  refine IsHomologyIso.of_comp_right (LinearMap.ext fun z => (pushforwardMap s φ).d_app z) (hT M) ?_
  convert (isHomologyIso_coendMapRight φ hM hM' hφ (homFunctor f b)).comp (hT M') using 1
  refine coend_hom_ext fun a p g _ x => ?_
  show LeftModule.Hom.app (pushforwardMap s φ) b
      (coendToInduced f M b (coendClass (homFunctor f b) M a g x)) =
    coendToInduced f M' b (coendMapRight (homFunctor f b) φ (coendClass (homFunctor f b) M a g x))
  refine (congrArg (LeftModule.Hom.app (pushforwardMap s φ) b)
    (coendToInduced_class M b a g x)).trans ((pushforwardMap_class s φ b a g x).trans ?_)
  rw [coendMapRight_coendClass, coendToInduced_class]

end ChainFactorization.DerivedExtension
