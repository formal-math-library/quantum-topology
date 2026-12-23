/-
A tensor category with enough compact projectives is cp-rigid exactly when its multiplication
functor has a cocontinuous right adjoint that is a functor of bimodule categories.
-/
import Canon.Lemmas.BraidedDualizability.UnitProduct
import Canon.Lemmas.CategoryTheory.Monoidal.DualOfComposedAdjoint
import Canon.Lemmas.PrTensor.ActionGenerators
import Canon.Lemmas.PrTensor.DeligneKellyEnoughProjectives
import Canon.Lemmas.PrTensor.GeneratorDuals
import Canon.Lemmas.PrTensor.InternalHomAction
import Canon.Lemmas.PrTensor.ReverseMonoidal
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Rigidity through the multiplication functor

Let `A` be a tensor category in the presentable setting with enough compact projectives and let
`A ⊠ A` be a Deligne–Kelly product. The multiplication functor `T : A ⊠ A ⥤ A` commutes with the
actions of `A` on the two factors, so its right adjoint `R` has comparison maps
`a · R z ⟶ R (a ⊗ z)` and `R z · a ⟶ R (z ⊗ a)`. This file proves that the following conditions
are equivalent:

* every compact projective object has a right dual and a left dual;
* a generating family of compact projective objects has right duals and left duals;
* `R` is cocontinuous and the comparison maps are isomorphisms.

For a compact projective object `d` the functor `x ↦ x ⊠ d` has a right adjoint, whose value at
`x ⊠ y` is `x ⊗ Hom(d, y)`, a copower of `x`. It commutes with the left action, and its composite
with `R` is the right adjoint of `- ⊗ d`. So the left comparison maps of `R` are isomorphisms
exactly when the right adjoint of `- ⊗ d` commutes with tensoring on the left for every `d`, which
says that every `d` has a right dual.

## Main statements

* `Checks.CpRigid.Multiplication`, `Checks.CpRigid.nonempty_multiplication`: the multiplication
  functor and the two actions with which it commutes.
* `Checks.CpRigid.Multiplication.forall_isIso_left_iff`, `forall_isIso_right_iff`: the left
  comparison maps detect right duals, the right ones detect left duals.
* `Checks.CpRigid.Multiplication.isCpRigid_iff`, `Checks.CpRigid.Multiplication.tfae`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 1.3.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite PrTensor PrTensorLemmas

universe u

namespace Checks.CpRigid

variable {k : Type u} [Field k]
variable {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A]
variable {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]

/-! ### Copowers -/

section Copower

variable {w : A} {U : ModuleCat.{u} k ⥤ A} (adj : U ⊣ (linearCoyoneda k A).obj (op w))

/-- The morphism from an object to its copower by a vector space that a vector gives. -/
def vec (V : ModuleCat.{u} k) : V →ₗ[k] (w ⟶ U.obj V) :=
  (adj.unit.app V).hom

/-- These morphisms are natural in the vector space. -/
theorem vec_map {V W : ModuleCat.{u} k} (f : V ⟶ W) (v : V) :
    vec adj V v ≫ U.map f = vec adj W (f.hom v) :=
  (congrArg (fun t => t.hom v) (adj.unit.naturality f)).symm

/-- A copower is the coproduct of the copies of the object that a basis indexes. -/
theorem nonempty_isColimit_vec {V : ModuleCat.{u} k} {ι : Type u} (b : Module.Basis ι k V) :
    Nonempty (IsColimit (Cofan.mk (U.obj V) fun i => vec adj V (b i))) := by
  have h (z : A) (f : U.obj V ⟶ z) (v : V) : (adj.homEquiv V z f).hom v = vec adj V v ≫ f := by
    rw [adj.homEquiv_unit]
    rfl
  let g (s : Cofan fun _ : ι => w) : V →ₗ[k] (w ⟶ s.pt) := b.constr k fun i => s.inj i
  have hg (s i) : g s (b i) = s.inj i := b.constr_basis k _ i
  refine ⟨Cofan.IsColimit.mk _ (fun s => (adj.homEquiv V s.pt).symm (ModuleCat.ofHom (g s)))
    (fun s i => (h _ _ _).symm.trans ((congrArg (fun t => t.hom (b i))
      ((adj.homEquiv V s.pt).apply_symm_apply _)).trans (hg s i))) fun s m hm => ?_⟩
  exact (Equiv.eq_symm_apply _).2 (ModuleCat.hom_ext (b.ext fun i =>
    (h _ _ _).trans ((hm i).trans (hg s i).symm)))

/-- Morphisms out of the image of a copower under a cocontinuous linear functor agree when they
agree on all vectors. -/
theorem hom_ext_vec {F : A ⥤ L} (hF : IsCocontinuousLinear k F) {V : ModuleCat.{u} k} {z : L}
    {f g : F.obj (U.obj V) ⟶ z} (h : ∀ v, F.map (vec adj V v) ≫ f = F.map (vec adj V v) ≫ g) :
    f = g := by
  obtain ⟨-, -, hp⟩ := hF
  obtain ⟨hc⟩ := nonempty_isColimit_vec adj (Module.Basis.ofVectorSpace k V)
  exact Cofan.IsColimit.hom_ext (isColimitCofanMkObjOfIsColimit F _ _ hc) _ _ fun i => h _

/-- A linear map from `V` to the morphisms out of `F w` gives a morphism out of the image of the
copower of `w` by `V`. -/
theorem exists_vec_comp_eq {F : A ⥤ L} (hF : IsCocontinuousLinear k F) {V : ModuleCat.{u} k}
    {z : L} (h : V →ₗ[k] (F.obj w ⟶ z)) :
    ∃ f : F.obj (U.obj V) ⟶ z, ∀ v, F.map (vec adj V v) ≫ f = h v := by
  obtain ⟨_, _, hp⟩ := hF
  let b := Module.Basis.ofVectorSpace k V
  obtain ⟨hc⟩ := nonempty_isColimit_vec adj b
  let hc' := isColimitCofanMkObjOfIsColimit F _ _ hc
  let f := Cofan.IsColimit.desc hc' fun i => h (b i)
  refine ⟨f, fun v => ?_⟩
  let g : V →ₗ[k] (F.obj w ⟶ z) :=
    Linear.rightComp k (F.obj w) f ∘ₗ F.mapLinearMap k ∘ₗ vec adj V
  exact congrArg (fun t : V →ₗ[k] (F.obj w ⟶ z) => t v)
    (b.ext (f₁ := g) (f₂ := h) fun i => Cofan.IsColimit.fac hc' _ i)

end Copower

/-! ### The right adjoint of `x ↦ x ⊠ d` -/

/-- A functor of two variables that is cocontinuous and linear in each of them extends along a
Deligne–Kelly product, with its values on the objects `x ⊠ y`. -/
theorem exists_extension {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
    {ext : A ⥤ A ⥤ P} (hP : IsDeligneKellyProduct k ext) [IsLocallyPresentable.{u} L]
    {F : A ⥤ A ⥤ L} (hF : IsCocontinuousBilinear k F) :
    ∃ (G : P ⥤ L) (e : ∀ x y : A, G.obj ((ext.obj x).obj y) ≅ (F.obj x).obj y),
      IsCocontinuousLinear k G ∧
      (∀ {x x' : A} (f : x ⟶ x') (y : A),
        G.map ((ext.map f).app y) ≫ (e x' y).hom = (e x y).hom ≫ (F.map f).app y) ∧
      ∀ (x : A) {y y' : A} (g : y ⟶ y'),
        G.map ((ext.obj x).map g) ≫ (e x y').hom = (e x y).hom ≫ (F.obj x).map g := by
  have := hP.isEquivalence L
  let X : (cocontinuousBilinear k A A L).FullSubcategory := ⟨F, hF⟩
  let E := postcompBilinear k L ext hP.isCocontinuousBilinear
  let e := (ObjectProperty.ι _).mapIso (E.objObjPreimageIso X)
  exact ⟨(E.objPreimage X).obj, fun x y => (e.app x).app y, (E.objPreimage X).property,
    fun f y => congrArg (fun t => t.app y) (e.hom.naturality f),
    fun x _ _ g => (e.hom.app x).naturality g⟩

section Injection

variable [MonoidalCategory A] {P : Type (u + 1)} [Category.{u} P] {ext : A ⥤ A ⥤ P}
  {U : ModuleCat.{u} k ⥤ A} (adj : U ⊣ (linearCoyoneda k A).obj (op (𝟙_ A))) {d : A} {Φ : P ⥤ A}
  (φ : ∀ x y : A, Φ.obj ((ext.obj x).obj y) ≅ x ⊗ U.obj (ModuleCat.of k (d ⟶ y)))

/-- Let `Φ` take the value `x ⊗ Hom(d, y)` at `x ⊠ y`, where a vector space stands for a copower of
the unit. A morphism `d ⟶ y` gives a morphism from `x` to this value. -/
def inj [MonoidalPreadditive A] [MonoidalLinear k A] (x y : A) :
    (d ⟶ y) →ₗ[k] (x ⟶ Φ.obj ((ext.obj x).obj y)) where
  toFun β := (ρ_ x).inv ≫ x ◁ vec adj (ModuleCat.of k (d ⟶ y)) β ≫ (φ x y).inv
  map_add' β β' := by
    rw [map_add, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' r β := by
    rw [map_smul, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
    rfl

variable [MonoidalPreadditive A] [MonoidalLinear k A]

/-- The injections are natural in the first variable. -/
theorem comp_inj (hφ : ∀ {x x' : A} (f : x ⟶ x') (y : A),
      Φ.map ((ext.map f).app y) ≫ (φ x' y).hom = (φ x y).hom ≫ f ▷ _)
    {x x' : A} (f : x ⟶ x') {y : A} (β : d ⟶ y) :
    f ≫ inj adj φ x' y β = inj adj φ x y β ≫ Φ.map ((ext.map f).app y) := by
  rw [← cancel_mono (φ x' y).hom]
  change (f ≫ (ρ_ x').inv ≫ x' ◁ vec adj (ModuleCat.of k (d ⟶ y)) β ≫ _) ≫ _ =
    (((ρ_ x).inv ≫ x ◁ vec adj (ModuleCat.of k (d ⟶ y)) β ≫ _) ≫ _) ≫ _
  simp only [Category.assoc, hφ, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [whisker_exchange, rightUnitor_inv_naturality_assoc]

/-- The injections are natural in the second variable. -/
theorem inj_comp (hφ : ∀ (x : A) {y y' : A} (g : y ⟶ y'),
      Φ.map ((ext.obj x).map g) ≫ (φ x y').hom =
        (φ x y).hom ≫ x ◁ U.map (ModuleCat.ofHom (Linear.rightComp k d g)))
    (x : A) {y y' : A} (g : y ⟶ y') (β : d ⟶ y) :
    inj adj φ x y β ≫ Φ.map ((ext.obj x).map g) = inj adj φ x y' (β ≫ g) := by
  have h := vec_map adj (ModuleCat.ofHom (Linear.rightComp k d g)) β
  rw [← cancel_mono (φ x y').hom]
  change (((ρ_ x).inv ≫ x ◁ vec adj (ModuleCat.of k (d ⟶ y)) β ≫ _) ≫ _) ≫ _ =
    ((ρ_ x).inv ≫ x ◁ vec adj (ModuleCat.of k (d ⟶ y')) (β ≫ g) ≫ _) ≫ _
  simp only [Category.assoc, hφ, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← MonoidalCategory.whiskerLeft_comp]
  exact congrArg (fun t => (ρ_ x).inv ≫ x ◁ t) h

/-- Tensoring an injection with an object gives an injection. -/
theorem whiskerLeft_inj (b x : A) {y : A} (β : d ⟶ y) :
    b ◁ inj adj φ x y β ≫ b ◁ (φ x y).hom ≫ (α_ b x _).inv ≫ (φ (b ⊗ x) y).inv =
      inj adj φ (b ⊗ x) y β := by
  change b ◁ ((ρ_ x).inv ≫ x ◁ vec adj (ModuleCat.of k (d ⟶ y)) β ≫ (φ x y).inv) ≫ _ =
    (ρ_ (b ⊗ x)).inv ≫ (b ⊗ x) ◁ vec adj (ModuleCat.of k (d ⟶ y)) β ≫ _
  rw [← MonoidalCategory.whiskerLeft_comp_assoc]
  simp

variable {x y : A} (hx : IsCocontinuousLinear k (tensorLeft x)) {F : A ⥤ L}
  (hF : IsCocontinuousLinear k F) {z : L}

include hx hF in
/-- Morphisms out of the image of the value at `x ⊠ y` agree when they agree on all injections. -/
theorem hom_ext_inj {f g : F.obj (Φ.obj ((ext.obj x).obj y)) ⟶ z}
    (h : ∀ β, F.map (inj adj φ x y β) ≫ f = F.map (inj adj φ x y β) ≫ g) : f = g := by
  rw [← cancel_epi (F.map (φ x y).inv)]
  refine hom_ext_vec adj (hx.comp k hF) fun v => ?_
  rw [← cancel_epi (F.map (ρ_ x).inv)]
  have h' := h v
  change F.map ((ρ_ x).inv ≫ x ◁ vec adj (ModuleCat.of k (d ⟶ y)) v ≫ _) ≫ f =
    F.map ((ρ_ x).inv ≫ x ◁ vec adj (ModuleCat.of k (d ⟶ y)) v ≫ _) ≫ g at h'
  simp only [F.map_comp, Category.assoc] at h'
  exact h'

include hx hF in
/-- A linear map from the morphisms `d ⟶ y` to the morphisms out of the image of `x` gives a
morphism out of the image of the value at `x ⊠ y`. -/
theorem exists_inj_comp_eq (h : (d ⟶ y) →ₗ[k] (F.obj x ⟶ z)) :
    ∃ f : F.obj (Φ.obj ((ext.obj x).obj y)) ⟶ z, ∀ β, F.map (inj adj φ x y β) ≫ f = h β := by
  obtain ⟨f, hf⟩ := exists_vec_comp_eq adj (hx.comp k hF) (V := ModuleCat.of k (d ⟶ y))
    (Linear.leftComp k z (F.map (ρ_ x).hom) ∘ₗ h)
  refine ⟨F.map (φ x y).hom ≫ f, fun β => ?_⟩
  have h' := hf β
  change F.map (x ◁ vec adj (ModuleCat.of k (d ⟶ y)) β) ≫ f = F.map (ρ_ x).hom ≫ h β at h'
  change F.map ((ρ_ x).inv ≫ x ◁ vec adj (ModuleCat.of k (d ⟶ y)) β ≫ _) ≫ _ = _
  simp only [F.map_comp, Category.assoc]
  rw [← F.map_comp_assoc (φ x y).inv, Iso.inv_hom_id, F.map_id, Category.id_comp, h',
    ← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp]

end Injection

section Adjunction

variable [MonoidalCategory A] {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  {ext : A ⥤ A ⥤ P} {U : ModuleCat.{u} k ⥤ A} (adj : U ⊣ (linearCoyoneda k A).obj (op (𝟙_ A)))
  {d : A} {Φ : P ⥤ A}
  (φ : ∀ x y : A, Φ.obj ((ext.obj x).obj y) ≅ x ⊗ U.obj (ModuleCat.of k (d ⟶ y)))
  (hφ₁ : ∀ {x x' : A} (f : x ⟶ x') (y : A),
    Φ.map ((ext.map f).app y) ≫ (φ x' y).hom = (φ x y).hom ≫ f ▷ _)
  (hφ₂ : ∀ (x : A) {y y' : A} (g : y ⟶ y'),
    Φ.map ((ext.obj x).map g) ≫ (φ x y').hom =
      (φ x y).hom ≫ x ◁ U.map (ModuleCat.ofHom (Linear.rightComp k d g)))
  [MonoidalPreadditive A] [MonoidalLinear k A] (hA : IsPrTensor k A)
  (hP : IsDeligneKellyProduct k ext) (hΦ : IsCocontinuousLinear k Φ)

include hφ₁ hφ₂ hA hP hΦ

/-- The functor `x ↦ x ⊠ d` is left adjoint to a cocontinuous functor with the values
`x ⊗ Hom(d, y)` at `x ⊠ y`. -/
theorem exists_adjunction :
    ∃ a : ext.flip.obj d ⊣ Φ, ∀ (x y : A) (β : d ⟶ y),
      (ext.map (inj adj φ x y β)).app d ≫ a.counit.app ((ext.obj x).obj y) = (ext.obj x).map β := by
  have := hA.locallyPresentable
  have := hP.isLocallyPresentable
  have hx (x : A) : IsCocontinuousLinear k (tensorLeft x) :=
    hA.isCocontinuousBilinear_curriedTensor.1 x
  have hS := hP.isCocontinuousBilinear.2 d
  have hθ (x y : A) : ∃ f : (ext.flip.obj d).obj (Φ.obj ((ext.obj x).obj y)) ⟶ (ext.obj x).obj y,
      ∀ β, (ext.flip.obj d).map (inj adj φ x y β) ≫ f = (ext.obj x).map β := by
    obtain ⟨_, _, -⟩ := hP.isCocontinuousBilinear.1 x
    exact exists_inj_comp_eq adj φ (hx x) hS ((ext.obj x).mapLinearMap k)
  choose θ hθ using hθ
  obtain ⟨ε, hε⟩ := hP.exists_natTrans_app (H := Φ ⋙ ext.flip.obj d) (H' := 𝟭 P)
    (hΦ.comp k hS) (isCocontinuousLinear_id k) θ (fun {x x' y y'} f g => by
      refine hom_ext_inj adj φ (hx x) hS fun β => ?_
      change (ext.flip.obj d).map _ ≫ (ext.flip.obj d).map (Φ.map _) ≫ _ =
        (ext.flip.obj d).map _ ≫ θ x y ≫ _
      rw [reassoc_of% hθ x y, ← Functor.map_comp_assoc, Φ.map_comp,
        ← reassoc_of% comp_inj adj φ hφ₁, inj_comp adj φ hφ₂, Functor.map_comp_assoc, hθ]
      change (ext.map f).app d ≫ (ext.obj x').map (β ≫ g) = (ext.obj x).map β ≫
        (ext.map f).app y ≫ (ext.obj x').map g
      simp)
  have hε' (x y : A) (β : d ⟶ y) : (ext.flip.obj d).map (inj adj φ x y β) ≫
      ε.app ((ext.obj x).obj y) = (ext.obj x).map β := by rw [hε, hθ]
  have hη {x x' : A} (f : x ⟶ x') : f ≫ inj adj φ x' d (𝟙 d) =
      inj adj φ x d (𝟙 d) ≫ Φ.map ((ext.flip.obj d).map f) := comp_inj adj φ hφ₁ f (𝟙 d)
  refine ⟨Adjunction.mkOfUnitCounit
    { unit := { app := fun x => inj adj φ x d (𝟙 d), naturality := fun _ _ f => hη f }
      counit := ε
      left_triangle := ?_
      right_triangle := ?_ }, hε'⟩
  · ext x
    have h := hε' x d (𝟙 d)
    simpa using h
  · let γ : Φ ⟶ Φ :=
      { app := fun w => inj adj φ (Φ.obj w) d (𝟙 d) ≫ Φ.map (ε.app w)
        naturality := fun w w' f => by
          rw [← Category.assoc, hη, Category.assoc, ← Φ.map_comp, Category.assoc, ← Φ.map_comp]
          exact congrArg (fun t => _ ≫ Φ.map t) (ε.naturality f) }
    have h : γ = 𝟙 Φ := hP.natTrans_ext hΦ hΦ fun x y => by
      refine hom_ext_inj adj φ (hx x) (isCocontinuousLinear_id k) fun β => ?_
      change inj adj φ x y β ≫ inj adj φ _ d (𝟙 d) ≫ Φ.map (ε.app _) = inj adj φ x y β ≫ 𝟙 _
      rw [reassoc_of% hη, ← Φ.map_comp, hε', inj_comp adj φ hφ₂, Category.id_comp, Category.comp_id]
    ext w
    have h' := congrArg (fun t => t.app w) h
    simpa [γ] using h'

/-- This right adjoint commutes with multiplication by an object on the first factor. -/
theorem exists_lineator (a : ext.flip.obj d ⊣ Φ) (ha : ∀ (x y : A) (β : d ⟶ y),
      (ext.map (inj adj φ x y β)).app d ≫ a.counit.app ((ext.obj x).obj y) = (ext.obj x).map β)
    {b : A} {M : P ⥤ P} (hM : IsCocontinuousLinear k M)
    (v : ∀ x y : A, M.obj ((ext.obj x).obj y) ≅ (ext.obj (b ⊗ x)).obj y)
    (hv₁ : ∀ {x x' : A} (f : x ⟶ x') (y : A),
      M.map ((ext.map f).app y) ≫ (v x' y).hom = (v x y).hom ≫ (ext.map (b ◁ f)).app y)
    (hv₂ : ∀ (x : A) {y y' : A} (g : y ⟶ y'),
      M.map ((ext.obj x).map g) ≫ (v x y').hom = (v x y).hom ≫ (ext.obj (b ⊗ x)).map g) :
    ∃ κ : Φ ⋙ tensorLeft b ≅ M ⋙ Φ, ∀ w : P,
      (v (Φ.obj w) d).hom ≫ (ext.map (κ.hom.app w)).app d ≫ a.counit.app (M.obj w) =
        M.map (a.counit.app w) := by
  have := hA.locallyPresentable
  have := hP.isLocallyPresentable
  have hx (x : A) : IsCocontinuousLinear k (tensorLeft x) :=
    hA.isCocontinuousBilinear_curriedTensor.1 x
  have hS := hP.isCocontinuousBilinear.2 d
  have hv₁' {x x' : A} (f : x ⟶ x') (y : A) :
      (ext.map (b ◁ f)).app y ≫ (v x' y).inv = (v x y).inv ≫ M.map ((ext.map f).app y) := by
    rw [Iso.comp_inv_eq, Category.assoc, hv₁, Iso.inv_hom_id_assoc]
  have hv₂' (x : A) {y y' : A} (g : y ⟶ y') :
      (ext.obj (b ⊗ x)).map g ≫ (v x y').inv = (v x y).inv ≫ M.map ((ext.obj x).map g) := by
    rw [Iso.comp_inv_eq, Category.assoc, hv₂, Iso.inv_hom_id_assoc]
  let θ (x y : A) : b ⊗ Φ.obj ((ext.obj x).obj y) ≅ Φ.obj (M.obj ((ext.obj x).obj y)) :=
    whiskerLeftIso b (φ x y) ≪≫ (α_ b x _).symm ≪≫ (φ (b ⊗ x) y).symm ≪≫ Φ.mapIso (v x y).symm
  have hθ (x y : A) (β : d ⟶ y) : b ◁ inj adj φ x y β ≫ (θ x y).hom =
      inj adj φ (b ⊗ x) y β ≫ Φ.map (v x y).inv := by
    rw [← whiskerLeft_inj]
    simp [θ]
  obtain ⟨κ, hκ⟩ := hP.exists_iso_app (H := Φ ⋙ tensorLeft b) (H' := M ⋙ Φ)
    (hΦ.comp k (hx b)) (hM.comp k hΦ) θ (fun {x x' y y'} f g => by
      refine hom_ext_inj adj φ (hx x) (hx b) fun β => ?_
      change b ◁ _ ≫ b ◁ Φ.map _ ≫ _ = b ◁ _ ≫ (θ x y).hom ≫ Φ.map (M.map _)
      rw [reassoc_of% hθ x y, ← MonoidalCategory.whiskerLeft_comp_assoc, Φ.map_comp,
        ← reassoc_of% comp_inj adj φ hφ₁, inj_comp adj φ hφ₂, MonoidalCategory.whiskerLeft_comp,
        Category.assoc, hθ, ← Φ.map_comp, M.map_comp, ← reassoc_of% hv₁', ← hv₂', Φ.map_comp,
        Φ.map_comp, ← reassoc_of% comp_inj adj φ hφ₁, reassoc_of% inj_comp adj φ hφ₂])
  have hc {w w' : P} (f : w ⟶ w') : (ext.map (Φ.map f)).app d ≫ a.counit.app w' =
      a.counit.app w ≫ f := a.counit.naturality f
  refine ⟨κ, fun w => hP.eq_of_eq_app (G := Φ ⋙ ext.flip.obj d ⋙ M) (G' := M)
    ((hΦ.comp k hS).comp k hM) hM
    (fun w => (v (Φ.obj w) d).hom ≫ (ext.map (κ.hom.app w)).app d ≫ a.counit.app (M.obj w))
    (fun w => M.map (a.counit.app w)) (fun {w w'} f => ?_) (fun {w w'} f => ?_)
    (fun x y => ?_) w⟩
  · have h : b ◁ Φ.map f ≫ κ.hom.app w' = κ.hom.app w ≫ Φ.map (M.map f) := κ.hom.naturality f
    change M.map ((ext.map (Φ.map f)).app d) ≫ _ = (_ ≫ _ ≫ _) ≫ M.map f
    rw [reassoc_of% hv₁, ← NatTrans.comp_app_assoc, ← ext.map_comp, h, ext.map_comp,
      NatTrans.comp_app_assoc, hc]
    simp only [Category.assoc]
  · change M.map ((ext.map (Φ.map f)).app d) ≫ _ = _
    rw [← M.map_comp, hc, M.map_comp]
  · refine hom_ext_inj adj φ (hx x) (hS.comp k hM) fun β => ?_
    change M.map ((ext.map _).app d) ≫ _ = M.map ((ext.map _).app d) ≫ M.map _
    rw [reassoc_of% hv₁, ← NatTrans.comp_app_assoc, ← ext.map_comp, hκ, hθ, ext.map_comp,
      NatTrans.comp_app_assoc, hc, reassoc_of% ha, ← M.map_comp, ha, ← reassoc_of% hv₂,
      Iso.hom_inv_id, Category.comp_id]

end Adjunction

variable [MonoidalCategory A] {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  {ext : A ⥤ A ⥤ P}

/-- For a compact projective object `d` the functor `x ↦ x ⊠ d` has a right adjoint, and this right
adjoint commutes with multiplication by an object on the first factor. -/
theorem exists_rightAdjoint (hA : IsPrTensor k A) (hP : IsDeligneKellyProduct k ext) {d : A}
    (hd : IsCompactProjective k d) :
    ∃ (Φ : P ⥤ A) (a : ext.flip.obj d ⊣ Φ), ∀ {b : A} {M : P ⥤ P} (_ : IsCocontinuousLinear k M)
      (v : ∀ x y : A, M.obj ((ext.obj x).obj y) ≅ (ext.obj (b ⊗ x)).obj y)
      (_ : ∀ {x x' : A} (f : x ⟶ x') (y : A),
        M.map ((ext.map f).app y) ≫ (v x' y).hom = (v x y).hom ≫ (ext.map (b ◁ f)).app y)
      (_ : ∀ (x : A) {y y' : A} (g : y ⟶ y'),
        M.map ((ext.obj x).map g) ≫ (v x y').hom = (v x y).hom ≫ (ext.obj (b ⊗ x)).map g)
      (δ : tensorLeft b ⋙ ext.flip.obj d ⟶ ext.flip.obj d ⋙ M) (_ : ∀ x, δ.app x = (v x d).inv)
      (w : P), IsIso (adjointLaxMap a δ w) := by
  have := hA.locallyPresentable
  have := hA.monoidalPreadditiveB
  have := hA.monoidalLinear
  have := hasColimits_of_isLocallyPresentable hA.locallyPresentable
  obtain ⟨hT₁, hT₂⟩ := hA.isCocontinuousBilinear_curriedTensor
  obtain ⟨U, adj, hU⟩ := exists_copowerAdjunction k (𝟙_ A)
  let H : A ⥤ A := (linearCoyoneda k A).obj (op d) ⋙ U
  have hH : IsCocontinuousLinear k H := (isCocontinuousLinear_linearCoyoneda k hd).comp k hU
  have hB : IsCocontinuousBilinear k (curriedTensor A ⋙ (Functor.whiskeringLeft A A A).obj H) :=
    ⟨fun x => hH.comp k (hT₁ x), fun y => hT₂ (H.obj y)⟩
  obtain ⟨Φ, φ, hΦ, hφ₁, hφ₂⟩ := exists_extension hP hB
  obtain ⟨a, ha⟩ := exists_adjunction adj φ hφ₁ hφ₂ hA hP hΦ
  refine ⟨Φ, a, fun {b M} hM v hv₁ hv₂ δ hδ w => ?_⟩
  obtain ⟨κ, hκ⟩ := exists_lineator adj φ hφ₁ hφ₂ hA hP hΦ a ha hM v hv₁ hv₂
  have h : adjointLaxMap a δ w = κ.hom.app w := by
    refine (a.homEquiv _ _).symm.injective ((Equiv.symm_apply_apply _ _).trans ?_)
    rw [Adjunction.homEquiv_counit, hδ, ← hκ w]
    exact Iso.inv_hom_id_assoc _ _
  rw [h]
  infer_instance

/-! ### Comparison maps of right adjoints -/

section ActMap

variable {B : Type*} [Category* B] [MonoidalCategory B] {E : Type*} [Category* E]

/-- The map by which the right adjoint of a composite `L ⋙ m`, isomorphic to `- ⊗ a`, commutes
with tensoring with `b` is the composite of the maps of the two right adjoints. -/
theorem actMap_comp {a b : B} {L : B ⥤ E} {m : E ⥤ B} {Φ : E ⥤ B} {R : B ⥤ E} (adjL : L ⊣ Φ)
    (adjm : m ⊣ R) (θ : L ⋙ m ≅ tensorRight a) (M : E ⥤ E) (δ : tensorLeft b ⋙ L ⟶ L ⋙ M)
    (δ' : M ⋙ m ⟶ m ⋙ tensorLeft b)
    (compat : ∀ x : B, m.map (δ.app x) ≫ δ'.app (L.obj x) ≫ b ◁ θ.hom.app x =
      θ.hom.app (b ⊗ x) ≫ (α_ b x a).hom) (z : B) :
    actMap ((adjL.comp adjm).ofNatIsoLeft θ) b z =
      adjointLaxMap adjL δ (R.obj z) ≫ Φ.map (adjointLaxMap adjm δ' z) := by
  let adj : tensorRight a ⊣ R ⋙ Φ := (adjL.comp adjm).ofNatIsoLeft θ
  rw [adjointLaxMap_comp]
  apply ((adjL.comp adjm).homEquiv _ _).symm.injective
  have hc (X) : adj.counit.app X = θ.inv.app _ ≫ (adjL.comp adjm).counit.app X := rfl
  have h : ((adjL.comp adjm).homEquiv _ _).symm (actMap adj b z) =
      θ.hom.app _ ≫ (adj.homEquiv _ _).symm (actMap adj b z) := by
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, hc, ← θ.hom.naturality_assoc,
      Iso.hom_inv_id_app_assoc]
  refine h.trans (Eq.trans ?_ (((adjL.comp adjm).homEquiv _ _).symm_apply_apply _).symm)
  rw [homEquiv_symm_actMap, hc, MonoidalCategory.whiskerLeft_comp]
  refine (reassoc_of% (compat (Φ.obj (R.obj z)))) _ |>.symm.trans ?_
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  refine (MonoidalCategory.whiskerLeft_comp_assoc b _ _ _).symm.trans ?_
  exact (congrArg (fun t => b ◁ t ≫ _) (θ.hom_inv_id_app _)).trans (by simp)

/-- When `d` has a right dual, the right adjoint of `- ⊗ d` commutes with tensoring on the left. -/
theorem isIso_actMap_of_hasRightDual (d : B) [HasRightDual d] {R : B ⥤ B} (adj : tensorRight d ⊣ R)
    (b z : B) : IsIso (actMap adj b z) := by
  let adj' : tensorRight d ⊣ tensorRight dᘁ := tensorRightAdjunction d dᘁ
  let e : tensorRight dᘁ ≅ R := adj'.rightAdjointUniq adj
  have h (z : B) : e.hom.app z ▷ d ≫ adj.counit.app z =
      (α_ z dᘁ d).hom ≫ z ◁ ε_ d dᘁ ≫ (ρ_ z).hom := by
    refine (Adjunction.rightAdjointUniq_hom_app_counit adj' adj z).trans ?_
    simp [adj', tensorRightAdjunction, tensorRightHomEquiv]
  have h' : b ◁ e.hom.app z ≫ actMap adj b z = (α_ b z dᘁ).inv ≫ e.hom.app (b ⊗ z) := by
    apply (adj.homEquiv _ _).symm.injective
    rw [homEquiv_symm_comp_actMap, Adjunction.homEquiv_counit]
    change _ = ((α_ b z dᘁ).inv ≫ e.hom.app (b ⊗ z)) ▷ d ≫ _
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, h,
      comp_whiskerRight, Category.assoc, h]
    monoidal
  have : actMap adj b z = b ◁ e.inv.app z ≫ (α_ b z dᘁ).inv ≫ e.hom.app (b ⊗ z) := by
    rw [← h', ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id_app]
    simp
  rw [this]
  infer_instance

end ActMap

section OneSided

variable {T : P ⥤ A} (m : ∀ x y : A, T.obj ((ext.obj x).obj y) ≅ x ⊗ y)
  (hm : ∀ {x x' : A} (f : x ⟶ x') (y : A),
    T.map ((ext.map f).app y) ≫ (m x' y).hom = (m x y).hom ≫ f ▷ y)
  {M : A → P ⥤ P} (hM : ∀ b, IsCocontinuousLinear k (M b))
  (v : ∀ b x y : A, (M b).obj ((ext.obj x).obj y) ≅ (ext.obj (b ⊗ x)).obj y)
  (hv₁ : ∀ (b : A) {x x' : A} (f : x ⟶ x') (y : A),
    (M b).map ((ext.map f).app y) ≫ (v b x' y).hom = (v b x y).hom ≫ (ext.map (b ◁ f)).app y)
  (hv₂ : ∀ (b x : A) {y y' : A} (g : y ⟶ y'),
    (M b).map ((ext.obj x).map g) ≫ (v b x y').hom = (v b x y).hom ≫ (ext.obj (b ⊗ x)).map g)
  (σ : ∀ b, M b ⋙ T ⟶ T ⋙ tensorLeft b)
  (hσ : ∀ b x y : A, T.map (v b x y).hom ≫ (m (b ⊗ x) y).hom ≫ (α_ b x y).hom =
    (σ b).app ((ext.obj x).obj y) ≫ b ◁ (m x y).hom)
  {R : A ⥤ P} (adj : T ⊣ R)

include hm hM hv₁ hv₂ hσ

/-- For a compact projective object `d`, the right adjoint of the multiplication functor commutes
with multiplication by `b`, seen through the right adjoint of `x ↦ x ⊠ d`, exactly when the right
adjoint of `- ⊗ d` commutes with tensoring with `b`. -/
theorem exists_isIso_actMap_iff (hA : IsPrTensor k A) (hP : IsDeligneKellyProduct k ext) {d : A}
    (hd : IsCompactProjective k d) :
    ∃ (Φ : P ⥤ A) (_ : ext.flip.obj d ⊣ Φ) (adj' : tensorRight d ⊣ R ⋙ Φ), ∀ b z : A,
      IsIso (actMap adj' b z) ↔ IsIso (Φ.map (adjointLaxMap adj (σ b) z)) := by
  obtain ⟨Φ, a, ha⟩ := exists_rightAdjoint hA hP hd
  let θ : ext.flip.obj d ⋙ T ≅ tensorRight d :=
    NatIso.ofComponents (fun x => m x d) fun f => hm f d
  refine ⟨Φ, a, (a.comp adj).ofNatIsoLeft θ, fun b z => ?_⟩
  let δ : tensorLeft b ⋙ ext.flip.obj d ⟶ ext.flip.obj d ⋙ M b :=
    { app := fun x => (v b x d).inv
      naturality := fun x x' f => by
        change (ext.map (b ◁ f)).app d ≫ _ = _ ≫ (M b).map ((ext.map f).app d)
        rw [Iso.comp_inv_eq, Category.assoc, hv₁, Iso.inv_hom_id_assoc] }
  have h := ha (hM b) (v b) (hv₁ b) (hv₂ b) δ (fun _ => rfl) (R.obj z)
  rw [actMap_comp a adj θ (M b) δ (σ b) (fun x => ?_) z]
  · exact ⟨fun _ => IsIso.of_isIso_comp_left (adjointLaxMap a δ (R.obj z)) _,
      fun _ => inferInstance⟩
  · change T.map (v b x d).inv ≫ (σ b).app ((ext.obj x).obj d) ≫ b ◁ (m x d).hom =
      (m (b ⊗ x) d).hom ≫ (α_ b x d).hom
    rw [← hσ, ← T.map_comp_assoc, Iso.inv_hom_id, T.map_id, Category.id_comp]

/-- The right adjoint of the multiplication functor commutes with multiplication on the left
exactly when every compact projective object has a right dual. -/
theorem forall_isIso_iff_forall_hasRightDual (hA : IsPrTensor k A)
    (hcp : HasEnoughCompactProjectives k A) (hP : IsDeligneKellyProduct k ext) :
    (∀ b z, IsIso (adjointLaxMap adj (σ b) z)) ↔
      ∀ d : A, IsCompactProjective k d → Nonempty (HasRightDual d) := by
  refine ⟨fun h d hd => ?_, fun h b z => ?_⟩
  · obtain ⟨Φ, -, adj', h'⟩ := exists_isIso_actMap_iff m hm hM v hv₁ hv₂ σ hσ adj hA hP hd
    have := h d (𝟙_ A)
    have : IsIso (actMap adj' d (𝟙_ A)) := (h' d (𝟙_ A)).2 inferInstance
    exact ⟨{ rightDual := _, exact := exactPairingOfActMap adj' }⟩
  · obtain ⟨-, ι, G, hG, hgen⟩ := hcp
    have := hasColimits_of_isLocallyPresentable hP.isLocallyPresentable
    have hsg := isStrongGenerator_of_colimitsClosure_eq_top _
      (colimitsClosure_deligneKelly_eq_top k hP G G hG hG hgen hgen)
    let f := adjointLaxMap adj (σ b) z
    have hf (i j : ι) : Function.Bijective fun g : (ext.obj (G i)).obj (G j) ⟶ _ => g ≫ f := by
      obtain ⟨_⟩ := h (G j) (hG j)
      obtain ⟨Φ, a, adj', h'⟩ := exists_isIso_actMap_iff m hm hM v hv₁ hv₂ σ hσ adj hA hP (hG j)
      have : IsIso (Φ.map f) := (h' b z).1 (isIso_actMap_of_hasRightDual (G j) adj' b z)
      let e : ((ext.obj (G i)).obj (G j) ⟶ (M b).obj (R.obj z)) ≃
          ((ext.obj (G i)).obj (G j) ⟶ R.obj (b ⊗ z)) :=
        (a.homEquiv (G i) _).trans ((asIso (Φ.map f)).homToEquiv.trans (a.homEquiv (G i) _).symm)
      have he : (fun g => g ≫ f) = e := by
        funext g
        exact ((a.homEquiv_naturality_right_symm _ f).trans
          (congrArg (· ≫ f) ((a.homEquiv (G i) _).symm_apply_apply g))).symm
      exact he ▸ e.bijective
    have : Mono f := ⟨fun g g' hg => hsg.1 g g' <| by
      rintro _ ⟨p⟩ q
      exact (hf p.1 p.2).1 (by simpa using congrArg (q ≫ ·) hg)⟩
    exact (ObjectProperty.isStrongGenerator_iff.1 hsg).2 f fun {_} hZ g => by
      obtain ⟨p⟩ := hZ
      exact (hf p.1 p.2).2 g

end OneSided

/-! ### The multiplication functor -/

/-- The multiplication functor `A ⊠ A ⥤ A` of a tensor category, as a functor of bimodule
categories: `A` acts on `A ⊠ A` from the left through the first factor and from the right through
the second one, and the multiplication functor commutes with both actions. Here `ext` is the
functor `(x, y) ↦ x ⊠ y`. -/
structure Multiplication (k : Type u) [Field k] [Linear k A] [Linear k P] (ext : A ⥤ A ⥤ P) where
  /-- The multiplication functor. -/
  functor : P ⥤ A
  /-- It is cocontinuous and linear. -/
  isCocontinuousLinear : IsCocontinuousLinear k functor
  /-- Its value at `x ⊠ y` is `x ⊗ y`. -/
  value (x y : A) : functor.obj ((ext.obj x).obj y) ≅ x ⊗ y
  /-- The values are natural in the first variable. -/
  value_left {x x' : A} (f : x ⟶ x') (y : A) :
    functor.map ((ext.map f).app y) ≫ (value x' y).hom = (value x y).hom ≫ f ▷ y
  /-- The values are natural in the second variable. -/
  value_right (x : A) {y y' : A} (g : y ⟶ y') :
    functor.map ((ext.obj x).map g) ≫ (value x y').hom = (value x y).hom ≫ x ◁ g
  /-- The left action of an object. -/
  leftAct (a : A) : P ⥤ P
  /-- It is cocontinuous and linear. -/
  leftAct_isCocontinuousLinear (a : A) : IsCocontinuousLinear k (leftAct a)
  /-- It multiplies the first factor from the left. -/
  leftValue (a x y : A) : (leftAct a).obj ((ext.obj x).obj y) ≅ (ext.obj (a ⊗ x)).obj y
  /-- This is natural in the first variable. -/
  leftValue_left (a : A) {x x' : A} (f : x ⟶ x') (y : A) :
    (leftAct a).map ((ext.map f).app y) ≫ (leftValue a x' y).hom =
      (leftValue a x y).hom ≫ (ext.map (a ◁ f)).app y
  /-- This is natural in the second variable. -/
  leftValue_right (a x : A) {y y' : A} (g : y ⟶ y') :
    (leftAct a).map ((ext.obj x).map g) ≫ (leftValue a x y').hom =
      (leftValue a x y).hom ≫ (ext.obj (a ⊗ x)).map g
  /-- The multiplication functor commutes with the left action. -/
  leftLinear (a : A) : leftAct a ⋙ functor ⟶ functor ⋙ tensorLeft a
  /-- On the objects `x ⊠ y` this is the associator. -/
  leftLinear_app (a x y : A) :
    functor.map (leftValue a x y).hom ≫ (value (a ⊗ x) y).hom ≫ (α_ a x y).hom =
      (leftLinear a).app ((ext.obj x).obj y) ≫ a ◁ (value x y).hom
  /-- The right action of an object. -/
  rightAct (a : A) : P ⥤ P
  /-- It is cocontinuous and linear. -/
  rightAct_isCocontinuousLinear (a : A) : IsCocontinuousLinear k (rightAct a)
  /-- It multiplies the second factor from the right. -/
  rightValue (a x y : A) : (rightAct a).obj ((ext.obj x).obj y) ≅ (ext.obj x).obj (y ⊗ a)
  /-- This is natural in the first variable. -/
  rightValue_left (a : A) {x x' : A} (f : x ⟶ x') (y : A) :
    (rightAct a).map ((ext.map f).app y) ≫ (rightValue a x' y).hom =
      (rightValue a x y).hom ≫ (ext.map f).app (y ⊗ a)
  /-- This is natural in the second variable. -/
  rightValue_right (a x : A) {y y' : A} (g : y ⟶ y') :
    (rightAct a).map ((ext.obj x).map g) ≫ (rightValue a x y').hom =
      (rightValue a x y).hom ≫ (ext.obj x).map (g ▷ a)
  /-- The multiplication functor commutes with the right action. -/
  rightLinear (a : A) : rightAct a ⋙ functor ⟶ functor ⋙ tensorRight a
  /-- On the objects `x ⊠ y` this is the associator. -/
  rightLinear_app (a x y : A) :
    functor.map (rightValue a x y).hom ≫ (value x (y ⊗ a)).hom ≫ (α_ x y a).inv =
      (rightLinear a).app ((ext.obj x).obj y) ≫ (value x y).hom ▷ a

/-- Every Deligne–Kelly product of a tensor category with itself carries the multiplication
functor and the two actions with which it commutes. -/
theorem nonempty_multiplication (hA : IsPrTensor k A) (hP : IsDeligneKellyProduct k ext) :
    Nonempty (Multiplication k ext) := by
  have := hA.locallyPresentable
  have := hP.isLocallyPresentable
  obtain ⟨hT₁, hT₂⟩ := hA.isCocontinuousBilinear_curriedTensor
  obtain ⟨hP₁, hP₂⟩ := hP.isCocontinuousBilinear
  have hl (a : A) : IsCocontinuousBilinear k (tensorLeft a ⋙ ext) :=
    ⟨fun x => hP₁ (a ⊗ x), fun y => (hT₁ a).comp k (hP₂ y)⟩
  have hr (a : A) : IsCocontinuousBilinear k
      (ext ⋙ (Functor.whiskeringLeft A A P).obj (tensorRight a)) :=
    ⟨fun x => (hT₂ a).comp k (hP₁ x), fun y => hP₂ (y ⊗ a)⟩
  obtain ⟨T, t, hT, ht₁, ht₂⟩ := exists_extension hP hA.isCocontinuousBilinear_curriedTensor
  choose M m hM hm₁ hm₂ using fun a => exists_extension hP (hl a)
  choose N n hN hn₁ hn₂ using fun a => exists_extension hP (hr a)
  have ht {x x' y y' : A} (f : x ⟶ x') (g : y ⟶ y') :
      T.map ((ext.map f).app y) ≫ T.map ((ext.obj x').map g) ≫ (t x' y').hom =
        (t x y).hom ≫ f ▷ y ≫ x' ◁ g :=
    (congrArg (_ ≫ ·) (ht₂ x' g)).trans ((reassoc_of% ht₁ f y) _)
  have hm (a : A) {x x' y y' : A} (f : x ⟶ x') (g : y ⟶ y') :
      (M a).map ((ext.map f).app y) ≫ (M a).map ((ext.obj x').map g) ≫ (m a x' y').hom =
        (m a x y).hom ≫ (ext.map (a ◁ f)).app y ≫ (ext.obj (a ⊗ x')).map g :=
    (congrArg (_ ≫ ·) (hm₂ a x' g)).trans ((reassoc_of% hm₁ a f y) _)
  have hn (a : A) {x x' y y' : A} (f : x ⟶ x') (g : y ⟶ y') :
      (N a).map ((ext.map f).app y) ≫ (N a).map ((ext.obj x').map g) ≫ (n a x' y').hom =
        (n a x y).hom ≫ (ext.map f).app (y ⊗ a) ≫ (ext.obj x').map (g ▷ a) :=
    (congrArg (_ ≫ ·) (hn₂ a x' g)).trans ((reassoc_of% hn₁ a f y) _)
  choose σ hσ using fun a => hP.exists_natTrans_app (H := M a ⋙ T) (H' := T ⋙ tensorLeft a)
    ((hM a).comp k hT) (hT.comp k (hT₁ a))
    (fun x y => T.map (m a x y).hom ≫ (t (a ⊗ x) y).hom ≫ (α_ a x y).hom ≫ a ◁ (t x y).inv)
    (fun {x x' y y'} f g => by
      change T.map ((M a).map _) ≫ _ = _ ≫ a ◁ T.map _
      rw [← cancel_mono (a ◁ (t x' y').hom)]
      simp only [Category.assoc, Functor.map_comp, ← MonoidalCategory.whiskerLeft_comp,
        Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.comp_id, ht]
      rw [Iso.inv_hom_id_assoc, ← T.map_comp_assoc, ← T.map_comp_assoc, Category.assoc, hm,
        T.map_comp, T.map_comp, Category.assoc, Category.assoc, reassoc_of% ht]
      simp)
  choose τ hτ using fun a => hP.exists_natTrans_app (H := N a ⋙ T) (H' := T ⋙ tensorRight a)
    ((hN a).comp k hT) (hT.comp k (hT₂ a))
    (fun x y => T.map (n a x y).hom ≫ (t x (y ⊗ a)).hom ≫ (α_ x y a).inv ≫ (t x y).inv ▷ a)
    (fun {x x' y y'} f g => by
      change T.map ((N a).map _) ≫ _ = _ ≫ T.map _ ▷ a
      rw [← cancel_mono ((t x' y').hom ▷ a)]
      simp only [Category.assoc, Functor.map_comp, ← comp_whiskerRight, Iso.inv_hom_id,
        id_whiskerRight, ht]
      rw [Iso.inv_hom_id_assoc, ← T.map_comp_assoc, ← T.map_comp_assoc, Category.assoc, hn,
        T.map_comp, T.map_comp, Category.assoc, Category.assoc, reassoc_of% ht]
      simp)
  exact ⟨{
    functor := T
    isCocontinuousLinear := hT
    value := t
    value_left := ht₁
    value_right := ht₂
    leftAct := M
    leftAct_isCocontinuousLinear := hM
    leftValue := m
    leftValue_left := hm₁
    leftValue_right := hm₂
    leftLinear := σ
    leftLinear_app := fun a x y => by rw [hσ]; simp
    rightAct := N
    rightAct_isCocontinuousLinear := hN
    rightValue := n
    rightValue_left := hn₁
    rightValue_right := hn₂
    rightLinear := τ
    rightLinear_app := fun a x y => by rw [hτ]; simp }⟩

omit [Preadditive A] [Linear k A] in
/-- A right dual for the reversed tensor product is a left dual. -/
theorem nonempty_hasRightDual_reverseMonoidal_iff (d : A) :
    Nonempty (@HasRightDual A _ (reverseMonoidal A) d) ↔ Nonempty (HasLeftDual d) := by
  refine ⟨fun ⟨h⟩ => ⟨?_⟩, fun ⟨h⟩ => ⟨?_⟩⟩
  · have e := h.exact
    exact { leftDual := h.rightDual
            exact := ⟨e.coevaluation', e.evaluation', e.evaluation_coevaluation',
              e.coevaluation_evaluation'⟩ }
  · have e := h.exact
    exact @HasRightDual.mk A _ (reverseMonoidal A) d h.leftDual
      (@ExactPairing.mk A _ (reverseMonoidal A) d h.leftDual e.coevaluation' e.evaluation'
        e.evaluation_coevaluation' e.coevaluation_evaluation')

namespace Multiplication

variable (T : Multiplication k ext) (hP : IsDeligneKellyProduct k ext)

include hP

/-- The right adjoint of the multiplication functor commutes with the left action exactly when
every compact projective object has a right dual. -/
theorem forall_isIso_left_iff (hA : IsPrTensor k A) (hcp : HasEnoughCompactProjectives k A)
    {R : A ⥤ P} (adj : T.functor ⊣ R) :
    (∀ a z, IsIso (adjointLaxMap adj (T.leftLinear a) z)) ↔
      ∀ d : A, IsCompactProjective k d → Nonempty (HasRightDual d) :=
  forall_isIso_iff_forall_hasRightDual T.value T.value_left T.leftAct_isCocontinuousLinear
    T.leftValue T.leftValue_left T.leftValue_right T.leftLinear T.leftLinear_app adj hA hcp hP

/-- The right adjoint of the multiplication functor commutes with the right action exactly when
every compact projective object has a left dual. -/
theorem forall_isIso_right_iff (hA : IsPrTensor k A) (hcp : HasEnoughCompactProjectives k A)
    {R : A ⥤ P} (adj : T.functor ⊣ R) :
    (∀ a z, IsIso (adjointLaxMap adj (T.rightLinear a) z)) ↔
      ∀ d : A, IsCompactProjective k d → Nonempty (HasLeftDual d) :=
  (@forall_isIso_iff_forall_hasRightDual k _ A _ _ _ (reverseMonoidal A) P _ _ _ ext.flip
    T.functor (fun x y => T.value y x) (fun f y => T.value_right y f) T.rightAct
    T.rightAct_isCocontinuousLinear (fun a x y => T.rightValue a y x)
    (fun a _ _ f y => T.rightValue_right a y f) (fun a x _ _ g => T.rightValue_left a g x)
    T.rightLinear (fun a x y => T.rightLinear_app a y x) R adj (isPrTensor_reverseMonoidal k hA)
    hcp (BraidedDualizability.isDeligneKellyProduct_flip hP)).trans
    (forall₂_congr fun d _ => nonempty_hasRightDual_reverseMonoidal_iff d)

/-- In a cp-rigid tensor category the right adjoint of the multiplication functor is cocontinuous:
the multiplication functor preserves compact projective objects. -/
theorem preservesColimits_rightAdjoint [IsCpRigid k A] {R : A ⥤ P} (adj : T.functor ⊣ R) :
    PreservesColimitsOfSize.{u, u} R := by
  have hA : IsPrTensor k A := IsCpRigid.toIsPrTensor
  obtain ⟨hc, ι, G, hG, hgen⟩ := IsCpRigid.hasEnoughCompactProjectives (k := k) (A := A)
  have := hasColimits_of_isLocallyPresentable hP.isLocallyPresentable
  obtain ⟨_, hl, _⟩ := T.isCocontinuousLinear
  have : R.Additive := adj.right_adjoint_additive
  have : R.Linear k := ⟨fun {x y} f r => (adj.homEquiv _ _).symm.injective
    (by simp [Adjunction.homEquiv_counit])⟩
  refine preservesColimits_of_comp_linearCoyoneda k R _
    (fun p : ι × ι => isCompactProjective_deligneKelly_obj k hP (hG p.1) (hG p.2))
    (colimitsClosure_deligneKelly_eq_top k hP G G hG hG hgen hgen) fun p => ?_
  obtain ⟨_⟩ := IsCpRigid.hasLeftDual_of_isCompactProjective (G p.1) (hG p.1)
  have h : IsCompactProjective k (G p.1 ⊗ G p.2) :=
    isCompactProjective_actionObj k hA.isCocontinuousBilinear_curriedTensor (G p.1) (hG p.2)
  obtain ⟨e⟩ := nonempty_linearCoyoneda_adjunction k adj ((ext.obj (G p.1)).obj (G p.2))
  have : PreservesColimitsOfSize.{u, u} ((linearCoyoneda k A).obj (op (G p.1 ⊗ G p.2))) := h
  exact preservesColimits_of_natIso
    ((linearCoyoneda k A).mapIso (T.value (G p.1) (G p.2)).op ≪≫ e)

/-- A tensor category with enough compact projectives is cp-rigid exactly when the multiplication
functor `A ⊠ A ⥤ A` has a cocontinuous right adjoint that commutes with the left and the right
action of `A`. -/
theorem isCpRigid_iff [IsPrTensor k A] (hcp : HasEnoughCompactProjectives k A) :
    IsCpRigid k A ↔ ∃ (R : A ⥤ P) (adj : T.functor ⊣ R), PreservesColimitsOfSize.{u, u} R ∧
      (∀ a z : A, IsIso (adjointLaxMap adj (T.leftLinear a) z)) ∧
        ∀ a z : A, IsIso (adjointLaxMap adj (T.rightLinear a) z) := by
  have hA : IsPrTensor k A := inferInstance
  refine ⟨fun h => ?_, fun ⟨R, adj, _, hl, hr⟩ => ?_⟩
  · have := hA.locallyPresentable
    have := hP.isLocallyPresentable
    obtain ⟨_, _, _⟩ := T.isCocontinuousLinear
    have := T.functor.isLeftAdjoint_of_isLocallyPresentable
    let adj := Adjunction.ofIsLeftAdjoint T.functor
    exact ⟨_, adj, T.preservesColimits_rightAdjoint hP adj,
      (T.forall_isIso_left_iff hP hA hcp adj).2 h.hasRightDual_of_isCompactProjective,
      (T.forall_isIso_right_iff hP hA hcp adj).2 h.hasLeftDual_of_isCompactProjective⟩
  · exact
      { hasEnoughCompactProjectives := hcp
        hasRightDual_of_isCompactProjective := (T.forall_isIso_left_iff hP hA hcp adj).1 hl
        hasLeftDual_of_isCompactProjective := (T.forall_isIso_right_iff hP hA hcp adj).1 hr }

/-- Definition-Proposition 1.3 of Brochier, Jordan and Snyder: for a tensor category with enough
compact projectives the following are equivalent.

1. Every compact projective object has a right dual and a left dual.
2. The members of a generating family of compact projective objects have right and left duals.
3. The multiplication functor has a cocontinuous right adjoint, and this right adjoint commutes
   with the left and the right action. -/
theorem tfae [IsPrTensor k A] (hcp : HasEnoughCompactProjectives k A) : List.TFAE
    [∀ d : A, IsCompactProjective k d → Nonempty (HasRightDual d) ∧ Nonempty (HasLeftDual d),
      ∃ (ι : Type u) (G : ι → A), (∀ i, IsCompactProjective k (G i)) ∧
        (ObjectProperty.ofObj G).colimitsClosure (fun J : Cat.{u, u} => (J : Type u)) = ⊤ ∧
        ∀ i, Nonempty (HasRightDual (G i)) ∧ Nonempty (HasLeftDual (G i)),
      ∃ (R : A ⥤ P) (adj : T.functor ⊣ R), PreservesColimitsOfSize.{u, u} R ∧
        (∀ a z : A, IsIso (adjointLaxMap adj (T.leftLinear a) z)) ∧
          ∀ a z : A, IsIso (adjointLaxMap adj (T.rightLinear a) z)] := by
  have : MonoidalPreadditive A := IsPrTensor.monoidalPreadditiveB k
  obtain ⟨hc, ι, G, hG, hgen⟩ := id hcp
  tfae_have 1 → 2 := fun h => ⟨ι, G, hG, hgen, fun i => h (G i) (hG i)⟩
  tfae_have 2 → 1 := fun ⟨_, G, _, hgen, h⟩ d hd =>
    ⟨nonempty_hasRightDual_of_colimitsClosure_eq_top k G hgen (fun i => (h i).1) d hd,
      nonempty_hasLeftDual_of_colimitsClosure_eq_top k G hgen (fun i => (h i).2) d hd⟩
  tfae_have 1 ↔ 3 := by
    rw [← T.isCpRigid_iff hP hcp]
    exact ⟨fun h => ⟨hcp, fun d hd => (h d hd).1, fun d hd => (h d hd).2⟩, fun h d hd =>
      ⟨h.hasRightDual_of_isCompactProjective d hd, h.hasLeftDual_of_isCompactProjective d hd⟩⟩
  tfae_finish

end Multiplication

end Checks.CpRigid
