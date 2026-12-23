import Canon.CategoryTheory.Monoidal.Fusion.CrossedBraided.Equivalence
import Canon.Models.GroupGradedObj.Crossed
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Limits.Pi
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.Tactic.Module
import Mathlib.RepresentationTheory.FDRep

universe w v u u₃

namespace CategoryTheory.CrossedBraidedEquivalenceSanity.ShModel

open MonoidalCategory Limits

variable (k : Type) [Field k] (G : Type)

/-- `Sh(G)`: families of finite-dimensional `k`-vector spaces indexed by `G`. -/
abbrev Sh : Type 1 := G → FGModuleCat.{0} k

/-- `Sh(G)` is preadditive, morphisms added pointwise. -/
instance shPreadditive : Preadditive (Sh k G) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ x, X x ⟶ Y x))
  add_comp _ _ _ f f' g := funext fun x => Preadditive.add_comp _ _ _ (f x) (f' x) (g x)
  comp_add _ _ _ f g g' := funext fun x => Preadditive.comp_add _ _ _ (f x) (g x) (g' x)

/-- `Sh(G)` is `k`-linear, scalars acting pointwise. -/
instance shLinear : Linear k (Sh k G) where
  homModule X Y := inferInstanceAs (Module k (∀ x, X x ⟶ Y x))
  smul_comp _ _ _ r f g := funext fun x => Linear.smul_comp _ _ _ r (f x) (g x)
  comp_smul _ _ _ f r g := funext fun x => Linear.comp_smul _ _ _ (f x) r (g x)

/-- Limits in `Sh(G)` are computed pointwise. -/
instance shHasLimitsOfShape (J : Type) [SmallCategory J] [HasLimitsOfShape J (FGModuleCat.{0} k)] :
    HasLimitsOfShape J (Sh k G) :=
  ⟨fun _ => pi.hasLimit_of_hasLimit_comp_eval⟩

instance : HasFiniteProducts (Sh k G) := ⟨fun _ => inferInstance⟩

instance : HasFiniteBiproducts (Sh k G) := HasFiniteBiproducts.of_hasFiniteProducts

instance : HasKernels (Sh k G) := inferInstance

instance : IsIdempotentComplete (Sh k G) :=
  (Idempotents.isIdempotentComplete_iff_idempotents_have_kernels _).2 fun _ _ _ => inferInstance

/-- The right dual of a family is the family of duals. -/
noncomputable instance shExactPairing (X : Sh k G) : ExactPairing X (fun x => (X x)ᘁ) where
  coevaluation' := fun x => η_ (X x) (X x)ᘁ
  evaluation' := fun x => ε_ (X x) (X x)ᘁ
  coevaluation_evaluation' := funext fun x => ExactPairing.coevaluation_evaluation (X x) (X x)ᘁ
  evaluation_coevaluation' := funext fun x => ExactPairing.evaluation_coevaluation (X x) (X x)ᘁ

noncomputable instance : RightRigidCategory (Sh k G) where
  rightDual X := ⟨fun x => (X x)ᘁ⟩

noncomputable instance : RigidCategory (Sh k G) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

/-- The tensor product of `Sh(G)` is additive in each variable, pointwise. -/
instance shMonoidalPreadditive : MonoidalPreadditive (Sh k G) where
  whiskerLeft_zero {X Y Z} := funext fun x =>
    MonoidalPreadditive.whiskerLeft_zero (X := X x) (Y := Y x) (Z := Z x)
  zero_whiskerRight {X Y Z} := funext fun x =>
    MonoidalPreadditive.zero_whiskerRight (X := X x) (Y := Y x) (Z := Z x)
  whiskerLeft_add f g := funext fun x => MonoidalPreadditive.whiskerLeft_add (f x) (g x)
  add_whiskerRight f g := funext fun x => MonoidalPreadditive.add_whiskerRight (f x) (g x)

/-- The tensor product of `Sh(G)` is `k`-linear in each variable, pointwise. -/
instance shMonoidalLinear : MonoidalLinear k (Sh k G) where
  whiskerLeft_smul X _ _ r f := funext fun x => MonoidalLinear.whiskerLeft_smul (X x) r (f x)
  smul_whiskerRight r _ _ f X := funext fun x => MonoidalLinear.smul_whiskerRight r (f x) (X x)

variable {k G}

/-- The morphism `X ⟶ Y` that is `f` at `g` and `0` elsewhere. -/
noncomputable def single [DecidableEq G] {X Y : Sh k G} (g : G) (f : X g ⟶ Y g) : X ⟶ Y :=
  fun x => if h : x = g then eqToHom (congrArg X h) ≫ f ≫ eqToHom (congrArg Y h).symm else 0

@[simp] lemma single_self [DecidableEq G] {X Y : Sh k G} (g : G) (f : X g ⟶ Y g) :
    single g f g = f := by
  simp [single]

lemma single_ne [DecidableEq G] {X Y : Sh k G} {g x : G} (f : X g ⟶ Y g) (h : x ≠ g) :
    single g f x = 0 := by
  simp [single, h]

variable (k) in
/-- The skyscraper `δ_g`: `k` at `g`, `0` elsewhere (as the space `PLift (x = g) → k`). -/
abbrev E (g : G) : Sh k G := fun x => FGModuleCat.of k (PLift (x = g) → k)

lemma E_hom_ext_ne {g x : G} (hx : x ≠ g) {V : FGModuleCat.{0} k} (f f' : V ⟶ E k g x) :
    f = f' :=
  FGModuleCat.hom_ext (LinearMap.ext fun _ => funext fun h => absurd h.down hx)

lemma E_hom_ext_ne' {g x : G} (hx : x ≠ g) {V : FGModuleCat.{0} k} (f f' : E k g x ⟶ V) :
    f = f' := by
  have : Subsingleton (E k g x) := ⟨fun a b => funext fun h => absurd h.down hx⟩
  exact FGModuleCat.hom_ext (LinearMap.ext fun a => by rw [Subsingleton.elim a 0, map_zero,
    map_zero])

/-- Two morphisms into `δ_g` agree when they agree at `g`. -/
lemma E_hom_ext {g : G} {Y : Sh k G} {f f' : Y ⟶ E k g} (h : f g = f' g) : f = f' := by
  funext x
  by_cases hx : x = g
  · subst hx; exact h
  · exact E_hom_ext_ne hx _ _

/-- Two morphisms out of `δ_g` agree when they agree at `g`. -/
lemma E_hom_ext' {g : G} {Y : Sh k G} {f f' : E k g ⟶ Y} (h : f g = f' g) : f = f' := by
  funext x
  by_cases hx : x = g
  · subst hx; exact h
  · exact E_hom_ext_ne' hx _ _

lemma E_not_isZero (g : G) : ¬ IsZero (E k g) := fun h => by
  have h1 := congrArg (fun f : E k g ⟶ E k g => (f g).hom.hom (fun _ => 1) ⟨rfl⟩)
    ((IsZero.iff_id_eq_zero _).1 h)
  exact one_ne_zero h1

instance E_simple [DecidableEq G] (g : G) : Simple (E k g) where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro _ h0
      apply E_not_isZero (k := k) g
      rw [IsZero.iff_id_eq_zero, ← IsIso.inv_hom_id f]
      conv_lhs => arg 2; rw [h0]
      exact Limits.comp_zero
    · intro hf
      have hg : f g ≠ 0 := fun h0 => hf (E_hom_ext (by rw [h0]; rfl))
      obtain ⟨y, hy⟩ : ∃ y, (f g).hom.hom y ≠ 0 := by
        by_contra! hy
        exact hg (FGModuleCat.hom_ext (LinearMap.ext hy))
      obtain ⟨c, hc⟩ : ∃ c, (f g).hom.hom y ⟨rfl⟩ = c ∧ c ≠ 0 := by
        refine ⟨_, rfl, fun h0 => hy (funext fun h => ?_)⟩
        cases h
        exact h0
      let s : E k g g ⟶ Y g := FGModuleCat.ofHom
        { toFun := fun φ => (φ ⟨rfl⟩ / c) • y
          map_add' := fun _ _ => by simp [add_div, add_smul]
          map_smul' := fun _ _ => by simp [mul_div_assoc, mul_smul] }
      have hs : single g s ≫ f = 𝟙 _ := E_hom_ext (by
        change single g s g ≫ f g = 𝟙 _
        rw [single_self]
        apply FGModuleCat.hom_ext; apply LinearMap.ext; intro φ; funext ⟨h⟩
        cases h
        change (f g).hom.hom ((φ ⟨rfl⟩ / c) • y) ⟨rfl⟩ = φ ⟨rfl⟩
        rw [map_smul, Pi.smul_apply, hc.1, smul_eq_mul, div_mul_cancel₀ _ hc.2])
      have : IsSplitEpi f := ⟨⟨single g s, hs⟩⟩
      exact isIso_of_mono_of_isSplitEpi f

section Decomposition

variable [Fintype G] [DecidableEq G] (X : Sh k G)

/-- The index set `Σ g, Fin (dim X_g)` of the decomposition of `X` into skyscrapers. -/
abbrev Idx : Type := Σ g : G, Fin (Module.finrank k (X g))

/-- The `i`-th coordinate `X_g ⟶ δ_g(g)` for the chosen basis of `X_g`. -/
noncomputable def πE (j : Idx X) : X j.1 ⟶ E k j.1 j.1 :=
  ⟨ModuleCat.ofHom (LinearMap.pi fun _ => (Module.finBasis k (X j.1)).coord j.2)⟩

/-- The `i`-th basis vector `δ_g(g) ⟶ X_g`. -/
noncomputable def ιE (j : Idx X) : E k j.1 j.1 ⟶ X j.1 :=
  ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (Module.finBasis k (X j.1) j.2) ∘ₗ
    LinearMap.proj ⟨rfl⟩)⟩

/-- `X ≅ ⊕_{(g, i)} δ_g` as a bicone. -/
noncomputable def skyBicone : Limits.Bicone fun j : Idx X => E k j.1 where
  pt := X
  π j := single j.1 (πE X j)
  ι j := single j.1 (ιE X j)
  ι_π j j' := by
    rcases j with ⟨g, i⟩
    rcases j' with ⟨g', i'⟩
    refine E_hom_ext ?_
    change single g (ιE X ⟨g, i⟩) g' ≫ single g' (πE X ⟨g', i'⟩) g' = _
    rw [single_self]
    by_cases hg : g = g'
    · subst hg
      rw [single_self]
      by_cases hi : i = i'
      · subst hi
        rw [dif_pos rfl]
        apply FGModuleCat.hom_ext; apply LinearMap.ext; intro φ; funext ⟨h⟩
        change (Module.finBasis k (X g)).coord i (φ ⟨rfl⟩ • _) = φ ⟨h⟩
        simp
      · rw [dif_neg (fun h => hi (by cases h; rfl))]
        apply FGModuleCat.hom_ext; apply LinearMap.ext; intro φ; funext ⟨h⟩
        change (Module.finBasis k (X g)).coord i' (φ ⟨rfl⟩ • _) = 0
        simp [Module.Basis.repr_self, Ne.symm hi]
    · rw [single_ne _ (Ne.symm hg), dif_neg (fun h => hg (congrArg Sigma.fst h)),
        Limits.zero_comp]
      rfl

lemma skyBicone_total : ∑ j, (skyBicone X).π j ≫ (skyBicone X).ι j = 𝟙 X := by
  funext x
  rw [Finset.sum_apply]
  change ∑ j : Idx X, single j.1 (πE X j) x ≫ single j.1 (ιE X j) x = 𝟙 (X x)
  rw [Fintype.sum_sigma, Finset.sum_eq_single x (fun g _ hg => by
    simp [single_ne _ (Ne.symm hg)]) (by simp)]
  simp only [single_self]
  apply (forget₂ (FGModuleCat.{0} k) (ModuleCat.{0} k)).map_injective
  rw [Functor.map_sum, CategoryTheory.Functor.map_id]
  ext v
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply]
  change ∑ d, (Module.finBasis k (X x)).coord d v • Module.finBasis k (X x) d = v
  simp [Module.Basis.coord_apply]

lemma isSemisimpleObject_sh : IsSemisimpleObject X := by
  let e := (Fintype.equivFin (Idx X)).symm
  exact ⟨_, _, (skyBicone X).whisker e, fun _ => E_simple _,
    ⟨((skyBicone X).whiskerIsBilimitIff e).symm (isBilimitOfTotal _ (skyBicone_total X))⟩,
    ⟨Iso.refl _⟩⟩

end Decomposition

variable (k G) in
instance shSemisimple [Fintype G] [DecidableEq G] : IsSemisimpleCategory (Sh k G) where
  isSemisimpleObject := isSemisimpleObject_sh
  comp_ne_zero {X Y Z} _ _ _ f g hf hg := by
    have := isIso_of_hom_simple hf
    have := isIso_of_hom_simple hg
    intro h
    have : IsIso (f ≫ g) := inferInstance
    exact Simple.not_isZero Z ((IsZero.iff_id_eq_zero _).2 (by
      rw [← IsIso.inv_hom_id (f ≫ g)]; simp [h]))

section Action

/-- Precomposition with `σ : G → G`, `F ↦ F ∘ σ`, as Mathlib's `Functor.pi'` of the
evaluations (hence strict monoidal, the tensor product of `Sh(G)` being pointwise). -/
abbrev pre (σ : G → G) : Sh k G ⥤ Sh k G :=
  Functor.pi' fun x => Pi.eval (fun _ : G => FGModuleCat.{0} k) (σ x)

instance (σ : G → G) : (pre (k := k) σ).Additive where

instance (σ : G → G) : (pre (k := k) σ).Linear k where

/-- `F ∘ a ≅ F ∘ b` when `a = b` pointwise. -/
@[simps]
def reindexIso (F : Sh k G) {a b : G → G} (h : ∀ x, a x = b x) :
    (fun x => F (a x) : Sh k G) ≅ fun x => F (b x) where
  hom x := eqToHom (congrArg F (h x))
  inv x := eqToHom (congrArg F (h x).symm)
  hom_inv_id := funext fun x => by simp
  inv_hom_id := funext fun x => by simp

lemma eqToHom_natural {F F' : Sh k G} (f : F ⟶ F') {a b : G} (h : a = b) :
    f a ≫ eqToHom (congrArg F' h) = eqToHom (congrArg F h) ≫ f b := by
  subst h; simp

lemma eqToHom_tensor {F F' : Sh k G} {a b : G} (h : a = b) :
    eqToHom (congrArg (F ⊗ F') h) = eqToHom (congrArg F h) ⊗ₘ eqToHom (congrArg F' h) := by
  subst h; simp

lemma tensor_aux {F F' : Sh k G} {a b : G} (h : a = b) :
    𝟙 (F a ⊗ F' a) ≫ eqToHom (congrArg (F ⊗ F') h) =
      (eqToHom (congrArg F h) ⊗ₘ eqToHom (congrArg F' h)) ≫ 𝟙 (F b ⊗ F' b) := by
  subst h; simp

lemma unit_aux {a b : G} (h : a = b) :
    𝟙 (𝟙_ (FGModuleCat.{0} k)) ≫ eqToHom (congrArg (𝟙_ (Sh k G)) h) = 𝟙 _ := by
  subst h; simp

variable [Group G]

variable (k) in
/-- `T_{(a,b)}`: `F ↦ (x ↦ F(a⁻¹ x b))`. -/
def transl (p : G × G) : LaxMonoidalFunctor (Sh k G) (Sh k G) :=
  LaxMonoidalFunctor.of (pre fun x => p.1⁻¹ * x * p.2)

open Functor.LaxMonoidal in
@[simp] lemma ε_transl (p : G × G) (x : G) : ε (transl k p).toFunctor x = 𝟙 _ := rfl

open Functor.LaxMonoidal in
@[simp] lemma μ_transl (p : G × G) (F F' : Sh k G) (x : G) :
    μ (transl k p).toFunctor F F' x = 𝟙 _ := rfl

open Functor.LaxMonoidal in
@[simp] lemma ε_transl_tensor (p q : G × G) (x : G) :
    ε (transl k p ⊗ transl k q).toFunctor x = 𝟙 _ := by
  rfl

open Functor.LaxMonoidal in
@[simp] lemma μ_transl_tensor (p q : G × G) (F F' : Sh k G) (x : G) :
    μ (transl k p ⊗ transl k q).toFunctor F F' x = 𝟙 _ := by
  rfl

open Functor.LaxMonoidal in
@[simp] lemma ε_unitLax (x : G) :
    ε (𝟙_ (LaxMonoidalFunctor (Sh k G) (Sh k G))).toFunctor x = 𝟙 _ := rfl

open Functor.LaxMonoidal in
@[simp] lemma μ_unitLax (F F' : Sh k G) (x : G) :
    μ (𝟙_ (LaxMonoidalFunctor (Sh k G) (Sh k G))).toFunctor F F' x = 𝟙 _ := rfl

/-- `σ_{(a,b)}(x) = a⁻¹ x b`. -/
abbrev σ (p : G × G) (x : G) : G := p.1⁻¹ * x * p.2

/-- `T_p ≅ T_q` for `p = q`, with components `eqToHom`. -/
def tIso {p q : G × G} (h : p = q) : transl k p ≅ transl k q :=
  have hx : ∀ x, σ p x = σ q x := fun x => by rw [h]
  LaxMonoidalFunctor.isoOfComponents (fun F => reindexIso F hx)
    (fun f => funext fun x => eqToHom_natural f (hx x))
    (funext fun x => unit_aux (hx x)) (fun _ _ => funext fun x => tensor_aux (hx x))

/-- `T_p ∘ T_q ≅ T_{pq}`. -/
def mulIso (p q : G × G) : transl k p ⊗ transl k q ≅ transl k (p * q) :=
  have hx : ∀ x, σ q (σ p x) = σ (p * q) x := fun x => by simp [mul_assoc]
  LaxMonoidalFunctor.isoOfComponents (fun F => reindexIso F hx)
    (fun f => funext fun x => eqToHom_natural f (hx x))
    (funext fun x => unit_aux (hx x)) (fun _ _ => funext fun x => tensor_aux (hx x))

/-- `𝟭 ≅ T_1`. -/
def oneIso : 𝟙_ (LaxMonoidalFunctor (Sh k G) (Sh k G)) ≅ transl k 1 :=
  have hx : ∀ x, id x = σ 1 x := fun x => by simp [σ]
  LaxMonoidalFunctor.isoOfComponents (fun F => reindexIso F hx)
    (fun f => funext fun x => eqToHom_natural f (hx x))
    (funext fun x => unit_aux (hx x)) (fun _ _ => funext fun x => tensor_aux (hx x))

section Components

variable {P Q R : LaxMonoidalFunctor (Sh k G) (Sh k G)} (F : Sh k G) (x : G)

@[simp] lemma tIso_app {p q : G × G} (h : p = q) :
    (tIso (k := k) h).hom.hom.app F x = eqToHom (congrArg F (by rw [h])) := rfl

@[simp] lemma mulIso_app (p q : G × G) :
    (mulIso (k := k) p q).hom.hom.app F x =
      eqToHom (congrArg F (by simp [mul_assoc] : σ q (σ p x) = σ (p * q) x)) := rfl

@[simp] lemma oneIso_app :
    (oneIso (k := k) (G := G)).hom.hom.app F x = eqToHom (congrArg F (by simp)) := rfl

@[simp] lemma comp_app' (a : P ⟶ Q) (b : Q ⟶ R) :
    (a ≫ b).hom.app F x = a.hom.app F x ≫ b.hom.app F x := rfl

@[simp] lemma id_app' : (LaxMonoidalFunctor.Hom.hom (𝟙 P)).app F x = 𝟙 _ := rfl

@[simp] lemma whiskerRight_app' (a : P ⟶ Q) : (a ▷ R).hom.app F x = a.hom.app (R.obj F) x := rfl

@[simp] lemma whiskerLeft_app' (p : G × G) (a : P ⟶ Q) :
    (transl k p ◁ a).hom.app F x = a.hom.app F (σ p x) := rfl

@[simp] lemma associator_app' : (α_ P Q R).hom.hom.app F x = 𝟙 _ := rfl

@[simp] lemma leftUnitor_app' : (λ_ P).hom.hom.app F x = 𝟙 _ := rfl

@[simp] lemma rightUnitor_app' : (ρ_ P).hom.hom.app F x = 𝟙 _ := rfl

lemma transl_obj (p : G × G) : (transl k p).obj F = fun x => F (σ p x) := rfl

lemma tensor_obj' : (P ⊗ Q).obj F = P.obj (Q.obj F) := rfl

lemma unit_obj' : (𝟙_ (LaxMonoidalFunctor (Sh k G) (Sh k G))).obj F = F := rfl

end Components

variable (k G) in
/-- The action `(a, b) ↦ T_{(a,b)}` of `G × G` on `Sh(G)` by two-sided translation. -/
def actionFunctor : Discrete (G × G) ⥤ LaxMonoidalFunctor (Sh k G) (Sh k G) where
  obj p := transl k p.as
  map f := (tIso (Discrete.eq_of_hom f)).hom
  map_id _ := by
    apply LaxMonoidalFunctor.hom_ext; apply NatTrans.ext; funext F x
    simp only [tIso_app, id_app']
    dsimp only [transl_obj]
    simp
  map_comp _ _ := by
    apply LaxMonoidalFunctor.hom_ext; apply NatTrans.ext; funext F x
    simp only [tIso_app, comp_app']
    dsimp only [transl_obj]
    simp

instance : (actionFunctor k G).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := oneIso
      μIso := fun p q => mulIso p.as q.as
      μIso_hom_natural_left := by
        intros; apply LaxMonoidalFunctor.hom_ext; apply NatTrans.ext; funext F x
        simp only [tIso_app, mulIso_app, oneIso_app, comp_app', id_app', whiskerRight_app',
          whiskerLeft_app', associator_app', leftUnitor_app', rightUnitor_app', actionFunctor]
        dsimp only [transl_obj, tensor_obj', unit_obj']
        simp
        all_goals first
          | (erw [eqToHom_trans]; done)
          | (erw [eqToHom_trans]; exact (eqToHom_refl _ _).symm)
      μIso_hom_natural_right := by
        intros; apply LaxMonoidalFunctor.hom_ext; apply NatTrans.ext; funext F x
        simp only [tIso_app, mulIso_app, oneIso_app, comp_app', id_app', whiskerRight_app',
          whiskerLeft_app', associator_app', leftUnitor_app', rightUnitor_app', actionFunctor]
        dsimp only [transl_obj, tensor_obj', unit_obj']
        simp
        all_goals first
          | (erw [eqToHom_trans]; done)
          | (erw [eqToHom_trans]; exact (eqToHom_refl _ _).symm)
      associativity := by
        intros; apply LaxMonoidalFunctor.hom_ext; apply NatTrans.ext; funext F x
        simp only [tIso_app, mulIso_app, oneIso_app, comp_app', id_app', whiskerRight_app',
          whiskerLeft_app', associator_app', leftUnitor_app', rightUnitor_app', actionFunctor]
        dsimp only [transl_obj, tensor_obj', unit_obj']
        simp
        all_goals first
          | (erw [eqToHom_trans]; done)
          | (erw [eqToHom_trans]; exact (eqToHom_refl _ _).symm)
      left_unitality := by
        intros; apply LaxMonoidalFunctor.hom_ext; apply NatTrans.ext; funext F x
        simp only [tIso_app, mulIso_app, oneIso_app, comp_app', id_app', whiskerRight_app',
          whiskerLeft_app', associator_app', leftUnitor_app', rightUnitor_app', actionFunctor]
        dsimp only [transl_obj, tensor_obj', unit_obj']
        simp
        all_goals first
          | (erw [eqToHom_trans]; done)
          | (erw [eqToHom_trans]; exact (eqToHom_refl _ _).symm)
      right_unitality := by
        intros; apply LaxMonoidalFunctor.hom_ext; apply NatTrans.ext; funext F x
        simp only [tIso_app, mulIso_app, oneIso_app, comp_app', id_app', whiskerRight_app',
          whiskerLeft_app', associator_app', leftUnitor_app', rightUnitor_app', actionFunctor]
        dsimp only [transl_obj, tensor_obj', unit_obj']
        simp
        all_goals first
          | (erw [eqToHom_trans]; done)
          | (erw [eqToHom_trans]; exact (eqToHom_refl _ _).symm) }

variable (k G) in
/-- The action of `G × G` on `Sh(G)` by two-sided translations, `T_{(a,b)}F(x) = F(a⁻¹ x b)`. -/
noncomputable def shAction : TensorAction k (G × G) (Sh k G) where
  action := actionFunctor k G
  isStrong p :=
    ⟨inferInstanceAs (IsIso (Functor.LaxMonoidal.ε (pre (k := k) fun x => p.1⁻¹ * x * p.2))),
      fun _ _ => inferInstanceAs
        (IsIso (Functor.LaxMonoidal.μ (pre (k := k) fun x => p.1⁻¹ * x * p.2) _ _))⟩
  isLinear p := ⟨inferInstanceAs (pre (k := k) fun x => p.1⁻¹ * x * p.2).Additive,
    inferInstanceAs ((pre (k := k) fun x => p.1⁻¹ * x * p.2).Linear k)⟩

end Action

section Unit

variable [DecidableEq G]

/-- `(PLift p → k) → k`, `φ ↦ φ(h)` if `p` holds, `0` otherwise. -/
def jLin (p : Prop) [Decidable p] : (PLift p → k) →ₗ[k] k where
  toFun φ := if h : p then φ ⟨h⟩ else 0
  map_add' _ _ := by split_ifs <;> simp
  map_smul' _ _ := by split_ifs <;> simp

/-- The inclusion `δ_g ⟶ 𝟙` of the summand `E_g` of the unit. -/
def jE (g : G) : E k g ⟶ 𝟙_ (Sh k G) := fun x => FGModuleCat.ofHom (jLin (k := k) (x = g))

/-- The projection `𝟙 ⟶ δ_g`. -/
def qE (g : G) : 𝟙_ (Sh k G) ⟶ E k g := fun _ => FGModuleCat.ofHom (LinearMap.pi fun _ => .id)

variable (k G) in
/-- `𝟙 = ⊕_g δ_g` as a bicone. -/
def unitBicone : Limits.Bicone fun g : G => E k g where
  pt := 𝟙_ (Sh k G)
  π := qE
  ι := jE
  ι_π g g' := by
    refine E_hom_ext ?_
    by_cases h : g = g'
    · subst h
      rw [dif_pos rfl]
      apply FGModuleCat.hom_ext; apply LinearMap.ext; intro φ; funext ⟨h⟩
      change jLin (k := k) (g = g) φ = φ ⟨h⟩
      simp [jLin]
    · rw [dif_neg h]
      apply FGModuleCat.hom_ext; apply LinearMap.ext; intro φ; funext ⟨h'⟩
      change jLin (k := k) (g' = g) φ = 0
      simp [jLin, Ne.symm h]

lemma unitBicone_total [Fintype G] :
    ∑ g, (unitBicone k G).π g ≫ (unitBicone k G).ι g = 𝟙 _ := by
  funext x
  rw [Finset.sum_apply]
  change ∑ g, qE g x ≫ jE g x = 𝟙 _
  apply (forget₂ (FGModuleCat.{0} k) (ModuleCat.{0} k)).map_injective
  rw [Functor.map_sum, CategoryTheory.Functor.map_id]
  ext
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply]
  change ∑ g, jLin (k := k) (x = g) (fun _ => 1) = 1
  simp [jLin]

end Unit

section Model

variable [Group G] [Fintype G] [DecidableEq G]

variable (k G) in
/-- The decomposition `𝟙 ≅ ⊕_g δ_g` (85). -/
noncomputable def unitIsoSh : 𝟙_ (Sh k G) ≅ ⨁ fun g => E k g :=
  biproduct.uniqueUpToIso _ (isBilimitOfTotal _ unitBicone_total)

@[reassoc]
lemma ι_unitIsoSh_inv (g : G) :
    biproduct.ι (fun g => E k g) g ≫ (unitIsoSh k G).inv = jE g :=
  biproduct.ι_desc _ _

/-- `T_{(a,b)}(δ_g) ≅ δ_{a g b⁻¹}`. -/
def translE (a b g : G) :
    ((shAction k G).action.obj ⟨(a, b)⟩).obj (E k g) ≅ E k (a * g * b⁻¹) where
  hom x := FGModuleCat.ofHom
    { toFun := fun φ h => φ ⟨by rw [h.down]; simp [mul_assoc]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  inv x := FGModuleCat.ofHom
    { toFun := fun φ h => φ ⟨by rw [← h.down]; simp [mul_assoc]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  hom_inv_id := funext fun _ => rfl
  inv_hom_id := funext fun _ => rfl

variable (k G) in
/-- **The `K3` object `Sh(G)`** (DGNO Definition 4.45, Remarks 4.46(ii)): finite-dimensional
`k`-vector spaces on `G` with the pointwise tensor product, `G × G` acting by two-sided
translations `T_{(a,b)}F(x) = F(a⁻¹ x b)`, the unit split into the skyscrapers `δ_g` (carried by
`T_{(a,b)}` onto `δ_{a g b⁻¹}`), and the symmetric braiding of `Sh(G)` as relative braiding. -/
noncomputable def shK3 : TwoSidedRelativeBraiding k G (Sh k G) where
  toTensorAction := shAction k G
  E := E k
  simple g := E_simple g
  unitIso := unitIsoSh k G
  unit_equivariant a b g := ⟨translE a b g, by
    rw [ι_unitIsoSh_inv, ι_unitIsoSh_inv_assoc]
    funext x
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro φ
    change jLin (k := k) (a⁻¹ * x * b = g) φ = jLin (k := k) (x = a * g * b⁻¹) _
    simp only [jLin, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h : a⁻¹ * x * b = g
    · have h' : x = a * g * b⁻¹ := by rw [← h]; simp [mul_assoc]
      rw [dif_pos h, dif_pos h']
      rfl
    · have h' : ¬ x = a * g * b⁻¹ := fun h' => h (by rw [h']; simp [mul_assoc])
      rw [dif_neg h, dif_neg h']⟩
  relBraiding X Y := β_ X.obj Y.obj
  relBraiding_naturality_left f Y := BraidedCategory.braiding_naturality_left f.1 Y.obj
  relBraiding_naturality_right X _ _ f := BraidedCategory.braiding_naturality_right X.obj f.1
  relBraiding_tensor_left _ _ _ := BraidedCategory.braiding_tensor_left_hom _ _ _
  relBraiding_tensor_right _ _ _ := BraidedCategory.braiding_tensor_right_hom _ _ _
  relBraiding_equivariant p X X' Y Y' _ _ φ ψ _ _ := by
    rw [BraidedCategory.braiding_naturality_assoc, tensorHom_comp_tensorHom_assoc, ψ.hom_inv_id,
      φ.hom_inv_id, id_tensorHom_id, Category.id_comp]
    funext x
    rw [Pi.comp_apply, Pi.comp_apply]
    erw [μ_transl, μ_transl, Category.id_comp]

end Model

end CategoryTheory.CrossedBraidedEquivalenceSanity.ShModel

namespace CategoryTheory.CrossedBraidedEquivalenceSanity

open MonoidalCategory Limits ZeroObject Functor.LaxMonoidal Functor.OplaxMonoidal
  _root_.CategoryTheory.MonoidalCategory.MonoidalLeftAction

section Witness

variable (G : Type) [Group G]

/-- The identity action of `G` on `Vect`, `T_g = 𝟭`, tensorators `λ_ (𝟭 Vect)`. -/
def trivialAction : TensorAction ℂ G (ModuleCat.{0} ℂ) where
  action := (Functor.const _).obj (𝟙_ _)
  actionMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => λ_ (𝟙_ _)
      μIso_hom_natural_left := by
        intros
        simp only [Functor.const_obj_obj, Functor.const_obj_map, whiskerRight_id,
          Category.id_comp, Iso.hom_inv_id, unitors_equal, Category.comp_id]
      μIso_hom_natural_right := by
        intros
        simp only [Functor.const_obj_obj, Functor.const_obj_map, whiskerLeft_id, unitors_equal,
          Category.id_comp, Category.comp_id]
      associativity := by
        intros
        simp only [Functor.const_obj_map, Functor.const_obj_obj, Category.comp_id,
          leftUnitor_whiskerRight, Category.assoc, MonoidalCategory.leftUnitor_naturality]
      left_unitality := by
        intros
        simp only [Functor.const_obj_obj, unitors_equal, Iso.refl_hom, whiskerRight_id,
          Category.id_comp, Iso.hom_inv_id, Discrete.monoidal_leftUnitor, eqToIso.hom,
          Functor.const_obj_map, Category.comp_id]
      right_unitality := by
        intros
        simp only [Functor.const_obj_obj, Iso.refl_hom, whiskerLeft_id, unitors_equal,
          Discrete.monoidal_rightUnitor, eqToIso.hom, Functor.const_obj_map, Category.comp_id,
          Category.id_comp] }
  isStrong _ := (LaxMonoidalFunctor.isStrong (ModuleCat.{0} ℂ)).prop_unit
  isLinear _ := (LaxMonoidalFunctor.isLinear ℂ (ModuleCat.{0} ℂ)).prop_unit

/-- The unit lax monoidal endofunctor has identity tensorator. -/
@[simp]
theorem unitLax_μ' (Y Z : ModuleCat.{0} ℂ) :
    μ (𝟙_ (LaxMonoidalFunctor (ModuleCat.{0} ℂ) (ModuleCat.{0} ℂ))).toFunctor Y Z = 𝟙 _ :=
  rfl

/-- The tensorator of the identity action has identity components. -/
@[simp]
theorem trivialAction_μ_app (g h : G) (X : ModuleCat.{0} ℂ) :
    (μ (trivialAction G).action ⟨g⟩ ⟨h⟩).hom.app X = 𝟙 _ :=
  rfl

/-- The inverse tensorator of the identity action has identity components. -/
@[simp]
theorem trivialAction_δ_app (g h : G) (X : ModuleCat.{0} ℂ) :
    (δ (trivialAction G).action ⟨g⟩ ⟨h⟩).hom.app X = 𝟙 _ :=
  rfl

/-- The counit of the identity action has identity components. -/
@[simp]
theorem trivialAction_η_app (X : ModuleCat.{0} ℂ) :
    (η (trivialAction G).action).hom.app X = 𝟙 _ :=
  rfl

/-- Each `T_g` of the identity action has identity tensorator. -/
@[simp]
theorem trivialAction_obj_μ (g : G) (Y Z : ModuleCat.{0} ℂ) :
    μ ((trivialAction G).action.obj ⟨g⟩).toFunctor Y Z = 𝟙 _ :=
  rfl

/-- Each `T_g` of the identity action is the identity on morphisms. -/
@[simp]
theorem trivialAction_obj_map (g : G) {Y Z : ModuleCat.{0} ℂ} (f : Y ⟶ Z) :
    ((trivialAction G).action.obj ⟨g⟩).map f = f :=
  rfl

/-- The identity action sends every morphism of `G` to the identity. -/
@[simp]
theorem trivialAction_map_app {g h : Discrete G} (f : g ⟶ h) (X : ModuleCat.{0} ℂ) :
    ((trivialAction G).action.map f).hom.app X = 𝟙 _ :=
  rfl

/-- The grading of `Vect` concentrated in degree `1` (`C_g = 0` for `g ≠ 1`). -/
def concentratedGrading : GroupGrading G (ModuleCat.{0} ℂ) where
  component g X := g = 1 ∨ IsZero X
  isClosedUnderIsomorphisms _ := ⟨fun e h => h.imp id fun hz => hz.of_iso e.symm⟩
  containsZero _ := ⟨⟨0, isZero_zero _, Or.inr (isZero_zero _)⟩⟩
  hom_eq_zero {g h} hgh {X Y} hX hY f := by
    rcases hX with rfl | hX
    · rcases hY with rfl | hY
      · exact absurd rfl hgh
      · exact hY.eq_of_tgt _ _
    · exact hX.eq_of_src _ _
  exists_iso_biproduct X :=
    letI : Unique ({1} : Finset G) := ⟨⟨⟨1, Finset.mem_singleton_self 1⟩⟩,
      fun i => Subtype.ext (Finset.mem_singleton.mp i.2)⟩
    ⟨{1}, fun _ => X, fun i => Or.inl (Finset.mem_singleton.mp i.2),
      ⟨(biproductUniqueIso fun _ : ({1} : Finset G) => X).symm⟩⟩
  tensor_mem {g h X Y} hX hY := by
    rcases hX with rfl | hX
    · rcases hY with rfl | hY
      · exact Or.inl (mul_one 1)
      · exact Or.inr ((IsZero.iff_id_eq_zero _).2 (by
          rw [← whiskerLeft_id, hY.eq_of_src (𝟙 Y) 0, MonoidalPreadditive.whiskerLeft_zero]))
    · exact Or.inr ((IsZero.iff_id_eq_zero _).2 (by
        rw [← id_whiskerRight, hX.eq_of_src (𝟙 X) 0, MonoidalPreadditive.zero_whiskerRight]))

/-- The braided `G`-crossed structure on `Vect` with grading concentrated in degree `1`,
trivial action and crossed braiding the braiding of `Vect`. -/
noncomputable def trivialCrossed : BraidedGCrossedCategory ℂ G (ModuleCat.{0} ℂ) where
  toGroupGrading := concentratedGrading G
  toTensorAction := trivialAction G
  component_act {g h X} hX := by
    rcases (hX : h = 1 ∨ IsZero X) with rfl | hX
    · exact Or.inl (by simp)
    · exact Or.inr hX
  braiding _ Y := β_ _ Y
  braiding_naturality_left _ _ f Y := BraidedCategory.braiding_naturality_left f Y
  braiding_naturality_right := by
    intros
    exact BraidedCategory.braiding_naturality_right _ _
  hexagon_right _ Y Z := by
    erw [unitLax_μ', id_whiskerRight, Category.comp_id]
    exact BraidedCategory.braiding_tensor_right_hom _ _ _
  hexagon_left _ _ Z := by
    erw [trivialAction_μ_app, id_whiskerRight, Category.comp_id]
    exact BraidedCategory.braiding_tensor_left_hom _ _ _
  braiding_act a _ X := by
    intro _ Y
    simp only [trivialAction_obj_μ, trivialAction_obj_map, LaxMonoidalFunctor.comp_hom,
      NatTrans.comp_app, trivialAction_μ_app, trivialAction_δ_app, trivialAction_map_app]
    change 𝟙 (X ⊗ Y) ≫ (β_ X Y).hom = (β_ X Y).hom ≫ (𝟙 Y ≫ 𝟙 Y ≫ 𝟙 Y) ▷ X ≫ 𝟙 (Y ⊗ X)
    simp only [Category.id_comp, Category.comp_id, id_whiskerRight]

/-- `V` with the identity equivariant structure for the identity action. -/
noncomputable def trivialEquivariant (V : ModuleCat.{0} ℂ) :
    (trivialCrossed G).toTensorAction.Equivariantization where
  obj := V
  iso _ := Iso.refl _
  iso_mul _ _ := rfl

end Witness

/-- Test (`G = 1`): the braiding of `Vect` is a braided `1`-crossed structure, its crossed
braiding (read through `T_1 ≅ 𝟭`) being the braiding. -/
theorem braidedGCrossed_trivialGroup_braiding :
    ∃ E : BraidedGCrossedCategory ℂ Unit (ModuleCat.{0} ℂ),
      ∀ {X : ModuleCat.{0} ℂ} (hX : E.component 1 X) (Y : ModuleCat.{0} ℂ),
        (E.braiding hX Y).hom ≫ (η E.action).hom.app Y ▷ X = (β_ X Y).hom :=
  ⟨trivialCrossed Unit, fun _ _ => by
    erw [trivialAction_η_app, id_whiskerRight, Category.comp_id]
    rfl⟩

section Oracle

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [HasFiniteBiproducts C]

/-- For `G = 1` every object is homogeneous of degree `1`. -/
theorem component_one_of_unit (E : BraidedGCrossedCategory k Unit C) (X : C) :
    E.component 1 X := by
  obtain ⟨s, Y, hY, ⟨e⟩⟩ := E.toGroupGrading.exists_iso_biproduct X
  have hc := E.toGroupGrading.isClosedUnderIsomorphisms 1
  rcases isEmpty_or_nonempty s with hs | hne
  · have hz : IsZero (⨁ Y) :=
      (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun j => isEmptyElim j)
    obtain ⟨Z, hZ, hZc⟩ := (E.toGroupGrading.containsZero 1).exists_zero
    exact hc.of_iso (hZ.iso (hz.of_iso e)) hZc
  · obtain ⟨i⟩ := hne
    have : Unique s := ⟨⟨i⟩, fun _ => Subsingleton.elim _ _⟩
    exact hc.of_iso (e ≪≫ biproductUniqueIso Y).symm (hY default)

/-- Test (`G = 1`, the substantive direction): a braided `1`-crossed structure on `C` is a
braiding of `C`, namely `c_{X,Y}` read through `η : T_1 ≅ 𝟭`, `β_{X,Y} = (η_Y ▷ X) ∘ c_{X,Y}`;
it satisfies both hexagons of a braided category. -/
theorem test_to_braided (E : BraidedGCrossedCategory k Unit C) :
    ∃ B : BraidedCategory C, ∀ {X : C} (hX : E.component 1 X) (Y : C),
      (@BraidedCategory.braiding C _ _ B X Y).hom =
        (E.braiding hX Y).hom ≫ (η E.action).hom.app Y ▷ X := by
  have h := component_one_of_unit E
  let n (Y : C) : (E.action.obj ⟨1⟩).obj Y ≅ Y :=
    { hom := (η E.action).hom.app Y
      inv := (ε E.action).hom.app Y
      hom_inv_id := by
        rw [← NatTrans.comp_app, ← LaxMonoidalFunctor.comp_hom, Functor.Monoidal.η_ε]
        rfl
      inv_hom_id := by
        rw [← NatTrans.comp_app, ← LaxMonoidalFunctor.comp_hom, Functor.Monoidal.ε_η]
        rfl }
  have nat {Y Z : C} (f : Y ⟶ Z) : (E.action.obj ⟨1⟩).map f ≫ (n Z).hom = (n Y).hom ≫ f :=
    (η E.action).hom.naturality f
  have mon (Y Z : C) :
      μ (E.action.obj ⟨1⟩).toFunctor Y Z ≫ (n (Y ⊗ Z)).hom =
        (n Y).hom ▷ _ ≫ Y ◁ (n Z).hom := by
    have := NatTrans.IsMonoidal.tensor (τ := (η E.action).hom) Y Z
    exact this.trans ((Category.comp_id _).trans (MonoidalCategory.tensorHom_def _ _))
  have unit11 (Z : C) :
      (μ E.action ⟨1⟩ ⟨1⟩).hom.app Z = (n ((E.action.obj ⟨1⟩).obj Z)).hom := by
    have := congrArg (fun f => f.hom.app Z) (Functor.LaxMonoidal.left_unitality (F := E.action) ⟨1⟩)
    have hmap : E.action.map (λ_ (⟨1⟩ : Discrete Unit)).hom = 𝟙 _ :=
      (congrArg E.action.map (Subsingleton.elim _ _)).trans (E.action.map_id _)
    simp only [hmap, Category.comp_id] at this
    have h1 : (ε E.action).hom.app ((E.action.obj ⟨1⟩).obj Z) ≫
        (μ E.action ⟨1⟩ ⟨1⟩).hom.app Z = 𝟙 _ := this.symm
    calc _ = (n _).hom ≫ (n _).inv ≫ (μ E.action ⟨1⟩ ⟨1⟩).hom.app Z := by
          rw [Iso.hom_inv_id_assoc]
      _ = _ := by erw [h1]; exact Category.comp_id _
  let b (X Y : C) : X ⊗ Y ≅ Y ⊗ X := E.braiding (h X) Y ≪≫ whiskerRightIso (n Y) X
  refine ⟨{ braiding := b
            braiding_naturality_right := ?_
            braiding_naturality_left := ?_
            hexagon_forward := ?_
            hexagon_reverse := ?_ }, fun _ _ => rfl⟩
  · intro X Y Z f
    simp only [b, Iso.trans_hom, whiskerRightIso_hom]
    rw [← Category.assoc, E.braiding_naturality_right, Category.assoc, ← comp_whiskerRight,
      nat, comp_whiskerRight, Category.assoc]
  · intro X Y Z f
    simp only [b, Iso.trans_hom, whiskerRightIso_hom]
    rw [← Category.assoc, E.braiding_naturality_left (h X) (h Y), Category.assoc,
      Category.assoc, whisker_exchange]
  · intro X Y Z
    simp only [b, Iso.trans_hom, whiskerRightIso_hom]
    rw [E.hexagon_right (h X) Y Z]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, mon]
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
      ← associator_inv_naturality_left_assoc, ← associator_inv_naturality_middle_assoc,
      Iso.inv_hom_id, Category.comp_id]
  · intro X Y Z
    simp only [b, Iso.trans_hom, whiskerRightIso_hom]
    have hl : (E.braiding (h (X ⊗ Y)) Z).hom = _ := E.hexagon_left (h X) (h Y) Z
    rw [hl]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have key : (E.braiding (h X) ((E.action.obj ⟨1⟩).obj Z)).hom ≫
        ((E.action.obj ⟨1⟩).map (n Z).hom ≫ (n Z).hom) ▷ X =
          X ◁ (n Z).hom ≫ (E.braiding (h X) Z).hom ≫ (n Z).hom ▷ X := by
      rw [comp_whiskerRight, ← Category.assoc, ← E.braiding_naturality_right, Category.assoc]
    rw [← comp_whiskerRight_assoc, unit11, ← nat, associator_inv_naturality_left]
    erw [Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight, key, comp_whiskerRight, ← associator_inv_naturality_middle_assoc,
      whiskerLeft_comp, Category.assoc]

/-- Characterisation (`G = 1`): a category with a braided `1`-crossed structure has a braiding.
So a category without braidings, as `Vec_{S₃}`, carries none; the crossed braiding has to be
invertible for this. Catalogue: qt-def-braided-g-crossed-category. -/
theorem nonempty_braidedCategory_of_trivialGroup (E : BraidedGCrossedCategory k Unit C) :
    Nonempty (BraidedCategory C) :=
  ⟨(test_to_braided E).choose⟩

end Oracle

/-- Degenerate (non-faithful grading, DGNO Definition 4.41): `Vect` with `C_g = 0` for
`g ≠ 1` is braided `ℤ/2`-crossed, though its grading is not faithful. -/
theorem braidedGCrossed_not_faithful :
    ∃ E : BraidedGCrossedCategory ℂ (Multiplicative (ZMod 2)) (ModuleCat.{0} ℂ),
      ¬ E.toGroupGrading.IsFaithful :=
  ⟨{ toGroupGrading := concentratedGrading _,
      toTensorAction := trivialAction _,
      component_act := (trivialCrossed _).component_act,
      braiding := (trivialCrossed _).braiding,
      braiding_naturality_left := (trivialCrossed _).braiding_naturality_left,
      braiding_naturality_right := (trivialCrossed _).braiding_naturality_right,
      hexagon_right := (trivialCrossed _).hexagon_right,
      hexagon_left := (trivialCrossed _).hexagon_left,
      braiding_act := (trivialCrossed _).braiding_act }, fun h => by
    obtain ⟨X, hX, hnz⟩ := h (Multiplicative.ofAdd 1)
    rcases (hX : Multiplicative.ofAdd (1 : ZMod 2) = 1 ∨ IsZero X) with h1 | hz
    · exact absurd h1 (by decide)
    · exact hnz hz⟩

section Image

variable {k : Type w} [Field k] {G : Type u₃} [Group G] [Finite G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [HasFiniteBiproducts C]

/-- The grading of the image of a `G`-crossed braiding under
`GCrossedBraiding.toBraidedGCrossedCategory` is faithful. -/
theorem toBraidedGCrossedCategory_isFaithful (E : GCrossedBraiding k G C) :
    E.toBraidedGCrossedCategory.toGroupGrading.IsFaithful :=
  E.exists_not_isZero

/-- A direct sum over a finite set of degrees is a direct sum over all degrees, the other
summands being zero objects of their components. -/
theorem exists_iso_biproduct_of_finset (γ : GroupGrading G C) (X : C) :
    ∃ Y : G → C, (∀ g, γ.component g (Y g)) ∧ Nonempty (X ≅ ⨁ Y) := by
  classical
  obtain ⟨s, Y', hY', ⟨e⟩⟩ := γ.exists_iso_biproduct X
  have hz : ∀ g : G, ∃ Z : C, IsZero Z ∧ γ.component g Z := fun g => by
    obtain ⟨Z, hZ, hZc⟩ := (γ.containsZero g).exists_zero
    exact ⟨Z, hZ, hZc⟩
  choose Z hZ hZc using hz
  let Y : G → C := fun g => if h : g ∈ s then Y' ⟨g, h⟩ else Z g
  have hYs : ∀ i : s, Y i = Y' i := fun i => dif_pos i.2
  have hY0 : ∀ g, g ∉ s → IsZero (Y g) := fun g hg => by
    have : Y g = Z g := dif_neg hg
    rw [this]
    exact hZ g
  refine ⟨Y, fun g => ?_, ⟨e ≪≫ biproduct.mapIso (fun i => eqToIso (hYs i).symm) ≪≫
    ⟨biproduct.fromSubtype Y (· ∈ s), biproduct.toSubtype Y (· ∈ s),
      biproduct.fromSubtype_toSubtype Y _, ?_⟩⟩⟩
  · by_cases h : g ∈ s
    · have : Y g = Y' ⟨g, h⟩ := dif_pos h
      rw [this]
      exact hY' ⟨g, h⟩
    · have : Y g = Z g := dif_neg h
      rw [this]
      exact hZc g
  · refine biproduct.hom_ext _ _ fun j => ?_
    by_cases h : j ∈ s
    · have h1 : biproduct.fromSubtype Y (· ∈ s) ≫ biproduct.π Y j =
          biproduct.π (Subtype.restrict (· ∈ s) Y) ⟨j, h⟩ :=
        (biproduct.fromSubtype_π Y (· ∈ s) j).trans (dif_pos h)
      exact ((Category.assoc _ _ _).trans
        ((congrArg (biproduct.toSubtype Y (· ∈ s) ≫ ·) h1).trans
          (biproduct.toSubtype_π Y (· ∈ s) ⟨j, h⟩))).trans (Category.id_comp _).symm
    · exact (hY0 j h).eq_of_tgt _ _

/-- The `G`-crossed braiding with the data of a braided `G`-crossed category whose grading is
faithful. -/
noncomputable def ofFaithful (F : BraidedGCrossedCategory k G C)
    (hF : F.toGroupGrading.IsFaithful) : GCrossedBraiding k G C where
  component := F.component
  isClosedUnderIsomorphisms := F.isClosedUnderIsomorphisms
  hom_eq_zero := F.hom_eq_zero
  exists_iso_biproduct := exists_iso_biproduct_of_finset F.toGroupGrading
  tensor_mem := F.tensor_mem
  exists_not_isZero := hF
  toTensorAction := F.toTensorAction
  component_act := F.component_act
  braiding := F.braiding
  braiding_naturality_left := F.braiding_naturality_left
  braiding_naturality_right := F.braiding_naturality_right
  hexagon_right := F.hexagon_right
  hexagon_left := F.hexagon_left
  braiding_act := F.braiding_act

/-- The image of `GCrossedBraiding.toBraidedGCrossedCategory`: a braided `G`-crossed category
for a finite group `G` comes from a `G`-crossed braiding if and only if its grading is
faithful. -/
theorem exists_toBraidedGCrossedCategory_eq_iff (F : BraidedGCrossedCategory k G C) :
    (∃ E : GCrossedBraiding k G C, E.toBraidedGCrossedCategory = F) ↔
      F.toGroupGrading.IsFaithful := by
  constructor
  · rintro ⟨E, rfl⟩
    exact toBraidedGCrossedCategory_isFaithful E
  · exact fun hF => ⟨ofFaithful F hF, rfl⟩

/-- `GCrossedBraiding.toBraidedGCrossedCategory` loses nothing: a `G`-crossed braiding is
determined by its braided `G`-crossed category. -/
theorem toBraidedGCrossedCategory_injective :
    Function.Injective
      (GCrossedBraiding.toBraidedGCrossedCategory : GCrossedBraiding k G C → _) := by
  intro E E' h
  have key : ∀ (F F' : BraidedGCrossedCategory k G C) (hF : F.toGroupGrading.IsFaithful)
      (hF' : F'.toGroupGrading.IsFaithful), F = F' → ofFaithful F hF = ofFaithful F' hF' := by
    rintro F _ hF hF' rfl
    rfl
  exact key _ _ (toBraidedGCrossedCategory_isFaithful E)
    (toBraidedGCrossedCategory_isFaithful E') h

end Image

/-- `GCrossedBraiding.toBraidedGCrossedCategory` is not surjective: `Vect` with its grading
concentrated in degree `1` is a braided `ℤ/2`-crossed category that comes from no
`ℤ/2`-crossed braiding. -/
theorem exists_forall_toBraidedGCrossedCategory_ne :
    ∃ F : BraidedGCrossedCategory ℂ (Multiplicative (ZMod 2)) (ModuleCat.{0} ℂ),
      ∀ E : GCrossedBraiding ℂ (Multiplicative (ZMod 2)) (ModuleCat.{0} ℂ),
        E.toBraidedGCrossedCategory ≠ F := by
  obtain ⟨F, hF⟩ := braidedGCrossed_not_faithful
  exact ⟨F, fun E h => hF ((exists_toBraidedGCrossedCategory_eq_iff F).1 ⟨E, h⟩)⟩

/-- Degenerate witness (`G = 1`): `Vect` with the trivial grading, the identity action and its
braiding, as a braided `1`-crossed category (`trivialCrossed Unit`). -/
noncomputable def crossedVectUnit : BraidedGCrossedCategory ℂ Unit (ModuleCat.{0} ℂ) :=
  trivialCrossed Unit

/-- Agreement: for the trivial action and a trivially equivariant `V`, the central structure
at `X ∈ C_g` is the braiding `X ⊗ V ≅ V ⊗ X` of `Vect`. -/
theorem halfBraiding_trivialEquivariant (G : Type) [Group G] {g : G} {X : ModuleCat.{0} ℂ}
    (hX : (trivialCrossed G).component g X) (V : ModuleCat.{0} ℂ) :
    (trivialCrossed G).halfBraiding hX (trivialEquivariant G V) = (β_ X V).hom := by
  show (β_ X V).hom ≫ 𝟙 V ▷ X = _
  rw [id_whiskerRight, Category.comp_id]

/-- Characterisation: the central structure is natural in the equivariant object. -/
theorem halfBraiding_naturality {k : Type w} [Field k] {G : Type u₃} [Group G] {C : Type u}
    [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
    [HasFiniteBiproducts C] (E : BraidedGCrossedCategory k G C) {g : G} {X : C}
    (hX : E.component g X) {Y Y' : E.toTensorAction.Equivariantization} (f : Y ⟶ Y') :
    X ◁ f.1 ≫ E.halfBraiding hX Y' = E.halfBraiding hX Y ≫ f.1 ▷ X := by
  simp only [BraidedGCrossedCategory.halfBraiding]
  rw [← Category.assoc, E.braiding_naturality_right, Category.assoc, ← comp_whiskerRight,
    f.2 g, comp_whiskerRight, Category.assoc]

/-- Agreement (reuse of `Fusion.Gauging`): for a `G`-crossed braiding with faithful grading,
`equivariantBraidingOfMem` is the equivariant braiding `halfBraiding` of its image under
`GCrossedBraiding.toBraidedGCrossedCategory`. -/
theorem equivariantBraidingOfMem_eq_halfBraiding {k : Type w} [Field k] {G : Type u₃} [Group G]
    [Finite G] {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [HasFiniteBiproducts C] (E : GCrossedBraiding k G C) {g : G} {Z : C}
    (hZ : E.component g Z) (Y : E.toTensorAction.Equivariantization) :
    E.equivariantBraidingOfMem hZ Y = E.toBraidedGCrossedCategory.halfBraiding hZ Y :=
  rfl

/-- Characterisation: at the unit object the scalar automorphism `ρ ∘ (𝟙 ◁ ι(c)) ∘ ρ⁻¹` is
`ι(c)` itself, for every `ι : kˣ → Aut(𝟙)` and `c ∈ kˣ`. -/
theorem scalarAut_tensorUnit {k : Type u} [Field k] {A : Type w} [Category.{v} A]
    [MonoidalCategory A] (ι : kˣ →* Aut (𝟙_ A)) (c : kˣ) :
    scalarAut k A ι (𝟙_ A) c = (ι c).hom := by
  unfold scalarAut
  rw [← unitors_equal]
  exact (Iso.inv_comp_eq _).2 ((leftUnitor_naturality (ι c).hom).trans (by rw [unitors_equal]))

/-- Non-instance: over `ℚ`, if `kˣ` acts trivially on `Aut(𝟙)` of the point, the scalar `2`
must act on `F(X)` both as `1` and as `2`, so every object of the hull vanishes. -/
theorem linearHull_point_isZero (F : LinearHull ℚ (Discrete PUnit.{1}) 1)
    (X : Discrete PUnit.{1}) : IsZero (F.obj.obj (Opposite.op X)) := by
  have h := F.property X (Units.mk0 2 two_ne_zero)
  rw [show scalarAut ℚ (Discrete PUnit.{1}) 1 X (Units.mk0 2 two_ne_zero) = 𝟙 X from
    Subsingleton.elim _ _, op_id, F.obj.map_id, Units.val_mk0, two_smul] at h
  rw [IsZero.iff_id_eq_zero]
  simpa using h

/-- Degenerate (`kˣ = 1`): over `𝔽₂` the constant functor at `𝔽₂` lies in the hull of the
point. -/
theorem linearHull_const_zmodTwo :
    linearHullProperty (ZMod 2) (Discrete PUnit.{1}) 1
      ((Functor.const _).obj (FGModuleCat.of (ZMod 2) (ZMod 2))) := by
  intro X c
  have hc : (c : ZMod 2) = 1 := by revert c; decide
  rw [hc, one_smul]
  rfl

open ShModel in
/-- Characterisation: restricting the two-sided translation action of `Sh(ℤ/3)` along
`inl : G → G × G` gives left translation, `T_{(a,1)}(δ_1) ≅ δ_a` for the generator `a`. -/
theorem comap_inl_skyscraper :
    Nonempty ((((shAction ℚ (Multiplicative (ZMod 3))).comap (MonoidHom.inl _ _)).action.obj
      ⟨Multiplicative.ofAdd 1⟩).obj (E ℚ 1) ≅ E ℚ (Multiplicative.ofAdd 1)) :=
  ⟨translE (Multiplicative.ofAdd 1) 1 1 ≪≫ eqToIso (congrArg (E ℚ) (by simp))⟩

open ShModel in
/-- Instance (`G = ℤ/3`, where `a g b⁻¹ ≠ a g b`): `Sh(ℤ/3)` with `ℤ/3 × ℤ/3` acting by
two-sided translations, `𝟙 = δ_0 ⊕ δ_1 ⊕ δ_2` and its symmetric braiding is an object of `K3`. -/
theorem k3_nonempty_zmodThree :
    Nonempty (TwoSidedRelativeBraiding ℚ (Multiplicative (ZMod 3))
      (Sh ℚ (Multiplicative (ZMod 3)))) :=
  ⟨shK3 ℚ _⟩

open ShModel in
/-- Characterisation (Remarks 4.46(i), in the model `Sh(ℤ/3)`): distinct unit summands are
orthogonal, `E_g ⊗ E_h = 0` for `g ≠ h`. -/
theorem shK3_summand_tensor_isZero {g h : Multiplicative (ZMod 3)} (hgh : g ≠ h) :
    IsZero ((shK3 ℚ (Multiplicative (ZMod 3))).E g ⊗ (shK3 ℚ (Multiplicative (ZMod 3))).E h) := by
  rw [IsZero.iff_id_eq_zero]
  funext x
  change 𝟙 (E ℚ g x ⊗ E ℚ h x) = 0
  by_cases hx : x = g
  · have hz : 𝟙 (E ℚ h x) = 0 := E_hom_ext_ne (fun hxh => hgh (hx.symm.trans hxh)) _ _
    rw [← whiskerLeft_id, hz, MonoidalPreadditive.whiskerLeft_zero]
  · have hz : 𝟙 (E ℚ g x) = 0 := E_hom_ext_ne hx _ _
    rw [← id_whiskerRight, hz, MonoidalPreadditive.zero_whiskerRight]

section K3

variable {k : Type w} [Field k] {G : Type u₃} [Group G] [Finite G] {A : Type u}
  [Category.{v} A] [MonoidalCategory A] [Preadditive A] [Linear k A] [MonoidalPreadditive A]
  [MonoidalLinear k A] [IsSemisimpleCategory A] [RigidCategory A]

/-- Characterisation: every summand `E_g` of the unit is nonzero (`𝟙` has `|G|` summands). -/
theorem summand_not_isZero (K : TwoSidedRelativeBraiding k G A) (g : G) : ¬ IsZero (K.E g) :=
  Simple.not_isZero _

/-- Non-instance: a category whose unit is simple carries no `K3` structure for `G ≠ 1`. -/
theorem isEmpty_of_simple_unit [Simple (𝟙_ A)] {g : G} (hg : g ≠ 1) :
    IsEmpty (TwoSidedRelativeBraiding k G A) := by
  refine ⟨fun K => ?_⟩
  have hj : ∀ h, biproduct.ι K.E h ≫ K.unitIso.inv ≠ 0 := fun h hj =>
    Simple.not_isZero (K.E h) ((IsZero.iff_id_eq_zero _).2 (by
      have := congrArg (· ≫ K.unitIso.hom ≫ biproduct.π K.E h) hj
      simpa using this))
  have := isIso_of_mono_of_nonzero (hj 1)
  have hp : K.unitIso.hom ≫ biproduct.π K.E g = 0 := by
    rw [← cancel_epi (biproduct.ι K.E 1 ≫ K.unitIso.inv)]
    simp [biproduct.ι_π_ne _ (Ne.symm hg)]
  apply Simple.not_isZero (K.E g)
  rw [IsZero.iff_id_eq_zero]
  have := congrArg (biproduct.ι K.E g ≫ K.unitIso.inv ≫ ·) hp
  simpa using this

variable [MonoidalLeftAction (FGModuleCat.{w} k) A]
  [∀ X : A, (actionRight (FGModuleCat.{w} k) X).Additive]
  [∀ X : A, (actionRight (FGModuleCat.{w} k) X).Linear k]

/-- Characterisation: the embedding carries the unit sheaf (`k` at every point) to `⊕_g E_g ≅ 𝟙`
(so `Sh(G)` has the pointwise unit, not the convolution unit `δ_1 ↦ E_1`). -/
theorem sheafEmbedding_unit (K : TwoSidedRelativeBraiding k G A) :
    Nonempty (K.sheafEmbedding.obj (𝟙_ (SheafOnFiniteSet k G)) ≅ 𝟙_ A) :=
  ⟨(biproduct.mapIso fun g => λₗ (K.E g) :
    (⨁ fun g => 𝟙_ (FGModuleCat.{w} k) ⊙ₗ K.E g) ≅ ⨁ K.E) ≪≫ K.unitIso.symm⟩

/-- Characterisation (Remarks 4.46(ii)): the embedding sends the skyscraper `δ_g` (`k` at `g`,
`0` elsewhere) to `E_g`. It fails for the lawful but non-additive trivial action `V ⊙ X = X`,
which sends `δ_g` to `⊕_h E_h ≅ 𝟙`. -/
theorem sheafEmbedding_skyscraper (K : TwoSidedRelativeBraiding k G A)
    (F : SheafOnFiniteSet k G) (g : G) (e : F g ≅ 𝟙_ (FGModuleCat.{w} k))
    (hF : ∀ h, h ≠ g → IsZero (F h)) : Nonempty (K.sheafEmbedding.obj F ≅ K.E g) := by
  classical
  let P : G → A := fun h => F h ⊙ₗ K.E h
  have hz (h : G) (hh : h ≠ g) : IsZero (P h) :=
    (actionRight (FGModuleCat.{w} k) (K.E h)).map_isZero (hF h hh)
  let eP : (⨁ P) ≅ P g :=
    { hom := biproduct.π P g
      inv := biproduct.ι P g
      hom_inv_id := biproduct.hom_ext' _ _ fun h => by
        by_cases hh : h = g
        · subst hh
          rw [biproduct.ι_π_self_assoc, Category.comp_id]
        · exact (hz h hh).eq_of_src _ _
      inv_hom_id := biproduct.ι_π_self P g }
  exact ⟨eP ≪≫ (actionRight (FGModuleCat.{w} k) (K.E g)).mapIso e ≪≫ λₗ (K.E g)⟩

/-- Degenerate (`G = 1`): `E_1 ≅ 𝟙` and the embedding is `V ↦ V ⊗ 𝟙`. -/
theorem sheafEmbedding_trivialGroup (K : TwoSidedRelativeBraiding k Unit A)
    (F : SheafOnFiniteSet k Unit) : Nonempty (K.sheafEmbedding.obj F ≅ F () ⊙ₗ 𝟙_ A) := by
  let e : K.E () ≅ 𝟙_ A := (K.unitIso ≪≫ biproductUniqueIso K.E).symm
  exact ⟨biproductUniqueIso (fun g => F g ⊙ₗ K.E g) ≪≫
    ⟨F () ⊴ₗ e.hom, F () ⊴ₗ e.inv, actionHomRight_hom_inv _ _, actionHomRight_inv_hom _ _⟩⟩

end K3

end CategoryTheory.CrossedBraidedEquivalenceSanity

namespace CategoryTheory.CrossedBraidedEquivalenceSanity.VecZ2Prep

open MonoidalCategory Limits
open _root_.CategoryTheory.Functor.LaxMonoidal _root_.ZeroObject TensorProduct

/-- `ℤ/2`, written multiplicatively. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

/-- The generator `u` of `ℤ/2`. -/
def gen : Z2 := Multiplicative.ofAdd 1

theorem gen_mul_gen : gen * gen = 1 := rfl

theorem gen_ne_one : gen ≠ 1 := by decide

theorem z2_cases (g : Z2) : g = 1 ∨ g = gen := by
  obtain ⟨a, rfl⟩ : ∃ a : ZMod 2, Multiplicative.ofAdd a = g := ⟨Multiplicative.toAdd g, rfl⟩
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem hom_ρ_apply {X Y : FDRep ℂ Z2} (f : X ⟶ Y) (g : Z2) (x : X) :
    f.hom.hom.hom (X.ρ g x) = Y.ρ g (f.hom.hom.hom x) :=
  congr($(f.comm g).hom.hom x)

theorem hom_ext' {X Y : FDRep ℂ Z2} {f g : X ⟶ Y} (h : ∀ x, f.hom.hom.hom x = g.hom.hom.hom x) :
    f = g := by
  ext : 2
  exact LinearMap.ext h

/-- A linear map commuting with `u` is a morphism of `ℤ/2`-representations. -/
noncomputable def mkHom {S X : FDRep ℂ Z2} (φ : S →ₗ[ℂ] X)
    (h : ∀ s, φ (S.ρ gen s) = X.ρ gen (φ s)) : S ⟶ X where
  hom := FGModuleCat.ofHom φ
  comm g := by
    rcases z2_cases g with rfl | rfl
    · simp
    · ext s
      exact h s

/-- The sign character `ℤ/2 → ℂ`, `1 ↦ 1`, `u ↦ -1`. -/
noncomputable def sgn (g : Z2) : ℂ := if g = 1 then 1 else -1

theorem sgn_one : sgn 1 = 1 := if_pos rfl

theorem sgn_gen : sgn gen = -1 := if_neg gen_ne_one

theorem sgn_mul (g h : Z2) : sgn (g * h) = sgn g * sgn h := by
  rcases z2_cases g with rfl | rfl <;> rcases z2_cases h with rfl | rfl <;>
    simp [gen_mul_gen, sgn_one, sgn_gen]

theorem sgn_mul_self (g : Z2) : sgn g * sgn g = 1 := by
  rw [← sgn_mul]
  rcases z2_cases g with rfl | rfl
  · exact sgn_one
  · rw [gen_mul_gen, sgn_one]

theorem sgn_injective {g h : Z2} (hgh : g ≠ h) : sgn g ≠ sgn h := by
  rcases z2_cases g with rfl | rfl <;> rcases z2_cases h with rfl | rfl <;>
    simp_all [sgn_one, sgn_gen] <;> norm_num

/-- `ℤ/2` acting on `V` through the character `sgn g`: `u ↦ sgn g • id`. -/
noncomputable def chiRep (V : Type) [AddCommGroup V] [Module ℂ V] (g : Z2) :
    Representation ℂ Z2 V where
  toFun h := if h = 1 then LinearMap.id else sgn g • LinearMap.id
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl
    · simp [Module.End.mul_eq_comp]
    · simp [gen_ne_one, Module.End.mul_eq_comp]
    · simp [gen_ne_one, Module.End.mul_eq_comp]
    · rw [gen_mul_gen, if_pos rfl, if_neg gen_ne_one]
      refine LinearMap.ext fun x => ?_
      simp [Module.End.mul_apply, smul_smul, sgn_mul_self]

theorem chiRep_gen (V : Type) [AddCommGroup V] [Module ℂ V] (g : Z2) (x : V) :
    chiRep V g gen x = sgn g • x := by
  rw [chiRep]
  dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
  rw [if_neg gen_ne_one]
  rfl

/-- The homogeneous component `Vec_{ℤ/2}` in degree `g`: `u` acts by the scalar `sgn g`. -/
def comp (g : Z2) : ObjectProperty (FDRep ℂ Z2) := fun X => ∀ x : X, X.ρ gen x = sgn g • x

theorem tensor_ρ_gen (X Y : FDRep ℂ Z2) (x : X) (y : Y) :
    (X ⊗ Y).ρ gen (x ⊗ₜ y) = X.ρ gen x ⊗ₜ Y.ρ gen y := rfl

theorem comp_tensor {g h : Z2} {X Y : FDRep ℂ Z2} (hX : comp g X) (hY : comp h Y) :
    comp (g * h) (X ⊗ Y) := by
  intro z
  have key : (X ⊗ Y).ρ gen = sgn (g * h) • (LinearMap.id : (X ⊗ Y : FDRep ℂ Z2) →ₗ[ℂ] _) :=
    TensorProduct.ext' fun x y => by
      rw [tensor_ρ_gen, hX, hY, sgn_mul, smul_tmul_smul]
      rfl
  rw [key]
  rfl

theorem comp_of_iso (g : Z2) {X Y : FDRep ℂ Z2} (e : X ≅ Y) (hX : comp g X) : comp g Y := by
  intro y
  have hy : e.hom.hom.hom.hom (e.inv.hom.hom.hom y) = y := congr($(e.inv_hom_id).hom.hom.hom y)
  rw [← hy, ← hom_ρ_apply, hX, map_smul]

/-- The `g`-eigenspace `{x | u x = sgn g • x}` of `X`. -/
noncomputable def eig (X : FDRep ℂ Z2) (g : Z2) : Submodule ℂ X :=
  LinearMap.ker (X.ρ gen - sgn g • LinearMap.id)

theorem mem_eig {X : FDRep ℂ Z2} {g : Z2} {x : X} : x ∈ eig X g ↔ X.ρ gen x = sgn g • x := by
  rw [eig, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  rfl

/-- The `g`-eigenspace as a representation. -/
noncomputable abbrev eigObj (X : FDRep ℂ Z2) (g : Z2) : FDRep ℂ Z2 :=
  FDRep.of (chiRep (eig X g) g)

theorem comp_eigObj (X : FDRep ℂ Z2) (g : Z2) : comp g (eigObj X g) := fun x =>
  chiRep_gen _ g x

theorem ρ_ρ (X : FDRep ℂ Z2) (x : X) : X.ρ gen (X.ρ gen x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, gen_mul_gen, map_one, Module.End.one_apply]

/-- The projection `x ↦ (x + sgn g • u x) / 2` onto the `g`-eigenspace. -/
noncomputable def projLin (X : FDRep ℂ Z2) (g : Z2) : X →ₗ[ℂ] eig X g :=
  LinearMap.codRestrict (eig X g) ((1 / 2 : ℂ) • (LinearMap.id + sgn g • X.ρ gen)) fun x => by
    rw [mem_eig]
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, map_smul,
      map_add, ρ_ρ]
    rcases z2_cases g with rfl | rfl <;> simp only [sgn_one, sgn_gen] <;> module

theorem projLin_apply (X : FDRep ℂ Z2) (g : Z2) (x : X) :
    (projLin X g x : X) = (1 / 2 : ℂ) • (x + sgn g • X.ρ gen x) := rfl

/-- The projection onto the `g`-eigenspace, a map of representations. -/
noncomputable def proj (X : FDRep ℂ Z2) (g : Z2) : X ⟶ eigObj X g :=
  mkHom (projLin X g) fun x => by
    refine Subtype.ext ?_
    change (projLin X g (X.ρ gen x) : X) = chiRep (eig X g) g gen (projLin X g x)
    rw [chiRep_gen, Submodule.coe_smul, projLin_apply, projLin_apply, ρ_ρ]
    rcases z2_cases g with rfl | rfl <;> simp only [sgn_one, sgn_gen] <;> module

/-- The inclusion of the `g`-eigenspace, a map of representations. -/
noncomputable def incl (X : FDRep ℂ Z2) (g : Z2) : eigObj X g ⟶ X :=
  mkHom (eig X g).subtype fun x => by
    change ((chiRep (eig X g) g gen x : eig X g) : X) = X.ρ gen x
    rw [chiRep_gen, Submodule.coe_smul, (mem_eig.1 x.2)]

theorem incl_proj_self (X : FDRep ℂ Z2) (g : Z2) : incl X g ≫ proj X g = 𝟙 _ :=
  hom_ext' fun x => Subtype.ext <| by
    change (projLin X g x : X) = x
    rw [projLin_apply, mem_eig.1 x.2, smul_smul, sgn_mul_self]
    module

theorem incl_proj_ne (X : FDRep ℂ Z2) {g h : Z2} (hgh : g ≠ h) : incl X g ≫ proj X h = 0 :=
  hom_ext' fun x => Subtype.ext <| by
    change (projLin X h x : X) = 0
    rw [projLin_apply, mem_eig.1 x.2, smul_smul]
    rcases z2_cases g with rfl | rfl <;> rcases z2_cases h with rfl | rfl
    · exact absurd rfl hgh
    · simp only [sgn_one, sgn_gen]; module
    · simp only [sgn_one, sgn_gen]; module
    · exact absurd rfl hgh

theorem proj_incl_sum (X : FDRep ℂ Z2) (x : X) :
    (incl X 1).hom.hom.hom ((proj X 1).hom.hom.hom x) +
      (incl X gen).hom.hom.hom ((proj X gen).hom.hom.hom x) = x := by
  change (projLin X 1 x : X) + (projLin X gen x : X) = x
  rw [projLin_apply, projLin_apply, sgn_one, sgn_gen]
  module

/-- `Rep(ℤ/2)` has finite biproducts (it is preadditive with finite limits). -/
instance hasFiniteBiproductsFDRepZ2Prep : HasFiniteBiproducts (FDRep ℂ Z2) :=
  HasFiniteBiproducts.of_hasFiniteProducts

theorem not_isZero_chi (g : Z2) : ¬ IsZero (FDRep.of (chiRep ℂ g)) := fun h => by
  have h1 := congr($(h.eq_of_src (𝟙 _) 0).hom.hom.hom (1 : ℂ))
  change (1 : ℂ) = 0 at h1
  exact one_ne_zero h1

theorem comp_zero (g : Z2) : comp g (0 : FDRep ℂ Z2) := fun x => by
  have hx : ∀ y : (0 : FDRep ℂ Z2), y = 0 := fun y =>
    congr($((isZero_zero (FDRep ℂ Z2)).eq_of_src (𝟙 _) 0).hom.hom.hom y)
  rw [hx x, map_zero, smul_zero]

/-- `X ≅ X_1 ⊕ X_u`, the sum of its two eigenspaces. -/
noncomputable def isoBiproduct (X : FDRep ℂ Z2) :
    X ≅ ⨁ (fun i : (Finset.univ : Finset Z2) => eigObj X i.1) where
  hom := biproduct.lift fun i => proj X i.1
  inv := biproduct.desc fun i => incl X i.1
  hom_inv_id := by
    rw [biproduct.lift_desc, Finset.sum_coe_sort Finset.univ (fun u => proj X u ≫ incl X u),
      Fintype.sum_eq_add 1 gen gen_ne_one.symm (fun j hj =>
        absurd (z2_cases j) (by tauto))]
    exact hom_ext' fun x => proj_incl_sum X x
  inv_hom_id := biproduct.hom_ext' _ _ fun j => biproduct.hom_ext _ _ fun i => by
    simp only [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, Category.id_comp]
    by_cases hij : j = i
    · subst hij
      rw [biproduct.ι_π_self, incl_proj_self]
    · rw [biproduct.ι_π_ne _ hij, incl_proj_ne X fun h => hij (Subtype.ext h)]

/-- The grading `Vec_{ℤ/2} = (Vec_{ℤ/2})_1 ⊕ (Vec_{ℤ/2})_u` of `Rep(ℤ/2)` by the sign
character (`-1 ∈ ℂ` the eigenvalue of `u`). -/
noncomputable def signGrading : GroupGrading Z2 (FDRep ℂ Z2) where
  component := comp
  isClosedUnderIsomorphisms g := ⟨fun e h => comp_of_iso g e h⟩
  containsZero g := ⟨⟨0, isZero_zero _, comp_zero g⟩⟩
  hom_eq_zero {g h} hgh {X Y} hX hY f := hom_ext' fun x => by
    have h1 := hom_ρ_apply f gen x
    rw [hX, map_smul, hY] at h1
    have h2 : (sgn h - sgn g) • f.hom.hom.hom x = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact absurd (sub_eq_zero.1 h3).symm (sgn_injective hgh)
    · exact h3
  exists_iso_biproduct X :=
    ⟨Finset.univ, fun i => eigObj X i.1, fun i => comp_eigObj X i.1, ⟨isoBiproduct X⟩⟩
  tensor_mem := comp_tensor

/-- The conjugation action of `ℤ/2` on `Vec_{ℤ/2}`, `T_g = 𝟭` (`ℤ/2` is abelian), tensorators
`λ_`. -/
noncomputable def conjAction : TensorAction ℂ Z2 (FDRep ℂ Z2) where
  action := (Functor.const _).obj (𝟙_ _)
  actionMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => λ_ (𝟙_ _)
      μIso_hom_natural_left := by
        intros
        simp only [Functor.const_obj_obj, Functor.const_obj_map, whiskerRight_id,
          Category.id_comp, Iso.hom_inv_id, unitors_equal, Category.comp_id]
      μIso_hom_natural_right := by
        intros
        simp only [Functor.const_obj_obj, Functor.const_obj_map, whiskerLeft_id, unitors_equal,
          Category.id_comp, Category.comp_id]
      associativity := by
        intros
        simp only [Functor.const_obj_map, Functor.const_obj_obj, Category.comp_id,
          leftUnitor_whiskerRight, Category.assoc, MonoidalCategory.leftUnitor_naturality]
      left_unitality := by
        intros
        simp only [Functor.const_obj_obj, unitors_equal, Iso.refl_hom, whiskerRight_id,
          Category.id_comp, Iso.hom_inv_id, Discrete.monoidal_leftUnitor, eqToIso.hom,
          Functor.const_obj_map, Category.comp_id]
      right_unitality := by
        intros
        simp only [Functor.const_obj_obj, Iso.refl_hom, whiskerLeft_id, unitors_equal,
          Discrete.monoidal_rightUnitor, eqToIso.hom, Functor.const_obj_map, Category.comp_id,
          Category.id_comp] }
  isStrong _ := (LaxMonoidalFunctor.isStrong (FDRep ℂ Z2)).prop_unit
  isLinear _ := (LaxMonoidalFunctor.isLinear ℂ (FDRep ℂ Z2)).prop_unit

end CategoryTheory.CrossedBraidedEquivalenceSanity.VecZ2Prep

namespace CategoryTheory.CrossedBraidedEquivalenceSanity

open MonoidalCategory

open VecZ2Prep in
/-- **`Vec_{ℤ/2}` as a braided `ℤ/2`-crossed category** (DGNO Remarks 4.42(ii), Proposition 4.61
at `G = ℤ/2`; EGNO Definition 8.24.1): `Rep(ℤ/2) ≃ Vec_{ℤ/2}` over `ℂ` with the faithful sign
grading, the conjugation action `T_g = 𝟭` and crossed braiding `c_{X,Y} = β_{X,Y}`, the swap
`x ⊗ y ↦ y ⊗ x`.
Catalogue: qt-def-braided-g-crossed-category. -/
noncomputable def vecZ2Crossed_prepWitness : BraidedGCrossedCategory ℂ Z2 (FDRep ℂ Z2) where
  toGroupGrading := signGrading
  toTensorAction := conjAction
  component_act {g h X} hX := by
    change comp (g * h * g⁻¹) X
    rwa [mul_inv_cancel_comm]
  braiding {_ X} _ Y := β_ X Y
  braiding_naturality_left _ _ f Y := BraidedCategory.braiding_naturality_left f Y
  braiding_naturality_right {_ X} _ _ _ f := BraidedCategory.braiding_naturality_right X f
  hexagon_right {_ X} _ Y Z := by
    change (β_ X (Y ⊗ Z)).hom = (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫
      Y ◁ (β_ X Z).hom ≫ (α_ Y Z X).inv ≫ 𝟙 (Y ⊗ Z) ▷ X
    rw [id_whiskerRight, Category.comp_id, BraidedCategory.braiding_tensor_right_hom]
  hexagon_left {_ _ X Y} _ _ Z := by
    change (β_ (X ⊗ Y) Z).hom = (α_ X Y Z).hom ≫ X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv ≫
      (β_ X Z).hom ▷ Y ≫ (α_ Z X Y).hom ≫ 𝟙 Z ▷ (X ⊗ Y)
    rw [id_whiskerRight, Category.comp_id, BraidedCategory.braiding_tensor_left_hom]
  braiding_act _ {_ X} _ Y := by
    change 𝟙 _ ≫ (β_ X Y).hom = (β_ X Y).hom ≫ (𝟙 Y ≫ 𝟙 Y ≫ 𝟙 Y) ▷ X ≫ 𝟙 _
    rw [Category.id_comp, Category.id_comp, Category.id_comp, id_whiskerRight,
      Category.comp_id, Category.comp_id]

/-- Non-degeneracy of `vecZ2Crossed_prepWitness`: its grading is faithful, both
`(Vec_{ℤ/2})_1` and `(Vec_{ℤ/2})_u` contain a nonzero object (`ℂ` with `u` acting by `±1`), so
the model is not concentrated in degree `1` (unlike `trivialCrossed`).
Catalogue: qt-def-braided-g-crossed-category. -/
theorem vecZ2Crossed_prepWitness_isFaithful :
    vecZ2Crossed_prepWitness.toGroupGrading.IsFaithful := fun g =>
  ⟨FDRep.of (VecZ2Prep.chiRep ℂ g), fun x => VecZ2Prep.chiRep_gen ℂ g x,
    VecZ2Prep.not_isZero_chi g⟩

open ShModel in
/-- **`K3` example for `G = ℤ/2` over `ℚ`**: `Sh(ℤ/2)` with `ℤ/2 × ℤ/2` acting by two-sided
translations, `𝟙 = δ_0 ⊕ δ_1`, relative braiding the symmetry of `Sh(ℤ/2)` (DGNO Definition 4.45,
Remarks 4.46(ii)).
Catalogue: qt-def-the-2-category-k3-semisimple-rigid-tensor-categories-with-g. -/
noncomputable def shK3ZModTwo_prepWitness :
    TwoSidedRelativeBraiding ℚ (Multiplicative (ZMod 2)) (Sh ℚ (Multiplicative (ZMod 2))) :=
  shK3 ℚ _

end CategoryTheory.CrossedBraidedEquivalenceSanity

namespace CategoryTheory.CrossedBraidedEquivalenceSanity

open MonoidalCategory Limits VecZ2Prep

/-- The sign grading of `Rep(ℤ/2) ≃ Vec_{ℤ/2}` as a faithful grading (`Fusion.Integral`): the
components of `signGrading`, the eigenspace decomposition indexed by `ℤ/2`, and in each degree
`g` the nonzero line `ℂ` on which `u` acts by `sgn g`.
Catalogue: qt-def-braided-g-crossed-category. -/
noncomputable def signGradingFaithful : MonoidalCategory.Grading (FDRep ℂ Z2) Z2 where
  component := comp
  isClosedUnderIsomorphisms g := ⟨fun e h => comp_of_iso g e h⟩
  hom_eq_zero := signGrading.hom_eq_zero
  exists_iso_biproduct X := ⟨fun g => eigObj X g, fun g => comp_eigObj X g,
    ⟨isoBiproduct X ≪≫ biproduct.whiskerEquiv (Equiv.subtypeUnivEquiv Finset.mem_univ)
      fun _ => Iso.refl _⟩⟩
  tensor_mem := comp_tensor
  exists_not_isZero g :=
    ⟨FDRep.of (chiRep ℂ g), fun x => chiRep_gen ℂ g x, not_isZero_chi g⟩

/-- Test for `Grading.toGroupGrading`: on the faithful sign grading of `Vec_{ℤ/2}` the
resulting grading puts the sign line `ℂ_u` (`u ↦ -1`) in degree `u` and not in degree `1`, and
is faithful; a grading concentrated in degree `1` (the fallback shape of `concentratedGrading`)
fails all three. Catalogue: qt-def-braided-g-crossed-category. -/
theorem toGroupGrading_signGradingFaithful :
    (Grading.toGroupGrading signGradingFaithful).component gen (FDRep.of (chiRep ℂ gen)) ∧
      ¬ (Grading.toGroupGrading signGradingFaithful).component 1 (FDRep.of (chiRep ℂ gen)) ∧
      (Grading.toGroupGrading signGradingFaithful).IsFaithful := by
  refine ⟨fun x => chiRep_gen ℂ gen x, fun h => ?_,
    fun g => ⟨FDRep.of (chiRep ℂ g), fun x => chiRep_gen ℂ g x, not_isZero_chi g⟩⟩
  have h1 : chiRep ℂ gen gen (1 : ℂ) = sgn 1 • (1 : ℂ) := h (1 : ℂ)
  rw [chiRep_gen, sgn_one, sgn_gen] at h1
  norm_num at h1

end CategoryTheory.CrossedBraidedEquivalenceSanity

namespace CategoryTheory.CrossedBraidedEquivalenceSanity.TestRows

open MonoidalCategory Limits VecZ2Prep Opposite

/-- The `ℤ/2`-crossed braiding of `Fusion.Gauging` on `Rep(ℤ/2) ≃ Vec_{ℤ/2}` over `ℂ`: the
faithful sign grading, the conjugation action `T_g = 𝟭` and crossed braiding the swap; the
same data as `vecZ2Crossed_prepWitness`, but over the faithful grading `signGradingFaithful`.
Catalogue: qt-def-braided-g-crossed-category. -/
noncomputable def vecZ2GCrossedBraiding : GCrossedBraiding ℂ Z2 (FDRep ℂ Z2) where
  toGrading := signGradingFaithful
  toTensorAction := conjAction
  component_act := vecZ2Crossed_prepWitness.component_act
  braiding := vecZ2Crossed_prepWitness.braiding
  braiding_naturality_left := vecZ2Crossed_prepWitness.braiding_naturality_left
  braiding_naturality_right := vecZ2Crossed_prepWitness.braiding_naturality_right
  hexagon_right := vecZ2Crossed_prepWitness.hexagon_right
  hexagon_left := vecZ2Crossed_prepWitness.hexagon_left
  braiding_act := vecZ2Crossed_prepWitness.braiding_act

/-- Test for `GCrossedBraiding.toBraidedGCrossedCategory` on `Vec_{ℤ/2}`: the image of the
sign-graded crossed braiding puts the sign line `ℂ_u` (`u` acting by `-1`) in degree `u` and not
in degree `1`, and its crossed braiding of `ℂ_u` with the trivial line `ℂ` is the swap. A
conversion that dropped the grading to one concentrated in degree `1` would put `ℂ_u` in
degree `1` and not in degree `u`, and so fail both first parts (as `u • 1 = -1`,
while degree `1` asks `u • 1 = 1`). Catalogue: qt-def-braided-g-crossed-category. -/
theorem toBraidedGCrossedCategory_vecZ2 :
    vecZ2GCrossedBraiding.toBraidedGCrossedCategory.component gen (FDRep.of (chiRep ℂ gen)) ∧
      ¬ vecZ2GCrossedBraiding.toBraidedGCrossedCategory.component 1 (FDRep.of (chiRep ℂ gen)) ∧
      (vecZ2GCrossedBraiding.toBraidedGCrossedCategory.braiding (g := gen)
          (X := FDRep.of (chiRep ℂ gen)) (fun x => chiRep_gen ℂ gen x)
          (FDRep.of (chiRep ℂ 1))).hom =
        (β_ (FDRep.of (chiRep ℂ gen)) (FDRep.of (chiRep ℂ 1))).hom := by
  refine ⟨fun x => chiRep_gen ℂ gen x, fun h => ?_, rfl⟩
  have h1 : chiRep ℂ gen gen (1 : ℂ) = sgn 1 • (1 : ℂ) := h (1 : ℂ)
  rw [chiRep_gen, sgn_one, sgn_gen] at h1
  norm_num at h1

/-- The trivial line `ℂ` as an equivariant object of `Vec_{ℤ/2}` under the conjugation action,
with the sign structure `u_g = sgn g • 𝟙` (so `u_u = -1`): a second equivariant structure on
the same object, other than the identity one.
Catalogue: qt-def-braided-g-crossed-category. -/
noncomputable def signEquivariant : vecZ2Crossed_prepWitness.toTensorAction.Equivariantization where
  obj := FDRep.of (chiRep ℂ 1)
  iso g :=
    { hom := sgn g • 𝟙 (FDRep.of (chiRep ℂ 1))
      inv := sgn g • 𝟙 (FDRep.of (chiRep ℂ 1))
      hom_inv_id := by
        change (sgn g • 𝟙 (FDRep.of (chiRep ℂ 1))) ≫ (sgn g • 𝟙 (FDRep.of (chiRep ℂ 1))) =
          𝟙 (FDRep.of (chiRep ℂ 1))
        rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, sgn_mul_self,
          one_smul]
      inv_hom_id := by
        change (sgn g • 𝟙 (FDRep.of (chiRep ℂ 1))) ≫ (sgn g • 𝟙 (FDRep.of (chiRep ℂ 1))) =
          𝟙 (FDRep.of (chiRep ℂ 1))
        rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, sgn_mul_self,
          one_smul] }
  iso_mul g h := by
    change 𝟙 _ ≫ (sgn (g * h) • 𝟙 (FDRep.of (chiRep ℂ 1))) =
      (sgn h • 𝟙 (FDRep.of (chiRep ℂ 1))) ≫ (sgn g • 𝟙 (FDRep.of (chiRep ℂ 1)))
    rw [Category.id_comp, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
      sgn_mul, mul_comm]

/-- Test for `BraidedGCrossedCategory.halfBraiding` on `Vec_{ℤ/2}`: at the sign line `ℂ_u`
(degree `u`) and the trivial line with the sign structure `u_u = -1`, the central structure
`(u_u ▷ X) ∘ c_{X,Y}` is minus the swap, as follows from `c = β` and `u_u = -1`. A
definition that forgot the factor `u_g` would give the swap itself, with the opposite sign.
Catalogue: qt-def-braided-g-crossed-category. -/
theorem halfBraiding_signEquivariant :
    vecZ2Crossed_prepWitness.halfBraiding (g := gen) (X := FDRep.of (chiRep ℂ gen))
        (fun x => chiRep_gen ℂ gen x) signEquivariant =
      -(β_ (FDRep.of (chiRep ℂ gen)) (FDRep.of (chiRep ℂ 1))).hom := by
  change (β_ (FDRep.of (chiRep ℂ gen)) (FDRep.of (chiRep ℂ 1))).hom ≫
    (sgn gen • 𝟙 (FDRep.of (chiRep ℂ 1))) ▷ FDRep.of (chiRep ℂ gen) = _
  rw [sgn_gen, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.comp_smul,
    Category.comp_id, neg_one_smul]

/-- The scalars `ℚˣ ⊆ Aut(𝟙)` of `FGModuleCat ℚ`: `c ↦ c • 𝟙` on the unit `ℚ`.
Catalogue: qt-con-k-linear-hull-of-an-abstract-braided-g-crossed-category. -/
noncomputable def unitScalars : ℚˣ →* Aut (𝟙_ (FGModuleCat.{0} ℚ)) where
  toFun c :=
    { hom := (c : ℚ) • 𝟙 _
      inv := ((c⁻¹ : ℚˣ) : ℚ) • 𝟙 _
      hom_inv_id := by simp [smul_smul]
      inv_hom_id := by simp [smul_smul] }
  map_one' := Iso.ext (by
    change ((1 : ℚˣ) : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) = 𝟙 _
    simp)
  map_mul' a b := Iso.ext (by
    change ((a * b : ℚˣ) : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) =
      ((b : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) ≫ ((a : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)))
    simp [smul_smul])

/-- The dual-space functor `V ↦ V*` of `FGModuleCat ℚ`, contravariant, `f ↦ f*`.
Catalogue: qt-con-k-linear-hull-of-an-abstract-braided-g-crossed-category. -/
noncomputable def dualFunctor : (FGModuleCat.{0} ℚ)ᵒᵖ ⥤ FGModuleCat.{0} ℚ where
  obj V := FGModuleCat.of ℚ (Module.Dual ℚ V.unop)
  map f := FGModuleCat.ofHom f.unop.hom.hom.dualMap
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Test for `linearHullProperty` on `FGModuleCat ℚ` with `ℚˣ` acting on `𝟙 = ℚ` by scalars:
the dual-space functor lies in the hull (a scalar `c` on `V` dualises to the scalar `c` on
`V*`), and the constant functor at `ℚ` does not (it sends the scalar `2` to `1 ≠ 2`). A
definition with `ℚˣ` acting trivially, or with `scalarAut` the identity, would exclude the
dual-space functor. Catalogue: qt-con-k-linear-hull-of-an-abstract-braided-g-crossed-category. -/
theorem linearHullProperty_dual_const :
    linearHullProperty ℚ (FGModuleCat.{0} ℚ) unitScalars dualFunctor ∧
      ¬ linearHullProperty ℚ (FGModuleCat.{0} ℚ) unitScalars
        ((Functor.const (FGModuleCat.{0} ℚ)ᵒᵖ).obj (FGModuleCat.of ℚ ℚ)) := by
  have hs (X : FGModuleCat.{0} ℚ) (c : ℚˣ) :
      scalarAut ℚ (FGModuleCat.{0} ℚ) unitScalars X c = (c : ℚ) • 𝟙 X := by
    change (ρ_ X).inv ≫ X ◁ ((c : ℚ) • 𝟙 _) ≫ (ρ_ X).hom = _
    rw [MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Iso.inv_hom_id]
  refine ⟨fun X c => ?_, fun h => ?_⟩
  · rw [hs]
    refine FGModuleCat.hom_ext
      (LinearMap.ext fun (φ : Module.Dual ℚ X) => LinearMap.ext fun v => ?_)
    change φ ((c : ℚ) • v) = (c : ℚ) • φ v
    exact map_smul φ _ v
  · have h2 := congrArg (fun f => f.hom.hom (1 : ℚ))
      (h (𝟙_ (FGModuleCat.{0} ℚ)) (Units.mk0 2 two_ne_zero))
    change (1 : ℚ) = (2 : ℚ) • (1 : ℚ) at h2
    norm_num at h2

/-- The dual-space functor as an object of the `ℚ`-linear hull of `FGModuleCat ℚ`.
Catalogue: qt-con-k-linear-hull-of-an-abstract-braided-g-crossed-category. -/
noncomputable def dualHullObj : LinearHull ℚ (FGModuleCat.{0} ℚ) unitScalars :=
  ⟨dualFunctor, linearHullProperty_dual_const.1⟩

/-- Test for `LinearHull`: the dual-space functor, an object of the hull, takes the value
`(ℚ²)*` of dimension `2` at `ℚ²` (`dim V* = dim V`, not proved here), which tells it from the
zero object of the hull (dimension `0` everywhere).
Catalogue: qt-con-k-linear-hull-of-an-abstract-braided-g-crossed-category. -/
theorem linearHull_dualHullObj_finrank :
    Module.finrank ℚ (dualHullObj.obj.obj (op (FGModuleCat.of ℚ (Fin 2 → ℚ)))) = 2 := by
  change Module.finrank ℚ (Module.Dual ℚ (Fin 2 → ℚ)) = 2
  rw [Subspace.dual_finrank_eq, Module.finrank_fin_fun]

/-- The pointwise action of `Vec = FGModuleCat ℚ` on `Sh(ℤ/2)`, `(V ⊙ F)(x) = V ⊗ F(x)`, every
structure map the one of `FGModuleCat ℚ` at each point.
Catalogue: qt-con-fully-faithful-tensor-embedding-sh-g-a-for-a-k3. -/
scoped instance pointwiseVecAction :
    MonoidalLeftAction (FGModuleCat.{0} ℚ) (ShModel.Sh ℚ Z2) where
  actionObj := fun V F x => V ⊗ F x
  actionHomLeft := fun f F x => f ▷ F x
  actionHomRight := fun V _ _ g x => V ◁ g x
  actionHom := fun f g x => f ⊗ₘ g x
  actionAssocIso := fun V W F =>
    { hom := fun x => (α_ V W (F x)).hom
      inv := fun x => (α_ V W (F x)).inv
      hom_inv_id := funext fun x => (α_ V W (F x)).hom_inv_id
      inv_hom_id := funext fun x => (α_ V W (F x)).inv_hom_id }
  actionUnitIso := fun F =>
    { hom := fun x => (λ_ (F x)).hom
      inv := fun x => (λ_ (F x)).inv
      hom_inv_id := funext fun x => (λ_ (F x)).hom_inv_id
      inv_hom_id := funext fun x => (λ_ (F x)).inv_hom_id }
  actionHom_def := fun f g => funext fun x => MonoidalCategory.tensorHom_def f (g x)
  actionHomRight_id := fun V F => funext fun x => whiskerLeft_id V (F x)
  id_actionHomLeft := fun V F => funext fun x => id_whiskerRight V (F x)
  actionHom_comp := fun f₁ f₂ g₁ g₂ => funext fun x =>
    (tensorHom_comp_tensorHom f₁ (g₁ x) f₂ (g₂ x)).symm
  actionAssocIso_hom_naturality := fun f g h => funext fun x => associator_naturality f g (h x)
  actionUnitIso_hom_naturality := fun f => funext fun x => (leftUnitor_naturality (f x)).symm
  whiskerLeft_actionHomLeft := fun V _ _ f F => funext fun x => whisker_assoc V f (F x)
  whiskerRight_actionHomLeft := fun W f F => funext fun x => by
    change (f ▷ W) ▷ F x = (α_ _ W (F x)).hom ≫ f ▷ (W ⊗ F x) ≫ (α_ _ W (F x)).inv
    rw [← associator_naturality_left_assoc, Iso.hom_inv_id, Category.comp_id]
  associator_actionHom := fun V₁ V₂ V₃ F => funext fun x => pentagon V₁ V₂ V₃ (F x)
  leftUnitor_actionHom := fun V F => funext fun x => leftUnitor_whiskerRight V (F x)
  rightUnitor_actionHom := fun V F => funext fun x => (triangle V (F x)).symm

/-- The pointwise action of `Vec` on `Sh(ℤ/2)` is additive in `V`.
Catalogue: qt-con-fully-faithful-tensor-embedding-sh-g-a-for-a-k3. -/
scoped instance pointwiseVecAction_additive (F : ShModel.Sh ℚ Z2) :
    (MonoidalLeftAction.actionRight (FGModuleCat.{0} ℚ) F).Additive where
  map_add := funext fun _ => MonoidalPreadditive.add_whiskerRight _ _

/-- The pointwise action of `Vec` on `Sh(ℤ/2)` is `ℚ`-linear in `V`.
Catalogue: qt-con-fully-faithful-tensor-embedding-sh-g-a-for-a-k3. -/
scoped instance pointwiseVecAction_linear (F : ShModel.Sh ℚ Z2) :
    (MonoidalLeftAction.actionRight (FGModuleCat.{0} ℚ) F).Linear ℚ where
  map_smul := fun f r => funext fun x => MonoidalLinear.smul_whiskerRight r f (F x)

open ShModel in
/-- Test for `TwoSidedRelativeBraiding.sheafEmbedding` on the `K3` object `Sh(ℤ/2)` over `ℚ`
(the unit split as `δ_1 ⊕ δ_u`), `Vec` acting pointwise: the skyscraper `δ_u` goes to
`ℚ ⊗ δ_u ≅ δ_u`, which is `0` at the point `1` and `ℚ` at the point `u` (computed from
`F ↦ ⊕_g F_g ⊗ E_g`, only the summand `g = u` surviving). The variant `F ↦ ⊕_g F_g ⊗ 𝟙` would
give `ℚ ⊗ 𝟙`, nonzero at `1`; the zero functor would vanish at `u`.
Catalogue: qt-con-fully-faithful-tensor-embedding-sh-g-a-for-a-k3. -/
theorem sheafEmbedding_skyscraperAt_gen :
    IsZero (((shK3 ℚ Z2).sheafEmbedding.obj (E ℚ gen)) 1) ∧
      ¬ IsZero (((shK3 ℚ Z2).sheafEmbedding.obj (E ℚ gen)) gen) := by
  have eU : E ℚ gen gen ≅ 𝟙_ (FGModuleCat.{0} ℚ) :=
    { hom := FGModuleCat.ofHom (LinearMap.proj (⟨rfl⟩ : PLift (gen = gen)))
      inv := FGModuleCat.ofHom (LinearMap.pi fun _ => LinearMap.id)
      hom_inv_id := rfl
      inv_hom_id := rfl }
  have hZ : ∀ h : Z2, h ≠ gen → IsZero (E ℚ gen h) := fun h hh =>
    (IsZero.iff_id_eq_zero _).2 (E_hom_ext_ne hh _ _)
  let P : Z2 → Sh ℚ Z2 := fun h =>
    MonoidalLeftActionStruct.actionObj (E ℚ gen h) ((shK3 ℚ Z2).E h)
  have hz (h : Z2) (hh : h ≠ gen) : IsZero (P h) :=
    (MonoidalLeftAction.actionRight (FGModuleCat.{0} ℚ) ((shK3 ℚ Z2).E h)).map_isZero (hZ h hh)
  let eP : (⨁ P) ≅ P gen :=
    { hom := biproduct.π P gen
      inv := biproduct.ι P gen
      hom_inv_id := biproduct.hom_ext' _ _ fun h => by
        by_cases hh : h = gen
        · subst hh
          rw [biproduct.ι_π_self_assoc, Category.comp_id]
        · exact (hz h hh).eq_of_src _ _
      inv_hom_id := biproduct.ι_π_self P gen }
  have e : (shK3 ℚ Z2).sheafEmbedding.obj (E ℚ gen) ≅ E ℚ gen :=
    eP ≪≫ (MonoidalLeftAction.actionRight (FGModuleCat.{0} ℚ) ((shK3 ℚ Z2).E gen)).mapIso eU ≪≫
      MonoidalLeftActionStruct.actionUnitIso ((shK3 ℚ Z2).E gen)
  refine ⟨(hZ 1 fun h => gen_ne_one h.symm).of_iso
    ((Pi.eval (fun _ : Z2 => FGModuleCat.{0} ℚ) 1).mapIso e), fun h => ?_⟩
  apply E_not_isZero (k := ℚ) gen
  rw [IsZero.iff_id_eq_zero]
  funext x
  by_cases hx : x = gen
  · subst hx
    exact (h.of_iso
      ((Pi.eval (fun _ : Z2 => FGModuleCat.{0} ℚ) gen).mapIso e).symm).eq_of_src _ _
  · exact E_hom_ext_ne hx _ _

/-- Where `Aut(𝟙) = ℚˣ` (bijectivity not proved here; `FGModuleCat ℚ` is no categorical group; `ι c`
acting on `𝟙 = ℚ` by the scalar `c`, for any such `ι`) the
`ℚ`-linear hull of `FGModuleCat ℚ` holds an object that does not vanish at the unit: the
dual-space functor, on which `c` acts by `c`. A hull whose scalars ignored `ι` (the trivial
action for every `ι`) would force `𝟙 = 2 • 𝟙` on each value and hold only objects zero there.
Catalogue: qt-con-k-linear-hull-of-an-abstract-braided-g-crossed-category. -/
theorem linearHull_regime_nonzero (ι : ℚˣ →* Aut (𝟙_ (FGModuleCat.{0} ℚ)))
    (hι : ∀ c : ℚˣ, (ι c).hom = (c : ℚ) • 𝟙 _) :
    ∃ F : (FGModuleCat.{0} ℚ)ᵒᵖ ⥤ FGModuleCat.{0} ℚ,
      linearHullProperty ℚ (FGModuleCat.{0} ℚ) ι F ∧ ¬ IsZero (F.obj (op (𝟙_ _))) := by
  have hs (X : FGModuleCat.{0} ℚ) (c : ℚˣ) :
      scalarAut ℚ (FGModuleCat.{0} ℚ) ι X c = (c : ℚ) • 𝟙 X := by
    change (ρ_ X).inv ≫ X ◁ (ι c).hom ≫ (ρ_ X).hom = _
    rw [hι, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Iso.inv_hom_id]
  refine ⟨dualFunctor, fun X c => ?_, fun h => ?_⟩
  · rw [hs]
    refine FGModuleCat.hom_ext
      (LinearMap.ext fun (φ : Module.Dual ℚ X) => LinearMap.ext fun v => ?_)
    change φ ((c : ℚ) • v) = (c : ℚ) • φ v
    exact map_smul φ _ v
  · have hz := (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).map_isZero h
    have hsub : Subsingleton (Module.Dual ℚ ℚ) := ModuleCat.isZero_iff_subsingleton.mp hz
    have h1 := congrArg (fun φ : Module.Dual ℚ ℚ => φ 1) (hsub.elim LinearMap.id 0)
    exact one_ne_zero h1

/-- The point `Discrete PUnit` lies outside DGNO's regime over `ℚ`: there is no identification
`ℚˣ ≃* Aut(𝟙)`, the unit of the point having one automorphism while `ℚˣ` has more than one
element. The degenerate hull rows at the point (`ι = 1`) are therefore outside the regime. -/
theorem degenerate_regime_excluded : IsEmpty (ℚˣ ≃* Aut (𝟙_ (Discrete PUnit.{1}))) := by
  refine ⟨fun e => ?_⟩
  have hA : Subsingleton (Aut (𝟙_ (Discrete PUnit.{1}))) :=
    ⟨fun a b => Iso.ext (Subsingleton.elim _ _)⟩
  have h := e.injective (hA.elim (e (-1)) (e 1))
  have h' := congrArg (fun u : ℚˣ => (u : ℚ)) h
  norm_num at h'

end CategoryTheory.CrossedBraidedEquivalenceSanity.TestRows

namespace CategoryTheory.CrossedBraidedEquivalenceSanity

open MonoidalCategory Limits

section Conjugation

variable {k : Type w} [Field k] {G : Type u₃} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [HasFiniteBiproducts C]

/-- `T_g` reflects zero objects, since `T_{g⁻¹} T_g ≅ T_1 ≅ 𝟭` and `T_{g⁻¹}` is
additive. -/
theorem isZero_of_isZero_action (E : BraidedGCrossedCategory k G C) (g : G) {X : C}
    (h : IsZero ((E.action.obj ⟨g⟩).obj X)) : IsZero X := by
  obtain ⟨_, _⟩ := E.isLinear g⁻¹
  have h' : IsZero ((E.action.obj ⟨g⁻¹⟩).obj ((E.action.obj ⟨g⟩).obj X)) :=
    (E.action.obj ⟨g⁻¹⟩).toFunctor.map_isZero h
  let e : E.action.obj ⟨g⁻¹⟩ ⊗ E.action.obj ⟨g⟩ ≅ 𝟙_ (LaxMonoidalFunctor C C) :=
    Functor.Monoidal.μIso E.action ⟨g⁻¹⟩ ⟨g⟩ ≪≫
      E.action.mapIso (Discrete.eqToIso (inv_mul_cancel g)) ≪≫
      (Functor.Monoidal.εIso E.action).symm
  have h1 : e.inv.hom.app X ≫ e.hom.hom.app X = 𝟙 X :=
    congrArg (fun f => f.hom.app X) e.inv_hom_id
  have h2 : e.inv.hom.app X = 0 := h'.eq_of_tgt _ _
  rw [IsZero.iff_id_eq_zero, ← h1, h2, zero_comp]

/-- **The action conjugates the degrees** (DGNO Definition 4.41(a), `g(C_h) ⊆ C_{ghg⁻¹}`): in
any braided `G`-crossed category a nonzero object `X` of degree `h` is carried by `T_g` to an
object whose only degree is `g h g⁻¹`. So the degree of `T_g(X)` is not `g⁻¹ h g`, nor `h`,
unless these agree with `g h g⁻¹`. Catalogue: qt-def-braided-g-crossed-category. -/
theorem component_action_iff (E : BraidedGCrossedCategory k G C) {g h a : G} {X : C}
    (hX : E.component h X) (hnz : ¬ IsZero X) :
    E.component a ((E.action.obj ⟨g⟩).obj X) ↔ a = g * h * g⁻¹ := by
  refine ⟨fun ha => ?_, fun ha => ha ▸ E.component_act hX⟩
  by_contra hne
  exact hnz (isZero_of_isZero_action E g ((IsZero.iff_id_eq_zero _).2
    (E.hom_eq_zero hne ha (E.component_act hX) (𝟙 _))))

end Conjugation

end CategoryTheory.CrossedBraidedEquivalenceSanity

namespace CategoryTheory.CrossedBraidedEquivalenceSanity.VecPerm

open MonoidalCategory Limits GroupGradedObj

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The symmetric group `S₃`, the smallest group that is not abelian. -/
abbrev S3 : Type := Equiv.Perm (Fin 3)

/-- The `3`-cycle `c = (0 1 2)` of `S₃`. -/
def cyc : S3 := finRotate 3

/-- The transposition `t = (0 1)` of `S₃`. -/
def tau : S3 := Equiv.swap 0 1

/-- In `S₃` the conjugates `c t c⁻¹ = (1 2)` and `c⁻¹ t c = (0 2)` of `t` differ. -/
theorem cyc_mul_tau_mul_inv :
    cyc * tau * cyc⁻¹ = Equiv.swap 1 2 ∧ cyc⁻¹ * tau * cyc = Equiv.swap 0 2 ∧
      cyc * tau * cyc⁻¹ ≠ cyc⁻¹ * tau * cyc := by
  decide

/-- `Vec_{S₃}` over `ℂ`: the finite-dimensional complex vector spaces graded by `S₃`, each a
vector space with its projections onto the homogeneous parts (`GroupGradedObj`). -/
abbrev VecS3 : Type 1 := GroupGradedObj S3 (FGModuleCat.{0} ℂ)

/-- **`Vec_{S₃}` as a braided `S₃`-crossed category** (DGNO Definition 4.41): the grading by
degree, the conjugation action `T_g(δ_h) = δ_{g h g⁻¹}` and the crossed braiding
`c_{X,Y} : X ⊗ Y ≅ T_g(Y) ⊗ X` the swap `x ⊗ y ↦ y ⊗ x`. The group is not abelian and the
action is not trivial. Catalogue: qt-def-braided-g-crossed-category. -/
noncomputable def vecS3Crossed : BraidedGCrossedCategory ℂ S3 VecS3 :=
  GroupGradedObj.crossed S3 (FGModuleCat.{0} ℂ) ℂ

/-- The simple object `δ_g` of `Vec_{S₃}`: the line `ℂ` placed in degree `g`. -/
abbrev line (g : S3) : VecS3 := single g (𝟙_ (FGModuleCat.{0} ℂ))

/-- The line `ℂ` is not a zero object. -/
theorem unit_not_isZero : ¬ IsZero (𝟙_ (FGModuleCat.{0} ℂ)) := fun h =>
  one_ne_zero (show (1 : ℂ) = 0 from congr($((IsZero.iff_id_eq_zero _).1 h).hom.hom (1 : ℂ)))

/-- `δ_g` is not a zero object. -/
theorem line_not_isZero (g : S3) : ¬ IsZero (line g) := fun h =>
  unit_not_isZero ((isZero_iff_obj _).1 h)

/-- An isomorphism `δ_a ⊗ δ_b ≅ δ_{a'} ⊗ δ_{b'}` forces `a b = a' b'`, both sides being
nonzero, of degrees `a b` and `a' b'`. -/
theorem mul_eq_mul_of_iso {a b a' b' : S3} (e : line a ⊗ line b ≅ line a' ⊗ line b') :
    a * b = a' * b' := by
  by_contra hne
  have h : 𝟙 (line a ⊗ line b) = 0 :=
    eq_zero_of_degree_of_ne hne (degree_tensor (degree_single a _) (degree_single b _))
      (degree_of_iso _ e.symm (degree_tensor (degree_single a' _) (degree_single b' _))) _
  exact unit_not_isZero (((isZero_iff_obj _).1 ((IsZero.iff_id_eq_zero _).2 h)).of_iso
    (λ_ (𝟙_ (FGModuleCat.{0} ℂ))).symm)

/-- Non-degeneracy of `vecS3Crossed`: the grading is faithful, `δ_g` being a nonzero object of
degree `g`. Catalogue: qt-def-braided-g-crossed-category. -/
theorem vecS3Crossed_isFaithful : vecS3Crossed.toGroupGrading.IsFaithful := fun g =>
  ⟨line g, degree_single g _, line_not_isZero g⟩

/-- Values of the grading of `vecS3Crossed`: `δ_h` has degree `g` only for `g = h`.
Catalogue: qt-def-braided-g-crossed-category. -/
theorem vecS3Crossed_component_line (g h : S3) : vecS3Crossed.component g (line h) ↔ g = h := by
  refine ⟨fun hg => ?_, fun hg => hg ▸ degree_single g _⟩
  by_contra hne
  exact line_not_isZero h ((IsZero.iff_id_eq_zero _).2
    (eq_zero_of_degree_of_ne hne hg (degree_single h _) (𝟙 _)))

/-- Values of the action of `vecS3Crossed`: `T_g(δ_h) = δ_{g h g⁻¹}`, on the nose.
Catalogue: qt-def-braided-g-crossed-category. -/
theorem vecS3Crossed_action_line (g h : S3) :
    (vecS3Crossed.action.obj ⟨g⟩).obj (line h) = line (g * h * g⁻¹) :=
  conjObj_single g h _

/-- Values of the grading on the action of `vecS3Crossed`: `T_g(δ_h)` has degree `g h g⁻¹` and
no other. Catalogue: qt-def-braided-g-crossed-category. -/
theorem vecS3Crossed_component_action_line (g h a : S3) :
    vecS3Crossed.component a ((vecS3Crossed.action.obj ⟨g⟩).obj (line h)) ↔ a = g * h * g⁻¹ := by
  rw [vecS3Crossed_action_line, vecS3Crossed_component_line]

/-- **The conjugate `g h g⁻¹` against `g⁻¹ h g`**, on `Vec_{S₃}` with `c = (0 1 2)` and
`t = (0 1)`: `T_c(δ_t)`, of degree `c t c⁻¹ = (1 2)`, does not have degree `c⁻¹ t c = (0 2)`.
Catalogue: qt-def-braided-g-crossed-category. -/
theorem vecS3Crossed_action_cyc_tau_not_inv :
    ¬ vecS3Crossed.component (cyc⁻¹ * tau * cyc)
      ((vecS3Crossed.action.obj ⟨cyc⟩).obj (line tau)) := fun h =>
  cyc_mul_tau_mul_inv.2.2 ((vecS3Crossed_component_action_line _ _ _).1 h).symm

/-- The action of `vecS3Crossed` moves the degrees: `T_c(δ_t)` does not have the degree `t` of
`δ_t`, so `T_g(C_h) ⊆ C_h` fails here. Catalogue: qt-def-braided-g-crossed-category. -/
theorem vecS3Crossed_action_cyc_tau_not_self :
    ¬ vecS3Crossed.component tau ((vecS3Crossed.action.obj ⟨cyc⟩).obj (line tau)) := fun h =>
  absurd ((vecS3Crossed_component_action_line _ _ _).1 h) (by decide)

/-- The inclusion with the other conjugate, `T_g(C_h) ⊆ C_{g⁻¹hg}`, is false for the conjugation
action on `Vec_{S₃}`. Catalogue: qt-def-braided-g-crossed-category. -/
theorem vecS3Crossed_not_inv_mul_mul :
    ¬ ∀ (g h : S3) (X : VecS3), vecS3Crossed.component h X →
      vecS3Crossed.component (g⁻¹ * h * g) ((vecS3Crossed.action.obj ⟨g⟩).obj X) := fun H =>
  vecS3Crossed_action_cyc_tau_not_inv (H cyc tau (line tau) (degree_single tau _))

/-- A braided `G`-crossed category may have a non-abelian group, a faithful grading and an
action that moves the degrees: on `Vec_{S₃}` some `T_g` carries a nonzero object of degree `h`
out of degree `h`. Catalogue: qt-def-braided-g-crossed-category. -/
theorem braidedGCrossed_action_moves_degree :
    ∃ E : BraidedGCrossedCategory ℂ S3 VecS3, E.toGroupGrading.IsFaithful ∧
      ∃ (g h : S3) (X : VecS3), E.component h X ∧ ¬ IsZero X ∧
        ¬ E.component h ((E.action.obj ⟨g⟩).obj X) :=
  ⟨vecS3Crossed, vecS3Crossed_isFaithful, cyc, tau, line tau, degree_single tau _,
    line_not_isZero tau, vecS3Crossed_action_cyc_tau_not_self⟩

/-- Values of the crossed braiding of `vecS3Crossed`: for `X` of degree `g` the isomorphism
`c_{X,Y} : X ⊗ Y ≅ T_g(Y) ⊗ X` is the swap of the underlying vector spaces.
Catalogue: qt-def-braided-g-crossed-category. -/
theorem vecS3Crossed_braiding_val {g : S3} {X : VecS3} (hX : vecS3Crossed.component g X)
    (Y : VecS3) : (vecS3Crossed.braiding hX Y).hom.val = (β_ X.obj Y.obj).hom :=
  rfl

/-- A braided `G`-crossed category need not be braided: `Vec_{S₃}` is braided `S₃`-crossed and
has no braiding, as `δ_c ⊗ δ_t ≇ δ_t ⊗ δ_c` (degrees `c t ≠ t c`). Unlike in the examples with
trivial action, here the crossed braiding is not a braiding in disguise.
Catalogue: qt-def-braided-g-crossed-category. -/
theorem braidedGCrossed_not_braided :
    Nonempty (BraidedGCrossedCategory ℂ S3 VecS3) ∧ IsEmpty (BraidedCategory VecS3) :=
  ⟨⟨vecS3Crossed⟩, ⟨fun B => absurd
    (mul_eq_mul_of_iso (@BraidedCategory.braiding _ _ _ B (line cyc) (line tau))) (by decide)⟩⟩

/-- Non-example: `Vec_{S₃}` with its grading by degree and an action fixing every object up to
isomorphism (such as the trivial action `T_g = 𝟭`) is not braided `S₃`-crossed, as `T_c(δ_t)`
must have degree `c t c⁻¹ ≠ t`. Catalogue: qt-def-braided-g-crossed-category. -/
theorem vecS3_not_crossed_of_action_fixing :
    ¬ ∃ E : BraidedGCrossedCategory ℂ S3 VecS3, (∀ g X, E.component g X ↔ degree g X) ∧
      ∀ g X, Nonempty ((E.action.obj ⟨g⟩).obj X ≅ X) := by
  rintro ⟨E, hE, hT⟩
  obtain ⟨e⟩ := hT cyc (line tau)
  have h1 : E.component tau (line tau) := (hE _ _).2 (degree_single tau _)
  have h2 : E.component tau ((E.action.obj ⟨cyc⟩).obj (line tau)) :=
    (E.isClosedUnderIsomorphisms tau).of_iso e.symm h1
  exact absurd ((component_action_iff E h1 (line_not_isZero tau)).1 h2) (by decide)

/-- Non-example: no braided `S₃`-crossed structure on `Vec_{S₃}` with its grading by degree has
an action by the other conjugate, `T_g(δ_h) ≅ δ_{g⁻¹hg}`, as `T_c(δ_t)` must have degree
`c t c⁻¹ ≠ c⁻¹ t c`. Catalogue: qt-def-braided-g-crossed-category. -/
theorem vecS3_not_crossed_of_action_inv :
    ¬ ∃ E : BraidedGCrossedCategory ℂ S3 VecS3, (∀ g X, E.component g X ↔ degree g X) ∧
      ∀ g h, Nonempty ((E.action.obj ⟨g⟩).obj (line h) ≅ line (g⁻¹ * h * g)) := by
  rintro ⟨E, hE, hT⟩
  obtain ⟨e⟩ := hT cyc tau
  have h1 : E.component tau (line tau) := (hE _ _).2 (degree_single tau _)
  have h2 : E.component (cyc⁻¹ * tau * cyc) ((E.action.obj ⟨cyc⟩).obj (line tau)) :=
    (E.isClosedUnderIsomorphisms _).of_iso e.symm ((hE _ _).2 (degree_single _ _))
  exact cyc_mul_tau_mul_inv.2.2 ((component_action_iff E h1 (line_not_isZero tau)).1 h2).symm

end CategoryTheory.CrossedBraidedEquivalenceSanity.VecPerm
