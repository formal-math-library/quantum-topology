import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Monoidal.Mon


universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

abbrev monadUnit {a : B} (p : a ⟶ a) [MonObj p] : 𝟙 a ⟶ p := MonObj.one

abbrev monadMul {a : B} (p : a ⟶ a) [MonObj p] : p ≫ p ⟶ p := MonObj.mul

structure MonadLMod (x : B) {a : B} (p : a ⟶ a) [MonObj p] where
  X : x ⟶ a
  actCod : X ≫ p ⟶ X
  actCod_one : (ρ_ X).inv ≫ X ◁ monadUnit p ≫ actCod = 𝟙 X
  actCod_assoc : X ◁ monadMul p ≫ actCod = (α_ X p p).inv ≫ actCod ▷ p ≫ actCod

structure MonadRMod {a : B} (p : a ⟶ a) [MonObj p] (x : B) where
  X : a ⟶ x
  actDom : p ≫ X ⟶ X
  one_actDom : (λ_ X).inv ≫ monadUnit p ▷ X ≫ actDom = 𝟙 X
  mul_actDom : monadMul p ▷ X ≫ actDom = (α_ p p X).hom ≫ p ◁ actDom ≫ actDom

/-- A *bimodule* over monads `p` on `a` and `q` on `b`: a 1-morphism `X : a ⟶ b` that `p` acts on
at the domain and `q` at the codomain, the two actions commuting. The single action of both monads
is `actDom ▷ q ≫ actCod`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.99
Convention: a bimodule is given by its two one-sided actions, which commute, in place of the one associative and unital action `ρ : Q ∘ M ∘ P ⇒ M`; the two forms determine each other, `ρ = actDom ▷ q ≫ actCod`, each one-sided action being `ρ` at the unit of the other monad. Composition is written in diagram order, so `p ≫ X` is `M ∘ P` and `X ≫ q` is `Q ∘ M`; any bicategory replaces the 2-category. -/
structure MonadBimod {a b : B} (p : a ⟶ a) [MonObj p] (q : b ⟶ b) [MonObj q]
    extends MonadRMod p b where
  actCod : X ≫ q ⟶ X
  actCod_one : (ρ_ X).inv ≫ X ◁ monadUnit q ≫ actCod = 𝟙 X
  actCod_assoc : X ◁ monadMul q ≫ actCod = (α_ X q q).inv ≫ actCod ▷ q ≫ actCod
  middle_assoc : actDom ▷ q ≫ actCod = (α_ p X q).hom ≫ p ◁ actCod ≫ actDom

@[reducible] def MonadBimod.toMonadLMod {a b : B} {p : a ⟶ a} [MonObj p] {q : b ⟶ b} [MonObj q]
    (M : MonadBimod p q) : MonadLMod a q where
  X := M.X
  actCod := M.actCod
  actCod_one := M.actCod_one
  actCod_assoc := M.actCod_assoc

namespace MonadLMod

variable {x a : B} {p : a ⟶ a} [MonObj p]

@[ext] structure Hom (M N : MonadLMod x p) where
  hom : M.X ⟶ N.X
  comm : M.actCod ≫ hom = hom ▷ p ≫ N.actCod := by cat_disch

attribute [reassoc] Hom.comm

attribute [local simp] Hom.comm Hom.comm_assoc

instance : Category (MonadLMod x p) where
  Hom := Hom
  id M := { hom := 𝟙 M.X }
  comp f g := { hom := f.hom ≫ g.hom }
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

theorem comp_actCod_one {e : B} (R : MonadLMod e p) {x : B} (f : x ⟶ e) :
    (ρ_ (f ≫ R.X)).inv ≫ (f ≫ R.X) ◁ monadUnit p ≫ (α_ f R.X p).hom ≫ f ◁ R.actCod =
      𝟙 (f ≫ R.X) := by
  calc _ = f ◁ ((ρ_ R.X).inv ≫ R.X ◁ monadUnit p ≫ R.actCod) := by bicategory
    _ = _ := by rw [R.actCod_one, whiskerLeft_id]

theorem comp_actCod_assoc {e : B} (R : MonadLMod e p) {x : B} (f : x ⟶ e) :
    (f ≫ R.X) ◁ monadMul p ≫ (α_ f R.X p).hom ≫ f ◁ R.actCod =
      (α_ (f ≫ R.X) p p).inv ≫ ((α_ f R.X p).hom ≫ f ◁ R.actCod) ▷ p ≫
        (α_ f R.X p).hom ≫ f ◁ R.actCod := by
  calc _ = (α_ f R.X (p ≫ p)).hom ≫ f ◁ (R.X ◁ monadMul p ≫ R.actCod) := by bicategory
    _ = _ := by rw [R.actCod_assoc]; bicategory

theorem whiskerRight_comm {e : B} (R : MonadLMod e p) {x : B} {f g : x ⟶ e} (θ : f ⟶ g) :
    ((α_ f R.X p).hom ≫ f ◁ R.actCod) ≫ θ ▷ R.X =
      (θ ▷ R.X) ▷ p ≫ (α_ g R.X p).hom ≫ g ◁ R.actCod := by
  rw [Category.assoc, whisker_exchange]
  simp only [whiskerRight_comp, Category.assoc, Iso.hom_inv_id_assoc]

@[simps] def compFunctor {e : B} (R : MonadLMod e p) (x : B) : (x ⟶ e) ⥤ MonadLMod x p where
  obj f :=
    { X := f ≫ R.X
      actCod := (α_ f R.X p).hom ≫ f ◁ R.actCod
      actCod_one := R.comp_actCod_one f
      actCod_assoc := R.comp_actCod_assoc f }
  map θ := { hom := θ ▷ R.X, comm := R.whiskerRight_comm θ }
  map_id _ := Hom.ext (id_whiskerRight _ _)
  map_comp _ _ := Hom.ext (comp_whiskerRight _ _ _)

def IsEilenbergMoore {e : B} (R : MonadLMod e p) : Prop :=
  ∀ x : B, (R.compFunctor x).IsEquivalence

end MonadLMod

namespace MonadRMod

variable {x a : B} {p : a ⟶ a} [MonObj p]

@[ext] structure Hom (M N : MonadRMod p x) where
  hom : M.X ⟶ N.X
  comm : M.actDom ≫ hom = p ◁ hom ≫ N.actDom := by cat_disch

attribute [reassoc] Hom.comm

attribute [local simp] Hom.comm Hom.comm_assoc

instance : Category (MonadRMod p x) where
  Hom := Hom
  id M := { hom := 𝟙 M.X }
  comp f g := { hom := f.hom ≫ g.hom }
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

theorem comp_one_actDom {k : B} (L : MonadRMod p k) {x : B} (f : k ⟶ x) :
    (λ_ (L.X ≫ f)).inv ≫ monadUnit p ▷ (L.X ≫ f) ≫ (α_ p L.X f).inv ≫ L.actDom ▷ f =
      𝟙 (L.X ≫ f) := by
  calc _ = ((λ_ L.X).inv ≫ monadUnit p ▷ L.X ≫ L.actDom) ▷ f := by bicategory
    _ = _ := by rw [L.one_actDom, id_whiskerRight]

theorem comp_mul_actDom {k : B} (L : MonadRMod p k) {x : B} (f : k ⟶ x) :
    monadMul p ▷ (L.X ≫ f) ≫ (α_ p L.X f).inv ≫ L.actDom ▷ f =
      (α_ p p (L.X ≫ f)).hom ≫ p ◁ ((α_ p L.X f).inv ≫ L.actDom ▷ f) ≫
        (α_ p L.X f).inv ≫ L.actDom ▷ f := by
  calc _ = (α_ (p ≫ p) L.X f).inv ≫ (monadMul p ▷ L.X ≫ L.actDom) ▷ f := by bicategory
    _ = _ := by rw [L.mul_actDom]; bicategory

theorem whiskerLeft_comm {k : B} (L : MonadRMod p k) {x : B} {f g : k ⟶ x} (θ : f ⟶ g) :
    ((α_ p L.X f).inv ≫ L.actDom ▷ f) ≫ L.X ◁ θ =
      p ◁ L.X ◁ θ ≫ (α_ p L.X g).inv ≫ L.actDom ▷ g := by
  rw [Category.assoc, ← whisker_exchange]
  simp only [comp_whiskerLeft, Category.assoc, Iso.inv_hom_id_assoc]

@[simps] def compFunctor {k : B} (L : MonadRMod p k) (x : B) : (k ⟶ x) ⥤ MonadRMod p x where
  obj f :=
    { X := L.X ≫ f
      actDom := (α_ p L.X f).inv ≫ L.actDom ▷ f
      one_actDom := L.comp_one_actDom f
      mul_actDom := L.comp_mul_actDom f }
  map θ := { hom := L.X ◁ θ, comm := L.whiskerLeft_comm θ }
  map_id _ := Hom.ext (whiskerLeft_id _ _)
  map_comp _ _ := Hom.ext (whiskerLeft_comp _ _ _)

def IsKleisli {k : B} (L : MonadRMod p k) : Prop :=
  ∀ x : B, (L.compFunctor x).IsEquivalence

end MonadRMod

namespace MonadBimod

variable {a b : B} {p : a ⟶ a} [MonObj p] {q : b ⟶ b} [MonObj q]

@[ext] structure Hom (M N : MonadBimod p q) where
  hom : M.X ⟶ N.X
  commDom : M.actDom ≫ hom = p ◁ hom ≫ N.actDom := by cat_disch
  commCod : M.actCod ≫ hom = hom ▷ q ≫ N.actCod := by cat_disch

attribute [reassoc] Hom.commDom Hom.commCod

attribute [local simp] Hom.commDom Hom.commDom_assoc Hom.commCod Hom.commCod_assoc

instance : Category (MonadBimod p q) where
  Hom := Hom
  id M := { hom := 𝟙 M.X }
  comp f g := { hom := f.hom ≫ g.hom }
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

end MonadBimod

structure SeparabilitySection {a : B} (p : a ⟶ a) [MonObj p] where
  sec : p ⟶ p ≫ p
  sec_mul : sec ≫ monadMul p = 𝟙 p
  mul_sec_dom : monadMul p ≫ sec = p ◁ sec ≫ (α_ p p p).inv ≫ monadMul p ▷ p
  mul_sec_cod : monadMul p ≫ sec = sec ▷ p ≫ (α_ p p p).hom ≫ p ◁ monadMul p

variable {x y b : B} {p : b ⟶ b} [MonObj p]

def relIdem (Δ : SeparabilitySection p) (N : MonadLMod x p) (M : MonadRMod p y) :
    N.X ≫ M.X ⟶ N.X ≫ M.X :=
  N.X ◁ (λ_ M.X).inv ≫ N.X ◁ (monadUnit p ▷ M.X) ≫ N.X ◁ (Δ.sec ▷ M.X) ≫
    N.X ◁ (α_ p p M.X).hom ≫ (α_ N.X p (p ≫ M.X)).inv ≫ N.actCod ▷ (p ≫ M.X) ≫ N.X ◁ M.actDom

structure RelativeTensor (Δ : SeparabilitySection p) (N : MonadLMod x p) (M : MonadRMod p y) where
  X : x ⟶ y
  π : N.X ≫ M.X ⟶ X
  ι : X ⟶ N.X ≫ M.X
  ι_π : ι ≫ π = 𝟙 X
  π_ι : π ≫ ι = relIdem Δ N M

theorem RelativeTensor.relIdem_π {Δ : SeparabilitySection p} {N : MonadLMod x p}
    {M : MonadRMod p y} (T : RelativeTensor Δ N M) : relIdem Δ N M ≫ T.π = T.π := by
  rw [← T.π_ι, Category.assoc, T.ι_π, Category.comp_id]

theorem whiskerLeft_relIdem_actDom (Δ : SeparabilitySection p) {r : x ⟶ x} [MonObj r]
    {q : y ⟶ y} [MonObj q] (N : MonadBimod r p) (M : MonadBimod p q) :
    r ◁ relIdem Δ N.toMonadLMod M.toMonadRMod ≫ (α_ r N.X M.X).inv ≫ N.actDom ▷ M.X =
      (α_ r N.X M.X).inv ≫ N.actDom ▷ M.X ≫ relIdem Δ N.toMonadLMod M.toMonadRMod := by
  refine Eq.symm ?_
  calc _ = (α_ r N.X M.X).inv ≫ N.actDom ▷ M.X ≫
        N.X ◁ ((λ_ M.X).inv ≫ monadUnit p ▷ M.X ≫ Δ.sec ▷ M.X ≫ (α_ p p M.X).hom) ≫
        (α_ N.X p (p ≫ M.X)).inv ≫ N.actCod ▷ (p ≫ M.X) ≫ N.X ◁ M.actDom := by
        rw [relIdem]; simp only [whiskerLeft_comp, Category.assoc]
    _ = (α_ r N.X M.X).inv ≫
        (r ≫ N.X) ◁ ((λ_ M.X).inv ≫ monadUnit p ▷ M.X ≫ Δ.sec ▷ M.X ≫ (α_ p p M.X).hom) ≫
        N.actDom ▷ (p ≫ (p ≫ M.X)) ≫
        (α_ N.X p (p ≫ M.X)).inv ≫ N.actCod ▷ (p ≫ M.X) ≫ N.X ◁ M.actDom := by
        rw [whisker_exchange_assoc]
    _ = (α_ r N.X M.X).inv ≫
        (r ≫ N.X) ◁ ((λ_ M.X).inv ≫ monadUnit p ▷ M.X ≫ Δ.sec ▷ M.X ≫ (α_ p p M.X).hom) ≫
        (α_ (r ≫ N.X) p (p ≫ M.X)).inv ≫ (N.actDom ▷ p ≫ N.actCod) ▷ (p ≫ M.X) ≫
        N.X ◁ M.actDom := by bicategory
    _ = (α_ r N.X M.X).inv ≫
        (r ≫ N.X) ◁ ((λ_ M.X).inv ≫ monadUnit p ▷ M.X ≫ Δ.sec ▷ M.X ≫ (α_ p p M.X).hom) ≫
        (α_ (r ≫ N.X) p (p ≫ M.X)).inv ≫
        ((α_ r N.X p).hom ≫ r ◁ N.actCod ≫ N.actDom) ▷ (p ≫ M.X) ≫
        N.X ◁ M.actDom := by rw [N.middle_assoc]
    _ = r ◁ (N.X ◁ ((λ_ M.X).inv ≫ monadUnit p ▷ M.X ≫ Δ.sec ▷ M.X ≫ (α_ p p M.X).hom) ≫
        (α_ N.X p (p ≫ M.X)).inv ≫ N.actCod ▷ (p ≫ M.X)) ≫ (α_ r N.X (p ≫ M.X)).inv ≫
        N.actDom ▷ (p ≫ M.X) ≫ N.X ◁ M.actDom := by bicategory
    _ = r ◁ (N.X ◁ ((λ_ M.X).inv ≫ monadUnit p ▷ M.X ≫ Δ.sec ▷ M.X ≫ (α_ p p M.X).hom) ≫
        (α_ N.X p (p ≫ M.X)).inv ≫ N.actCod ▷ (p ≫ M.X)) ≫ (α_ r N.X (p ≫ M.X)).inv ≫
        (r ≫ N.X) ◁ M.actDom ≫ N.actDom ▷ M.X := by
        rw [← whisker_exchange N.actDom M.actDom]
    _ = _ := by rw [relIdem]; bicategory

theorem relIdem_whiskerRight_actCod (Δ : SeparabilitySection p) {r : x ⟶ x} [MonObj r]
    {q : y ⟶ y} [MonObj q] (N : MonadBimod r p) (M : MonadBimod p q) :
    relIdem Δ N.toMonadLMod M.toMonadRMod ▷ q ≫ (α_ N.X M.X q).hom ≫ N.X ◁ M.actCod =
      (α_ N.X M.X q).hom ≫ N.X ◁ M.actCod ≫ relIdem Δ N.toMonadLMod M.toMonadRMod := by
  refine Eq.symm ?_
  calc _ = (α_ N.X M.X q).hom ≫ N.X ◁ (M.actCod ≫ (λ_ M.X).inv ≫ monadUnit p ▷ M.X ≫
        Δ.sec ▷ M.X ≫ (α_ p p M.X).hom) ≫
        (α_ N.X p (p ≫ M.X)).inv ≫ N.actCod ▷ (p ≫ M.X) ≫ N.X ◁ M.actDom := by
        rw [relIdem]; simp only [whiskerLeft_comp, Category.assoc]
    _ = (α_ N.X M.X q).hom ≫ N.X ◁ ((λ_ (M.X ≫ q)).inv ≫ monadUnit p ▷ (M.X ≫ q) ≫
        Δ.sec ▷ (M.X ≫ q) ≫ (α_ p p (M.X ≫ q)).hom ≫ p ◁ p ◁ M.actCod) ≫
        (α_ N.X p (p ≫ M.X)).inv ≫ N.actCod ▷ (p ≫ M.X) ≫ N.X ◁ M.actDom := by
        rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
          associator_naturality_right]
    _ = (α_ N.X M.X q).hom ≫ N.X ◁ ((λ_ (M.X ≫ q)).inv ≫ monadUnit p ▷ (M.X ≫ q) ≫
        Δ.sec ▷ (M.X ≫ q) ≫ (α_ p p (M.X ≫ q)).hom) ≫ (α_ N.X p (p ≫ (M.X ≫ q))).inv ≫
        (N.X ≫ p) ◁ (p ◁ M.actCod) ≫ N.actCod ▷ (p ≫ M.X) ≫ N.X ◁ M.actDom := by
        bicategory
    _ = (α_ N.X M.X q).hom ≫ N.X ◁ ((λ_ (M.X ≫ q)).inv ≫ monadUnit p ▷ (M.X ≫ q) ≫
        Δ.sec ▷ (M.X ≫ q) ≫ (α_ p p (M.X ≫ q)).hom) ≫ (α_ N.X p (p ≫ (M.X ≫ q))).inv ≫
        N.actCod ▷ (p ≫ (M.X ≫ q)) ≫ N.X ◁ (p ◁ M.actCod) ≫ N.X ◁ M.actDom := by
        rw [whisker_exchange_assoc]
    _ = (α_ N.X M.X q).hom ≫ N.X ◁ ((λ_ (M.X ≫ q)).inv ≫ monadUnit p ▷ (M.X ≫ q) ≫
        Δ.sec ▷ (M.X ≫ q) ≫ (α_ p p (M.X ≫ q)).hom) ≫ (α_ N.X p (p ≫ (M.X ≫ q))).inv ≫
        N.actCod ▷ (p ≫ (M.X ≫ q)) ≫
        N.X ◁ ((α_ p M.X q).inv ≫ (α_ p M.X q).hom ≫ p ◁ M.actCod ≫ M.actDom) := by
        bicategory
    _ = (α_ N.X M.X q).hom ≫ N.X ◁ ((λ_ (M.X ≫ q)).inv ≫ monadUnit p ▷ (M.X ≫ q) ≫
        Δ.sec ▷ (M.X ≫ q) ≫ (α_ p p (M.X ≫ q)).hom) ≫ (α_ N.X p (p ≫ (M.X ≫ q))).inv ≫
        N.actCod ▷ (p ≫ (M.X ≫ q)) ≫
        N.X ◁ ((α_ p M.X q).inv ≫ M.actDom ▷ q ≫ M.actCod) := by
        rw [← M.middle_assoc]
    _ = _ := by rw [relIdem]; bicategory

theorem RelativeTensor.one_actDom {Δ : SeparabilitySection p} {r : x ⟶ x} [MonObj r]
    {q : y ⟶ y} [MonObj q] {N : MonadBimod r p} {M : MonadBimod p q}
    (T : RelativeTensor Δ N.toMonadLMod M.toMonadRMod) :
    (λ_ T.X).inv ≫ monadUnit r ▷ T.X ≫
        r ◁ T.ι ≫ (α_ r N.X M.X).inv ≫ N.actDom ▷ M.X ≫ T.π = 𝟙 T.X := by
  calc _ = T.ι ≫ (((λ_ N.X).inv ≫ monadUnit r ▷ N.X ≫ N.actDom) ▷ M.X) ≫ T.π := by
        rw [← whisker_exchange_assoc]; bicategory
    _ = 𝟙 _ := by rw [N.one_actDom, id_whiskerRight, Category.id_comp, T.ι_π]

theorem RelativeTensor.mul_actDom {Δ : SeparabilitySection p} {r : x ⟶ x} [MonObj r]
    {q : y ⟶ y} [MonObj q] {N : MonadBimod r p} {M : MonadBimod p q}
    (T : RelativeTensor Δ N.toMonadLMod M.toMonadRMod) :
    monadMul r ▷ T.X ≫ r ◁ T.ι ≫ (α_ r N.X M.X).inv ≫ N.actDom ▷ M.X ≫ T.π =
      (α_ r r T.X).hom ≫ r ◁ (r ◁ T.ι ≫ (α_ r N.X M.X).inv ≫ N.actDom ▷ M.X ≫ T.π) ≫
        r ◁ T.ι ≫ (α_ r N.X M.X).inv ≫ N.actDom ▷ M.X ≫ T.π := by
  calc _ = (r ≫ r) ◁ T.ι ≫ (α_ r r (N.X ≫ M.X)).hom ≫ (α_ r r (N.X ≫ M.X)).inv ≫
        (α_ (r ≫ r) N.X M.X).inv ≫ (monadMul r ▷ N.X ≫ N.actDom) ▷ M.X ≫ T.π := by
        rw [← whisker_exchange_assoc]; bicategory
    _ = (r ≫ r) ◁ T.ι ≫ (α_ r r (N.X ≫ M.X)).hom ≫ (α_ r r (N.X ≫ M.X)).inv ≫
        (α_ (r ≫ r) N.X M.X).inv ≫
        ((α_ r r N.X).hom ≫ r ◁ N.actDom ≫ N.actDom) ▷ M.X ≫ T.π := by
        rw [N.mul_actDom]
    _ = (α_ r r T.X).hom ≫ r ◁ r ◁ T.ι ≫ r ◁ (α_ r N.X M.X).inv ≫
        r ◁ (N.actDom ▷ M.X) ≫ (α_ r N.X M.X).inv ≫ N.actDom ▷ M.X ≫ T.π := by
        bicategory
    _ = (α_ r r T.X).hom ≫ r ◁ r ◁ T.ι ≫ r ◁ (α_ r N.X M.X).inv ≫
        r ◁ (N.actDom ▷ M.X) ≫ (α_ r N.X M.X).inv ≫ N.actDom ▷ M.X ≫
        relIdem Δ N.toMonadLMod M.toMonadRMod ≫ T.π := by rw [T.relIdem_π]
    _ = (α_ r r T.X).hom ≫ r ◁ r ◁ T.ι ≫ r ◁ (α_ r N.X M.X).inv ≫
        r ◁ (N.actDom ▷ M.X) ≫ r ◁ relIdem Δ N.toMonadLMod M.toMonadRMod ≫
        (α_ r N.X M.X).inv ≫ N.actDom ▷ M.X ≫ T.π := by
        rw [reassoc_of% whiskerLeft_relIdem_actDom Δ N M]
    _ = _ := by rw [← T.π_ι]; simp only [whiskerLeft_comp, Category.assoc]

theorem RelativeTensor.actCod_one {Δ : SeparabilitySection p} {r : x ⟶ x} [MonObj r]
    {q : y ⟶ y} [MonObj q] {N : MonadBimod r p} {M : MonadBimod p q}
    (T : RelativeTensor Δ N.toMonadLMod M.toMonadRMod) :
    (ρ_ T.X).inv ≫ T.X ◁ monadUnit q ≫
        T.ι ▷ q ≫ (α_ N.X M.X q).hom ≫ N.X ◁ M.actCod ≫ T.π = 𝟙 T.X := by
  calc _ = T.ι ≫ N.X ◁ ((ρ_ M.X).inv ≫ M.X ◁ monadUnit q ≫ M.actCod) ≫ T.π := by
        rw [whisker_exchange_assoc]; bicategory
    _ = 𝟙 _ := by rw [M.actCod_one, whiskerLeft_id, Category.id_comp, T.ι_π]

theorem RelativeTensor.actCod_assoc {Δ : SeparabilitySection p} {r : x ⟶ x} [MonObj r]
    {q : y ⟶ y} [MonObj q] {N : MonadBimod r p} {M : MonadBimod p q}
    (T : RelativeTensor Δ N.toMonadLMod M.toMonadRMod) :
    T.X ◁ monadMul q ≫ T.ι ▷ q ≫ (α_ N.X M.X q).hom ≫ N.X ◁ M.actCod ≫ T.π =
      (α_ T.X q q).inv ≫ (T.ι ▷ q ≫ (α_ N.X M.X q).hom ≫ N.X ◁ M.actCod ≫ T.π) ▷ q ≫
        T.ι ▷ q ≫ (α_ N.X M.X q).hom ≫ N.X ◁ M.actCod ≫ T.π := by
  calc _ = T.ι ▷ (q ≫ q) ≫ (α_ N.X M.X (q ≫ q)).hom ≫
        N.X ◁ (M.X ◁ monadMul q ≫ M.actCod) ≫ T.π := by
        rw [whisker_exchange_assoc]; bicategory
    _ = T.ι ▷ (q ≫ q) ≫ (α_ N.X M.X (q ≫ q)).hom ≫
        N.X ◁ ((α_ M.X q q).inv ≫ M.actCod ▷ q ≫ M.actCod) ≫ T.π := by
        rw [M.actCod_assoc]
    _ = (α_ T.X q q).inv ≫ (T.ι ▷ q) ▷ q ≫ ((α_ N.X M.X q).hom ≫ N.X ◁ M.actCod) ▷ q ≫
        (α_ N.X M.X q).hom ≫ N.X ◁ M.actCod ≫ T.π := by bicategory
    _ = (α_ T.X q q).inv ≫ (T.ι ▷ q) ▷ q ≫ ((α_ N.X M.X q).hom ≫ N.X ◁ M.actCod) ▷ q ≫
        (α_ N.X M.X q).hom ≫ N.X ◁ M.actCod ≫ relIdem Δ N.toMonadLMod M.toMonadRMod ≫
        T.π := by rw [T.relIdem_π]
    _ = (α_ T.X q q).inv ≫ (T.ι ▷ q) ▷ q ≫ ((α_ N.X M.X q).hom ≫ N.X ◁ M.actCod) ▷ q ≫
        relIdem Δ N.toMonadLMod M.toMonadRMod ▷ q ≫
        (α_ N.X M.X q).hom ≫ N.X ◁ M.actCod ≫ T.π := by
        rw [reassoc_of% relIdem_whiskerRight_actCod Δ N M]
    _ = _ := by rw [← T.π_ι]; simp only [comp_whiskerRight, Category.assoc]

theorem RelativeTensor.middle_assoc {Δ : SeparabilitySection p} {r : x ⟶ x} [MonObj r]
    {q : y ⟶ y} [MonObj q] {N : MonadBimod r p} {M : MonadBimod p q}
    (T : RelativeTensor Δ N.toMonadLMod M.toMonadRMod) :
    (r ◁ T.ι ≫ (α_ r N.X M.X).inv ≫ N.actDom ▷ M.X ≫ T.π) ▷ q ≫
        T.ι ▷ q ≫ (α_ N.X M.X q).hom ≫ N.X ◁ M.actCod ≫ T.π =
      (α_ r T.X q).hom ≫ r ◁ (T.ι ▷ q ≫ (α_ N.X M.X q).hom ≫ N.X ◁ M.actCod ≫ T.π) ≫
        r ◁ T.ι ≫ (α_ r N.X M.X).inv ≫ N.actDom ▷ M.X ≫ T.π := by
  calc _ = (r ◁ T.ι) ▷ q ≫ ((α_ r N.X M.X).inv ≫ N.actDom ▷ M.X) ▷ q ≫
        relIdem Δ N.toMonadLMod M.toMonadRMod ▷ q ≫
        (α_ N.X M.X q).hom ≫ N.X ◁ M.actCod ≫ T.π := by
        rw [← T.π_ι]; simp only [comp_whiskerRight, Category.assoc]
    _ = (r ◁ T.ι) ▷ q ≫ ((α_ r N.X M.X).inv ≫ N.actDom ▷ M.X) ▷ q ≫
        (α_ N.X M.X q).hom ≫ N.X ◁ M.actCod ≫ relIdem Δ N.toMonadLMod M.toMonadRMod ≫
        T.π := by rw [reassoc_of% relIdem_whiskerRight_actCod Δ N M]
    _ = (r ◁ T.ι) ▷ q ≫ ((α_ r N.X M.X).inv ≫ N.actDom ▷ M.X) ▷ q ≫
        (α_ N.X M.X q).hom ≫ N.X ◁ M.actCod ≫ T.π := by rw [T.relIdem_π]
    _ = (r ◁ T.ι) ▷ q ≫ (α_ r (N.X ≫ M.X) q).hom ≫ r ◁ (α_ N.X M.X q).hom ≫
        (α_ r N.X (M.X ≫ q)).inv ≫ N.actDom ▷ (M.X ≫ q) ≫ N.X ◁ M.actCod ≫ T.π := by
        bicategory
    _ = (r ◁ T.ι) ▷ q ≫ (α_ r (N.X ≫ M.X) q).hom ≫ r ◁ (α_ N.X M.X q).hom ≫
        (α_ r N.X (M.X ≫ q)).inv ≫ (r ≫ N.X) ◁ M.actCod ≫ N.actDom ▷ M.X ≫ T.π := by
        rw [← whisker_exchange_assoc N.actDom M.actCod]
    _ = (α_ r T.X q).hom ≫ r ◁ (T.ι ▷ q) ≫ r ◁ ((α_ N.X M.X q).hom ≫ N.X ◁ M.actCod) ≫
        (α_ r N.X M.X).inv ≫ N.actDom ▷ M.X ≫ T.π := by bicategory
    _ = (α_ r T.X q).hom ≫ r ◁ (T.ι ▷ q) ≫ r ◁ ((α_ N.X M.X q).hom ≫ N.X ◁ M.actCod) ≫
        (α_ r N.X M.X).inv ≫ N.actDom ▷ M.X ≫ relIdem Δ N.toMonadLMod M.toMonadRMod ≫
        T.π := by rw [T.relIdem_π]
    _ = (α_ r T.X q).hom ≫ r ◁ (T.ι ▷ q) ≫ r ◁ ((α_ N.X M.X q).hom ≫ N.X ◁ M.actCod) ≫
        r ◁ relIdem Δ N.toMonadLMod M.toMonadRMod ≫
        (α_ r N.X M.X).inv ≫ N.actDom ▷ M.X ≫ T.π := by
        rw [reassoc_of% whiskerLeft_relIdem_actDom Δ N M]
    _ = _ := by rw [← T.π_ι]; simp only [whiskerLeft_comp, Category.assoc]

def RelativeTensor.bimod {Δ : SeparabilitySection p} {r : x ⟶ x} [MonObj r] {q : y ⟶ y}
    [MonObj q] {N : MonadBimod r p} {M : MonadBimod p q}
    (T : RelativeTensor Δ N.toMonadLMod M.toMonadRMod) : MonadBimod r q :=
  { X := T.X
    actDom := r ◁ T.ι ≫ (α_ r N.X M.X).inv ≫ N.actDom ▷ M.X ≫ T.π
    actCod := T.ι ▷ q ≫ (α_ N.X M.X q).hom ≫ N.X ◁ M.actCod ≫ T.π
    one_actDom := T.one_actDom
    mul_actDom := T.mul_actDom
    actCod_one := T.actCod_one
    actCod_assoc := T.actCod_assoc
    middle_assoc := T.middle_assoc }

/-- A *splitting* of a monad `p` on `a` through `b`: an adjunction `l ⊣ r` with `l : a ⟶ b` and an
isomorphism of monads `ψ : l ≫ r ≅ p`, where `l ≫ r` carries the monad of the adjunction: `ψ`
takes the unit of the adjunction to the unit of `p`, and the whiskered counit to the
multiplication. A monad is splitable when such data exist for some `b`, `l` and `r`.

Convention: a splitting is a choice of data, not the property that one exists, so `b`, `l` and `r` are parameters of its type; composition is written in diagram order, so `l ≫ r` is the source's `R ∘ L`.
See more: douglas-reutter-fusion-2-categories-4-manifolds p.99 -/
structure MonadSplitting {a b : B} (p : a ⟶ a) [MonObj p] (l : a ⟶ b) (r : b ⟶ a) where
  adj : Bicategory.Adjunction l r
  ψ : l ≫ r ≅ p
  unit_ψ : adj.unit ≫ ψ.hom = monadUnit p
  mul_ψ : (α_ l r (l ≫ r)).hom ≫ l ◁ (α_ r l r).inv ≫ l ◁ (adj.counit ▷ r) ≫ l ◁ (λ_ r).hom ≫
    ψ.hom = ψ.hom ▷ (l ≫ r) ≫ p ◁ ψ.hom ≫ monadMul p

namespace MonadSplitting

variable {a : B} {q : a ⟶ a} [MonObj q] {l : a ⟶ b} {r : b ⟶ a}

def IsEilenbergMoore (S : MonadSplitting q l r) : Prop :=
  ∃ (R : MonadLMod b q) (h : R.X = r), R.actCod = eqToHom (by rw [h]) ≫
    (r ◁ S.ψ.inv ≫ (α_ r l r).inv ≫ S.adj.counit ▷ r ≫ (λ_ r).hom) ≫ eqToHom h.symm ∧
    R.IsEilenbergMoore

def IsKleisli (S : MonadSplitting q l r) : Prop :=
  ∃ (L : MonadRMod q b) (h : L.X = l), L.actDom = eqToHom (by rw [h]) ≫
    (S.ψ.inv ▷ l ≫ (α_ l r l).hom ≫ l ◁ S.adj.counit ≫ (ρ_ l).hom) ≫ eqToHom h.symm ∧
    L.IsKleisli

end MonadSplitting

def IsMonadic {a : B} (r : b ⟶ a) : Prop :=
  ∃ (l : a ⟶ b) (q : a ⟶ a) (_ : MonObj q) (S : MonadSplitting q l r), S.IsEilenbergMoore

def IsSeparableMonadic {a : B} (r : b ⟶ a) : Prop :=
  ∃ (l : a ⟶ b) (q : a ⟶ a) (_ : MonObj q) (S : MonadSplitting q l r),
    S.IsEilenbergMoore ∧ Nonempty (SeparabilitySection q)

def IsBimoduleTrivial {a : B} (q : a ⟶ a) [MonObj q] : Prop :=
  ∃ (Δ : SeparabilitySection q) (b : B) (N : MonadRMod q b) (M : MonadLMod b q)
    (T : RelativeTensor Δ M N) (φ : N.X ≫ M.X ≅ q), Nonempty (T.X ≅ 𝟙 b) ∧
    (α_ q N.X M.X).inv ≫ N.actDom ▷ M.X ≫ φ.hom = q ◁ φ.hom ≫ monadMul q ∧
    (α_ N.X M.X q).hom ≫ N.X ◁ M.actCod ≫ φ.hom = φ.hom ▷ q ≫ monadMul q

end CategoryTheory.Bicategory
