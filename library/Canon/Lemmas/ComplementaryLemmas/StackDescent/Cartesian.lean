/-
Cartesian functors between categories over a base.
-/
import Canon.CategoryTheory.FiberedCategory.Stack.Descent.Restriction

/-!
# Cartesian functors

Let `p : 𝒳 ⥤ 𝒮` be a functor and `𝒜` a category over `𝒮`.  This file handles the cartesian functors
from `𝒜` to `p`, those which send every arrow to a cartesian one, through their underlying functors
to `𝒳` and natural transformations.

## Main definitions

* `ComplementaryLemmas.StackDescent.functor`, `natTrans`: the underlying functor and transformation.
* `ComplementaryLemmas.StackDescent.ofUnique`: a cartesian functor from objects and a law which picks the
  arrows between them.

## Main results

* `ComplementaryLemmas.StackDescent.app_eq_of_app_eq`: the component of a morphism of cartesian functors at
  the source of an arrow is determined by that at its target.
* `ComplementaryLemmas.StackDescent.exists_hom`: a morphism of cartesian functors from its components.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Functor

namespace ComplementaryLemmas.StackDescent

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳] {p : 𝒳 ⥤ 𝒮}
  {𝒜 : BasedCategory.{v₃, u₃} 𝒮}

/-- The underlying functor of a cartesian functor. -/
def functor (σ : (cartesianFunctors 𝒜 p).FullSubcategory) : 𝒜.obj ⥤ 𝒳 :=
  σ.obj.toFunctor

/-- A strongly cartesian arrow is so over every arrow over which it lies. -/
theorem isStronglyCartesian_of_isHomLift {a b : 𝒳} {φ : a ⟶ b} {R S R' S' : 𝒮} {f : R ⟶ S}
    {f' : R' ⟶ S'} (h : p.IsStronglyCartesian f φ) (hf : p.IsHomLift f' φ) :
    p.IsStronglyCartesian f' φ := by
  have := h.toIsHomLift
  subst_hom_lift p f φ
  subst_hom_lift p f' φ
  exact h

/-- A cartesian functor sends an arrow to a cartesian arrow over its image in the base. -/
theorem isStronglyCartesian_map (σ : (cartesianFunctors 𝒜 p).FullSubcategory) {Y Z : 𝒜.obj}
    (φ : Y ⟶ Z) : p.IsStronglyCartesian (𝒜.p.map φ) ((functor σ).map φ) :=
  isStronglyCartesian_of_isHomLift (σ.property φ)
    (BasedFunctor.preserves_isHomLift σ.obj (𝒜.p.map φ) φ)

/-- The value of a cartesian functor lies over the image of the object in the base. -/
theorem obj_functor (σ : (cartesianFunctors 𝒜 p).FullSubcategory) (Y : 𝒜.obj) :
    p.obj ((functor σ).obj Y) = 𝒜.p.obj Y :=
  σ.obj.w_obj Y

/-- A cartesian functor from objects and a law which picks the arrows between them. -/
noncomputable def ofUnique (A : 𝒜.obj → 𝒳) (P : ∀ {Y Z : 𝒜.obj}, (Y ⟶ Z) → (A Y ⟶ A Z) → Prop)
    (h : ∀ {Y Z : 𝒜.obj} (φ : Y ⟶ Z), ∃! m, P φ m) (h_id : ∀ Y, P (𝟙 Y) (𝟙 (A Y)))
    (h_comp : ∀ {Y Z W : 𝒜.obj} (φ : Y ⟶ Z) (ψ : Z ⟶ W) {m n},
      P φ m → P ψ n → P (φ ≫ ψ) (m ≫ n))
    (hP : ∀ {Y Z : 𝒜.obj} (φ : Y ⟶ Z) {m}, P φ m → p.IsStronglyCartesian (𝒜.p.map φ) m) :
    (cartesianFunctors 𝒜 p).FullSubcategory where
  obj :=
    { obj := A
      map φ := (h φ).choose
      map_id Y := ((h (𝟙 Y)).choose_spec.2 _ (h_id Y)).symm
      map_comp φ ψ := ((h (φ ≫ ψ)).choose_spec.2 _
        (h_comp φ ψ (h φ).choose_spec.1 (h ψ).choose_spec.1)).symm
      w := CategoryTheory.Functor.ext
        (fun Y => have := hP _ (h_id Y); IsHomLift.domain_eq p (𝒜.p.map (𝟙 Y)) (𝟙 (A Y)))
        fun _ _ φ => have := hP φ (h φ).choose_spec.1
          IsHomLift.fac' p (𝒜.p.map φ) (h φ).choose }
  property _ _ φ := isStronglyCartesian_of_isHomLift (hP φ (h φ).choose_spec.1)
    (IsHomLift.map p (h φ).choose)

/-- The arrows of `ofUnique` are picked by the law. -/
theorem map_ofUnique (A : 𝒜.obj → 𝒳) (P : ∀ {Y Z : 𝒜.obj}, (Y ⟶ Z) → (A Y ⟶ A Z) → Prop)
    (h h_id h_comp hP) {Y Z : 𝒜.obj} (φ : Y ⟶ Z) :
    P φ ((functor (ofUnique (p := p) A P h h_id h_comp hP)).map φ) :=
  (h φ).choose_spec.1

variable {σ τ : (cartesianFunctors 𝒜 p).FullSubcategory}

/-- The underlying natural transformation of a morphism of cartesian functors. -/
def natTrans (α : σ ⟶ τ) : functor σ ⟶ functor τ :=
  α.hom.toNatTrans

/-- The components of a morphism of cartesian functors lie over identities. -/
theorem isHomLift_natTrans (α : σ ⟶ τ) (Y : 𝒜.obj) :
    p.IsHomLift (𝟙 (𝒜.p.obj Y)) ((natTrans α).app Y) :=
  α.hom.isHomLift' Y

/-- Morphisms of cartesian functors with the same components are equal. -/
theorem hom_ext_app {α β : σ ⟶ τ} (h : ∀ Y, (natTrans α).app Y = (natTrans β).app Y) : α = β :=
  ObjectProperty.hom_ext _ (BasedNatTrans.ext _ _ (NatTrans.ext (funext h)))

/-- The component of a morphism at the source of an arrow is determined by that at its target. -/
theorem app_eq_of_app_eq {α β : σ ⟶ τ} {Y Z : 𝒜.obj} (e : Y ⟶ Z)
    (h : (natTrans α).app Z = (natTrans β).app Z) : (natTrans α).app Y = (natTrans β).app Y := by
  have := isStronglyCartesian_map τ e
  have := isHomLift_natTrans α Y
  have := isHomLift_natTrans β Y
  refine IsStronglyCartesian.ext p (𝒜.p.map e) ((functor τ).map e) (𝟙 (𝒜.p.obj Y)) ?_
  rw [← (natTrans α).naturality, ← (natTrans β).naturality, h]

/-- A morphism of cartesian functors from components which lie over the identities and agree, after
some arrow out of every object, with arrows that are compatible with composition. -/
theorem exists_hom (n : ∀ Y, (functor σ).obj Y ⟶ (functor τ).obj Y)
    (hn : ∀ Y, p.IsHomLift (𝟙 (𝒜.p.obj Y)) (n Y))
    (h : ∀ {Y Z : 𝒜.obj} (φ : Y ⟶ Z), ∃ (W : 𝒜.obj) (e : Z ⟶ W),
      (functor σ).map φ ≫ n Z ≫ (functor τ).map e = n Y ≫ (functor τ).map (φ ≫ e)) :
    ∃ α : σ ⟶ τ, ∀ Y, (natTrans α).app Y = n Y := by
  refine ⟨⟨⟨⟨n, fun Y Z φ => ?_⟩, hn⟩⟩, fun _ => rfl⟩
  obtain ⟨W, e, he⟩ := h φ
  have := isStronglyCartesian_map τ e
  have := isStronglyCartesian_map τ φ
  have := isStronglyCartesian_map σ φ
  have := hn Y
  have := hn Z
  have h₁ : (functor σ).map φ ≫ n Z = n Y ≫ (functor τ).map φ := by
    refine IsStronglyCartesian.ext p (𝒜.p.map e) ((functor τ).map e) (𝒜.p.map φ) ?_
    rw [Category.assoc, he, (functor τ).map_comp, Category.assoc]
  exact h₁

/-- A morphism over the identity restricts along an arrow. -/
theorem exists_restrict {Y Z : 𝒜.obj} (e : Y ⟶ Z) {u : (functor σ).obj Z ⟶ (functor τ).obj Z}
    (hu : p.IsHomLift (𝟙 (𝒜.p.obj Z)) u) :
    ∃ n : (functor σ).obj Y ⟶ (functor τ).obj Y, p.IsHomLift (𝟙 (𝒜.p.obj Y)) n ∧
      n ≫ (functor τ).map e = (functor σ).map e ≫ u := by
  have := isStronglyCartesian_map σ e
  have := isStronglyCartesian_map τ e
  obtain ⟨n, ⟨hn, hn'⟩, -⟩ := IsStronglyCartesian.universal_property p (𝒜.p.map e)
    ((functor τ).map e) (𝟙 _) (𝒜.p.map e) (Category.id_comp _).symm ((functor σ).map e ≫ u)
  exact ⟨n, hn, hn'⟩

end ComplementaryLemmas.StackDescent
