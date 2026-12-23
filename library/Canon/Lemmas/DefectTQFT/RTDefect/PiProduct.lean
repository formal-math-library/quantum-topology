/-
The Deligne product of a finite family of linear monoidal categories.
-/
import Canon.Lemmas.CategoryTheory.MatMonoidal.Braided
import Canon.Lemmas.CategoryTheory.ConstMonoidal
import Canon.TensorCat.DeligneProduct
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Pi.Monoidal
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# The Deligne product of a family of categories

For a family `C i` of `k`-linear categories this file
constructs that product in the form of the constructed product of two categories
(`TensorCat.DeligneProduct`): the linear product has the families `(X i)` as objects and the
tensor products `⨂ᵢ Hom(X i, Y i)` as morphism spaces, and
`DefectTQFT.RTDefect.PiDeligne k C` is its
completion under finite direct sums.

* `DefectTQFT.RTDefect.PiLinearProduct k C`: the linear product,
  with its monoidal and braided structures
  taken factor by factor.
* `DefectTQFT.RTDefect.PiDeligne k C`: the Deligne product `⊠ᵢ C i`.
* `DefectTQFT.RTDefect.PiLinearProduct.pure`: the monoidal braided functor from the
  product category.
* `DefectTQFT.RTDefect.PiLinearProduct.place j`: the monoidal functor `X ↦ (…, 𝟙, X, 𝟙, …)` from the
  factor `j`.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe v u

namespace DefectTQFT.RTDefect

/-- An object of the linear product of a family of linear categories: a family `(X i)` with
`X i` an object of `C i`. -/
structure PiLinearProduct (k : Type v) {ι : Type} (C : ι → Type u) : Type u where
  /-- The members of the family. -/
  obj : ∀ i, C i

namespace PiLinearProduct

variable {k : Type v} [Field k] {ι : Type} {C : ι → Type u}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]

/-- The composition of tensors of morphisms, factor by factor. -/
noncomputable def compₗ (p q r : ∀ i, C i) :
    (⨂[k] i, (p i ⟶ q i)) →ₗ[k] (⨂[k] i, (q i ⟶ r i)) →ₗ[k] ⨂[k] i, (p i ⟶ r i) :=
  PiTensorProduct.map₂ fun i => Linear.comp (p i) (q i) (r i)

/-- Composition of two pure tensors is taken factor by factor. -/
theorem compₗ_tprod (p q r : ∀ i, C i) (f : ∀ i, p i ⟶ q i) (g : ∀ i, q i ⟶ r i) :
    compₗ p q r (PiTensorProduct.tprod k f) (PiTensorProduct.tprod k g) =
      PiTensorProduct.tprod k fun i => f i ≫ g i :=
  PiTensorProduct.map₂_tprod_tprod _ f g

/-- The linear product: morphisms from `(X i)` to `(Y i)` are the elements of
`⨂ᵢ Hom(X i, Y i)`, composed factor by factor. -/
noncomputable instance category : Category.{v} (PiLinearProduct k C) where
  Hom p q := ⨂[k] i, (p.obj i ⟶ q.obj i)
  id p := PiTensorProduct.tprod k fun i => 𝟙 (p.obj i)
  comp {p q r} s t := compₗ p.obj q.obj r.obj s t
  id_comp {p q} t := by
    induction t using PiTensorProduct.induction_on with
    | smul_tprod a g => simp [compₗ_tprod]
    | add x y hx hy => rw [map_add, hx, hy]
  comp_id {p q} s := by
    induction s using PiTensorProduct.induction_on with
    | smul_tprod a g => simp [compₗ_tprod]
    | add x y hx hy => rw [LinearMap.map_add₂, hx, hy]
  assoc {p q r t} a b c := by
    induction a using PiTensorProduct.induction_on with
    | add x y hx hy => simp only [LinearMap.map_add₂, hx, hy]
    | smul_tprod z f =>
      induction b using PiTensorProduct.induction_on with
      | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
      | smul_tprod z' g =>
        induction c using PiTensorProduct.induction_on with
        | add x y hx hy => simp only [map_add, hx, hy]
        | smul_tprod z'' h =>
          simp only [map_smul, LinearMap.smul_apply, compₗ_tprod, Category.assoc, smul_smul]
          congr 1
          ring

/-- The morphism spaces of the linear product, as abelian groups. -/
noncomputable instance preadditive : Preadditive (PiLinearProduct k C) where
  homGroup p q := inferInstanceAs (AddCommGroup (⨂[k] i, (p.obj i ⟶ q.obj i)))
  add_comp p q r s s' t := (compₗ p.obj q.obj r.obj).map_add₂ s s' t
  comp_add p q r s t t' := (compₗ p.obj q.obj r.obj s).map_add t t'

/-- The morphism spaces of the linear product, as vector spaces. -/
noncomputable instance linear : Linear k (PiLinearProduct k C) where
  homModule p q := inferInstanceAs (Module k (⨂[k] i, (p.obj i ⟶ q.obj i)))
  smul_comp p q r a s t := (compₗ p.obj q.obj r.obj).map_smul₂ a s t
  comp_smul p q r s a t := (compₗ p.obj q.obj r.obj s).map_smul a t

/-- The pure tensor `⊗ᵢ f i` of a family of morphisms. -/
noncomputable def homMk {p q : PiLinearProduct k C} (f : ∀ i, p.obj i ⟶ q.obj i) : p ⟶ q :=
  PiTensorProduct.tprod k f

/-- The identity of a family is the tensor of the identities. -/
theorem id_eq (p : PiLinearProduct k C) : 𝟙 p = homMk fun i => 𝟙 (p.obj i) :=
  rfl

/-- Composition of pure tensors is factorwise. -/
@[simp]
theorem homMk_comp_homMk {p q r : PiLinearProduct k C} (f : ∀ i, p.obj i ⟶ q.obj i)
    (g : ∀ i, q.obj i ⟶ r.obj i) : homMk f ≫ homMk g = homMk fun i => f i ≫ g i :=
  compₗ_tprod p.obj q.obj r.obj f g

/-- A property of morphisms stable under sums that holds for the multiples of pure tensors holds
for every morphism. -/
theorem hom_induction {p q : PiLinearProduct k C} {motive : (p ⟶ q) → Prop}
    (smul_homMk : ∀ (a : k) (f : ∀ i, p.obj i ⟶ q.obj i), motive (a • homMk f))
    (add : ∀ s t : p ⟶ q, motive s → motive t → motive (s + t)) (s : p ⟶ q) : motive s :=
  PiTensorProduct.induction_on s smul_homMk add

/-- The isomorphism given by a family of isomorphisms. -/
noncomputable def isoMk {p q : PiLinearProduct k C} (e : ∀ i, p.obj i ≅ q.obj i) : p ≅ q where
  hom := homMk fun i => (e i).hom
  inv := homMk fun i => (e i).inv
  hom_inv_id := by simp [id_eq]
  inv_hom_id := by simp [id_eq]

/-- The forward morphism of an isomorphism given by a family. -/
@[simp]
theorem isoMk_hom {p q : PiLinearProduct k C} (e : ∀ i, p.obj i ≅ q.obj i) :
    (isoMk e).hom = homMk fun i => (e i).hom :=
  rfl

/-- The backward morphism of an isomorphism given by a family. -/
@[simp]
theorem isoMk_inv {p q : PiLinearProduct k C} (e : ∀ i, p.obj i ≅ q.obj i) :
    (isoMk e).inv = homMk fun i => (e i).inv :=
  rfl

section Monoidal

variable [∀ i, MonoidalCategory (C i)] [∀ i, MonoidalPreadditive (C i)]
  [∀ i, MonoidalLinear k (C i)]

/-- The tensor product of families, factor by factor. -/
abbrev tensorObj (p q : PiLinearProduct k C) : PiLinearProduct k C :=
  ⟨fun i => p.obj i ⊗ q.obj i⟩

/-- The tensor product of morphisms of the linear product, as a bilinear map. -/
noncomputable def tensorHomₗ (p q p' q' : PiLinearProduct k C) :
    (p ⟶ q) →ₗ[k] (p' ⟶ q') →ₗ[k] (tensorObj p p' ⟶ tensorObj q q') :=
  PiTensorProduct.map₂ fun i => TensorCat.tensorHomₗ k (p.obj i) (q.obj i) (p'.obj i) (q'.obj i)

/-- The tensor product of two pure tensors is factorwise. -/
@[simp]
theorem tensorHomₗ_homMk {p q p' q' : PiLinearProduct k C} (f : ∀ i, p.obj i ⟶ q.obj i)
    (f' : ∀ i, p'.obj i ⟶ q'.obj i) :
    tensorHomₗ p q p' q' (homMk f) (homMk f') =
      homMk (p := tensorObj p p') (q := tensorObj q q') fun i => f i ⊗ₘ f' i :=
  PiTensorProduct.map₂_tprod_tprod _ f f'

/-- The factorwise tensor product, with factorwise associator and unitors. -/
noncomputable instance monoidalCategoryStruct :
    MonoidalCategoryStruct (PiLinearProduct k C) where
  tensorObj := tensorObj
  whiskerLeft p _ _ t := tensorHomₗ _ _ _ _ (𝟙 p) t
  whiskerRight s q := tensorHomₗ _ _ _ _ s (𝟙 q)
  tensorHom s t := tensorHomₗ _ _ _ _ s t
  tensorUnit := ⟨fun i => 𝟙_ (C i)⟩
  associator p q r := isoMk fun i => α_ (p.obj i) (q.obj i) (r.obj i)
  leftUnitor p := isoMk fun i => λ_ (p.obj i)
  rightUnitor p := isoMk fun i => ρ_ (p.obj i)

/-- The associator of the linear product is natural. -/
theorem associator_naturality {p₁ p₂ p₃ q₁ q₂ q₃ : PiLinearProduct k C} (s₁ : p₁ ⟶ q₁)
    (s₂ : p₂ ⟶ q₂) (s₃ : p₃ ⟶ q₃) :
    ((s₁ ⊗ₘ s₂) ⊗ₘ s₃) ≫ (α_ q₁ q₂ q₃).hom =
      (α_ p₁ p₂ p₃).hom ≫ (s₁ ⊗ₘ (s₂ ⊗ₘ s₃)) := by
  change tensorHomₗ _ _ _ _ (tensorHomₗ _ _ _ _ s₁ s₂) s₃ ≫ _ =
    _ ≫ tensorHomₗ _ _ _ _ s₁ (tensorHomₗ _ _ _ _ s₂ s₃)
  induction s₁ using hom_induction with
  | add s s' hs hs' =>
    simp only [map_add, LinearMap.add_apply, Preadditive.add_comp, Preadditive.comp_add, hs, hs']
  | smul_homMk a f =>
    induction s₂ using hom_induction with
    | add s s' hs hs' =>
      simp only [map_add, LinearMap.add_apply, Preadditive.add_comp, Preadditive.comp_add, hs,
        hs']
    | smul_homMk b g =>
      induction s₃ using hom_induction with
      | add s s' hs hs' =>
        simp only [map_add, Preadditive.add_comp, Preadditive.comp_add, hs, hs']
      | smul_homMk c h =>
        simp only [map_smul, LinearMap.smul_apply, Linear.smul_comp, Linear.comp_smul, smul_smul,
          tensorHomₗ_homMk]
        refine congrArg₂ (· • ·) (by ring) ?_
        exact (homMk_comp_homMk _ _).trans <| ((congrArg homMk
          (funext fun i => MonoidalCategory.associator_naturality (f i) (g i) (h i))).trans
            (homMk_comp_homMk _ _).symm)

/-- The tensor product of identities is the identity. -/
theorem id_tensorHom_id (p q : PiLinearProduct k C) :
    tensorHomₗ p p q q (𝟙 p) (𝟙 q) = 𝟙 (tensorObj p q) :=
  (tensorHomₗ_homMk _ _).trans
    (congrArg homMk (funext fun i => MonoidalCategory.id_tensorHom_id (p.obj i) (q.obj i)))

/-- The tensor product of composites is the composite of the tensor products. -/
theorem tensorHom_comp_tensorHom {p₁ q₁ r₁ p₂ q₂ r₂ : PiLinearProduct k C} (s₁ : p₁ ⟶ q₁)
    (s₂ : p₂ ⟶ q₂) (t₁ : q₁ ⟶ r₁) (t₂ : q₂ ⟶ r₂) :
    tensorHomₗ p₁ q₁ p₂ q₂ s₁ s₂ ≫ tensorHomₗ q₁ r₁ q₂ r₂ t₁ t₂ =
      tensorHomₗ p₁ r₁ p₂ r₂ (s₁ ≫ t₁) (s₂ ≫ t₂) := by
  induction s₁ using hom_induction with
  | add s s' hs hs' => simp only [map_add, LinearMap.add_apply, Preadditive.add_comp, hs, hs']
  | smul_homMk a f₁ =>
    induction s₂ using hom_induction with
    | add s s' hs hs' => simp only [map_add, Preadditive.add_comp, hs, hs']
    | smul_homMk b f₂ =>
      induction t₁ using hom_induction with
      | add s s' hs hs' =>
        simp only [map_add, LinearMap.add_apply, Preadditive.comp_add, hs, hs']
      | smul_homMk c g₁ =>
        induction t₂ using hom_induction with
        | add s s' hs hs' => simp only [map_add, Preadditive.comp_add, hs, hs']
        | smul_homMk d g₂ =>
          simp only [map_smul, LinearMap.smul_apply, Linear.smul_comp, Linear.comp_smul,
            smul_smul, tensorHomₗ_homMk, homMk_comp_homMk]
          exact congrArg₂ (· • ·) (by ring) (congrArg homMk (funext fun i =>
            MonoidalCategory.tensorHom_comp_tensorHom (f₁ i) (f₂ i) (g₁ i) (g₂ i)))

/-- The left unitor of the linear product is natural. -/
theorem leftUnitor_naturality {p q : PiLinearProduct k C} (s : p ⟶ q) :
    tensorHomₗ _ _ p q (𝟙 (𝟙_ (PiLinearProduct k C))) s ≫ (λ_ q).hom = (λ_ p).hom ≫ s := by
  induction s using hom_induction with
  | add s s' hs hs' => simp only [map_add, Preadditive.add_comp, Preadditive.comp_add, hs, hs']
  | smul_homMk a f =>
    rw [map_smul, Linear.smul_comp, Linear.comp_smul, id_eq, tensorHomₗ_homMk]
    refine congrArg (a • ·) ((homMk_comp_homMk _ _).trans
      ((congrArg homMk (funext fun i => ?_)).trans (homMk_comp_homMk _ _).symm))
    exact show (𝟙 (𝟙_ (C i)) ⊗ₘ f i) ≫ (λ_ (q.obj i)).hom = (λ_ (p.obj i)).hom ≫ f i by simp

/-- The right unitor of the linear product is natural. -/
theorem rightUnitor_naturality {p q : PiLinearProduct k C} (s : p ⟶ q) :
    tensorHomₗ p q _ _ s (𝟙 (𝟙_ (PiLinearProduct k C))) ≫ (ρ_ q).hom = (ρ_ p).hom ≫ s := by
  induction s using hom_induction with
  | add s s' hs hs' =>
    simp only [map_add, LinearMap.add_apply, Preadditive.add_comp, Preadditive.comp_add, hs, hs']
  | smul_homMk a f =>
    rw [map_smul, LinearMap.smul_apply, Linear.smul_comp, Linear.comp_smul, id_eq,
      tensorHomₗ_homMk]
    refine congrArg (a • ·) ((homMk_comp_homMk _ _).trans
      ((congrArg homMk (funext fun i => ?_)).trans (homMk_comp_homMk _ _).symm))
    exact show (f i ⊗ₘ 𝟙 (𝟙_ (C i))) ≫ (ρ_ (q.obj i)).hom = (ρ_ (p.obj i)).hom ≫ f i by simp

/-- The pentagon identity of the linear product. -/
theorem pentagon (p q r t : PiLinearProduct k C) :
    tensorHomₗ _ _ t t (α_ p q r).hom (𝟙 t) ≫ (α_ p (q ⊗ r) t).hom ≫
        tensorHomₗ p p _ _ (𝟙 p) (α_ q r t).hom =
      (α_ (p ⊗ q) r t).hom ≫ (α_ p q (r ⊗ t)).hom := by
  refine (congrArg₂ (fun a b => a ≫ (α_ p (q ⊗ r) t).hom ≫ b)
    (tensorHomₗ_homMk _ _) (tensorHomₗ_homMk _ _)).trans ?_
  refine (congrArg _ (homMk_comp_homMk _ _)).trans ((homMk_comp_homMk _ _).trans
    ((congrArg homMk (funext fun i => ?_)).trans (homMk_comp_homMk _ _).symm))
  exact show ((α_ (p.obj i) (q.obj i) (r.obj i)).hom ⊗ₘ 𝟙 (t.obj i)) ≫
      (α_ (p.obj i) (q.obj i ⊗ r.obj i) (t.obj i)).hom ≫
        (𝟙 (p.obj i) ⊗ₘ (α_ (q.obj i) (r.obj i) (t.obj i)).hom) =
    (α_ (p.obj i ⊗ q.obj i) (r.obj i) (t.obj i)).hom ≫
      (α_ (p.obj i) (q.obj i) (r.obj i ⊗ t.obj i)).hom by simp

/-- The triangle identity of the linear product. -/
theorem triangle (p q : PiLinearProduct k C) :
    (α_ p (𝟙_ (PiLinearProduct k C)) q).hom ≫ tensorHomₗ p p _ _ (𝟙 p) (λ_ q).hom =
      tensorHomₗ _ _ q q (ρ_ p).hom (𝟙 q) := by
  refine (congrArg _ (tensorHomₗ_homMk _ _)).trans
    (((homMk_comp_homMk _ _).trans (congrArg homMk (funext fun i => ?_))).trans
      (tensorHomₗ_homMk _ _).symm)
  exact show (α_ (p.obj i) (𝟙_ (C i)) (q.obj i)).hom ≫ (𝟙 (p.obj i) ⊗ₘ (λ_ (q.obj i)).hom) =
    (ρ_ (p.obj i)).hom ⊗ₘ 𝟙 (q.obj i) by simp

/-- The linear product is monoidal under the factorwise tensor product. -/
noncomputable instance monoidalCategory : MonoidalCategory (PiLinearProduct k C) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := id_tensorHom_id)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := tensorHom_comp_tensorHom)
    (associator_naturality := associator_naturality)
    (leftUnitor_naturality := leftUnitor_naturality)
    (rightUnitor_naturality := rightUnitor_naturality)
    (pentagon := pentagon)
    (triangle := triangle)

/-- The tensor product of the linear product is additive in each variable. -/
instance monoidalPreadditive : MonoidalPreadditive (PiLinearProduct k C) where
  whiskerLeft_zero {p q r} := (tensorHomₗ p p q r (𝟙 p)).map_zero
  zero_whiskerRight {p q r} := LinearMap.map_zero₂ (tensorHomₗ q r p p) (𝟙 p)
  whiskerLeft_add {p q r} s t := (tensorHomₗ p p q r (𝟙 p)).map_add s t
  add_whiskerRight {p q r} s t := (tensorHomₗ q r p p).map_add₂ s t (𝟙 p)

/-- The tensor product of the linear product is linear in each variable. -/
instance monoidalLinear : MonoidalLinear k (PiLinearProduct k C) where
  whiskerLeft_smul p {q r} a t := (tensorHomₗ p p q r (𝟙 p)).map_smul a t
  smul_whiskerRight a {p q} s r := (tensorHomₗ p q r r).map_smul₂ a s (𝟙 r)

/-- A family of morphisms gives its pure tensor. -/
noncomputable def pure : (∀ i, C i) ⥤ PiLinearProduct k C where
  obj p := ⟨p⟩
  map {p q} f := homMk (p := ⟨p⟩) (q := ⟨q⟩) f
  map_comp f g := (homMk_comp_homMk f g).symm

/-- The functor of pure tensors is monoidal, with identities as structure morphisms. -/
noncomputable instance pureMonoidal : (pure (k := k) (C := C)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun {p q} f r => by
        simp only [Iso.refl_hom]
        erw [Category.comp_id, Category.id_comp]
        exact tensorHomₗ_homMk _ _ |>.trans (congrArg homMk (funext fun i => by
          exact MonoidalCategory.tensorHom_id (f i) (r i)))
      μIso_hom_natural_right := fun {p q} r f => by
        simp only [Iso.refl_hom]
        erw [Category.comp_id, Category.id_comp]
        exact tensorHomₗ_homMk _ _ |>.trans (congrArg homMk (funext fun i => by
          exact MonoidalCategory.id_tensorHom (r i) (f i)))
      associativity := fun p q r => by
        simp only [Iso.refl_hom]
        erw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id,
          Category.id_comp, Category.id_comp, Category.id_comp, Category.comp_id]
        rfl
      left_unitality := fun p => by
        simp only [Iso.refl_hom]
        erw [MonoidalCategory.id_whiskerRight, Category.id_comp, Category.id_comp]
        rfl
      right_unitality := fun p => by
        simp only [Iso.refl_hom]
        erw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp]
        rfl }

section Braided

variable [∀ i, BraidedCategory (C i)]

/-- The braiding of the linear product is natural. -/
theorem braiding_naturality {p q p' q' : PiLinearProduct k C} (s : p ⟶ q) (t : p' ⟶ q') :
    tensorHomₗ _ _ _ _ s t ≫ (isoMk (p := q ⊗ q') (q := q' ⊗ q) fun i =>
      β_ (q.obj i) (q'.obj i)).hom =
      (isoMk (p := p ⊗ p') (q := p' ⊗ p) fun i => β_ (p.obj i) (p'.obj i)).hom ≫
        tensorHomₗ _ _ _ _ t s := by
  induction s using hom_induction with
  | add s s' hs hs' =>
    simp only [map_add, LinearMap.add_apply, Preadditive.add_comp, Preadditive.comp_add, hs, hs']
  | smul_homMk a f =>
    induction t using hom_induction with
    | add t t' ht ht' =>
      simp only [map_add, LinearMap.add_apply, Preadditive.add_comp, Preadditive.comp_add, ht,
        ht']
    | smul_homMk b g =>
      simp only [map_smul, LinearMap.smul_apply, Linear.smul_comp, Linear.comp_smul, smul_smul,
        tensorHomₗ_homMk, isoMk_hom]
      refine congrArg₂ (· • ·) (by ring) ?_
      exact (homMk_comp_homMk _ _).trans <| ((congrArg homMk
        (funext fun i => BraidedCategory.braiding_naturality (f i) (g i))).trans
          (homMk_comp_homMk _ _).symm)

/-- The first hexagon identity of the linear product. -/
theorem hexagon_forward (p q r : PiLinearProduct k C) :
    (α_ p q r).hom ≫ (isoMk (p := p ⊗ (q ⊗ r)) (q := (q ⊗ r) ⊗ p)
        fun i => β_ (p.obj i) (q.obj i ⊗ r.obj i)).hom ≫ (α_ q r p).hom =
      tensorHomₗ _ _ r r (isoMk (p := p ⊗ q) (q := q ⊗ p) fun i => β_ (p.obj i) (q.obj i)).hom
          (𝟙 r) ≫ (α_ q p r).hom ≫
        tensorHomₗ q q _ _ (𝟙 q)
          (isoMk (p := p ⊗ r) (q := r ⊗ p) fun i => β_ (p.obj i) (r.obj i)).hom := by
  refine Eq.trans ?_ (congrArg₂ (fun a b => a ≫ (α_ q p r).hom ≫ b)
    (tensorHomₗ_homMk _ _) (tensorHomₗ_homMk _ _)).symm
  refine ((congrArg _ (homMk_comp_homMk _ _)).trans (homMk_comp_homMk _ _)).trans
    ((congrArg homMk (funext fun i => ?_)).trans
      ((congrArg _ (homMk_comp_homMk _ _)).trans (homMk_comp_homMk _ _)).symm)
  exact show (α_ (p.obj i) (q.obj i) (r.obj i)).hom ≫ (β_ (p.obj i) (q.obj i ⊗ r.obj i)).hom ≫
      (α_ (q.obj i) (r.obj i) (p.obj i)).hom =
    ((β_ (p.obj i) (q.obj i)).hom ⊗ₘ 𝟙 (r.obj i)) ≫ (α_ (q.obj i) (p.obj i) (r.obj i)).hom ≫
      (𝟙 (q.obj i) ⊗ₘ (β_ (p.obj i) (r.obj i)).hom) by simp

/-- The second hexagon identity of the linear product. -/
theorem hexagon_reverse (p q r : PiLinearProduct k C) :
    (α_ p q r).inv ≫ (isoMk (p := (p ⊗ q) ⊗ r) (q := r ⊗ (p ⊗ q))
        fun i => β_ (p.obj i ⊗ q.obj i) (r.obj i)).hom ≫ (α_ r p q).inv =
      tensorHomₗ p p _ _ (𝟙 p)
          (isoMk (p := q ⊗ r) (q := r ⊗ q) fun i => β_ (q.obj i) (r.obj i)).hom ≫
        (α_ p r q).inv ≫
        tensorHomₗ _ _ q q
          (isoMk (p := p ⊗ r) (q := r ⊗ p) fun i => β_ (p.obj i) (r.obj i)).hom (𝟙 q) := by
  refine Eq.trans ?_ (congrArg₂ (fun a b => a ≫ (α_ p r q).inv ≫ b)
    (tensorHomₗ_homMk _ _) (tensorHomₗ_homMk _ _)).symm
  refine ((congrArg _ (homMk_comp_homMk _ _)).trans (homMk_comp_homMk _ _)).trans
    ((congrArg homMk (funext fun i => ?_)).trans
      ((congrArg _ (homMk_comp_homMk _ _)).trans (homMk_comp_homMk _ _)).symm)
  exact show (α_ (p.obj i) (q.obj i) (r.obj i)).inv ≫ (β_ (p.obj i ⊗ q.obj i) (r.obj i)).hom ≫
      (α_ (r.obj i) (p.obj i) (q.obj i)).inv =
    (𝟙 (p.obj i) ⊗ₘ (β_ (q.obj i) (r.obj i)).hom) ≫ (α_ (p.obj i) (r.obj i) (q.obj i)).inv ≫
      ((β_ (p.obj i) (r.obj i)).hom ⊗ₘ 𝟙 (q.obj i)) by simp

/-- The linear product is braided by the tensor of the braidings of the factors. -/
noncomputable instance braidedCategory : BraidedCategory (PiLinearProduct k C) where
  braiding p q := isoMk fun i => β_ (p.obj i) (q.obj i)
  braiding_naturality_right p _ _ t := braiding_naturality (𝟙 p) t
  braiding_naturality_left s r := braiding_naturality s (𝟙 r)
  hexagon_forward := hexagon_forward
  hexagon_reverse := hexagon_reverse

end Braided

end Monoidal

end PiLinearProduct

/-- The completion of the linear product under finite direct sums: its objects are the finite
families of families `(X i)`, regarded as formal direct sums. -/
abbrev PiDeligne (k : Type v) [Field k] {ι : Type} (C : ι → Type u)
    [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)] : Type max 1 u :=
  Mat_ (PiLinearProduct k C)

namespace PiDeligne

variable {k : Type v} [Field k] {ι : Type} {C : ι → Type u}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, MonoidalPreadditive (C i)]
  [∀ i, MonoidalLinear k (C i)]

/-- The tensor product of the Deligne product of a family. -/
noncomputable instance monoidalCategory : MonoidalCategory (PiDeligne k C) :=
  Mat_.instMonoidalCategory_canon

/-- The braiding of the Deligne product of a family. -/
noncomputable instance braidedCategory [∀ i, BraidedCategory (C i)] :
    BraidedCategory (PiDeligne k C) :=
  Mat_.instBraidedCategory_canon

end PiDeligne

namespace PiLinearProduct

variable {ι : Type} [DecidableEq ι] {C : ι → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, MonoidalCategory (C i)]

/-- The insertion into `j` seen at `l`, by the answer to `j = l`: the identity, or the constant
functor at the unit. -/
def slotOf (j l : ι) : Decidable (j = l) → (C j ⥤ C l)
  | .isTrue h => h ▸ 𝟭 (C j)
  | .isFalse _ => (Functor.const (C j)).obj (𝟙_ (C l))

/-- The component at `l` of the insertion into the slot `j`: the identity when `l = j`, and the
constant functor at the unit otherwise. -/
def slot (j l : ι) : C j ⥤ C l :=
  slotOf j l inferInstance

/-- For either answer the insertion is monoidal. -/
@[instance_reducible]
def slotOfMonoidal (j l : ι) : ∀ d : Decidable (j = l), (slotOf (C := C) j l d).Monoidal
  | .isTrue h => by subst h; exact inferInstanceAs (𝟭 (C j)).Monoidal
  | .isFalse _ => Functor.constUnitMonoidalB (C j) (D := C l)

/-- The insertion into a slot is monoidal. -/
instance slotMonoidal (j l : ι) : (slot (C := C) j l).Monoidal :=
  slotOfMonoidal j l inferInstance

variable {k : Type v} [Field k] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)]

/-- The functor `X ↦ (…, 𝟙, X, 𝟙, …)` that puts an object of `C j` into the slot `j`. -/
noncomputable def place (j : ι) : C j ⥤ PiLinearProduct k C :=
  Functor.pi' (fun l => slot (C := C) j l) ⋙ pure

/-- Putting an object into a slot is monoidal. -/
noncomputable instance placeMonoidal (j : ι) : (place (k := k) (C := C) j).Monoidal :=
  inferInstanceAs (Functor.pi' (fun l => slot (C := C) j l) ⋙ pure).Monoidal

end PiLinearProduct

end DefectTQFT.RTDefect
