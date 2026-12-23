/-
The product of the ribbon categories of finitely many regions.
-/
import Canon.TensorCat.AdditiveCompletion
import Canon.TensorCat.DeligneProduct
import Canon.TensorCat.LinearRibbonCat
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# The product of the categories of the regions around a defect

Each region of a theory with surface defects carries a ribbon category.  Where several regions
meet, the labels are objects and morphisms of the product of their categories.

## Main definitions

* `FurtherTheory.RTDefect.familyCategory k hθ S`: the linear product of the categories of the
  regions in `S`, whose objects are the families of objects.
* `FurtherTheory.RTDefect.regionCategory k hθ S`: its completion under finite direct sums.
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped TensorProduct

noncomputable section

universe w v u

namespace FurtherTheory.RTDefect

/-- The objects of the `k`-linear product of a family of `k`-linear categories: the families
`(X i)` with `X i` an object of `C i`. -/
def FamilyProduct (_k : Type v) {J : Type w} (C : J → Type u) : Type max w u :=
  ∀ i, C i

namespace FamilyProduct

/-- A family as an object of the linear product. -/
abbrev mk {k : Type v} {J : Type w} {C : J → Type u} (p : ∀ i, C i) : FamilyProduct k C :=
  p

/-- The member of a family at `i`. -/
abbrev obj {k : Type v} {J : Type w} {C : J → Type u} (p : FamilyProduct k C) (i : J) : C i :=
  p i

variable {k : Type v} [Field k] {J : Type w} {C : J → Type u}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]

/-- The composition of tensors of morphisms, factor by factor. -/
def compₗ (p q r : ∀ i, C i) :
    (⨂[k] i, (p i ⟶ q i)) →ₗ[k] (⨂[k] i, (q i ⟶ r i)) →ₗ[k] ⨂[k] i, (p i ⟶ r i) :=
  PiTensorProduct.map₂ fun i => Linear.comp (p i) (q i) (r i)

/-- Composition of two pure tensors is taken factor by factor. -/
theorem compₗ_tprod (p q r : ∀ i, C i) (f : ∀ i, p i ⟶ q i) (g : ∀ i, q i ⟶ r i) :
    compₗ p q r (PiTensorProduct.tprod k f) (PiTensorProduct.tprod k g) =
      PiTensorProduct.tprod k fun i => f i ≫ g i :=
  PiTensorProduct.map₂_tprod_tprod _ f g

/-- The tensor of the identities is neutral on the left. -/
theorem id_compₗ (p q : ∀ i, C i) (t : ⨂[k] i, (p i ⟶ q i)) :
    compₗ p p q (PiTensorProduct.tprod k fun i => 𝟙 (p i)) t = t := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod a g => simp [compₗ_tprod]
  | add x y hx hy => rw [map_add, hx, hy]

/-- The tensor of the identities is neutral on the right. -/
theorem compₗ_id (p q : ∀ i, C i) (s : ⨂[k] i, (p i ⟶ q i)) :
    compₗ p q q s (PiTensorProduct.tprod k fun i => 𝟙 (q i)) = s := by
  induction s using PiTensorProduct.induction_on with
  | smul_tprod a g => simp [compₗ_tprod]
  | add x y hx hy => rw [LinearMap.map_add₂, hx, hy]

/-- The composition of tensors of morphisms is associative. -/
theorem compₗ_assoc (p q r t : ∀ i, C i) (a : ⨂[k] i, (p i ⟶ q i)) (b : ⨂[k] i, (q i ⟶ r i))
    (c : ⨂[k] i, (r i ⟶ t i)) :
    compₗ p r t (compₗ p q r a b) c = compₗ p q t a (compₗ q r t b c) := by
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

/-- The linear product: morphisms from `(X i)` to `(Y i)` are the elements of
`⨂ᵢ Hom(X i, Y i)`, composed factor by factor. -/
instance category : Category.{max w v} (FamilyProduct k C) where
  Hom p q := ⨂[k] i, (p.obj i ⟶ q.obj i)
  id p := PiTensorProduct.tprod k fun i => 𝟙 (p.obj i)
  comp {p q r} s t := compₗ p.obj q.obj r.obj s t
  id_comp := id_compₗ _ _
  comp_id := compₗ_id _ _
  assoc := compₗ_assoc _ _ _ _

/-- The morphism spaces of the linear product, as abelian groups. -/
instance preadditive : Preadditive (FamilyProduct k C) where
  homGroup p q := inferInstanceAs (AddCommGroup (⨂[k] i, (p.obj i ⟶ q.obj i)))
  add_comp p q r s s' t := (compₗ p.obj q.obj r.obj).map_add₂ s s' t
  comp_add p q r s t t' := (compₗ p.obj q.obj r.obj s).map_add t t'

/-- The morphism spaces of the linear product, as vector spaces. -/
instance linear : Linear k (FamilyProduct k C) where
  homModule p q := inferInstanceAs (Module k (⨂[k] i, (p.obj i ⟶ q.obj i)))
  smul_comp p q r a s t := (compₗ p.obj q.obj r.obj).map_smul₂ a s t
  comp_smul p q r s a t := (compₗ p.obj q.obj r.obj s).map_smul a t

/-- The pure tensor `⊗ᵢ f i` of a family of morphisms. -/
def homMk {p q : FamilyProduct k C} (f : ∀ i, p.obj i ⟶ q.obj i) : p ⟶ q :=
  PiTensorProduct.tprod k f

/-- The identity of a family is the tensor of the identities. -/
theorem id_eq (p : FamilyProduct k C) : 𝟙 p = homMk fun i => 𝟙 (p.obj i) :=
  rfl

/-- Composition of pure tensors is factorwise. -/
@[simp]
theorem homMk_comp_homMk {p q r : FamilyProduct k C} (f : ∀ i, p.obj i ⟶ q.obj i)
    (g : ∀ i, q.obj i ⟶ r.obj i) : homMk f ≫ homMk g = homMk fun i => f i ≫ g i :=
  compₗ_tprod p.obj q.obj r.obj f g

/-- A property of morphisms stable under sums that holds for the multiples of pure tensors holds
for every morphism. -/
theorem hom_induction {p q : FamilyProduct k C} {motive : (p ⟶ q) → Prop}
    (smul_homMk : ∀ (a : k) (f : ∀ i, p.obj i ⟶ q.obj i), motive (a • homMk f))
    (add : ∀ s t : p ⟶ q, motive s → motive t → motive (s + t)) (s : p ⟶ q) : motive s :=
  PiTensorProduct.induction_on s smul_homMk add

/-- The isomorphism given by a family of isomorphisms. -/
def isoMk {p q : FamilyProduct k C} (e : ∀ i, p.obj i ≅ q.obj i) : p ≅ q where
  hom := homMk fun i => (e i).hom
  inv := homMk fun i => (e i).inv
  hom_inv_id := by simp [id_eq]
  inv_hom_id := by simp [id_eq]

/-- The forward morphism of an isomorphism given by a family. -/
@[simp]
theorem isoMk_hom {p q : FamilyProduct k C} (e : ∀ i, p.obj i ≅ q.obj i) :
    (isoMk e).hom = homMk fun i => (e i).hom :=
  rfl

/-- The backward morphism of an isomorphism given by a family. -/
@[simp]
theorem isoMk_inv {p q : FamilyProduct k C} (e : ∀ i, p.obj i ≅ q.obj i) :
    (isoMk e).inv = homMk fun i => (e i).inv :=
  rfl

/-- The tensor of natural automorphisms is natural. -/
theorem twist_naturality (θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)) {p q : FamilyProduct k C} (s : p ⟶ q) :
    s ≫ homMk (p := q) (q := q) (fun i => (θ i).hom.app (q.obj i)) =
      homMk (p := p) (q := p) (fun i => (θ i).hom.app (p.obj i)) ≫ s := by
  induction s using hom_induction with
  | add s s' hs hs' => rw [Preadditive.add_comp, Preadditive.comp_add, hs, hs']
  | smul_homMk a f =>
    rw [Linear.smul_comp, Linear.comp_smul, homMk_comp_homMk, homMk_comp_homMk]
    exact congrArg (fun x => a • homMk x) (funext fun i => (θ i).hom.naturality (f i))

/-- The automorphism `⊗ᵢ θ i` of the identity functor. -/
def twist (θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)) : 𝟭 (FamilyProduct k C) ≅ 𝟭 (FamilyProduct k C) :=
  NatIso.ofComponents (fun p => isoMk fun i => (θ i).app (p.obj i)) (twist_naturality θ)

section Monoidal

variable [∀ i, MonoidalCategory (C i)] [∀ i, MonoidalPreadditive (C i)]
  [∀ i, MonoidalLinear k (C i)]

/-- The tensor product of families, factor by factor. -/
abbrev tensorObj (p q : FamilyProduct k C) : FamilyProduct k C :=
  mk fun i => p.obj i ⊗ q.obj i

/-- The tensor product of morphisms of the linear product, as a bilinear map. -/
def tensorHomₗ (p q p' q' : FamilyProduct k C) :
    (p ⟶ q) →ₗ[k] (p' ⟶ q') →ₗ[k] (tensorObj p p' ⟶ tensorObj q q') :=
  PiTensorProduct.map₂ fun i => TensorCat.tensorHomₗ k (p.obj i) (q.obj i) (p'.obj i) (q'.obj i)

/-- The tensor product of two pure tensors is factorwise. -/
@[simp]
theorem tensorHomₗ_homMk {p q p' q' : FamilyProduct k C} (f : ∀ i, p.obj i ⟶ q.obj i)
    (f' : ∀ i, p'.obj i ⟶ q'.obj i) :
    tensorHomₗ p q p' q' (homMk f) (homMk f') =
      homMk (p := tensorObj p p') (q := tensorObj q q') fun i => f i ⊗ₘ f' i :=
  PiTensorProduct.map₂_tprod_tprod _ f f'

/-- The factorwise tensor product, with factorwise associator and unitors. -/
instance monoidalCategoryStruct :
    MonoidalCategoryStruct (FamilyProduct k C) where
  tensorObj := tensorObj
  whiskerLeft p _ _ t := tensorHomₗ _ _ _ _ (𝟙 p) t
  whiskerRight s q := tensorHomₗ _ _ _ _ s (𝟙 q)
  tensorHom s t := tensorHomₗ _ _ _ _ s t
  tensorUnit := mk fun i => 𝟙_ (C i)
  associator p q r := isoMk fun i => α_ (p.obj i) (q.obj i) (r.obj i)
  leftUnitor p := isoMk fun i => λ_ (p.obj i)
  rightUnitor p := isoMk fun i => ρ_ (p.obj i)

/-- The associator of the linear product is natural. -/
theorem associator_naturality {p₁ p₂ p₃ q₁ q₂ q₃ : FamilyProduct k C} (s₁ : p₁ ⟶ q₁)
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
theorem id_tensorHom_id (p q : FamilyProduct k C) :
    tensorHomₗ p p q q (𝟙 p) (𝟙 q) = 𝟙 (tensorObj p q) :=
  (tensorHomₗ_homMk _ _).trans
    (congrArg homMk (funext fun i => MonoidalCategory.id_tensorHom_id (p.obj i) (q.obj i)))

/-- The tensor product of composites is the composite of the tensor products. -/
theorem tensorHom_comp_tensorHom {p₁ q₁ r₁ p₂ q₂ r₂ : FamilyProduct k C} (s₁ : p₁ ⟶ q₁)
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
theorem leftUnitor_naturality {p q : FamilyProduct k C} (s : p ⟶ q) :
    tensorHomₗ _ _ p q (𝟙 (𝟙_ (FamilyProduct k C))) s ≫ (λ_ q).hom = (λ_ p).hom ≫ s := by
  induction s using hom_induction with
  | add s s' hs hs' => simp only [map_add, Preadditive.add_comp, Preadditive.comp_add, hs, hs']
  | smul_homMk a f =>
    rw [map_smul, Linear.smul_comp, Linear.comp_smul, id_eq, tensorHomₗ_homMk]
    refine congrArg (a • ·) ((homMk_comp_homMk _ _).trans
      ((congrArg homMk (funext fun i => ?_)).trans (homMk_comp_homMk _ _).symm))
    exact show (𝟙 (𝟙_ (C i)) ⊗ₘ f i) ≫ (λ_ (q.obj i)).hom = (λ_ (p.obj i)).hom ≫ f i by simp

/-- The right unitor of the linear product is natural. -/
theorem rightUnitor_naturality {p q : FamilyProduct k C} (s : p ⟶ q) :
    tensorHomₗ p q _ _ s (𝟙 (𝟙_ (FamilyProduct k C))) ≫ (ρ_ q).hom = (ρ_ p).hom ≫ s := by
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
theorem pentagon (p q r t : FamilyProduct k C) :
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
theorem triangle (p q : FamilyProduct k C) :
    (α_ p (𝟙_ (FamilyProduct k C)) q).hom ≫ tensorHomₗ p p _ _ (𝟙 p) (λ_ q).hom =
      tensorHomₗ _ _ q q (ρ_ p).hom (𝟙 q) := by
  refine (congrArg _ (tensorHomₗ_homMk _ _)).trans
    (((homMk_comp_homMk _ _).trans (congrArg homMk (funext fun i => ?_))).trans
      (tensorHomₗ_homMk _ _).symm)
  exact show (α_ (p.obj i) (𝟙_ (C i)) (q.obj i)).hom ≫ (𝟙 (p.obj i) ⊗ₘ (λ_ (q.obj i)).hom) =
    (ρ_ (p.obj i)).hom ⊗ₘ 𝟙 (q.obj i) by simp

/-- The linear product is monoidal under the factorwise tensor product. -/
instance monoidalCategory : MonoidalCategory (FamilyProduct k C) :=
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
instance monoidalPreadditive : MonoidalPreadditive (FamilyProduct k C) where
  whiskerLeft_zero {p q r} := (tensorHomₗ p p q r (𝟙 p)).map_zero
  zero_whiskerRight {p q r} := LinearMap.map_zero₂ (tensorHomₗ q r p p) (𝟙 p)
  whiskerLeft_add {p q r} s t := (tensorHomₗ p p q r (𝟙 p)).map_add s t
  add_whiskerRight {p q r} s t := (tensorHomₗ q r p p).map_add₂ s t (𝟙 p)

/-- The tensor product of the linear product is linear in each variable. -/
instance monoidalLinear : MonoidalLinear k (FamilyProduct k C) where
  whiskerLeft_smul p {q r} a t := (tensorHomₗ p p q r (𝟙 p)).map_smul a t
  smul_whiskerRight a {p q} s r := (tensorHomₗ p q r r).map_smul₂ a s (𝟙 r)

section Braided

variable [∀ i, BraidedCategory (C i)]

/-- The braiding of the linear product is natural. -/
theorem braiding_naturality {p q p' q' : FamilyProduct k C} (s : p ⟶ q) (t : p' ⟶ q') :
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
theorem hexagon_forward (p q r : FamilyProduct k C) :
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
theorem hexagon_reverse (p q r : FamilyProduct k C) :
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
instance braidedCategory : BraidedCategory (FamilyProduct k C) where
  braiding p q := isoMk fun i => β_ (p.obj i) (q.obj i)
  braiding_naturality_right p _ _ t := braiding_naturality (𝟙 p) t
  braiding_naturality_left s r := braiding_naturality s (𝟙 r)
  hexagon_forward := hexagon_forward
  hexagon_reverse := hexagon_reverse

end Braided

/-- The first zigzag identity of the evaluations and coevaluations of the members. -/
theorem coevaluation_evaluation [∀ i, RightRigidCategory (C i)] (p : FamilyProduct k C) :
    (mk fun i => (p.obj i)ᘁ : FamilyProduct k C) ◁
        homMk (p := 𝟙_ _) (q := p ⊗ mk fun i => (p.obj i)ᘁ) (fun i => η_ (p.obj i) (p.obj i)ᘁ) ≫
      (α_ _ _ _).inv ≫
        homMk (p := (mk fun i => (p.obj i)ᘁ) ⊗ p) (q := 𝟙_ _)
          (fun i => ε_ (p.obj i) (p.obj i)ᘁ) ▷ (mk fun i => (p.obj i)ᘁ : FamilyProduct k C) =
      (ρ_ _).hom ≫ (λ_ _).inv := by
  refine Eq.trans ?_ (homMk_comp_homMk _ _).symm
  refine (congrArg₂ (fun a b => a ≫ (α_ _ _ _).inv ≫ b) (tensorHomₗ_homMk _ _)
    (tensorHomₗ_homMk _ _)).trans ?_
  refine ((congrArg _ (homMk_comp_homMk _ _)).trans (homMk_comp_homMk _ _)).trans
    (congrArg homMk (funext fun i => ?_))
  exact show (𝟙 ((p.obj i)ᘁ : C i) ⊗ₘ η_ (p.obj i) (p.obj i)ᘁ) ≫
      (α_ ((p.obj i)ᘁ : C i) (p.obj i) (p.obj i)ᘁ).inv ≫
        (ε_ (p.obj i) (p.obj i)ᘁ ⊗ₘ 𝟙 ((p.obj i)ᘁ : C i)) =
      (ρ_ ((p.obj i)ᘁ : C i)).hom ≫ (λ_ ((p.obj i)ᘁ : C i)).inv by simp

/-- The second zigzag identity of the evaluations and coevaluations of the members. -/
theorem evaluation_coevaluation [∀ i, RightRigidCategory (C i)] (p : FamilyProduct k C) :
    homMk (p := 𝟙_ _) (q := p ⊗ mk fun i => (p.obj i)ᘁ) (fun i => η_ (p.obj i) (p.obj i)ᘁ) ▷ p ≫
      (α_ _ _ _).hom ≫
        p ◁ homMk (p := (mk fun i => (p.obj i)ᘁ) ⊗ p) (q := 𝟙_ _)
          (fun i => ε_ (p.obj i) (p.obj i)ᘁ) =
      (λ_ p).hom ≫ (ρ_ p).inv := by
  refine Eq.trans ?_ (homMk_comp_homMk _ _).symm
  refine (congrArg₂ (fun a b => a ≫ (α_ _ _ _).hom ≫ b) (tensorHomₗ_homMk _ _)
    (tensorHomₗ_homMk _ _)).trans ?_
  refine ((congrArg _ (homMk_comp_homMk _ _)).trans (homMk_comp_homMk _ _)).trans
    (congrArg homMk (funext fun i => ?_))
  exact show (η_ (p.obj i) (p.obj i)ᘁ ⊗ₘ 𝟙 (p.obj i)) ≫
      (α_ (p.obj i) ((p.obj i)ᘁ : C i) (p.obj i)).hom ≫
        (𝟙 (p.obj i) ⊗ₘ ε_ (p.obj i) (p.obj i)ᘁ) = (λ_ (p.obj i)).hom ≫ (ρ_ (p.obj i)).inv by simp

/-- The dual of a family is the family of the duals. -/
instance rightRigidCategory [∀ i, RightRigidCategory (C i)] :
    RightRigidCategory (FamilyProduct k C) where
  rightDual p :=
    { rightDual := mk fun i => (p.obj i)ᘁ
      exact :=
        { coevaluation' := homMk fun i => η_ (p.obj i) (p.obj i)ᘁ
          evaluation' := homMk fun i => ε_ (p.obj i) (p.obj i)ᘁ
          coevaluation_evaluation' := coevaluation_evaluation p
          evaluation_coevaluation' := evaluation_coevaluation p } }

section Ribbon

variable [∀ i, BraidedCategory (C i)]

/-- The product of twists is a twist. -/
theorem isTwist_twist {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)} (h : ∀ i, IsTwist (θ i)) :
    IsTwist (twist (k := k) θ) := fun p q => by
  refine Eq.trans ?_ (congrArg (fun x => (β_ p q).hom ≫ (β_ q p).hom ≫ x)
    (tensorHomₗ_homMk _ _)).symm
  refine Eq.trans ?_ ((congrArg _ (homMk_comp_homMk _ _)).trans (homMk_comp_homMk _ _)).symm
  exact congrArg homMk (funext fun i => h i (p.obj i) (q.obj i))

/-- The product of ribbon structures is a ribbon structure. -/
theorem isRibbon_twist [∀ i, RightRigidCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
    (h : ∀ i, IsRibbon (θ i)) : IsRibbon (twist (k := k) θ) := by
  refine ⟨isTwist_twist fun i => (h i).1, fun p => ?_⟩
  refine (eq_rightAdjointMate_of_whiskerRight_comp_evaluation _ _ ?_).symm
  refine (congrArg (· ≫ _) (tensorHomₗ_homMk _ _)).trans
    (Eq.trans ?_ (congrArg (· ≫ _) (tensorHomₗ_homMk _ _)).symm)
  refine (homMk_comp_homMk _ _).trans (Eq.trans (congrArg homMk (funext fun i => ?_))
    (homMk_comp_homMk _ _).symm)
  have h₁ := rightAdjointMate_comp_evaluation ((θ i).hom.app (p.obj i))
  have h₂ := (h i).2 (p.obj i)
  simp only at h₂
  rw [h₂] at h₁
  rw [← id_tensorHom, ← tensorHom_id] at h₁
  exact h₁

end Ribbon

end Monoidal

end FamilyProduct

variable {ι : Type w} {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, MonoidalPreadditive (C i)] [∀ i, BraidedCategory (C i)]
  [∀ i, RightRigidCategory (C i)]

/-- The **linear product `⨂_{i ∈ S} C i` of the ribbon categories of the regions in a finite set
`S`**.

Its objects are the families `(X i)` with an object of `C i` for each region of `S`, and its
morphisms the elements of `⨂ᵢ Hom(X i, Y i)`.  Composition, tensor product, unit, duals, braiding
and twist are those of the regions in every place of a family.

See more: muger-subfactors-categories-ii p.6
See more: muger-subfactors-categories-ii p.5
See more: rowell-wang-math-tqc p.36
Convention: a finite family at once, where the sources take two categories; duals, braiding and twist are taken place by place, as the sources say for the product of modular categories. -/
def familyCategory (k : Type v) [Field k] [∀ i, Linear k (C i)] [∀ i, MonoidalLinear k (C i)]
    {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)} (hθ : ∀ i, IsRibbon (θ i)) (S : Finset ι) :
    LinearRibbonCat.{max w u, max w v} k where
  Obj := FamilyProduct k fun i : S => C i
  twist := FamilyProduct.twist fun i : S => θ i
  isRibbon := FamilyProduct.isRibbon_twist fun i => hθ i

/-- The completion of a linear ribbon category under finite direct sums, with the duals, the
braiding and the twist of the members of a family. -/
def directSums {k : Type v} [Field k] (B : LinearRibbonCat.{u, w} k) :
    LinearRibbonCat.{max u 1, w} k where
  Obj := additiveCompletion (⟨B.Obj⟩ : LinearMonoidalCat k)
  rightRigid := additiveCompletion.rightRigidCategory (⟨B.Obj⟩ : LinearMonoidalCat k)
  braided := additiveCompletion.braidedCategory (⟨B.Obj⟩ : LinearMonoidalCat k)
  twist := additiveTwist (C := ⟨B.Obj⟩) B.twist
  isRibbon := isRibbon_additiveTwist (C := ⟨B.Obj⟩) B.isRibbon

/-- The **product `⊠_{i ∈ S} C i` of the ribbon categories of the regions in a finite set `S`**:
the completion of their linear product under finite direct sums.

See more: muger-subfactors-categories-ii p.6
See more: rowell-wang-math-tqc p.36
See more: muger-structure-modular-categories p.11
Convention: a finite family at once, the sources taking two categories: two regions give theirs, one its completion under direct sums, none the vector spaces; only direct sums are added, as in the sources, which is Deligne's product for semisimple categories with scalar endomorphisms of simples. -/
def regionCategory (k : Type v) [Field k] [∀ i, Linear k (C i)] [∀ i, MonoidalLinear k (C i)]
    {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)} (hθ : ∀ i, IsRibbon (θ i)) (S : Finset ι) :
    LinearRibbonCat.{max w u 1, max w v} k :=
  directSums (familyCategory k hθ S)

end FurtherTheory.RTDefect

end
