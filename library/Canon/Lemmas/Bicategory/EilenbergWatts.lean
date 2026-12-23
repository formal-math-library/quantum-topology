import Canon.Lemmas.Bicategory.HomAction
import Canon.Lemmas.DrinfeldCenter.Factorization

/-!
# An Eilenberg–Watts theorem in a bicategory

Let `a` and `b` be objects of a bicategory. The endomorphisms of `a` act on the category of
morphisms `a ⟶ b` by composition (`TensorCat.homLeftAction`), and composition on the right with
an endomorphism of `b` is a module endofunctor (`TensorCat.postcompFunctor`).

Suppose the identity of `b` is a retract of `g ≫ f` for some `f : a ⟶ b` and `g : b ⟶ a`: there
are `s : 𝟙 b ⟶ g ≫ f` and `p : g ≫ f ⟶ 𝟙 b` with `s ≫ p = 𝟙`. Then every `m : a ⟶ b` is a retract
of `(m ≫ g) ≫ f`, the image of `f` under the action of `m ≫ g`, and so:

* `TensorCat.moduleEnd_hom_ext_of_app`: a morphism of module endofunctors of `a ⟶ b` is
  determined by its component at `f`;
* `TensorCat.postcompFunctor_faithful`, `TensorCat.postcompFunctor_full`: composition on the
  right is fully faithful, a morphism `P ⟶ Q` being recovered from `f ≫ P ⟶ f ≫ Q` by
  `TensorCat.homRecover`;
* `TensorCat.postcompObjIso`, `TensorCat.postcompFunctor_essSurj`: a module endofunctor `F` is a
  retract of composition with `g ≫ F f`, so composition on the right is essentially surjective
  when idempotents split in `b ⟶ b`;
* `TensorCat.isTensorEquivalent_mop_moduleEnd_hom`: in the `k`-linear setting the endomorphisms
  of `b` are tensor equivalent to the dual category, with the reversed tensor product, of the
  module category `a ⟶ b` over the endomorphisms of `a`.

For the bicategory of algebras and bimodules of a monoidal category, with `a` the trivial
algebra, `b` a separable algebra `A` and `f`, `g` the regular one-sided modules, this is the
theorem of Eilenberg and Watts: the module endofunctors of the category of right `A`-modules
are the functors `- ⊗_A P` for `A`-`A`-bimodules `P`.
-/

namespace TensorCat

open CategoryTheory Bicategory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

universe w₁ w v u

attribute [local instance] homLeftAction

section Retraction

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} (f : a ⟶ b) (g : b ⟶ a)
  (p : g ≫ f ⟶ 𝟙 b) (s : 𝟙 b ⟶ g ≫ f)

/-- The morphism `m ⟶ (m ≫ g) ≫ f` induced by `s : 𝟙 b ⟶ g ≫ f`. -/
def homIncl (m : a ⟶ b) : m ⟶ (m ≫ g) ≫ f :=
  (Bicategory.rightUnitor m).inv ≫ m ◁ s ≫ (α_ m g f).inv

/-- The morphism `(m ≫ g) ≫ f ⟶ m` induced by `p : g ≫ f ⟶ 𝟙 b`. -/
def homProj (m : a ⟶ b) : (m ≫ g) ≫ f ⟶ m :=
  (α_ m g f).hom ≫ m ◁ p ≫ (Bicategory.rightUnitor m).hom

variable {f g p s}

theorem homIncl_homProj (hsp : s ≫ p = 𝟙 (𝟙 b)) (m : a ⟶ b) :
    homIncl f g s m ≫ homProj f g p m = 𝟙 m := by
  simp only [homIncl, homProj, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Bicategory.whiskerLeft_comp_assoc, hsp]
  simp

end Retraction

section EilenbergWatts

variable (k : Type w₁) [Ring k] {B : Type u} [Bicategory.{w, v} B] {a b : B}
  [Preadditive (a ⟶ b)] [Linear k (a ⟶ b)]

variable {f : a ⟶ b} {g : b ⟶ a} {p : g ≫ f ⟶ 𝟙 b} {s : 𝟙 b ⟶ g ≫ f}

/-- The component at `m` of a morphism of module endofunctors of `a ⟶ b` is determined by its
component at `f`, when the identity of `b` is a retract of `g ≫ f`. -/
theorem natTrans_app_eq (hsp : s ≫ p = 𝟙 (𝟙 b)) {F G : ModuleEnd k (a ⟶ a) (a ⟶ b)}
    (ν : F ⟶ G) (m : a ⟶ b) :
    (ModuleEnd.natTrans ν).app m = F.toFunctor.map (homIncl f g s m) ≫
      δₗ F.toFunctor (m ≫ g) f ≫ (m ≫ g) ⊴ₗ (ModuleEnd.natTrans ν).app f ≫
        μₗ G.toFunctor (m ≫ g) f ≫ G.toFunctor.map (homProj f g p m) := by
  have h1 := ModuleEnd.δₗ_natTrans ν (m ≫ g) f
  have h2 := (ModuleEnd.natTrans ν).naturality (homProj f g p m)
  rw [reassoc_of% h1, δₗ_comp_μₗ_assoc]
  change _ = _ ≫ (ModuleEnd.natTrans ν).app ((m ≫ g) ≫ f) ≫ _
  rw [← h2, ← F.toFunctor.map_comp_assoc, homIncl_homProj hsp, F.toFunctor.map_id,
    Category.id_comp]

/-- A morphism of module endofunctors of `a ⟶ b` is determined by its component at `f`. -/
theorem moduleEnd_hom_ext_of_app (hsp : s ≫ p = 𝟙 (𝟙 b)) {F G : ModuleEnd k (a ⟶ a) (a ⟶ b)}
    {ν ν' : F ⟶ G} (h : (ModuleEnd.natTrans ν).app f = (ModuleEnd.natTrans ν').app f) :
    ν = ν' := by
  ext m
  rw [natTrans_app_eq k hsp ν m, natTrans_app_eq k hsp ν' m, h]

end EilenbergWatts

section Recover

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} (g : b ⟶ a)
  (p : g ≫ f ⟶ 𝟙 b) (s : 𝟙 b ⟶ g ≫ f)

/-- The morphism `P ⟶ Q` read off from a morphism `f ≫ P ⟶ f ≫ Q`, through the retraction of
`g ≫ f` onto the identity of `b`. -/
def homRecover {P Q : b ⟶ b} (θ : f ≫ P ⟶ f ≫ Q) : P ⟶ Q :=
  (Bicategory.leftUnitor P).inv ≫ Bicategory.whiskerRight s P ≫ (α_ g f P).hom ≫ g ◁ θ ≫
    (α_ g f Q).inv ≫ Bicategory.whiskerRight p Q ≫ (Bicategory.leftUnitor Q).hom

variable {g p s}

theorem homRecover_whiskerLeft (hsp : s ≫ p = 𝟙 (𝟙 b)) {P Q : b ⟶ b} (φ : P ⟶ Q) :
    homRecover g p s (f ◁ φ) = φ := by
  have h1 : (α_ g f P).hom ≫ g ◁ f ◁ φ ≫ (α_ g f Q).inv = Bicategory.whiskerLeft (g ≫ f) φ := by
    simp
  simp only [homRecover]
  rw [reassoc_of% h1, ← Bicategory.whisker_exchange_assoc, ← Bicategory.comp_whiskerRight_assoc,
    hsp]
  simp

/-- A family of morphisms `θ m : m ≫ P ⟶ m ≫ Q`, natural in `m : a ⟶ b` and compatible with
the associativity constraint, is recovered at `f` from its component at `f`. -/
theorem whiskerLeft_homRecover (hsp : s ≫ p = 𝟙 (𝟙 b)) {P Q : b ⟶ b}
    (θ : ∀ m : a ⟶ b, m ≫ P ⟶ m ≫ Q)
    (hnat : ∀ {m m' : a ⟶ b} (η : m ⟶ m'), η ▷ P ≫ θ m' = θ m ≫ η ▷ Q)
    (hmod : ∀ (c : a ⟶ a) (m : a ⟶ b),
      (α_ c m P).hom ≫ c ◁ θ m = θ (c ≫ m) ≫ (α_ c m Q).hom) :
    f ◁ homRecover g p s (θ f) = θ f := by
  have h1 := hmod (f ≫ g) f
  have h2 := hnat (homProj f g p f)
  have h3 : f ◁ g ◁ θ f = (α_ f g (f ≫ P)).inv ≫ (α_ (f ≫ g) f P).inv ≫
      θ ((f ≫ g) ≫ f) ≫ (α_ (f ≫ g) f Q).hom ≫ (α_ f g (f ≫ Q)).hom := by
    rw [← reassoc_of% h1]
    simp
  have hA : (α_ (f ≫ g) f Q).hom ≫ (α_ f g (f ≫ Q)).hom ≫ f ◁ (α_ g f Q).inv ≫
      f ◁ Bicategory.whiskerRight p Q ≫ f ◁ (Bicategory.leftUnitor Q).hom =
        homProj f g p f ▷ Q := by
    simp only [homProj]
    bicategory
  have hB : f ◁ (Bicategory.leftUnitor P).inv ≫ f ◁ Bicategory.whiskerRight s P ≫
      f ◁ (α_ g f P).hom ≫ (α_ f g (f ≫ P)).inv ≫ (α_ (f ≫ g) f P).inv =
        homIncl f g s f ▷ P := by
    simp only [homIncl]
    bicategory
  simp only [homRecover, Bicategory.whiskerLeft_comp]
  rw [h3]
  simp only [Category.assoc]
  rw [hA, reassoc_of% hB, ← h2, ← Bicategory.comp_whiskerRight_assoc, homIncl_homProj hsp]
  simp

end Recover

section ObjIso

variable (k : Type w₁) [Ring k] {B : Type u} [Bicategory.{w, v} B] {a b : B}
  [Preadditive (a ⟶ b)] [Linear k (a ⟶ b)] (f : a ⟶ b) (g : b ⟶ a)

/-- The isomorphism `F (m ≫ g ≫ f) ≅ F ((m ≫ g) ≫ f) ≅ (m ≫ g) ≫ F f ≅ m ≫ g ≫ F f` for a module
endofunctor `F` of `a ⟶ b`. -/
def postcompObjIsoApp (F : ModuleEnd k (a ⟶ a) (a ⟶ b)) (m : a ⟶ b) :
    F.toFunctor.obj (m ≫ g ≫ f) ≅ m ≫ g ≫ F.toFunctor.obj f where
  hom := F.toFunctor.map (α_ m g f).inv ≫ δₗ F.toFunctor (m ≫ g) f ≫
    (α_ m g (F.toFunctor.obj f)).hom
  inv := (α_ m g (F.toFunctor.obj f)).inv ≫ μₗ F.toFunctor (m ≫ g) f ≫
    F.toFunctor.map (α_ m g f).hom
  hom_inv_id := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, δₗ_comp_μₗ_assoc]
    rw [← F.toFunctor.map_comp, Iso.inv_hom_id, F.toFunctor.map_id]
  inv_hom_id := by
    simp only [Category.assoc]
    rw [← F.toFunctor.map_comp_assoc, Iso.hom_inv_id, F.toFunctor.map_id, Category.id_comp,
      μₗ_comp_δₗ_assoc, Iso.inv_hom_id]

theorem postcompObjIsoApp_naturality (F : ModuleEnd k (a ⟶ a) (a ⟶ b)) {m m' : a ⟶ b}
    (η : m ⟶ m') :
    F.toFunctor.map (η ▷ (g ≫ f)) ≫ (postcompObjIsoApp k f g F m').hom =
      (postcompObjIsoApp k f g F m).hom ≫ η ▷ (g ≫ F.toFunctor.obj f) := by
  have e1 : F.toFunctor.map (η ▷ (g ≫ f)) ≫ F.toFunctor.map (α_ m' g f).inv =
      F.toFunctor.map (α_ m g f).inv ≫ F.toFunctor.map ((η ▷ g) ▷ f) := by
    rw [← F.toFunctor.map_comp, ← F.toFunctor.map_comp,
      Bicategory.associator_inv_naturality_left]
  have e2 : F.toFunctor.map ((η ▷ g) ▷ f) ≫ δₗ F.toFunctor (m' ≫ g) f =
      δₗ F.toFunctor (m ≫ g) f ≫ (η ▷ g) ▷ F.toFunctor.obj f :=
    δₗ_naturality_left F.toFunctor (η ▷ g) f
  simp only [postcompObjIsoApp, Category.assoc]
  rw [reassoc_of% e1, reassoc_of% e2, Bicategory.associator_naturality_left]

theorem postcompObjIsoApp_comm (F : ModuleEnd k (a ⟶ a) (a ⟶ b)) (c : a ⟶ a) (m : a ⟶ b) :
    (F.toFunctor.map (α_ c m (g ≫ f)).hom ≫ δₗ F.toFunctor c (m ≫ g ≫ f)) ≫
        c ◁ (postcompObjIsoApp k f g F m).hom =
      (postcompObjIsoApp k f g F (c ≫ m)).hom ≫ (α_ c m (g ≫ F.toFunctor.obj f)).hom := by
  have e1 : δₗ F.toFunctor c (m ≫ g ≫ f) ≫ c ◁ F.toFunctor.map (α_ m g f).inv =
      F.toFunctor.map (c ◁ (α_ m g f).inv) ≫ δₗ F.toFunctor c ((m ≫ g) ≫ f) :=
    (δₗ_naturality_right F.toFunctor c (α_ m g f).inv).symm
  have e2 : δₗ F.toFunctor c ((m ≫ g) ≫ f) ≫ c ◁ δₗ F.toFunctor (m ≫ g) f =
      F.toFunctor.map (α_ c (m ≫ g) f).inv ≫ δₗ F.toFunctor (c ≫ m ≫ g) f ≫
        (α_ c (m ≫ g) (F.toFunctor.obj f)).hom := by
    have h := δₗ_associativity F.toFunctor c (m ≫ g) f
    change δₗ F.toFunctor (c ≫ m ≫ g) f ≫ (α_ c (m ≫ g) (F.toFunctor.obj f)).hom =
      F.toFunctor.map (α_ c (m ≫ g) f).hom ≫ δₗ F.toFunctor c ((m ≫ g) ≫ f) ≫
        c ◁ δₗ F.toFunctor (m ≫ g) f at h
    rw [h, ← F.toFunctor.map_comp_assoc, Iso.inv_hom_id, F.toFunctor.map_id,
      Category.id_comp]
  have e3 : δₗ F.toFunctor ((c ≫ m) ≫ g) f =
      F.toFunctor.map ((α_ c m g).hom ▷ f) ≫ δₗ F.toFunctor (c ≫ m ≫ g) f ≫
        (α_ c m g).inv ▷ F.toFunctor.obj f := by
    have h := δₗ_naturality_left F.toFunctor (α_ c m g).hom f
    change F.toFunctor.map ((α_ c m g).hom ▷ f) ≫ δₗ F.toFunctor (c ≫ m ≫ g) f =
      δₗ F.toFunctor ((c ≫ m) ≫ g) f ≫ (α_ c m g).hom ▷ F.toFunctor.obj f at h
    rw [reassoc_of% h, ← Bicategory.comp_whiskerRight, Iso.hom_inv_id,
      Bicategory.id_whiskerRight]
    exact (Category.comp_id _).symm
  have e4 : F.toFunctor.map (α_ c m (g ≫ f)).hom ≫ F.toFunctor.map (c ◁ (α_ m g f).inv) ≫
      F.toFunctor.map (α_ c (m ≫ g) f).inv =
        F.toFunctor.map (α_ (c ≫ m) g f).inv ≫ F.toFunctor.map ((α_ c m g).hom ▷ f) := by
    rw [← F.toFunctor.map_comp, ← F.toFunctor.map_comp, ← F.toFunctor.map_comp]
    congr 1
    bicategory
  have e5 : (α_ c (m ≫ g) (F.toFunctor.obj f)).hom ≫ c ◁ (α_ m g (F.toFunctor.obj f)).hom =
      (α_ c m g).inv ▷ F.toFunctor.obj f ≫ (α_ (c ≫ m) g (F.toFunctor.obj f)).hom ≫
        (α_ c m (g ≫ F.toFunctor.obj f)).hom := by
    bicategory
  simp only [postcompObjIsoApp, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% e1, reassoc_of% e2, e5, e3, reassoc_of% e4]
  simp only [Category.assoc]

end ObjIso

section FullyFaithful

variable (k : Type w₁) [Ring k] {B : Type u} [Bicategory.{w, v} B] (a b : B)
  [Preadditive (a ⟶ b)] [Linear k (a ⟶ b)]
  [∀ P : b ⟶ b, (postcomp a P).Additive] [∀ P : b ⟶ b, (postcomp a P).Linear k]
  [∀ P : b ⟶ b, Limits.PreservesFiniteColimits (postcomp a P)]

variable {f : a ⟶ b} {g : b ⟶ a} {p : g ≫ f ⟶ 𝟙 b} {s : 𝟙 b ⟶ g ≫ f}

/-- Composition on the right is faithful when the identity of `b` is a retract of `g ≫ f`. -/
theorem postcompFunctor_faithful (hsp : s ≫ p = 𝟙 (𝟙 b)) : (postcompFunctor k a b).Faithful where
  map_injective := by
    intro P Q φ ψ h
    have h1 := congrArg (fun φ => (ModuleEnd.natTrans φ.unmop).app f) h
    have h2 : f ◁ φ = f ◁ ψ := h1
    rw [← homRecover_whiskerLeft hsp φ, h2, homRecover_whiskerLeft hsp ψ]

/-- Composition on the right is full when the identity of `b` is a retract of `g ≫ f`. -/
theorem postcompFunctor_full (hsp : s ≫ p = 𝟙 (𝟙 b)) : (postcompFunctor k a b).Full where
  map_surjective := by
    intro P Q φ
    refine ⟨homRecover g p s ((ModuleEnd.natTrans φ.unmop).app f), ?_⟩
    apply Quiver.Hom.unmop_inj
    refine moduleEnd_hom_ext_of_app k hsp ?_
    exact whiskerLeft_homRecover hsp (fun m => (ModuleEnd.natTrans φ.unmop).app m)
      (fun η => (ModuleEnd.natTrans φ.unmop).naturality η)
      (fun c m => ModuleEnd.δₗ_natTrans φ.unmop c m)

variable {a b} (f g)

/-- A module endofunctor `F` of `a ⟶ b`, applied after composition with `g ≫ f`, is composition
with `g ≫ F f`. -/
def postcompObjIso (F : ModuleEnd k (a ⟶ a) (a ⟶ b)) :
    F ⊗ postcompEnd k a (g ≫ f) ≅ postcompEnd k a (g ≫ F.toFunctor.obj f) :=
  ModuleEnd.isoMk (NatIso.ofComponents (fun m => postcompObjIsoApp k f g F m)
    (fun η => postcompObjIsoApp_naturality k f g F η))
    (fun c m => postcompObjIsoApp_comm k f g F c m)

variable {f g}

variable (a b) in
/-- Composition on the right is essentially surjective when the identity of `b` is a retract
of `g ≫ f` and idempotents of endomorphisms of `b` split: a module endofunctor `F` is a retract
of composition with `g ≫ F f`. -/
theorem postcompFunctor_essSurj (hsp : s ≫ p = 𝟙 (𝟙 b)) [IsIdempotentComplete (b ⟶ b)] :
    (postcompFunctor k a b).EssSurj where
  mem_essImage F := by
    have := postcompFunctor_faithful k a b hsp
    have := postcompFunctor_full k a b hsp
    let i : F.unmop ⟶ postcompEnd k a (g ≫ F.unmop.toFunctor.obj f) :=
      (ρ_ F.unmop).inv ≫ F.unmop ◁ ((postcompUnitIso k a b).hom ≫ postcompEndMap k s) ≫
        (postcompObjIso k f g F.unmop).hom
    let r : postcompEnd k a (g ≫ F.unmop.toFunctor.obj f) ⟶ F.unmop :=
      (postcompObjIso k f g F.unmop).inv ≫
        F.unmop ◁ (postcompEndMap k p ≫ (postcompUnitIso k a b).inv) ≫ (ρ_ F.unmop).hom
    have h1 : ((postcompUnitIso k a b).hom ≫ postcompEndMap k s) ≫
        postcompEndMap k p ≫ (postcompUnitIso k a b).inv = 𝟙 _ := by
      rw [Category.assoc, ← Category.assoc (postcompEndMap k s), ← postcompEndMap_comp, hsp,
        postcompEndMap_id, Category.id_comp, Iso.hom_inv_id]
    have hir : i ≫ r = 𝟙 F.unmop := by
      simp only [i, r, Category.assoc, Iso.hom_inv_id_assoc]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, h1, MonoidalCategory.whiskerLeft_id,
        Category.id_comp, Iso.inv_hom_id]
    exact (isStableUnderRetracts_essImage (postcompFunctor k a b)).of_retract
      (⟨i.mop, r.mop, Quiver.Hom.unmop_inj hir⟩ :
        Retract F ((postcompFunctor k a b).obj (g ≫ F.unmop.toFunctor.obj f)))
      ((postcompFunctor k a b).obj_mem_essImage _)

end FullyFaithful

section Equivalence

variable (k : Type w₁) [Field k] {B : Type u} [Bicategory.{w, v} B] (a b : B)
  [Preadditive (a ⟶ a)] [Linear k (a ⟶ a)] [Preadditive (a ⟶ b)] [Linear k (a ⟶ b)]
  [Preadditive (b ⟶ b)] [Linear k (b ⟶ b)] [ActionLinear k (a ⟶ a) (a ⟶ b)]
  [∀ P : b ⟶ b, (postcomp a P).Additive] [∀ P : b ⟶ b, (postcomp a P).Linear k]
  [∀ P : b ⟶ b, Limits.PreservesFiniteColimits (postcomp a P)]
  [∀ m : a ⟶ b, (precomp b m).Additive] [∀ m : a ⟶ b, (precomp b m).Linear k]
  [IsIdempotentComplete (b ⟶ b)]

/-- **Eilenberg–Watts in a bicategory.** Let `a`, `b` be objects of a bicategory whose
categories of morphisms `a ⟶ a`, `a ⟶ b`, `b ⟶ b` are `k`-linear, with bilinear composition,
right exact composition with endomorphisms of `b`, and split idempotents in `b ⟶ b`. If the
identity of `b` is a retract of `g ≫ f` for some `f : a ⟶ b` and `g : b ⟶ a`, then composition on
the right is a tensor equivalence from the endomorphisms of `b` to the dual category, with the
reversed tensor product, of the category `a ⟶ b` on which the endomorphisms of `a` act. -/
theorem isTensorEquivalent_mop_moduleEnd_hom {f : a ⟶ b} {g : b ⟶ a} {p : g ≫ f ⟶ 𝟙 b}
    {s : 𝟙 b ⟶ g ≫ f} (hsp : s ≫ p = 𝟙 (𝟙 b)) :
    IsTensorEquivalent k (b ⟶ b) (ModuleEnd k (a ⟶ a) (a ⟶ b))ᴹᵒᵖ := by
  have := postcompFunctor_faithful k a b hsp
  have := postcompFunctor_full k a b hsp
  have := postcompFunctor_essSurj k a b hsp
  have : (postcompFunctor k a b).IsEquivalence := {}
  exact ⟨postcompFunctor k a b, inferInstance, IsTensorFunctor.of_isEquivalence _, inferInstance⟩

end Equivalence

end TensorCat
