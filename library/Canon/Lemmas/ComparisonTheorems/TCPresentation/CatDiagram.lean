/-
Diagrams of categories on a simplicial set and their transformations.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Whiskering

/-!
# Diagrams of categories

A diagram of categories on a simplicial set `K` has a category at every vertex, a functor on every
edge and an isomorphism on every triangle.  Pseudonatural transformations of such diagrams, and the
modifications of these, are composed, and composition with a transformation whose functors are
equivalences is an equivalence.

## Main definitions

* `ComparisonTheorems.TCPresentation.CatDiagram K`: the diagrams of categories.
* `ComparisonTheorems.TCPresentation.CatTrans A T`: the category of pseudonatural transformations.

## Main results

* `ComparisonTheorems.TCPresentation.CatTrans.full_precomp`, `faithful_precomp`: composition with an
  equivalence on the left is fully faithful.
* `ComparisonTheorems.TCPresentation.CatTrans.descend`: functors whose composites with an equivalence
  form a transformation form one.
* `ComparisonTheorems.TCPresentation.CatTrans.full_postcomp`, `faithful_postcomp`, `exists_comp_iso`:
  composition with an equivalence on the right is fully faithful and essentially surjective.
-/

universe a v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Simplicial SSet

namespace ComparisonTheorems.TCPresentation

set_option linter.checkUnivs false in
/-- A diagram of categories on a simplicial set `K`: a category for every vertex, a functor for
every edge and an isomorphism of functors for every triangle. -/
structure CatDiagram (K : SSet.{a}) where
  /-- The category at a vertex. -/
  obj (x : K _⦋0⦌) : Type u₁
  /-- The category structure. -/
  [category (x : K _⦋0⦌) : Category.{v₁} (obj x)]
  /-- The functor of an edge. -/
  map {x y : K _⦋0⦌} (e : Edge x y) : obj x ⥤ obj y
  /-- The isomorphism of a triangle. -/
  comp {x y z : K _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z} (t : Edge.CompStruct e f g) :
    map e ⋙ map f ≅ map g

instance {K : SSet.{a}} (A : CatDiagram.{a, v₁, u₁} K) (x : K _⦋0⦌) : Category.{v₁} (A.obj x) :=
  A.category x

/-- A pseudonatural transformation of diagrams of categories: a functor for every vertex and an
isomorphism for every edge, compatible with the isomorphisms of the triangles. -/
structure CatTrans {K : SSet.{a}} (A : CatDiagram.{a, v₁, u₁} K)
    (T : CatDiagram.{a, v₂, u₂} K) where
  /-- The functor at a vertex. -/
  app (x : K _⦋0⦌) : A.obj x ⥤ T.obj x
  /-- The isomorphism at an edge. -/
  naturality {x y : K _⦋0⦌} (e : Edge x y) : app x ⋙ T.map e ≅ A.map e ⋙ app y
  /-- The isomorphisms are compatible with the triangles. -/
  naturality_comp {x y z : K _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (t : Edge.CompStruct e f g) (a : A.obj x) :
    (T.comp t).hom.app ((app x).obj a) ≫ (naturality g).hom.app a =
      (T.map f).map ((naturality e).hom.app a) ≫ (naturality f).hom.app ((A.map e).obj a) ≫
        (app z).map ((A.comp t).hom.app a)

namespace CatTrans

variable {K : SSet.{a}} {A : CatDiagram.{a, v₁, u₁} K} {T : CatDiagram.{a, v₂, u₂} K}
  {A' : CatDiagram.{a, v₃, u₃} K} {T' : CatDiagram.{a, v₄, u₄} K}

/-- A modification of pseudonatural transformations: a natural transformation for every vertex,
compatible with the isomorphisms of the edges. -/
@[ext]
structure Hom (σ τ : CatTrans A T) where
  /-- The natural transformation at a vertex. -/
  app (x : K _⦋0⦌) : σ.app x ⟶ τ.app x
  /-- It is compatible with the isomorphisms of the edges. -/
  naturality {x y : K _⦋0⦌} (e : Edge x y) (a : A.obj x) :
    (T.map e).map ((app x).app a) ≫ (τ.naturality e).hom.app a =
      (σ.naturality e).hom.app a ≫ (app y).app ((A.map e).obj a)

/-- The transformations between two diagrams of categories form a category. -/
instance : Category (CatTrans A T) where
  Hom := Hom
  id σ := ⟨fun x => 𝟙 _, fun e a => by simp⟩
  comp m n := ⟨fun x => m.app x ≫ n.app x, fun e a => by
    rw [NatTrans.comp_app, NatTrans.comp_app, Functor.map_comp, Category.assoc, n.naturality,
      ← Category.assoc, m.naturality, Category.assoc]⟩
  id_comp m := Hom.ext (funext fun x => Category.id_comp (m.app x))
  comp_id m := Hom.ext (funext fun x => Category.comp_id (m.app x))
  assoc m n p := Hom.ext (funext fun x => Category.assoc (m.app x) _ _)

/-- Modifications with the same components are equal. -/
@[ext]
theorem hom_ext {σ τ : CatTrans A T} {m n : σ ⟶ τ} (h : ∀ x a, (m.app x).app a = (n.app x).app a) :
    m = n :=
  Hom.ext (funext fun x => NatTrans.ext (funext fun a => h x a))

/-- The components of an identity are identities. -/
@[simp]
theorem id_app (σ : CatTrans A T) (x : K _⦋0⦌) : Hom.app (𝟙 σ) x = 𝟙 (σ.app x) :=
  rfl

/-- The components of a composite are composites. -/
@[simp, reassoc]
theorem comp_app {σ τ ρ : CatTrans A T} (m : σ ⟶ τ) (n : τ ⟶ ρ) (x : K _⦋0⦌) :
    (m ≫ n).app x = m.app x ≫ n.app x :=
  rfl

/-- Invertible natural transformations that form a modification form an invertible one. -/
def isoMk {σ τ : CatTrans A T} (m : ∀ x, σ.app x ≅ τ.app x)
    (h : ∀ {x y : K _⦋0⦌} (e : Edge x y) (a : A.obj x),
      (T.map e).map ((m x).hom.app a) ≫ (τ.naturality e).hom.app a =
        (σ.naturality e).hom.app a ≫ (m y).hom.app ((A.map e).obj a)) : σ ≅ τ where
  hom := ⟨fun x => (m x).hom, h⟩
  inv := ⟨fun x => (m x).inv, fun {x y} e a => by
    rw [← cancel_mono ((m y).hom.app ((A.map e).obj a)), Category.assoc, Category.assoc, ← h e a,
      ← Category.assoc, ← Functor.map_comp]
    simp⟩
  hom_inv_id := hom_ext fun x a => (m x).hom_inv_id_app a
  inv_hom_id := hom_ext fun x a => (m x).inv_hom_id_app a

/-- The components of an isomorphism of transformations. -/
@[simps]
def appIso {σ τ : CatTrans A T} (e : σ ≅ τ) (x : K _⦋0⦌) : σ.app x ≅ τ.app x where
  hom := e.hom.app x
  inv := e.inv.app x
  hom_inv_id := congrArg (fun m => Hom.app m x) e.hom_inv_id
  inv_hom_id := congrArg (fun m => Hom.app m x) e.inv_hom_id

/-- The isomorphism of a composite of transformations at an edge. -/
def compNaturality (σ : CatTrans A A') (τ : CatTrans A' T) {x y : K _⦋0⦌} (e : Edge x y) :
    (σ.app x ⋙ τ.app x) ⋙ T.map e ≅ A.map e ⋙ σ.app y ⋙ τ.app y :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (σ.app x) (τ.naturality e) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (σ.naturality e) (τ.app y) ≪≫
      Functor.associator _ _ _

/-- The isomorphism of a composite of transformations at an edge, on an object. -/
@[simp]
theorem compNaturality_hom_app (σ : CatTrans A A') (τ : CatTrans A' T) {x y : K _⦋0⦌}
    (e : Edge x y) (a : A.obj x) : (compNaturality σ τ e).hom.app a =
      (τ.naturality e).hom.app ((σ.app x).obj a) ≫ (τ.app y).map ((σ.naturality e).hom.app a) := by
  simp [compNaturality]

/-- The composite of two transformations. -/
abbrev comp (σ : CatTrans A A') (τ : CatTrans A' T) : CatTrans A T where
  app x := σ.app x ⋙ τ.app x
  naturality e := compNaturality σ τ e
  naturality_comp {x y z e f g} t a := by
    have h₁ := σ.naturality_comp t a
    have h₂ := τ.naturality_comp t ((σ.app x).obj a)
    have h₃ := (τ.naturality f).hom.naturality ((σ.naturality e).hom.app a)
    simp only [Functor.comp_map, Functor.comp_obj] at h₃
    simp only [compNaturality_hom_app, Functor.comp_obj, Functor.comp_map, Functor.map_comp,
      Category.assoc]
    rw [reassoc_of% h₂, ← Functor.map_comp, h₁, reassoc_of% h₃]
    simp only [Functor.map_comp]

/-- Composition of transformations is associative. -/
def compAssoc (σ : CatTrans A A') (τ : CatTrans A' T) (υ : CatTrans T T') :
    (σ.comp τ).comp υ ≅ σ.comp (τ.comp υ) :=
  isoMk (fun _ => Functor.associator _ _ _) fun e a => by simp

/-- Composition with a transformation on the left. -/
def precomp (σ : CatTrans A A') : CatTrans A' T ⥤ CatTrans A T where
  obj τ := σ.comp τ
  map {τ τ'} m := ⟨fun x => Functor.whiskerLeft (σ.app x) (m.app x), fun {x y} e a => by
    have h := m.naturality e ((σ.app x).obj a)
    have h' := (m.app y).naturality ((σ.naturality e).hom.app a)
    simp only [Functor.comp_obj] at h'
    simp only [compNaturality_hom_app, Functor.whiskerLeft_app, Category.assoc]
    rw [reassoc_of% h, ← h']⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Composition with a transformation on the right. -/
def postcomp (τ : CatTrans A' T) : CatTrans A A' ⥤ CatTrans A T where
  obj σ := σ.comp τ
  map {σ σ'} m := ⟨fun x => Functor.whiskerRight (m.app x) (τ.app x), fun {x y} e a => by
    have h := m.naturality e a
    have h' := (τ.naturality e).hom.naturality ((m.app x).app a)
    simp only [Functor.comp_map, Functor.comp_obj] at h'
    simp only [compNaturality_hom_app, Functor.whiskerRight_app, Category.assoc]
    rw [reassoc_of% h', ← Functor.map_comp, h, Functor.map_comp]⟩
  map_id σ := hom_ext fun x a => by simp
  map_comp m n := hom_ext fun x a => by simp

/-- Composition with an equivalence on the left is faithful. -/
theorem faithful_precomp (σ : CatTrans A A') (h : ∀ x, (σ.app x).IsEquivalence) :
    (precomp σ : CatTrans A' T ⥤ CatTrans A T).Faithful where
  map_injective {_ _} _ _ hmn := Hom.ext (funext fun x =>
    have := h x
    ((Functor.whiskeringLeft _ _ (T.obj x)).obj (σ.app x)).map_injective
      (congrArg (fun f => Hom.app f x) hmn))

/-- Composition with an equivalence on the left is full. -/
theorem full_precomp (σ : CatTrans A A') (h : ∀ x, (σ.app x).IsEquivalence) :
    (precomp σ : CatTrans A' T ⥤ CatTrans A T).Full where
  map_surjective {τ τ'} n := by
    have := h
    choose m hm using fun x =>
      ((Functor.whiskeringLeft _ _ (T.obj x)).obj (σ.app x)).map_surjective (n.app x)
    have hm' (x : K _⦋0⦌) (a : A.obj x) : (m x).app ((σ.app x).obj a) = (n.app x).app a :=
      congrArg (fun f => NatTrans.app f a) (hm x)
    have key {x y : K _⦋0⦌} (e : Edge x y) (a : A.obj x) :
        (T.map e).map ((m x).app ((σ.app x).obj a)) ≫
            (τ'.naturality e).hom.app ((σ.app x).obj a) =
          (τ.naturality e).hom.app ((σ.app x).obj a) ≫
            (m y).app ((A'.map e).obj ((σ.app x).obj a)) := by
      have h₁ := n.naturality e a
      have h₂ := (m y).naturality ((σ.naturality e).hom.app a)
      simp only [Functor.comp_obj] at h₂
      simp only [precomp, compNaturality_hom_app, Category.assoc] at h₁
      rw [hm', ← cancel_mono ((τ'.app y).map ((σ.naturality e).hom.app a)), Category.assoc, h₁,
        Category.assoc, ← h₂, hm']
    refine ⟨⟨m, fun {x y} e a => ?_⟩, hom_ext fun x a => hm' x a⟩
    have h₃ : Functor.whiskerRight (m x) (T.map e) ≫ (τ'.naturality e).hom =
        (τ.naturality e).hom ≫ Functor.whiskerLeft (A'.map e) (m y) :=
      ((Functor.whiskeringLeft _ _ (T.obj y)).obj (σ.app x)).map_injective
        (NatTrans.ext (funext fun a => key e a))
    exact congrArg (fun f => NatTrans.app f a) h₃

/-- Composition with an equivalence on the right is faithful. -/
theorem faithful_postcomp (τ : CatTrans A' T) (h : ∀ x, (τ.app x).IsEquivalence) :
    (postcomp τ : CatTrans A A' ⥤ CatTrans A T).Faithful where
  map_injective {_ _} _ _ hmn := hom_ext fun x a =>
    have := h x
    (τ.app x).map_injective (congrArg (fun f => (Hom.app f x).app a) hmn)

/-- Composition with an equivalence on the right is full. -/
theorem full_postcomp (τ : CatTrans A' T) (h : ∀ x, (τ.app x).IsEquivalence) :
    (postcomp τ : CatTrans A A' ⥤ CatTrans A T).Full where
  map_surjective {σ σ'} n := by
    have := h
    choose m hm using fun x =>
      ((Functor.whiskeringRight (A.obj x) _ _).obj (τ.app x)).map_surjective (n.app x)
    have hm' (x : K _⦋0⦌) (a : A.obj x) : (τ.app x).map ((m x).app a) = (n.app x).app a :=
      congrArg (fun f => NatTrans.app f a) (hm x)
    refine ⟨⟨m, fun {x y} e a => (τ.app y).map_injective ?_⟩, hom_ext fun x a => hm' x a⟩
    have h₁ := n.naturality e a
    have h₂ := (τ.naturality e).hom.naturality ((m x).app a)
    simp only [Functor.comp_obj, Functor.comp_map] at h₂
    simp only [postcomp, compNaturality_hom_app, Category.assoc] at h₁
    rw [← cancel_epi ((τ.naturality e).hom.app ((σ.app x).obj a)), Functor.map_comp,
      Functor.map_comp, ← reassoc_of% h₂, hm', hm', h₁]

/-- Composition with an equivalence on the right is essentially surjective. -/
theorem exists_comp_iso (τ : CatTrans A' T) (h : ∀ x, (τ.app x).IsEquivalence) (ψ : CatTrans A T) :
    ∃ φ : CatTrans A A', Nonempty (φ.comp τ ≅ ψ) := by
  have := h
  let F (x : K _⦋0⦌) : A.obj x ⥤ A'.obj x := ψ.app x ⋙ (τ.app x).inv
  let κ (x : K _⦋0⦌) : F x ⋙ τ.app x ≅ ψ.app x := Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (ψ.app x) (τ.app x).asEquivalence.counitIso ≪≫ (ψ.app x).rightUnitor
  let θ {x y : K _⦋0⦌} (e : Edge x y) : (F x ⋙ A'.map e) ⋙ τ.app y ≅ (A.map e ⋙ F y) ⋙ τ.app y :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (F x) (τ.naturality e).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (κ x) (T.map e) ≪≫
        ψ.naturality e ≪≫ Functor.isoWhiskerLeft (A.map e) (κ y).symm ≪≫
          (Functor.associator _ _ _).symm
  let N {x y : K _⦋0⦌} (e : Edge x y) : F x ⋙ A'.map e ≅ A.map e ⋙ F y :=
    ((Functor.whiskeringRight (A.obj x) _ _).obj (τ.app y)).preimageIso (θ e)
  have hN {x y : K _⦋0⦌} (e : Edge x y) (a : A.obj x) : (τ.naturality e).hom.app ((F x).obj a) ≫
      (τ.app y).map ((N e).hom.app a) ≫ (κ y).hom.app ((A.map e).obj a) =
        (T.map e).map ((κ x).hom.app a) ≫ (ψ.naturality e).hom.app a := by
    have h₁ : (τ.app y).map ((N e).hom.app a) = (θ e).hom.app a :=
      congrArg (fun f => NatTrans.app f a)
        (((Functor.whiskeringRight (A.obj x) _ _).obj (τ.app y)).map_preimage (θ e).hom)
    rw [h₁]
    simp [θ]
  refine ⟨⟨F, N, fun {x y z e f g} t a => (τ.app z).map_injective ?_⟩,
    ⟨isoMk κ fun {x y} e a => ?_⟩⟩
  · have h₁ := τ.naturality_comp t ((F x).obj a)
    have h₂ := ψ.naturality_comp t a
    have h₃ := (τ.naturality f).hom.naturality ((N e).hom.app a)
    have h₄ := (κ z).hom.naturality ((A.comp t).hom.app a)
    have h₅ := (T.comp t).hom.naturality ((κ x).hom.app a)
    simp only [Functor.comp_obj, Functor.comp_map] at h₃ h₄ h₅
    rw [← cancel_epi ((τ.naturality f).hom.app ((A'.map e).obj ((F x).obj a))),
      ← cancel_epi ((T.map f).map ((τ.naturality e).hom.app ((F x).obj a))),
      ← cancel_mono ((κ z).hom.app ((A.map g).obj a))]
    simp only [Functor.map_comp, Category.assoc]
    rw [← reassoc_of% h₁, hN g a, h₄, ← reassoc_of% h₃, reassoc_of% (hN f ((A.map e).obj a)),
      ← reassoc_of% h₅, h₂]
    simp only [← Functor.map_comp_assoc]
    rw [← hN e a]
  · rw [compNaturality_hom_app, Category.assoc, hN]

section Descent

variable (σ : CatTrans A A') [∀ x, (σ.app x).IsEquivalence] (ψ : CatTrans A T)
  (F : ∀ x, A'.obj x ⥤ T.obj x) (κ : ∀ x, σ.app x ⋙ F x ≅ ψ.app x)

/-- The isomorphisms that functors `F x` inherit at an edge when their composites with an
equivalence of diagrams form a transformation. -/
noncomputable def descendNaturality {x y : K _⦋0⦌} (e : Edge x y) :
    F x ⋙ T.map e ≅ A'.map e ⋙ F y :=
  ((Functor.whiskeringLeft _ _ (T.obj y)).obj (σ.app x)).preimageIso
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (κ x) (T.map e) ≪≫
      ψ.naturality e ≪≫ Functor.isoWhiskerLeft (A.map e) (κ y).symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (σ.naturality e).symm (F y) ≪≫ Functor.associator _ _ _)

/-- The isomorphisms that functors inherit are compatible with those of the composites. -/
theorem descendNaturality_hom_app {x y : K _⦋0⦌} (e : Edge x y) (a : A.obj x) :
    (descendNaturality σ ψ F κ e).hom.app ((σ.app x).obj a) ≫
        (F y).map ((σ.naturality e).hom.app a) ≫ (κ y).hom.app ((A.map e).obj a) =
      (T.map e).map ((κ x).hom.app a) ≫ (ψ.naturality e).hom.app a := by
  have h := congrArg (fun f => NatTrans.app f a)
    (((Functor.whiskeringLeft _ _ (T.obj y)).obj (σ.app x)).map_preimage
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (κ x) (T.map e) ≪≫
      ψ.naturality e ≪≫ Functor.isoWhiskerLeft (A.map e) (κ y).symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (σ.naturality e).symm (F y) ≪≫ Functor.associator _ _ _).hom)
  have h' : (descendNaturality σ ψ F κ e).hom.app ((σ.app x).obj a) = _ := h
  rw [h']
  simp [← Functor.map_comp_assoc]

/-- Functors whose composites with an equivalence of diagrams form a transformation form one. -/
noncomputable def descend : CatTrans A' T where
  app := F
  naturality e := descendNaturality σ ψ F κ e
  naturality_comp {x y z e f g} t a' := by
    have key : Functor.whiskerLeft (F x) (T.comp t).hom ≫ (descendNaturality σ ψ F κ g).hom =
        (Functor.associator _ _ _).inv ≫
          Functor.whiskerRight (descendNaturality σ ψ F κ e).hom (T.map f) ≫
            (Functor.associator _ _ _).hom ≫
              Functor.whiskerLeft (A'.map e) (descendNaturality σ ψ F κ f).hom ≫
                (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (A'.comp t).hom (F z) := by
      refine ((Functor.whiskeringLeft _ _ (T.obj z)).obj (σ.app x)).map_injective
        (NatTrans.ext (funext fun a => ?_))
      have h₁ := congrArg (F z).map (σ.naturality_comp t a)
      have h₂ := ψ.naturality_comp t a
      have h₃ := (descendNaturality σ ψ F κ f).hom.naturality ((σ.naturality e).hom.app a)
      have h₄ := (κ z).hom.naturality ((A.comp t).hom.app a)
      have h₅ := (T.comp t).hom.naturality ((κ x).hom.app a)
      have h₆ := descendNaturality_hom_app σ ψ F κ e a
      simp only [Functor.comp_obj, Functor.comp_map, Functor.map_comp] at h₁ h₃ h₄ h₅
      simp only [Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app, NatTrans.comp_app,
        Functor.associator_inv_app, Functor.associator_hom_app, Functor.whiskerRight_app,
        Functor.comp_obj, Category.id_comp]
      rw [← cancel_mono ((F z).map ((σ.naturality g).hom.app a)),
        ← cancel_mono ((κ z).hom.app ((A.map g).obj a))]
      simp only [Category.assoc]
      rw [descendNaturality_hom_app, ← reassoc_of% h₅, h₂, reassoc_of% h₁, h₄, ← reassoc_of% h₃,
        reassoc_of% (descendNaturality_hom_app σ ψ F κ f ((A.map e).obj a))]
      simp only [← Functor.map_comp_assoc]
      rw [h₆]
    simpa using congrArg (fun f => NatTrans.app f a') key

/-- The transformation that functors form has the given composite with the equivalence. -/
noncomputable def compDescendIso : σ.comp (σ.descend ψ F κ) ≅ ψ :=
  isoMk κ fun {x y} e a => by
    have h := descendNaturality_hom_app σ ψ F κ e a
    rw [compNaturality_hom_app, Category.assoc]
    exact h.symm

end Descent

end CatTrans

end ComparisonTheorems.TCPresentation
