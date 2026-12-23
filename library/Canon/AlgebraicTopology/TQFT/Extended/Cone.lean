import Canon.AlgebraicTopology.TQFT.CobordismHypothesis
import Canon.Geometry.Manifold.Bordism.DisjointUnion
import Canon.RingTheory.Frobenius.Comultiplication
import Canon.AlgebraicTopology.TQFT.HilbertSpaceCat
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Topology.Algebra.LinearMapCompletion
import Canon.AlgebraicTopology.TQFT.Extended.Duals
import Canon.AlgebraicTopology.Theta.FramedTangle
import Canon.Lemmas.ComplementaryLemmas.TowerLimit.Invariance
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Topology.Category.TopCat.Limits.Basic

universe w v₁ v₂ u₁ u₂ v u

open CategoryTheory MonoidalCategory Limits Opposite

namespace CategoryTheory

/-- The cone `Cn(f)` of a symmetric monoidal functor `f : C → D`, as a type synonym for `D`: its
objects are the objects of `D`, and its bicategory structure is `MonoidalCone.bicategory`.
This is the strict truncation of the source's cone at `n = 2`: `C` and `D` are symmetric monoidal
1-categories, `D` is read as a locally discrete bicategory, and `Cn(f)` is only a bicategory.
Not claimed: the source's case of `C` a symmetric monoidal (∞, n − 1)-category and `D` a
symmetric monoidal (∞, n)-category, and the symmetric monoidal structure on `Cn(f)`, which is
not constructed.
See more: Lurie, On the classification of topological field theories, §4.3, unnumbered
(introducing the cone Cn(f), before Remark 4.3.16).
See more: Lurie, On the classification of topological field theories, §4.3, p. 101, prose.
Catalogue: qt-con-cone-cn-f-of-a-symmetric-monoidal-functor. -/
@[nolint unusedArguments]
def MonoidalCone {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]
    (f : C ⥤ D) [f.Braided] : Type u₂ :=
  D

namespace MonoidalCone

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]
  (f : C ⥤ D) [f.Braided]

/-- A 1-morphism `X → Y` of the cone `Cn(f)` of a symmetric monoidal functor `f : C → D`: a pair
`(c, η)` with `c ∈ C` and `η : f(c) ⊗ X → Y` in `D`. The objects of `Cn(f)` are those of `D`.
This is the strict truncation: `C` and `D` are symmetric monoidal 1-categories, `D` is locally
discrete and `n = 2`, so `η` is a morphism of `D`, not an object of a mapping
(∞, n − 1)-category. Not reached: the source's cases `f : B^{k−1} Bord → D` (Theorem 4.3.19)
and the delooping `B C` of an (∞, n)-category `C`.
See more: Lurie, On the classification of topological field theories, §4.3, unnumbered
(introducing the cone Cn(f), before Remark 4.3.16).
See more: Lurie, On the classification of topological field theories, §4.3, p. 101, prose.
Catalogue: qt-con-cone-cn-f-of-a-symmetric-monoidal-functor. -/
structure Hom (X Y : D) where
  /-- The parameter `c ∈ C`. -/
  obj : C
  /-- The map `η : f(c) ⊗ X → Y`. -/
  hom : f.obj obj ⊗ X ⟶ Y

variable {f}

/-- A 2-morphism `(c, η) → (c', η')` of `Cn(f)`: a map `φ : c → c'` in `C` with
`η' ∘ (f(φ) ⊗ X) = η`.
The source does not say what these 2-morphisms are. This is the library's reading in the strict
truncation (`C`, `D` symmetric monoidal 1-categories, `D` locally discrete, `n = 2`), where the
2-cell of `D` comparing `η` with `η' ∘ (f(φ) ⊗ X)` is an equation. The direction `φ : c → c'` is
the one for which `Ω(B C) ≃ C` (Remark 4.3.18 (ii)): for `D = Discrete PUnit` each hom-category is
equivalent to `C` by `(c, η) ↦ c`.
See more: Lurie, On the classification of topological field theories, §4.3, unnumbered
(introducing the cone Cn(f), before Remark 4.3.16).
See more: Lurie, On the classification of topological field theories, §4.3, p. 101, prose.
Catalogue: qt-con-cone-cn-f-of-a-symmetric-monoidal-functor. -/
@[ext]
structure Hom₂ {X Y : D} (a b : Hom f X Y) where
  /-- The map of parameters `φ : c → c'`. -/
  map : a.obj ⟶ b.obj
  w : f.map map ▷ X ≫ b.hom = a.hom

/-- The hom-category `Map_{Cn(f)}(X, Y)` of pairs `(c, η)` and their 2-morphisms.
This is the strict truncation (`n = 2`, `C` and `D` 1-categories, `D` locally discrete). The
source does not describe the structure of this (∞, n − 1)-category; the direction
`φ : c → c'` of its morphisms is the one fixed by `Ω(B C) ≃ C`.
See more: Lurie, On the classification of topological field theories, §4.3, unnumbered
(introducing the cone Cn(f), before Remark 4.3.16).
See more: Lurie, On the classification of topological field theories, §4.3, p. 101, prose.
Catalogue: qt-con-cone-cn-f-of-a-symmetric-monoidal-functor. -/
instance Hom.category (X Y : D) : Category (Hom f X Y) where
  Hom := Hom₂
  id a := ⟨𝟙 _, by rw [Functor.map_id, id_whiskerRight, Category.id_comp]⟩
  comp φ ψ := ⟨φ.map ≫ ψ.map, by rw [Functor.map_comp, comp_whiskerRight, Category.assoc, ψ.w, φ.w]⟩
  id_comp φ := Hom₂.ext (Category.id_comp φ.map)
  comp_id φ := Hom₂.ext (Category.comp_id φ.map)
  assoc φ ψ χ := Hom₂.ext (Category.assoc φ.map ψ.map χ.map)

/-- Composition `(c', η') ∘ (c, η) = (c' ⊗ c, η' ∘ (f(c') ⊗ η) ∘ α ∘ (δ ⊗ X))` of 1-morphisms
of `Cn(f)`, with `δ : f(c' ⊗ c) ≅ f(c') ⊗ f(c)` the monoidal structure of `f`.
See more: Lurie, On the classification of topological field theories, §4.3, unnumbered
(introducing the cone Cn(f), before Remark 4.3.16).
See more: Lurie, On the classification of topological field theories, §4.3, p. 101, prose.
Catalogue: qt-con-cone-cn-f-of-a-symmetric-monoidal-functor. -/
def Hom.comp {X Y Z : D} (a : Hom f X Y) (b : Hom f Y Z) : Hom f X Z where
  obj := b.obj ⊗ a.obj
  hom := Functor.OplaxMonoidal.δ f b.obj a.obj ▷ X ≫ (α_ _ _ _).hom ≫ f.obj b.obj ◁ a.hom ≫ b.hom

variable (f) in
/-- The action on 1-morphisms of the canonical functor `D → Cn(f)`, the identity on objects: it
carries `η : X → Y` to `(1, η ∘ λ ∘ (ε ⊗ X))`, with `ε : f(1) ≅ 1` the unit constraint of `f`.
This is the 1-morphism assignment only, in the truncation where `C` and `D` are symmetric
monoidal 1-categories and `D` is locally discrete; its functoriality is `ofHomPseudofunctor`.
Not claimed: the symmetric monoidal structure on `Cn(f)` and on `D → Cn(f)`, and the case of
`D` a symmetric monoidal bicategory or (∞, n)-category.
See more: Lurie, On the classification of topological field theories, Remark 4.3.16.
Catalogue: qt-con-canonical-functor-d-cn-f. -/
def ofHom {X Y : D} (g : X ⟶ Y) : Hom f X Y where
  obj := 𝟙_ C
  hom := Functor.OplaxMonoidal.η f ▷ X ≫ (λ_ X).hom ≫ g

/-- An invertible 2-morphism of `Cn(f)` from an isomorphism `e : c ≅ c'` of parameters with
`η' ∘ (f(e) ⊗ X) = η`.
See more: Lurie, On the classification of topological field theories, §4.3, unnumbered
(introducing the cone Cn(f), before Remark 4.3.16).
Catalogue: qt-con-cone-cn-f-of-a-symmetric-monoidal-functor. -/
def Hom₂.isoMk {X Y : D} {a b : Hom f X Y} (e : a.obj ≅ b.obj)
    (w : f.map e.hom ▷ X ≫ b.hom = a.hom) : a ≅ b where
  hom := ⟨e.hom, w⟩
  inv := ⟨e.inv, by
    rw [← w, ← comp_whiskerRight_assoc, ← Functor.map_comp, e.inv_hom_id, Functor.map_id,
      id_whiskerRight, Category.id_comp]⟩
  hom_inv_id := Hom₂.ext e.hom_inv_id
  inv_hom_id := Hom₂.ext e.inv_hom_id

open Functor.OplaxMonoidal in
/-- Left whiskering in `Cn(f)`: `φ : c → c'` gives `φ ⊗ c_a : (c, η) ∘ a → (c', η') ∘ a`.
See more: Lurie, On the classification of topological field theories, §4.3, unnumbered
(introducing the cone Cn(f), before Remark 4.3.16).
Catalogue: qt-con-cone-cn-f-of-a-symmetric-monoidal-functor. -/
def Hom.whiskerLeft {X Y Z : D} (a : Hom f X Y) {b b' : Hom f Y Z} (φ : b ⟶ b') :
    a.comp b ⟶ a.comp b' where
  map := φ.map ▷ a.obj
  w := by
    have hφ : f.map φ.map ▷ Y ≫ b'.hom = b.hom := φ.w
    simp only [Hom.comp, ← comp_whiskerRight_assoc, ← δ_natural_left]
    rw [comp_whiskerRight_assoc, associator_naturality_left_assoc,
      ← whisker_exchange_assoc, hφ]

open Functor.OplaxMonoidal in
/-- Right whiskering in `Cn(f)`: `ψ : c → c'` gives `c_b ⊗ ψ : b ∘ (c, η) → b ∘ (c', η')`.
See more: Lurie, On the classification of topological field theories, §4.3, unnumbered
(introducing the cone Cn(f), before Remark 4.3.16).
Catalogue: qt-con-cone-cn-f-of-a-symmetric-monoidal-functor. -/
def Hom.whiskerRight {X Y Z : D} {a a' : Hom f X Y} (ψ : a ⟶ a') (b : Hom f Y Z) :
    a.comp b ⟶ a'.comp b where
  map := b.obj ◁ ψ.map
  w := by
    have hψ : f.map ψ.map ▷ X ≫ a'.hom = a.hom := ψ.w
    simp only [Hom.comp, ← comp_whiskerRight_assoc, ← δ_natural_right]
    rw [comp_whiskerRight_assoc, associator_naturality_middle_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hψ]

open Functor.OplaxMonoidal in
/-- The associator of `Cn(f)`, with parameter map `α⁻¹ : c ⊗ (b ⊗ a) → (c ⊗ b) ⊗ a`; it
commutes with the `η`s by the associativity of the comonoidal structure `δ` of `f`.
See more: Lurie, On the classification of topological field theories, §4.3, unnumbered
(introducing the cone Cn(f), before Remark 4.3.16).
Catalogue: qt-con-cone-cn-f-of-a-symmetric-monoidal-functor. -/
def Hom.associator {X Y Z W : D} (a : Hom f X Y) (b : Hom f Y Z) (c : Hom f Z W) :
    (a.comp b).comp c ≅ a.comp (b.comp c) :=
  Hom₂.isoMk (α_ c.obj b.obj a.obj).symm (by
    simp only [Hom.comp, Iso.symm_hom]
    calc _ = (f.map (α_ c.obj b.obj a.obj).inv ≫ δ f (c.obj ⊗ b.obj) a.obj ≫
            δ f c.obj b.obj ▷ f.obj a.obj) ▷ X ≫ (α_ _ _ X).hom ≫ _ ◁ a.hom ≫
            (α_ _ _ Y).hom ≫ f.obj c.obj ◁ b.hom ≫ c.hom := by
          rw [whisker_exchange_assoc]; monoidal
      _ = (δ f c.obj (b.obj ⊗ a.obj) ≫ f.obj c.obj ◁ δ f b.obj a.obj ≫ (α_ _ _ _).inv) ▷ X ≫
            (α_ _ _ X).hom ≫ _ ◁ a.hom ≫ (α_ _ _ Y).hom ≫ f.obj c.obj ◁ b.hom ≫ c.hom := by
          rw [associativity_inv]
      _ = _ := by monoidal)

open Functor.OplaxMonoidal in
/-- The left unitor `(1, …) ∘ (c, η) ≅ (c, η)` of `Cn(f)`, with parameter map `ρ : c ⊗ 1 → c`.
See more: Lurie, On the classification of topological field theories, §4.3, unnumbered
(introducing the cone Cn(f), before Remark 4.3.16).
Catalogue: qt-con-cone-cn-f-of-a-symmetric-monoidal-functor. -/
def Hom.leftUnitor {X Y : D} (a : Hom f X Y) : (ofHom f (𝟙 X)).comp a ≅ a :=
  Hom₂.isoMk (ρ_ a.obj) (by
    simp only [Hom.comp, ofHom, Category.comp_id, ← right_unitality_hom]
    monoidal)

open Functor.OplaxMonoidal in
/-- The right unitor `(c, η) ∘ (1, …) ≅ (c, η)` of `Cn(f)`, with parameter map `λ : 1 ⊗ c → c`.
See more: Lurie, On the classification of topological field theories, §4.3, unnumbered
(introducing the cone Cn(f), before Remark 4.3.16).
Catalogue: qt-con-cone-cn-f-of-a-symmetric-monoidal-functor. -/
def Hom.rightUnitor {X Y : D} (a : Hom f X Y) : a.comp (ofHom f (𝟙 Y)) ≅ a :=
  Hom₂.isoMk (λ_ a.obj) (by
    simp only [Hom.comp, ofHom, Category.comp_id, ← left_unitality_hom]
    rw [whisker_exchange_assoc, leftUnitor_naturality]
    monoidal)

/-- The bicategory `Cn(f)`: objects those of `D`, 1-morphisms the pairs `(c, η)`, composition
`Hom.comp`, identities `(1, η_f ⊗ X)`, 2-morphisms `Hom₂`, and associator and unitors from those
of `C`. This is the strict truncation (`n = 2`, `C` and `D` 1-categories, `D` locally discrete)
and only the underlying bicategory. Not claimed: the symmetric monoidal structure that the
source asserts on `Cn(f)`, which is not constructed. The direction of 2-cells (`Hom₂`) and the
parameter order `c' ⊗ c` of composition are the library's choices.
See more: Lurie, On the classification of topological field theories, §4.3, unnumbered
(introducing the cone Cn(f), before Remark 4.3.16).
See more: Lurie, On the classification of topological field theories, §4.3, p. 101, prose.
Catalogue: qt-con-cone-cn-f-of-a-symmetric-monoidal-functor. -/
instance bicategory : Bicategory.{v₁, max u₁ v₂} (MonoidalCone f) where
  Hom X Y := Hom f X Y
  id X := ofHom (X := X) (Y := X) f (𝟙 _)
  comp a b := a.comp b
  homCategory X Y := Hom.category (f := f) X Y
  whiskerLeft a _ _ φ := Hom.whiskerLeft a φ
  whiskerRight ψ b := Hom.whiskerRight ψ b
  associator := Hom.associator
  leftUnitor := Hom.leftUnitor
  rightUnitor := Hom.rightUnitor
  whiskerLeft_id _ _ := Hom₂.ext (id_whiskerRight _ _)
  whiskerLeft_comp _ _ _ _ φ ψ := Hom₂.ext (comp_whiskerRight φ.map ψ.map _)
  id_whiskerLeft φ := Hom₂.ext (MonoidalCategory.whiskerRight_id φ.map)
  comp_whiskerLeft _ _ _ _ φ := Hom₂.ext (whiskerRight_tensor φ.map _ _)
  id_whiskerRight _ _ := Hom₂.ext (MonoidalCategory.whiskerLeft_id _ _)
  comp_whiskerRight φ ψ _ := Hom₂.ext (MonoidalCategory.whiskerLeft_comp _ φ.map ψ.map)
  whiskerRight_id φ := Hom₂.ext (MonoidalCategory.id_whiskerLeft φ.map)
  whiskerRight_comp φ _ _ := Hom₂.ext (tensor_whiskerLeft _ _ φ.map)
  whisker_assoc _ _ _ φ _ := Hom₂.ext (by
    show _ ◁ φ.map ▷ _ = (α_ _ _ _).inv ≫ (_ ◁ φ.map) ▷ _ ≫ (α_ _ _ _).hom
    simp only [MonoidalCategory.whisker_assoc, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id])
  whisker_exchange φ ψ := Hom₂.ext (whisker_exchange ψ.map φ.map).symm
  pentagon _ _ _ _ := by
    apply Hom₂.ext
    show _ ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ▷ _ = (α_ _ _ _).inv ≫ (α_ _ _ _).inv
    monoidal
  triangle _ _ := by
    apply Hom₂.ext
    show (α_ _ _ _).inv ≫ (ρ_ _).hom ▷ _ = _ ◁ (λ_ _).hom
    monoidal

variable (f) in
/-- The canonical functor `D → Cn(f)` as a pseudofunctor `LocallyDiscrete D ⥤ᵖ Cn(f)`: the
identity on objects, `g ↦ ofHom f g` on 1-morphisms, with `ofHom (g ≫ h) ≅ ofHom g ∘ ofHom h`
given by `ρ⁻¹ : 1 → 1 ⊗ 1` and `ofHom (𝟙 X)` the identity of `Cn(f)`.
See more: Lurie, On the classification of topological field theories, Remark 4.3.16.
Catalogue: qt-con-canonical-functor-d-cn-f. -/
def ofHomPseudofunctor : Pseudofunctor (LocallyDiscrete D) (MonoidalCone f) :=
  LocallyDiscrete.mkPseudofunctor (B₀ := D) (C := MonoidalCone f) (fun X => X)
    (fun g => ofHom f g) (fun X => Iso.refl (ofHom f (𝟙 X)))
    (fun g h => Hom₂.isoMk (a := ofHom f (g ≫ h)) (b := (ofHom f g).comp (ofHom f h))
      (ρ_ (𝟙_ C)).symm (by
      rw [Iso.symm_hom]
      calc _ = (f.map (ρ_ (𝟙_ C)).inv ≫ Functor.OplaxMonoidal.δ f (𝟙_ C) (𝟙_ C) ≫
              _ ◁ Functor.OplaxMonoidal.η f ≫ (ρ_ _).hom) ▷ _ ≫ (ofHom f (g ≫ h)).hom := by
            simp only [Hom.comp, ofHom, MonoidalCategory.whiskerLeft_comp, Category.assoc]
            rw [whisker_exchange_assoc, leftUnitor_naturality_assoc]
            monoidal
        _ = _ := by
          rw [Functor.OplaxMonoidal.right_unitality_hom, ← Functor.map_comp,
            Iso.inv_hom_id, Functor.map_id, id_whiskerRight]
          exact Category.id_comp _))
    (fun _ _ _ => by
      have h {X Y : D} {a b : Hom f X Y} (p : a = b) :
          Hom₂.map (eqToHom p) = eqToHom (congrArg Hom.obj p) := by
        subst p
        rfl
      apply Hom₂.ext
      rw [h]
      refine Eq.trans ?_ (eqToHom_refl _ _).symm
      show (ρ_ _).inv ≫ _ ◁ (ρ_ _).inv ≫ (α_ _ _ _).inv ≫ (ρ_ _).hom ▷ _ ≫ (ρ_ _).hom = 𝟙 (𝟙_ C)
      monoidal)
    (fun _ => by
      have h {X Y : D} {a b : Hom f X Y} (p : a = b) :
          Hom₂.map (eqToHom p) = eqToHom (congrArg Hom.obj p) := by
        subst p
        rfl
      apply Hom₂.ext
      rw [h]
      refine Eq.trans ?_ (eqToHom_refl _ _).symm
      show (ρ_ _).inv ≫ _ ◁ 𝟙 _ ≫ (ρ_ _).hom = 𝟙 (𝟙_ C)
      monoidal)
    (fun _ => by
      have h {X Y : D} {a b : Hom f X Y} (p : a = b) :
          Hom₂.map (eqToHom p) = eqToHom (congrArg Hom.obj p) := by
        subst p
        rfl
      apply Hom₂.ext
      rw [h]
      refine Eq.trans ?_ (eqToHom_refl _ _).symm
      show (ρ_ _).inv ≫ 𝟙 _ ▷ _ ≫ (λ_ _).hom = 𝟙 (𝟙_ C)
      monoidal)

end MonoidalCone

end CategoryTheory

namespace ComplementaryLemmas

/-- The edges of the graph of a tower: one from `k + 1` to `k` for every natural number `k`. -/
inductive TowerEdge : ℕ → ℕ → Type
  | down (k : ℕ) : TowerEdge (k + 1) k

/-- The graph of a tower `⋯ → X 2 → X 1 → X 0`, with the natural numbers as its vertices. -/
def TowerGraph : Type := ℕ

instance : Quiver TowerGraph := ⟨TowerEdge⟩

variable {C : Type*} [Category C] {X : ℕ → C ⥤ TopCat.{u}} (r : ∀ k, X (k + 1) ⟶ X k)

/-- The spaces and maps of a tower of functors at an object. -/
def towerDiagramAt (T : C) : TowerGraph ⥤q TopCat.{u} where
  obj k := (X k).obj T
  map
    | .down k => (r k).app T

/-- The homotopy limit of a tower of functors with values in spaces. Its value at an object `T` is
the homotopy limit of the spaces `X k T`: a point is a sequence of points `x k` of `X k T` with
paths from the image of `x (k + 1)` to `x k`. -/
def towerHomotopyLimit : C ⥤ TopCat.{u} where
  obj T := TopCat.of (TopCat.HomotopyLimit (towerDiagramAt r T))
  map f := TopCat.ofHom (homotopyLimitMap (fun k => ((X k).map f).hom) fun
    | _, _, .down k, x => (ConcreteCategory.congr_hom ((r k).naturality f) x).symm)
  map_id T := by
    ext p
    exact homotopyLimit_ext (fun k => ConcreteCategory.congr_hom ((X k).map_id T) _)
      fun _ b _ _ => ConcreteCategory.congr_hom ((X b).map_id T) _
  map_comp f g := by
    ext p
    exact homotopyLimit_ext (fun k => ConcreteCategory.congr_hom ((X k).map_comp f g) _)
      fun _ b _ _ => ConcreteCategory.congr_hom ((X b).map_comp f g) _

end ComplementaryLemmas

namespace CategoryTheory.Theta

/-- The geometric enrichment `Bordᶠʳ_n(X) = lim_k Tangᶠʳ_{n⊂n+k}(B^k X)`, a limit up to homotopy:
the value at a cell `T` is the homotopy limit of the tower of the spaces `∫_{ℝᵏ × j(T)} F_k` along
the restrictions `r_k`, where `F_k` is the coefficient sheaf of the `k`-fold deloop `B^k X` and
`P k = ℝᵏ × −`. The functors `j` and `P`, the disks `E k`, the coefficients `F k` and the
restrictions `r` are inputs: this is `Bordᶠʳ_n(X)` when they are the ones of the source.
See more: Ayala–Francis, The cobordism hypothesis, Definition 5.7.
Catalogue: qt-def-geometric-enrichment-of-the-cobordism-category-bord-fr-n-x. -/
noncomputable def framedBordismEnrichment {n : ℕ} {N : Type*} [Category N] {M : ℕ → Type u}
    [∀ k, Category.{u} (M k)] (j : (ZeroPointed n)ᵒᵖ ⥤ N) (P : ∀ k, N ⥤ M k)
    (E : ∀ k, ObjectProperty (M k)) (F : ∀ k, (E k).FullSubcategory ⥤ TopCat.{u})
    (r : ∀ k, geometricTangleEnrichment j (P (k + 1)) (E (k + 1)) (F (k + 1)) ⟶
      geometricTangleEnrichment j (P k) (E k) (F k)) :
    (ZeroPointed n)ᵒᵖ ⥤ TopCat.{u} :=
  ComplementaryLemmas.towerHomotopyLimit
    (X := fun k => geometricTangleEnrichment j (P k) (E k) (F k)) r

end CategoryTheory.Theta
