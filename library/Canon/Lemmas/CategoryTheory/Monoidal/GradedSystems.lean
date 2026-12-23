import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Graded systems of objects

Let symmetric monoidal categories with pullback functors be given over the objects of a category
`S`, and let `U` be a commutative monoid object.  A graded system consists of sets of indices that
are functorial on `S`, with a degree, a morphism to `U`, and of compatible objects for all indices.
Graded systems are a symmetric monoidal category: the tensor product has the pairs of indices, with
the products of degrees.  Everything is defined index by index, so the coherence is that of the
given monoidal categories.

## Main definitions and results

* `CategoryTheory.TensorPullback 𝒜`: the pullback functors.
* `CategoryTheory.GradedSystem F U`: the graded systems, a symmetric monoidal category.
-/

universe w v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

section Monoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (G : C ⥤ D)

theorem map_associator_tensorHom [G.Monoidal] {a b c : C} {a' b' c' : D} (x : G.obj a ⟶ a')
    (y : G.obj b ⟶ b') (z : G.obj c ⟶ c') :
    G.map (α_ a b c).hom ≫ δ G a (b ⊗ c) ≫ (x ⊗ₘ (δ G b c ≫ (y ⊗ₘ z))) =
      (δ G (a ⊗ b) c ≫ ((δ G a b ≫ (x ⊗ₘ y)) ⊗ₘ z)) ≫ (α_ a' b' c').hom := by
  have h₁ : x ⊗ₘ (δ G b c ≫ (y ⊗ₘ z)) = _ ◁ δ G b c ≫ (x ⊗ₘ y ⊗ₘ z) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  have h₂ : (δ G a b ≫ (x ⊗ₘ y)) ⊗ₘ z = δ G a b ▷ _ ≫ ((x ⊗ₘ y) ⊗ₘ z) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  rw [h₁, h₂, Category.assoc, Category.assoc, associator_naturality,
    Functor.OplaxMonoidal.associativity_assoc]

theorem map_leftUnitor_tensorHom [G.Monoidal] {a : C} {a' : D} (x : G.obj a ⟶ a') :
    G.map (λ_ a).hom ≫ x = (δ G (𝟙_ C) a ≫ (η G ⊗ₘ x)) ≫ (λ_ a').hom := by
  rw [tensorHom_def, Category.assoc, Category.assoc, leftUnitor_naturality, map_leftUnitor,
    Category.assoc, Category.assoc]

theorem map_rightUnitor_tensorHom [G.Monoidal] {a : C} {a' : D} (x : G.obj a ⟶ a') :
    G.map (ρ_ a).hom ≫ x = (δ G a (𝟙_ C) ≫ (x ⊗ₘ η G)) ≫ (ρ_ a').hom := by
  rw [tensorHom_def', Category.assoc, Category.assoc, rightUnitor_naturality, map_rightUnitor,
    Category.assoc, Category.assoc]

theorem map_braiding_tensorHom [BraidedCategory C] [BraidedCategory D] [G.Braided] {a b : C}
    {a' b' : D} (x : G.obj a ⟶ a') (y : G.obj b ⟶ b') :
    G.map (β_ a b).hom ≫ δ G b a ≫ (y ⊗ₘ x) = (δ G a b ≫ (x ⊗ₘ y)) ≫ (β_ a' b').hom := by
  simp

end Monoidal

variable {S : Type u₁} [Category.{v₁} S] (𝒜 : S → Type u₂) [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)]

/-- Pullback functors between symmetric monoidal categories. -/
structure TensorPullback where
  /-- The pullback functors. -/
  map {A B : S} (f : A ⟶ B) : 𝒜 B ⥤ 𝒜 A
  [braided {A B : S} (f : A ⟶ B) : (map f).Braided]
  /-- The pullback functors of composites. -/
  comp {A B C : S} {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C} (w : f ≫ g = h) : map g ⋙ map f ≅ map h
  [isMonoidal_comp {A B C : S} {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C} (w : f ≫ g = h) :
    NatTrans.IsMonoidal (comp w).hom]
  comp_assoc {A B C D : S} {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ D} {fg : A ⟶ C} {gh : B ⟶ D}
    {fgh : A ⟶ D} (w₁ : f ≫ g = fg) (w₂ : g ≫ h = gh) (w₃ : f ≫ gh = fgh) (w₄ : fg ≫ h = fgh)
    (c : 𝒜 D) : (map f).map ((comp w₂).hom.app c) ≫ (comp w₃).hom.app c =
      (comp w₁).hom.app ((map h).obj c) ≫ (comp w₄).hom.app c
  isEquivalence_id (A : S) : (map (𝟙 A)).IsEquivalence

variable {𝒜} (F : TensorPullback 𝒜) (U : S)

namespace TensorPullback

variable {A B C : S}

instance (f : A ⟶ B) : (F.map f).Braided :=
  F.braided f

instance {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C} (w : f ≫ g = h) :
    NatTrans.IsMonoidal (F.comp w).hom :=
  F.isMonoidal_comp w

instance (A : S) : (F.map (𝟙 A)).IsEquivalence :=
  F.isEquivalence_id A

end TensorPullback

/-- A system of objects with degrees. -/
structure GradedSystem where
  /-- The indices. -/
  index : S → Type w
  /-- Restriction of indices. -/
  restrict {A B : S} (f : A ⟶ B) : index B → index A
  restrict_comp {A B C : S} (f : A ⟶ B) (g : B ⟶ C) (i : index C) :
    restrict (f ≫ g) i = restrict f (restrict g i)
  /-- The degree of an index. -/
  degree {A : S} (i : index A) : A ⟶ U
  degree_restrict {A B : S} (f : A ⟶ B) (i : index B) : degree (restrict f i) = f ≫ degree i
  /-- The objects. -/
  obj {A : S} (i : index A) : 𝒜 A
  /-- Restrictions of indices have the pullbacks as objects. -/
  iso {A B : S} (f : A ⟶ B) {i : index B} {j : index A} (h : restrict f i = j) :
    (F.map f).obj (obj i) ≅ obj j
  iso_comp {A B C : S} {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C} (w : f ≫ g = h) {i : index C}
    {j : index B} {l : index A} (h₁ : restrict g i = j) (h₂ : restrict f j = l)
    (h₃ : restrict h i = l) : (F.map f).map (iso g h₁).hom ≫ (iso f h₂).hom =
      (F.comp w).hom.app (obj i) ≫ (iso h h₃).hom

namespace GradedSystem

variable {F U}

/-- A morphism of graded systems. -/
structure Hom (X Y : GradedSystem.{w} F U) where
  /-- The map of indices. -/
  index {A : S} (i : X.index A) : Y.index A
  restrict_index {A B : S} (f : A ⟶ B) (i : X.index B) :
    Y.restrict f (index i) = index (X.restrict f i)
  degree_index {A : S} (i : X.index A) : Y.degree (index i) = X.degree i
  /-- The morphisms of objects. -/
  app {A : S} (i : X.index A) : X.obj i ⟶ Y.obj (index i)
  naturality {A B : S} (f : A ⟶ B) {i : X.index B} {j : X.index A} (h : X.restrict f i = j)
    (h' : Y.restrict f (index i) = index j) : (F.map f).map (app i) ≫ (Y.iso f h').hom =
      (X.iso f h).hom ≫ app j

attribute [reassoc] Hom.naturality

instance : Category (GradedSystem.{w} F U) where
  Hom := Hom
  id X :=
    { index i := i
      restrict_index _ _ := rfl
      degree_index _ := rfl
      app _ := 𝟙 _
      naturality f _ _ _ _ := by simp }
  comp φ ψ :=
    { index i := ψ.index (φ.index i)
      restrict_index f i := by rw [ψ.restrict_index, φ.restrict_index]
      degree_index i := by rw [ψ.degree_index, φ.degree_index]
      app i := φ.app i ≫ ψ.app (φ.index i)
      naturality f i j h h' := by
        rw [Functor.map_comp, Category.assoc, ψ.naturality f ((φ.restrict_index f i).trans (by rw [h])),
          φ.naturality_assoc f h] }

variable {X Y Z : GradedSystem.{w} F U}

theorem hom_ext {φ ψ : X ⟶ Y} (h : ∀ {A : S} (i : X.index A), φ.index i = ψ.index i)
    (h' : ∀ {A : S} (i : X.index A), φ.app i ≍ ψ.app i) : φ = ψ := by
  obtain ⟨a, _, _, b, _⟩ := φ
  obtain ⟨a', _, _, b', _⟩ := ψ
  obtain rfl : @a = @a' := by
    funext A i
    exact h i
  obtain rfl : @b = @b' := by
    funext A i
    exact eq_of_heq (h' i)
  rfl

section IsoMk

variable (e : ∀ A, X.index A ≃ Y.index A)
  (he : ∀ {A B : S} (f : A ⟶ B) (i : X.index B), Y.restrict f (e B i) = e A (X.restrict f i))
  (hd : ∀ {A : S} (i : X.index A), Y.degree (e A i) = X.degree i)
  (a : ∀ {A : S} (i : X.index A), X.obj i ≅ Y.obj (e A i))
  (ha : ∀ {A B : S} (f : A ⟶ B) {i : X.index B} {j : X.index A} (h : X.restrict f i = j)
    (h' : Y.restrict f (e B i) = e A j), (F.map f).map (a i).hom ≫ (Y.iso f h').hom =
      (X.iso f h).hom ≫ (a j).hom)

include ha in
theorem naturality_inv {A B : S} (f : A ⟶ B) {i : Y.index B} {j : Y.index A} {i' : X.index B}
    {j' : X.index A} (hi : e B i' = i) (hj : e A j' = j) (h : Y.restrict f i = j)
    (h' : X.restrict f i' = j') :
    (F.map f).map (eqToHom (congrArg Y.obj hi.symm) ≫ (a i').inv) ≫ (X.iso f h').hom =
      (Y.iso f h).hom ≫ eqToHom (congrArg Y.obj hj.symm) ≫ (a j').inv := by
  subst hi hj
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp, Iso.eq_comp_inv,
    Category.assoc, ← ha f h' h, ← Functor.map_comp_assoc, Iso.inv_hom_id, Functor.map_id,
    Category.id_comp]

/-- Isomorphisms of graded systems. -/
def isoMk : X ≅ Y where
  hom := ⟨fun {A} => e A, he, hd, fun i => (a i).hom, ha⟩
  inv :=
    { index {A} i := (e A).symm i
      restrict_index {A B} f i := by
        refine (e A).injective ?_
        rw [← he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      degree_index i := by rw [← hd, Equiv.apply_symm_apply]
      app {A} i := eqToHom (congrArg Y.obj ((e A).apply_symm_apply i).symm) ≫ (a _).inv
      naturality {A B} f i j h h' := naturality_inv e a ha f ((e B).apply_symm_apply i)
        ((e A).apply_symm_apply j) h h' }
  hom_inv_id := hom_ext (fun {A} i => (e A).symm_apply_apply i) fun {A} i => by
    have h (i' : X.index A) (hi : i' = i) :
        (a i).hom ≫ eqToHom (congrArg (fun l => Y.obj (e A l)) hi.symm) ≫ (a i').inv ≍
          𝟙 (X.obj i) := by
      subst hi
      rw [eqToHom_refl, Category.id_comp, Iso.hom_inv_id]
    exact h _ ((e A).symm_apply_apply i)
  inv_hom_id := hom_ext (fun {A} i => (e A).apply_symm_apply i) fun {A} i => by
    refine (heq_of_eq ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (a _).inv_hom_id).trans (Category.comp_id _)))).trans ?_
    exact eqToHom_heq_id_dom _ _ _

end IsoMk

section Tensor

attribute [local instance] Hom.monoid Hom.commMonoid

variable [CartesianMonoidalCategory S] [BraidedCategory S] [MonObj U] [IsCommMonObj U]

variable (X Y) in
/-- The tensor product has the pairs of indices. -/
def tensorObj : GradedSystem.{w} F U where
  index A := X.index A × Y.index A
  restrict f i := (X.restrict f i.1, Y.restrict f i.2)
  restrict_comp f g i := Prod.ext (X.restrict_comp f g i.1) (Y.restrict_comp f g i.2)
  degree i := X.degree i.1 * Y.degree i.2
  degree_restrict f i := by
    rw [X.degree_restrict, Y.degree_restrict, MonObj.comp_mul]
  obj i := X.obj i.1 ⊗ Y.obj i.2
  iso f _ _ h := (μIso (F.map f) _ _).symm ≪≫
    (X.iso f (Prod.ext_iff.1 h).1 ⊗ᵢ Y.iso f (Prod.ext_iff.1 h).2)
  iso_comp {A B C f g h} w i j l h₁ h₂ h₃ := by
    have a := X.iso_comp w (Prod.ext_iff.1 h₁).1 (Prod.ext_iff.1 h₂).1 (Prod.ext_iff.1 h₃).1
    have b := Y.iso_comp w (Prod.ext_iff.1 h₁).2 (Prod.ext_iff.1 h₂).2 (Prod.ext_iff.1 h₃).2
    have c : ((F.comp w).hom.app (X.obj i.1) ⊗ₘ (F.comp w).hom.app (Y.obj i.2)) =
        μ (F.map f) _ _ ≫ (F.map f).map (μ (F.map g) _ _) ≫
          (F.comp w).hom.app (X.obj i.1 ⊗ Y.obj i.2) ≫ δ (F.map h) _ _ := by
      have c := NatTrans.IsMonoidal.tensor (τ := (F.comp w).hom) (X.obj i.1) (Y.obj i.2)
      rw [comp_μ, Category.assoc] at c
      rw [reassoc_of% c, μ_δ, Category.comp_id]
    simp only [Iso.trans_hom, Iso.symm_hom, μIso_inv, tensorIso_hom, Functor.map_comp,
      Category.assoc]
    rw [← δ_natural_assoc, tensorHom_comp_tensorHom, a, b, ← tensorHom_comp_tensorHom, c]
    simp

variable (F U) in
/-- The unit has one index. -/
def unit : GradedSystem.{w} F U where
  index _ := PUnit
  restrict _ i := i
  restrict_comp _ _ _ := rfl
  degree _ := 1
  degree_restrict f _ := (MonObj.comp_one f).symm
  obj {A} _ := 𝟙_ (𝒜 A)
  iso f _ _ _ := (εIso (F.map f)).symm
  iso_comp {A B C f g h} w i j l h₁ h₂ h₃ := by
    have c := NatTrans.IsMonoidal.unit (τ := (F.comp w).hom)
    rw [comp_ε, Category.assoc] at c
    simp only [Iso.symm_hom, εIso_inv]
    rw [← cancel_epi (ε (F.map f) ≫ (F.map f).map (ε (F.map g))), Category.assoc, Category.assoc,
      reassoc_of% c, ε_η, ← Functor.map_comp_assoc, ε_η, Functor.map_id, Category.id_comp, ε_η]

/-- The tensor product of morphisms. -/
def tensorHom {X' Y' : GradedSystem.{w} F U} (φ : X ⟶ X') (ψ : Y ⟶ Y') :
    tensorObj X Y ⟶ tensorObj X' Y' where
  index i := (φ.index i.1, ψ.index i.2)
  restrict_index f i := Prod.ext (φ.restrict_index f i.1) (ψ.restrict_index f i.2)
  degree_index i := congrArg₂ (· * ·) (φ.degree_index i.1) (ψ.degree_index i.2)
  app i := φ.app i.1 ⊗ₘ ψ.app i.2
  naturality f i j h h' := by
    have a := φ.naturality f (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h').1
    have b := ψ.naturality f (Prod.ext_iff.1 h).2 (Prod.ext_iff.1 h').2
    simp only [tensorObj, Iso.trans_hom, Iso.symm_hom, μIso_inv, tensorIso_hom, Category.assoc]
    rw [← δ_natural_assoc, tensorHom_comp_tensorHom, a, b, tensorHom_comp_tensorHom]

/-- The associator, index by index. -/
def associator (X Y Z : GradedSystem.{w} F U) :
    tensorObj (tensorObj X Y) Z ≅ tensorObj X (tensorObj Y Z) :=
  isoMk (fun _ => Equiv.prodAssoc _ _ _) (fun _ _ => rfl) (fun _ => (mul_assoc _ _ _).symm)
    (fun i => α_ (X.obj i.1.1) (Y.obj i.1.2) (Z.obj i.2)) fun f _ _ _ _ =>
      map_associator_tensorHom (F.map f) _ _ _

/-- The left unitor, index by index. -/
def leftUnitor (X : GradedSystem.{w} F U) : tensorObj (unit F U) X ≅ X :=
  isoMk (fun _ => Equiv.punitProd _) (fun _ _ => rfl) (fun _ => (one_mul _).symm)
    (fun i => λ_ (X.obj i.2)) fun f _ _ _ _ => map_leftUnitor_tensorHom (F.map f) _

/-- The right unitor, index by index. -/
def rightUnitor (X : GradedSystem.{w} F U) : tensorObj X (unit F U) ≅ X :=
  isoMk (fun _ => Equiv.prodPUnit _) (fun _ _ => rfl) (fun _ => (mul_one _).symm)
    (fun i => ρ_ (X.obj i.1)) fun f _ _ _ _ => map_rightUnitor_tensorHom (F.map f) _

/-- The braiding, index by index. -/
def braiding (X Y : GradedSystem.{w} F U) : tensorObj X Y ≅ tensorObj Y X :=
  isoMk (fun _ => Equiv.prodComm _ _) (fun _ _ => rfl) (fun _ => mul_comm _ _)
    (fun i => β_ (X.obj i.1) (Y.obj i.2)) fun f _ _ _ _ => map_braiding_tensorHom (F.map f) _ _

instance : MonoidalCategoryStruct (GradedSystem.{w} F U) where
  tensorObj X Y := tensorObj X Y
  tensorHom φ ψ := tensorHom φ ψ
  whiskerLeft X _ _ φ := tensorHom (𝟙 X) φ
  whiskerRight φ Y := tensorHom φ (𝟙 Y)
  tensorUnit := unit.{w} F U
  associator X Y Z := associator X Y Z
  leftUnitor X := leftUnitor X
  rightUnitor X := rightUnitor X

instance : MonoidalCategory (GradedSystem.{w} F U) :=
  .ofTensorHom
    (id_tensorHom_id := fun X Y => hom_ext (fun _ => rfl) fun _ => heq_of_eq (id_tensorHom_id _ _))
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun φ ψ φ' ψ' => hom_ext (fun _ => rfl) fun _ => heq_of_eq
      (tensorHom_comp_tensorHom _ _ _ _))
    (associator_naturality := fun φ ψ θ => hom_ext (fun _ => rfl) fun _ => heq_of_eq
      (associator_naturality _ _ _))
    (leftUnitor_naturality := fun {X Y} φ => hom_ext (fun _ => rfl) fun i => heq_of_eq
      (show (𝟙 _ ⊗ₘ φ.app i.2) ≫ (λ_ _).hom = (λ_ (X.obj i.2)).hom ≫ φ.app i.2 by simp))
    (rightUnitor_naturality := fun {X Y} φ => hom_ext (fun _ => rfl) fun i => heq_of_eq
      (show (φ.app i.1 ⊗ₘ 𝟙 _) ≫ (ρ_ _).hom = (ρ_ (X.obj i.1)).hom ≫ φ.app i.1 by simp))
    (pentagon := fun W X Y Z => hom_ext (fun _ => rfl) fun i => heq_of_eq
      (show ((α_ (W.obj i.1.1.1) (X.obj i.1.1.2) (Y.obj i.1.2)).hom ⊗ₘ 𝟙 (Z.obj i.2)) ≫
          (α_ _ _ _).hom ≫ (𝟙 _ ⊗ₘ (α_ _ _ _).hom) = (α_ _ _ _).hom ≫ (α_ _ _ _).hom by simp))
    (triangle := fun X Y => hom_ext (fun _ => rfl) fun i => heq_of_eq
      (show (α_ (X.obj i.1.1) (𝟙_ _) (Y.obj i.2)).hom ≫ (𝟙 _ ⊗ₘ (λ_ _).hom) =
        (ρ_ _).hom ⊗ₘ 𝟙 _ by simp))

instance : SymmetricCategory (GradedSystem.{w} F U) where
  braiding X Y := braiding X Y
  braiding_naturality_right X Y Z φ := hom_ext (fun _ => rfl) fun i => heq_of_eq
    (show (𝟙 (X.obj i.1) ⊗ₘ φ.app i.2) ≫ (β_ _ _).hom =
      (β_ _ _).hom ≫ (φ.app i.2 ⊗ₘ 𝟙 _) by simp)
  braiding_naturality_left φ Z := hom_ext (fun _ => rfl) fun i => heq_of_eq
    (show (φ.app i.1 ⊗ₘ 𝟙 (Z.obj i.2)) ≫ (β_ _ _).hom =
      (β_ _ _).hom ≫ (𝟙 _ ⊗ₘ φ.app i.1) by simp)
  hexagon_forward X Y Z := hom_ext (fun _ => rfl) fun i => heq_of_eq
    (show (α_ (X.obj i.1.1) (Y.obj i.1.2) (Z.obj i.2)).hom ≫ (β_ _ _).hom ≫ (α_ _ _ _).hom =
      ((β_ _ _).hom ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom ≫ (𝟙 _ ⊗ₘ (β_ _ _).hom) by simp)
  hexagon_reverse X Y Z := hom_ext (fun _ => rfl) fun i => heq_of_eq
    (show (𝟙 _ ≫ (α_ (X.obj i.1) (Y.obj i.2.1) (Z.obj i.2.2)).inv) ≫ (β_ _ _).hom ≫
        𝟙 _ ≫ (α_ _ _ _).inv = (𝟙 _ ⊗ₘ (β_ _ _).hom) ≫ (𝟙 _ ≫ (α_ _ _ _).inv) ≫
          ((β_ _ _).hom ⊗ₘ 𝟙 _) by simp)
  symmetry X Y := hom_ext (fun _ => rfl) fun i => heq_of_eq
    (SymmetricCategory.symmetry (X.obj i.1) (Y.obj i.2))

end Tensor

end GradedSystem

end CategoryTheory

end
