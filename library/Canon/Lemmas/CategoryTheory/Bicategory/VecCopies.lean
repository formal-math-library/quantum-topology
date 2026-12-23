/-
Copies of the one-object 2-category of finite-dimensional vector spaces.
-/
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Copies of the one-object 2-category of finite-dimensional vector spaces

Let `k` be a field and `r` an equivalence relation on a type `I`.  The bicategory `VecCopies k r`
has the elements of `I` as objects; a 1-morphism from `i` to `j` is a finite-dimensional vector
space over `k` which is zero unless `i` and `j` are related; 1-morphisms are composed by the tensor
product and 2-morphisms are linear maps.  So the category of 1-morphisms from `i` to `j` is that
of finite-dimensional vector spaces when `i` and `j` are related, and is zero otherwise.

* For `I` a point this is the one-object 2-category of finite-dimensional vector spaces.
* For `r` the equality it is a disjoint union of copies of that 2-category, one for each `i`.
* For `r` the relation relating everything it is a point made thick: all its objects are
  equivalent.

The file uses Mathlib only, so that it can serve as a model in tests of several notions.

## Main results

* `CategoryTheory.VecCopies.instBicategory`, the preadditive and linear structures on the
  categories of 1-morphisms, and `whiskerLeft_add`, `add_whiskerRight`, `whiskerLeft_smul`,
  `smul_whiskerRight`.
* `simple_iff`: the simple 1-morphisms are the lines; `exists_bicone_simple`: each 1-morphism is a
  finite direct sum of lines; `comp_ne_zero`, `instIsIdempotentComplete`, `subsingleton_simpleClass`.
* `isLeftAdjoint`, `isRightAdjoint`: each 1-morphism has both adjoints, given by the dual space.
* `nonempty_equivalence_iff`: two objects are equivalent exactly when they are related.
* `exists_equivalence_of_fullyFaithful`: a 1-morphism which is fully faithful under
  postcomposition is, up to isomorphism, the 1-morphism of an equivalence.
* `exists_not_isZero_iff`: there is a nonzero 1-morphism from `i` to `j` exactly when they are
  related.
* `infinite_simple`: over an infinite field there are infinitely many simple 1-morphisms between
  two related objects, although they form one isomorphism class.
-/

namespace CategoryTheory

open Limits MonoidalCategory

/-- The objects of the bicategory of copies of the 2-category of finite-dimensional vector spaces
over `k`, indexed by `I` and glued along the equivalence relation `r`. -/
structure VecCopies (k : Type) [Field k] {I : Type} (r : Setoid I) where
  /-- The index of the object. -/
  as : I

namespace VecCopies

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type} [Field k] {I : Type} {r : Setoid I}

variable (k r) in
/-- The objects are the elements of the index type. -/
def equiv : VecCopies k r ≃ I where
  toFun := as
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### Tensor products and duals of zero spaces -/

variable (k) in
/-- The tensor product of a zero space with a finite-dimensional vector space is zero. -/
theorem isZero_tensor_left {V W : FGModuleCat.{0} k} (h : IsZero V) : IsZero (V ⊗ W) := by
  rw [IsZero.iff_id_eq_zero] at h ⊢
  rw [← id_tensorHom_id, h, MonoidalPreadditive.zero_tensor]

variable (k) in
/-- The tensor product of a finite-dimensional vector space with a zero space is zero. -/
theorem isZero_tensor_right {V W : FGModuleCat.{0} k} (h : IsZero W) : IsZero (V ⊗ W) := by
  rw [IsZero.iff_id_eq_zero] at h ⊢
  rw [← id_tensorHom_id, h, MonoidalPreadditive.tensor_zero]

variable (k) in
/-- The dual of a zero space is zero. -/
theorem isZero_rightDual {V : FGModuleCat.{0} k} (h : IsZero V) : IsZero Vᘁ := by
  rw [IsZero.iff_id_eq_zero]
  have h0 : η_ V Vᘁ = 0 := (isZero_tensor_left k h).eq_of_tgt _ _
  have := ExactPairing.coevaluation_evaluation V Vᘁ
  rw [h0, MonoidalPreadditive.whiskerLeft_zero, zero_comp] at this
  have h2 : (ρ_ Vᘁ).hom = 0 := by
    rw [← cancel_mono (λ_ Vᘁ).inv, ← this, zero_comp]
  rw [← cancel_epi (ρ_ Vᘁ).hom, h2, zero_comp, zero_comp]

variable (k) in
/-- A finite direct sum of zero spaces is zero. -/
theorem isZero_biproduct {J : Type} [Finite J] (F : J → FGModuleCat.{0} k)
    (h : ∀ x, IsZero (F x)) : IsZero (⨁ F) := by
  have := Fintype.ofFinite J
  rw [IsZero.iff_id_eq_zero, ← biproduct.total]
  exact Finset.sum_eq_zero fun x _ => by rw [(h x).eq_of_tgt (biproduct.π F x) 0, zero_comp]

variable (k) in
/-- The line is not zero. -/
theorem not_isZero_unit : ¬IsZero (𝟙_ (FGModuleCat.{0} k)) := fun h => by
  have h0 := h.eq_of_src (𝟙 (𝟙_ (FGModuleCat.{0} k))) 0
  have h1 := congrArg
    (fun f : 𝟙_ (FGModuleCat.{0} k) ⟶ 𝟙_ (FGModuleCat.{0} k) => f.hom.hom (1 : k)) h0
  exact one_ne_zero (α := k) h1

/-! ### The bicategory -/

/-- A 1-morphism of `VecCopies k r` from `i` to `j`: a finite-dimensional vector space, which is
zero unless `i` and `j` are related. -/
structure Hom₁ (i j : VecCopies k r) where
  /-- The underlying vector space. -/
  obj : FGModuleCat.{0} k
  /-- The space is zero unless the two objects are related. -/
  isZero : ¬r i.as j.as → IsZero obj

/-- The 2-morphisms are the linear maps. -/
instance (i j : VecCopies k r) : Category (Hom₁ i j) where
  Hom V W := V.obj ⟶ W.obj
  id V := 𝟙 V.obj
  comp f g := f ≫ g

/-- An isomorphism of the underlying spaces is an isomorphism of 1-morphisms. -/
abbrev isoMk {i j : VecCopies k r} {V W : Hom₁ i j} (e : V.obj ≅ W.obj) : V ≅ W :=
  ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩

/-- The identity 1-morphism: the line. -/
abbrev id₁ (i : VecCopies k r) : Hom₁ i i := ⟨𝟙_ _, fun h => absurd (r.refl _) h⟩

/-- Composition of 1-morphisms: the tensor product. -/
abbrev comp₁ {i j l : VecCopies k r} (V : Hom₁ i j) (W : Hom₁ j l) : Hom₁ i l :=
  ⟨V.obj ⊗ W.obj, fun h => by
    by_cases h₁ : r i.as j.as
    · exact isZero_tensor_right k (W.isZero fun h₂ => h (r.trans h₁ h₂))
    · exact isZero_tensor_left k (V.isZero h₁)⟩

/-- Whiskering on the left. -/
abbrev whiskerLeft₁ {i j l : VecCopies k r} (V : Hom₁ i j) {W W' : Hom₁ j l} (f : W ⟶ W') :
    comp₁ V W ⟶ comp₁ V W' :=
  V.obj ◁ (show W.obj ⟶ W'.obj from f)

/-- Whiskering on the right. -/
abbrev whiskerRight₁ {i j l : VecCopies k r} {V V' : Hom₁ i j} (f : V ⟶ V') (W : Hom₁ j l) :
    comp₁ V W ⟶ comp₁ V' W :=
  (show V.obj ⟶ V'.obj from f) ▷ W.obj

/-- The associator. -/
abbrev associator₁ {i j l m : VecCopies k r} (X : Hom₁ i j) (Y : Hom₁ j l) (Z : Hom₁ l m) :
    comp₁ (comp₁ X Y) Z ≅ comp₁ X (comp₁ Y Z) := isoMk (α_ X.obj Y.obj Z.obj)

/-- The left unitor. -/
abbrev leftUnitor₁ {i j : VecCopies k r} (X : Hom₁ i j) : comp₁ (id₁ i) X ≅ X := isoMk (λ_ X.obj)

/-- The right unitor. -/
abbrev rightUnitor₁ {i j : VecCopies k r} (X : Hom₁ i j) : comp₁ X (id₁ j) ≅ X := isoMk (ρ_ X.obj)

/-- The bicategory of copies of the 2-category of finite-dimensional vector spaces. -/
instance instBicategory : Bicategory (VecCopies k r) where
  Hom i j := Hom₁ i j
  id i := id₁ i
  comp V W := comp₁ V W
  whiskerLeft V _ _ f := whiskerLeft₁ V f
  whiskerRight f Z := whiskerRight₁ f Z
  associator X Y Z := associator₁ X Y Z
  leftUnitor X := leftUnitor₁ X
  rightUnitor X := rightUnitor₁ X
  whiskerLeft_id f g := MonoidalCategory.whiskerLeft_id (C := FGModuleCat.{0} k) f.obj g.obj
  whiskerLeft_comp f _ _ _ η θ :=
    MonoidalCategory.whiskerLeft_comp (C := FGModuleCat.{0} k) f.obj η θ
  id_whiskerLeft η := MonoidalCategory.id_whiskerLeft (C := FGModuleCat.{0} k) η
  comp_whiskerLeft f g h h' η :=
    MonoidalCategory.tensor_whiskerLeft (C := FGModuleCat.{0} k) f.obj g.obj (Z := h.obj)
      (Z' := h'.obj) η
  id_whiskerRight f g := MonoidalCategory.id_whiskerRight (C := FGModuleCat.{0} k) f.obj g.obj
  comp_whiskerRight η θ i := MonoidalCategory.comp_whiskerRight (C := FGModuleCat.{0} k) η θ i.obj
  whiskerRight_id η := MonoidalCategory.whiskerRight_id (C := FGModuleCat.{0} k) η
  whiskerRight_comp {_ _ _ _ f f'} η g h :=
    MonoidalCategory.whiskerRight_tensor (C := FGModuleCat.{0} k) (X := f.obj) (X' := f'.obj) η
      g.obj h.obj
  whisker_assoc f g g' η h :=
    MonoidalCategory.whisker_assoc (C := FGModuleCat.{0} k) f.obj (Y := g.obj) (Y' := g'.obj) η
      h.obj
  whisker_exchange η θ := MonoidalCategory.whisker_exchange (C := FGModuleCat.{0} k) η θ
  pentagon f g h i := MonoidalCategory.pentagon (C := FGModuleCat.{0} k) f.obj g.obj h.obj i.obj
  triangle f g := MonoidalCategory.triangle (C := FGModuleCat.{0} k) f.obj g.obj

/-- The 1-morphism given by a vector space, between two related objects. -/
abbrev ofRel {i j : VecCopies k r} (h : r i.as j.as) (W : FGModuleCat.{0} k) : i ⟶ j :=
  ⟨W, fun h' => absurd h h'⟩

/-- The line, as a 1-morphism between two related objects. -/
abbrev line {i j : VecCopies k r} (h : r i.as j.as) : i ⟶ j := ofRel h (𝟙_ _)

/-! ### Linear structure -/

/-- The 2-morphisms between two 1-morphisms from `i` to `j` are linear maps, so the category of
1-morphisms from `i` to `j` is preadditive. -/
instance instPreadditive (i j : VecCopies k r) : Preadditive (i ⟶ j) where
  homGroup V W := inferInstanceAs (AddCommGroup (V.obj ⟶ W.obj))
  add_comp _ _ _ f g h := Preadditive.add_comp (C := FGModuleCat.{0} k) _ _ _ f g h
  comp_add _ _ _ f g h := Preadditive.comp_add (C := FGModuleCat.{0} k) _ _ _ f g h

/-- The category of 1-morphisms from `i` to `j` is linear over `k`, with the multiplication of
linear maps by scalars. -/
instance instLinear (i j : VecCopies k r) : Linear k (i ⟶ j) where
  homModule V W := inferInstanceAs (Module k (V.obj ⟶ W.obj))
  smul_comp _ _ _ c f g := Linear.smul_comp (C := FGModuleCat.{0} k) _ _ _ c f g
  comp_smul _ _ _ f c g := Linear.comp_smul (C := FGModuleCat.{0} k) _ _ _ f c g

section Whisker

open Bicategory

variable {i j l : VecCopies k r}

/-- Whiskering on the left with a 1-morphism is additive in the 2-morphism. -/
theorem whiskerLeft_add (f : i ⟶ j) {g h : j ⟶ l} (η θ : g ⟶ h) :
    f ◁ (η + θ) = f ◁ η + f ◁ θ :=
  MonoidalPreadditive.whiskerLeft_add (C := FGModuleCat.{0} k) (X := f.obj) η θ

/-- Whiskering on the right with a 1-morphism is additive in the 2-morphism. -/
theorem add_whiskerRight {f g : i ⟶ j} (η θ : f ⟶ g) (h : j ⟶ l) :
    (η + θ) ▷ h = η ▷ h + θ ▷ h :=
  MonoidalPreadditive.add_whiskerRight (C := FGModuleCat.{0} k) (X := h.obj) η θ

/-- Whiskering on the left with a 1-morphism commutes with the multiplication of 2-morphisms by
scalars. -/
theorem whiskerLeft_smul (f : i ⟶ j) {g h : j ⟶ l} (c : k) (η : g ⟶ h) :
    f ◁ (c • η) = c • f ◁ η :=
  MonoidalLinear.whiskerLeft_smul (C := FGModuleCat.{0} k) f.obj c η

/-- Whiskering on the right with a 1-morphism commutes with the multiplication of 2-morphisms by
scalars. -/
theorem smul_whiskerRight {f g : i ⟶ j} (c : k) (η : f ⟶ g) (h : j ⟶ l) :
    (c • η) ▷ h = c • η ▷ h :=
  MonoidalLinear.smul_whiskerRight (C := FGModuleCat.{0} k) c η h.obj

end Whisker

/-! ### Zero 1-morphisms -/

/-- A 1-morphism is a zero object exactly when its space is zero. -/
theorem isZero_iff {i j : VecCopies k r} (V : i ⟶ j) : IsZero V ↔ IsZero V.obj := by
  rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero]
  rfl

/-- The identity 1-morphisms are not zero. -/
theorem not_isZero_id (i : VecCopies k r) : ¬IsZero (𝟙 i) := fun h =>
  not_isZero_unit k ((isZero_iff _).1 h)

/-- The line between two related objects is not zero. -/
theorem not_isZero_line {i j : VecCopies k r} (h : r i.as j.as) : ¬IsZero (line h) := fun h' =>
  not_isZero_unit k ((isZero_iff _).1 h')

/-- A 1-morphism which is not zero joins two related objects. -/
theorem rel_of_not_isZero {i j : VecCopies k r} {V : i ⟶ j} (hV : ¬IsZero V) : r i.as j.as :=
  not_not.1 fun h => hV ((isZero_iff V).2 (V.isZero h))

/-- There is a nonzero 1-morphism from `i` to `j` exactly when `i` and `j` are related. -/
theorem exists_not_isZero_iff {i j : VecCopies k r} :
    (∃ V : i ⟶ j, ¬IsZero V) ↔ r i.as j.as :=
  ⟨fun ⟨_, hV⟩ => rel_of_not_isZero hV, fun h => ⟨line h, not_isZero_line h⟩⟩

/-- The composite of a zero 1-morphism with any 1-morphism is zero. -/
theorem isZero_comp_left {i j l : VecCopies k r} {V : i ⟶ j} (W : j ⟶ l) (hV : IsZero V) :
    IsZero (V ≫ W) :=
  (isZero_iff _).2 (isZero_tensor_left k ((isZero_iff V).1 hV))

/-! ### Biproducts -/

/-- The biproduct of a finite family of 1-morphisms, computed on the underlying spaces. -/
noncomputable abbrev bicone₁ {i j : VecCopies k r} {J : Type} [Finite J] (F : J → (i ⟶ j)) :
    Bicone F where
  pt := ⟨⨁ fun x => (F x).obj, fun h => isZero_biproduct k _ fun x => (F x).isZero h⟩
  π x := biproduct.π (fun x => (F x).obj) x
  ι x := biproduct.ι (fun x => (F x).obj) x
  ι_π x y := by
    classical
    by_cases hxy : x = y
    · subst hxy
      rw [dif_pos rfl]
      exact biproduct.ι_π_self (fun x => (F x).obj) x
    · rw [dif_neg hxy]
      exact biproduct.ι_π_ne (fun x => (F x).obj) hxy

/-- The categories of 1-morphisms have finite biproducts. -/
instance instHasFiniteBiproducts (i j : VecCopies k r) : HasFiniteBiproducts (i ⟶ j) where
  out _ := ⟨fun F =>
    ⟨⟨⟨bicone₁ F, isBilimitOfTotal _ (biproduct.total (f := fun x => (F x).obj))⟩⟩⟩⟩

/-! ### Simple 1-morphisms -/

variable (k) in
/-- A zero object of the category of finite-dimensional vector spaces has dimension zero. -/
theorem finrank_eq_zero_of_isZero {W : FGModuleCat.{0} k} (h : IsZero W) :
    Module.finrank k W = 0 := by
  have : Subsingleton W := ⟨fun x y => by
    have h0 := congrArg (fun f : W ⟶ W => f.hom.hom) (h.eq_of_src (𝟙 W) 0)
    have hx := congrArg (fun f : W →ₗ[k] W => f x) h0
    have hy := congrArg (fun f : W →ₗ[k] W => f y) h0
    exact (hx.trans hy.symm)⟩
  exact Module.finrank_zero_of_subsingleton

variable (k) in
/-- The simple finite-dimensional vector spaces are the lines. -/
theorem simple_iff_finrank_eq_one (W : FGModuleCat.{0} k) :
    Simple W ↔ Module.finrank k W = 1 := by
  constructor
  · intro hW
    have hnt : Nontrivial W := by
      by_contra hV
      rw [not_nontrivial_iff_subsingleton] at hV
      refine Simple.not_isZero W ((IsZero.iff_id_eq_zero _).2 ?_)
      ext x
      exact Subsingleton.elim _ _
    obtain ⟨v, hv⟩ := exists_ne (0 : W)
    let f : FGModuleCat.of k k ⟶ W := FGModuleCat.ofHom (LinearMap.toSpanSingleton k W v)
    have hinj : Function.Injective (LinearMap.toSpanSingleton k W v) := smul_left_injective k hv
    have : Mono f := (ModuleCat.isFG k).ι.mono_of_mono_map
      ((ModuleCat.mono_iff_injective _).2 hinj)
    have hf : f ≠ 0 := fun h => hv (by
      have := congrArg (fun g : FGModuleCat.of k k ⟶ W => g.hom.hom (1 : k)) h
      change LinearMap.toSpanSingleton k W v 1 = 0 at this
      rwa [LinearMap.toSpanSingleton_apply, one_smul] at this)
    have := isIso_of_mono_of_nonzero hf
    exact (LinearEquiv.finrank_eq (FGModuleCat.isoToLinearEquiv (asIso f))).symm.trans
      (Module.finrank_self k)
  · intro h
    have : Simple ((forget₂ (FGModuleCat.{0} k) (ModuleCat.{0} k)).obj W) :=
      simple_of_finrank_eq_one (k := k) h
    exact (forget₂ (FGModuleCat k) (ModuleCat k)).simple_of_simple_obj _

/-- The functor to finite-dimensional vector spaces which forgets the two objects. -/
def forget (i j : VecCopies k r) : (i ⟶ j) ⥤ FGModuleCat.{0} k where
  obj V := V.obj
  map f := f

/-- The functor from the 1-morphisms from `i` to `j` to finite-dimensional vector spaces is
faithful. -/
instance (i j : VecCopies k r) : (forget i j).Faithful := ⟨fun h => h⟩

/-- The functor from the 1-morphisms from `i` to `j` to finite-dimensional vector spaces is full. -/
instance (i j : VecCopies k r) : (forget i j).Full := ⟨fun f => ⟨f, rfl⟩⟩

/-- Between two related objects, the 1-morphisms form the category of finite-dimensional vector
spaces. -/
theorem isEquivalence_forget {i j : VecCopies k r} (h : r i.as j.as) :
    (forget i j).IsEquivalence where
  essSurj := ⟨fun W => ⟨ofRel h W, ⟨Iso.refl _⟩⟩⟩

/-- The simple 1-morphisms are the lines. -/
theorem simple_iff {i j : VecCopies k r} (V : i ⟶ j) :
    Simple V ↔ Module.finrank k V.obj = 1 := by
  constructor
  · intro hV
    have := isEquivalence_forget (rel_of_not_isZero (Simple.not_isZero V))
    exact (simple_iff_finrank_eq_one k V.obj).1 (simple_obj (forget i j) V)
  · intro hV
    have h : r i.as j.as := not_not.1 fun h => by
      rw [finrank_eq_zero_of_isZero k (V.isZero h)] at hV
      exact zero_ne_one hV
    have := isEquivalence_forget h
    have : Simple ((forget i j).obj V) := (simple_iff_finrank_eq_one k V.obj).2 hV
    exact (simple_obj_iff (forget i j) V).1 this

/-- The space of a simple 1-morphism is a simple object. -/
theorem simple_obj_of_simple {i j : VecCopies k r} (V : i ⟶ j) [hV : Simple V] : Simple V.obj :=
  (simple_iff_finrank_eq_one k V.obj).2 ((simple_iff V).1 hV)

/-- The unit object of the category of finite-dimensional vector spaces over `k` has dimension one.
-/
theorem finrank_unit : Module.finrank k (𝟙_ (FGModuleCat.{0} k)) = 1 :=
  Module.finrank_self k

/-- The line between two related objects is simple. -/
theorem simple_line {i j : VecCopies k r} (h : r i.as j.as) : Simple (line h) :=
  (simple_iff _).2 finrank_unit

/-- The identity 1-morphisms are simple. -/
instance simple_id (i : VecCopies k r) : Simple (𝟙 i) :=
  (simple_iff _).2 finrank_unit

/-- Two simple 1-morphisms between the same objects are isomorphic. -/
theorem nonempty_iso_of_simple {i j : VecCopies k r} {V W : i ⟶ j} (hV : Simple V)
    (hW : Simple W) : Nonempty (V ≅ W) := by
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (((simple_iff V).1 hV).trans ((simple_iff W).1 hW).symm)
  exact ⟨isoMk e.toFGModuleCatIso⟩

/-- A simple 1-morphism between two objects is isomorphic to the line. -/
theorem nonempty_iso_line {i j : VecCopies k r} {V : i ⟶ j} (hV : Simple V) :
    Nonempty (V ≅ line (rel_of_not_isZero (Simple.not_isZero V))) :=
  nonempty_iso_of_simple hV (simple_line _)

/-- There is at most one isomorphism class of simple 1-morphisms between two objects. -/
instance subsingleton_simpleClass (i j : VecCopies k r) :
    Subsingleton {x : Quotient (isIsomorphicSetoid (i ⟶ j)) // Simple x.out} :=
  ⟨fun x y => Subtype.ext (by
    obtain ⟨e⟩ := nonempty_iso_of_simple x.2 y.2
    rw [← x.1.out_eq, ← y.1.out_eq]
    exact Quotient.sound ⟨e⟩)⟩

/-- There is a simple 1-morphism from `i` to `j`, up to isomorphism, exactly when `i` and `j` are
related. -/
theorem nonempty_simpleClass_iff {i j : VecCopies k r} :
    Nonempty {x : Quotient (isIsomorphicSetoid (i ⟶ j)) // Simple x.out} ↔ r i.as j.as := by
  constructor
  · rintro ⟨x, hx⟩
    exact rel_of_not_isZero (Simple.not_isZero x.out)
  · intro h
    have := simple_line (k := k) h
    obtain ⟨e⟩ : Nonempty ((Quotient.mk (isIsomorphicSetoid (i ⟶ j)) (line h)).out ≅ line h) :=
      Quotient.mk_out (s := isIsomorphicSetoid (i ⟶ j)) (line h)
    exact ⟨⟨_, Simple.of_iso e⟩⟩

/-! ### Semisimplicity of the categories of 1-morphisms -/

/-- Every 1-morphism is a finite direct sum of simple ones. -/
theorem exists_bicone_simple {i j : VecCopies k r} (V : i ⟶ j) :
    ∃ (n : ℕ) (S : Fin n → (i ⟶ j)) (b : Bicone S),
      (∀ x, Simple (S x)) ∧ Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ V) := by
  by_cases h : r i.as j.as
  · let b := Module.finBasis k V.obj
    refine ⟨Module.finrank k V.obj, fun _ => line h,
      { pt := V
        π := fun x => FGModuleCat.ofHom (b.coord x)
        ι := fun x => FGModuleCat.ofHom (LinearMap.toSpanSingleton k V.obj (b x))
        ι_π := fun x y => ?_ },
      fun _ => simple_line h, ⟨isBilimitOfTotal _ ?_⟩, ⟨Iso.refl _⟩⟩
    · have key : (FGModuleCat.ofHom (LinearMap.toSpanSingleton k V.obj (b x)) ≫
          FGModuleCat.ofHom (b.coord y) : FGModuleCat.of k k ⟶ FGModuleCat.of k k) =
          if x = y then 𝟙 _ else 0 := by
        ext
        change b.coord y ((1 : k) • b x) = _
        rw [one_smul, Module.Basis.coord_apply, Module.Basis.repr_self]
        by_cases hxy : x = y
        · subst hxy; simp
        · simp [hxy]
      by_cases hxy : x = y
      · subst hxy
        rw [dif_pos rfl, eqToHom_refl]
        rw [if_pos rfl] at key
        exact key
      · rw [dif_neg hxy]
        rw [if_neg hxy] at key
        exact key
    · have key : ∑ x, (FGModuleCat.ofHom (b.coord x) ≫
          FGModuleCat.ofHom (LinearMap.toSpanSingleton k V.obj (b x)) : V.obj ⟶ V.obj) =
          𝟙 V.obj := by
        ext v
        change ((forget₂ (FGModuleCat.{0} k) (ModuleCat.{0} k)).map _).hom v = v
        rw [Functor.map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
        exact b.sum_repr v
      exact key
  · let b : Bicone (fun x : Fin 0 => (x.elim0 : i ⟶ j)) :=
      { pt := V
        π := fun x => x.elim0
        ι := fun x => x.elim0
        ι_π := fun x => x.elim0 }
    exact ⟨0, _, b, fun x => x.elim0,
      ⟨isBilimitOfTotal b (((isZero_iff V).2 (V.isZero h)).eq_of_src _ _)⟩, ⟨Iso.refl _⟩⟩

/-- Schur's lemma: nonzero 2-morphisms between simple 1-morphisms compose to a nonzero one. -/
theorem comp_ne_zero {i j : VecCopies k r} {X Y Z : i ⟶ j} [Simple X] [Simple Y] [Simple Z]
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≠ 0) (hg : g ≠ 0) : f ≫ g ≠ 0 := by
  have := simple_obj_of_simple X
  have := simple_obj_of_simple Y
  have : IsIso (show X.obj ⟶ Y.obj from f) := isIso_of_hom_simple hf
  intro h
  refine hg ?_
  have h' : (show X.obj ⟶ Y.obj from f) ≫ (show Y.obj ⟶ Z.obj from g) = 0 := h
  rw [← IsIso.inv_hom_id_assoc (show X.obj ⟶ Y.obj from f) (show Y.obj ⟶ Z.obj from g), h',
    comp_zero]

/-- Idempotent 2-morphisms split. -/
instance instIsIdempotentComplete (i j : VecCopies k r) : IsIdempotentComplete (i ⟶ j) where
  idempotents_split V p hp := by
    obtain ⟨Y, ι, e, h₁, h₂⟩ :=
      IsIdempotentComplete.idempotents_split (C := FGModuleCat.{0} k) V.obj p hp
    refine ⟨⟨Y, fun h => ?_⟩, ι, e, h₁, h₂⟩
    rw [IsZero.iff_id_eq_zero, ← h₁, (V.isZero h).eq_of_tgt ι 0, zero_comp]

/-! ### Adjoints -/

section Adjoint

open Bicategory

variable {i j : VecCopies k r}

/-- The dual 1-morphism, in the opposite direction. -/
noncomputable abbrev dual₁ (V : i ⟶ j) : j ⟶ i :=
  ⟨(V.obj)ᘁ, fun h => isZero_rightDual k (V.isZero fun h' => h (r.symm h'))⟩

/-- An exact pairing of the underlying spaces is an adjunction of 1-morphisms. -/
def adjunctionOfExactPairing (V : i ⟶ j) (W : j ⟶ i) [ExactPairing V.obj W.obj] :
    Bicategory.Adjunction V W where
  unit := η_ V.obj W.obj
  counit := ε_ V.obj W.obj
  left_triangle := by
    unfold leftZigzag bicategoricalComp
    dsimp only [BicategoricalCoherence.iso]
    rw [Iso.trans_hom, Bicategory.whiskerRightIso_hom, Iso.refl_hom, Bicategory.id_whiskerRight,
      Category.comp_id]
    exact ExactPairing.evaluation_coevaluation V.obj W.obj
  right_triangle := by
    unfold rightZigzag bicategoricalComp
    dsimp only [BicategoricalCoherence.iso]
    rw [Iso.trans_hom, Bicategory.whiskerRightIso_hom, Iso.refl_hom, Bicategory.id_whiskerRight,
      Category.id_comp]
    exact ExactPairing.coevaluation_evaluation V.obj W.obj

/-- Every 1-morphism has a right adjoint: its dual. -/
theorem isLeftAdjoint (V : i ⟶ j) : IsLeftAdjoint V :=
  .mk (adjunctionOfExactPairing V (dual₁ V))

/-- Every 1-morphism has a left adjoint: its dual. -/
theorem isRightAdjoint (V : i ⟶ j) : IsRightAdjoint V :=
  letI := BraidedCategory.exactPairing_swap V.obj (V.obj)ᘁ
  .mk (adjunctionOfExactPairing (dual₁ V) V)

end Adjoint

/-! ### Equivalences of objects -/

variable (k) in
/-- For the unit object of the category of finite-dimensional vector spaces, the inverse of the left
unitor whiskered on the right, the associator and the left unitor whiskered on the left compose to
the left unitor followed by the inverse of the right unitor. -/
theorem unit_triangle :
    (λ_ (𝟙_ (FGModuleCat.{0} k))).inv ▷ 𝟙_ (FGModuleCat.{0} k) ≫
        (α_ (𝟙_ (FGModuleCat.{0} k)) (𝟙_ (FGModuleCat.{0} k)) (𝟙_ (FGModuleCat.{0} k))).hom ≫
          𝟙_ (FGModuleCat.{0} k) ◁ (λ_ (𝟙_ (FGModuleCat.{0} k))).hom =
      (λ_ (𝟙_ (FGModuleCat.{0} k))).hom ≫ (ρ_ (𝟙_ (FGModuleCat.{0} k))).inv := by
  monoidal

section Equivalence

open Bicategory

variable {i j : VecCopies k r}

/-- Two related objects are equivalent, through the line. -/
def equivalenceOfRel (h : r i.as j.as) : i ≌ j where
  hom := line h
  inv := line (r.symm h)
  unit := isoMk (λ_ (𝟙_ (FGModuleCat.{0} k))).symm
  counit := isoMk (λ_ (𝟙_ (FGModuleCat.{0} k)))
  left_triangle := by
    apply Iso.ext
    rw [leftZigzagIso_hom]
    unfold leftZigzag bicategoricalComp
    dsimp only [BicategoricalCoherence.iso]
    rw [Iso.trans_hom, Bicategory.whiskerRightIso_hom, Iso.refl_hom, Bicategory.id_whiskerRight,
      Category.comp_id]
    exact unit_triangle k

/-- Equivalent objects are related. -/
theorem rel_of_equivalence (e : i ≌ j) : r i.as j.as := by
  by_contra h
  have h0 : IsZero e.hom := (isZero_iff _).2 (e.hom.isZero h)
  exact not_isZero_id i ((isZero_comp_left e.inv h0).of_iso e.unit)

/-- Two objects are equivalent exactly when they are related. -/
theorem nonempty_equivalence_iff : Nonempty (i ≌ j) ↔ r i.as j.as :=
  ⟨fun ⟨e⟩ => rel_of_equivalence e, fun h => ⟨equivalenceOfRel h⟩⟩

end Equivalence

/-! ### Fully faithful 1-morphisms -/

variable (k) in
/-- An endomorphism of the line is a scalar. -/
theorem end_unit_eq_smul (φ : 𝟙_ (FGModuleCat.{0} k) ⟶ 𝟙_ (FGModuleCat.{0} k)) :
    φ = (φ.hom.hom (1 : k) : k) • 𝟙 (𝟙_ (FGModuleCat.{0} k)) := by
  ext
  change φ.hom.hom (1 : k) = (φ.hom.hom (1 : k) : k) • (1 : k)
  rw [smul_eq_mul, mul_one]

section FullyFaithful

open Bicategory

variable {i : VecCopies k r}

/-- A 2-endomorphism of an identity 1-morphism is a scalar. -/
theorem end_id_eq_smul (φ : 𝟙 i ⟶ 𝟙 i) : ∃ c : k, φ = c • 𝟙 (𝟙 i) :=
  ⟨_, end_unit_eq_smul k φ⟩

/-- Distinct scalars give distinct 2-endomorphisms of an identity 1-morphism. -/
theorem smul_id_injective (i : VecCopies k r) :
    Function.Injective fun c : k => c • 𝟙 (𝟙 i) := fun c d h => by
  have h1 := congrArg
    (fun f : 𝟙_ (FGModuleCat.{0} k) ⟶ 𝟙_ (FGModuleCat.{0} k) => f.hom.hom (1 : k)) h
  change c • (1 : k) = d • (1 : k) at h1
  rwa [smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h1

/-- A 1-morphism for which postcomposition is fully faithful is, up to isomorphism, the
1-morphism of an equivalence. -/
theorem exists_equivalence_of_fullyFaithful {A : VecCopies k r} (V : A ⟶ i)
    (hV : ∀ a : VecCopies k r, (postcomp a V).Full ∧ (postcomp a V).Faithful) :
    ∃ e : A ≌ i, Nonempty (e.hom ≅ V) := by
  have hfull := (hV A).1
  have hfaith := (hV A).2
  have hnz : ¬IsZero V.obj := fun h0 => by
    have h1 : (postcomp A V).map (𝟙 (𝟙 A)) = (postcomp A V).map 0 :=
      ((isZero_iff (𝟙 A ≫ V)).2 (isZero_tensor_right k h0)).eq_of_src _ _
    exact not_isZero_id A ((IsZero.iff_id_eq_zero _).2 ((postcomp A V).map_injective h1))
  have hr : r A.as i.as := not_not.1 fun h => hnz (V.isZero h)
  have hscal : ∀ g : V.obj ⟶ V.obj, ∃ c : k, g = c • 𝟙 V.obj := fun g => by
    obtain ⟨φ, hφ⟩ := (postcomp A V).map_surjective
      (show (𝟙 A ≫ V) ⟶ (𝟙 A ≫ V) from (λ_ V.obj).hom ≫ g ≫ (λ_ V.obj).inv)
    obtain ⟨c, rfl⟩ := end_id_eq_smul φ
    refine ⟨c, ?_⟩
    have h2 : (c • 𝟙 (𝟙_ (FGModuleCat.{0} k))) ▷ V.obj =
        (λ_ V.obj).hom ≫ g ≫ (λ_ V.obj).inv := hφ
    rw [MonoidalLinear.smul_whiskerRight, MonoidalCategory.id_whiskerRight] at h2
    calc g = (λ_ V.obj).inv ≫ ((λ_ V.obj).hom ≫ g ≫ (λ_ V.obj).inv) ≫ (λ_ V.obj).hom := by
          rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
            Iso.inv_hom_id_assoc]
      _ = c • 𝟙 V.obj := by
          rw [← h2, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]
  have hfin : Module.finrank k V.obj = 1 := by
    have hnt : Nontrivial V.obj := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      refine hnz ((IsZero.iff_id_eq_zero _).2 ?_)
      ext x
      exact Subsingleton.elim _ _
    obtain ⟨v, hv⟩ := exists_ne (0 : V.obj)
    rw [finrank_eq_one_iff_of_nonzero' v hv]
    intro w
    obtain ⟨f, hf⟩ : ∃ f : Module.Dual k V.obj, f v ≠ 0 := by
      by_contra hcon
      exact hv ((Module.forall_dual_apply_eq_zero_iff k v).1 fun f =>
        not_not.1 fun hf => hcon ⟨f, hf⟩)
    obtain ⟨c, hc⟩ := hscal (FGModuleCat.ofHom (f.smulRight w))
    have hc' := congrArg (fun g : V.obj ⟶ V.obj => g.hom.hom v) hc
    change f v • w = c • v at hc'
    refine ⟨(f v)⁻¹ * c, ?_⟩
    rw [mul_smul, ← hc', smul_smul, inv_mul_cancel₀ hf, one_smul]
  exact ⟨equivalenceOfRel hr, nonempty_iso_of_simple (simple_line hr) ((simple_iff V).2 hfin)⟩

end FullyFaithful

/-! ### Infinitely many simple 1-morphisms -/

/-- The line, with the vector space structure transported along the translation by `t`: its zero
vector is `t`. -/
def Shifted (_t : k) : Type := k

namespace Shifted

variable (t : k)

/-- The translation by `-t`, from the shifted line to the line. -/
def toLine : Shifted t ≃ k where
  toFun a := (show k from a) - t
  invFun b := b + t
  left_inv a := sub_add_cancel (show k from a) t
  right_inv b := add_sub_cancel_right b t

/-- The additive group structure of the shifted line, transported from `k` along the translation by
`-t`. -/
instance : AddCommGroup (Shifted t) := (toLine t).addCommGroup

/-- The vector space structure of the shifted line, transported from `k` along the translation by
`-t`. -/
instance : Module k (Shifted t) := (toLine t).module k

/-- The shifted line is isomorphic to the line. -/
def linearEquiv : Shifted t ≃ₗ[k] k := (toLine t).linearEquiv k

/-- The shifted line is finite-dimensional. -/
instance : Module.Finite k (Shifted t) := Module.Finite.equiv (linearEquiv t).symm

/-- The zero vector of the shifted line is `t`. -/
theorem zero_eq : ((0 : Shifted t) : k) = t := by
  change (0 : k) + t = t
  rw [zero_add]

end Shifted

/-- The shifted line, as a finite-dimensional vector space. -/
def shifted (t : k) : FGModuleCat.{0} k := FGModuleCat.of k (Shifted t)

/-- The shifted line has dimension one. -/
theorem finrank_shifted (t : k) : Module.finrank k (shifted t) = 1 :=
  (Shifted.linearEquiv t).finrank_eq.trans (Module.finrank_self k)

/-- The shifted lines are pairwise distinct objects: their zero vectors differ. -/
theorem shifted_injective : Function.Injective (shifted (k := k)) := fun t s h => by
  have h1 := congrArg (fun V : FGModuleCat.{0} k => (⟨V, 0⟩ : Σ T : Type, T)) h
  have h2 : HEq ((0 : Shifted t) : k) ((0 : Shifted s) : k) := (Sigma.mk.inj h1).2
  rw [← Shifted.zero_eq t, ← Shifted.zero_eq s]
  exact eq_of_heq h2

/-- Over an infinite field there are infinitely many simple 1-morphisms between two related
objects (all of them isomorphic). -/
theorem infinite_simple [Infinite k] {i j : VecCopies k r} (h : r i.as j.as) :
    Infinite {V : i ⟶ j // Simple V} :=
  Infinite.of_injective
    (fun t : k => ⟨ofRel h (shifted t), (simple_iff _).2 (finrank_shifted t)⟩)
    fun _ _ hts => shifted_injective (congrArg (fun V : {V : i ⟶ j // Simple V} => V.1.obj) hts)

end VecCopies

end CategoryTheory
