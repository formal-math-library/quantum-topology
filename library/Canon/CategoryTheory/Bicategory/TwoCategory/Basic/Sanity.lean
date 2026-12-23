import Canon.CategoryTheory.Bicategory.TwoCategory.Basic
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Preadditive.SingleObj
import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
import Mathlib.CategoryTheory.SingleObj
import Mathlib.GroupTheory.Perm.Basic

/-!
# Tests for `Canon.CategoryTheory.Bicategory.TwoCategory.Basic`

## The 2-category of additive categories

`AdditiveCat.homClass` singles out the additive functors among all functors between additive
categories; the bicategory `AdditiveCat` has them as 1-morphisms and all natural
transformations between them as 2-morphisms.

## The other 2-categories

* `LocallyInducedSanity`: a class of 1-morphisms closed under identities and composition, and
  the bicategory it cuts out (same objects, the 1-morphisms of the class, all 2-morphisms);
* `AdditiveCatSanity`, second part: the objects of `Add`, and a 2-morphism that is not
  invertible;
* `AbelianCatSanity`: abelian categories and exact functors;
* `TriangulatedCatSanity`: triangulated categories, triangulated functors and the natural
  transformations that commute with the shifts.
-/

namespace CategoryTheory.AdditiveCatSanity

open Limits CategoryTheory.Bicategory

universe v u

/-- A functor is a 1-morphism exactly when it is additive. -/
theorem homClass_mem_iff_additive {a b : AdditiveCat.{v, u}} (f : a.carrier ⟶ b.carrier) :
    AdditiveCat.homClass.mem f ↔ f.toFunctor.Additive :=
  Iff.rfl

/-- A functor is a 1-morphism exactly when its maps on Hom-sets preserve sums. -/
theorem homClass_mem_iff_map_add {a b : AdditiveCat.{v, u}} (f : a.carrier ⟶ b.carrier) :
    AdditiveCat.homClass.mem f ↔
      ∀ (X Y : a.carrier) (g h : X ⟶ Y),
        f.toFunctor.map (g + h) = f.toFunctor.map g + f.toFunctor.map h :=
  ⟨fun hf _ _ _ _ => hf.map_add, fun h => ⟨fun {X Y g g'} => h X Y g g'⟩⟩

/-- Equivalently, a 1-morphism is a functor that preserves zero morphisms and finite
biproducts. -/
theorem homClass_mem_iff_preservesFiniteBiproducts {a b : AdditiveCat.{v, u}}
    (f : a.carrier ⟶ b.carrier) :
    AdditiveCat.homClass.mem f ↔
      ∃ _ : f.toFunctor.PreservesZeroMorphisms, PreservesFiniteBiproducts f.toFunctor := by
  constructor
  · intro (hf : f.toFunctor.Additive)
    exact ⟨inferInstance, inferInstance⟩
  · rintro ⟨_, _⟩
    have := hasBinaryBiproducts_of_finite_biproducts a.carrier
    have := hasBinaryBiproducts_of_finite_biproducts b.carrier
    have : PreservesBinaryBiproducts f.toFunctor :=
      preservesBinaryBiproducts_of_preservesBiproducts f.toFunctor
    exact Functor.additive_of_preservesBinaryBiproducts f.toFunctor

/-- The 1-morphisms are the functors that are exact for the split exact structure. -/
theorem homClass_mem_iff_isSplitExact {a b : AdditiveCat.{v, u}} (f : a.carrier ⟶ b.carrier) :
    AdditiveCat.homClass.mem f ↔ f.toFunctor.IsSplitExact :=
  AdditiveCat.homClass_mem_iff f

/-- The category of `ℤ`-modules as an object of the 2-category of additive categories. -/
def intMod : AdditiveCat.{0, 1} where
  carrier := Cat.of (ModuleCat.{0} ℤ)
  preadditive := inferInstanceAs (Preadditive (ModuleCat.{0} ℤ))
  hasFiniteBiproducts := inferInstanceAs (HasFiniteBiproducts (ModuleCat.{0} ℤ))

/-- The category of `ℚ`-vector spaces as an object of the 2-category of additive categories. -/
def ratMod : AdditiveCat.{0, 1} where
  carrier := Cat.of (ModuleCat.{0} ℚ)
  preadditive := inferInstanceAs (Preadditive (ModuleCat.{0} ℚ))
  hasFiniteBiproducts := inferInstanceAs (HasFiniteBiproducts (ModuleCat.{0} ℚ))

/-- The functor on `ℤ`-modules constant at `ℤ`. -/
def constInt : intMod.carrier ⟶ intMod.carrier :=
  Functor.toCatHom ((Functor.const (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ))

/-- The functor on `ℤ`-modules constant at `0`. -/
def constZero : intMod.carrier ⟶ intMod.carrier :=
  Functor.toCatHom ((Functor.const (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ PUnit))

/-- A functor that is not a 1-morphism: the constant functor at `ℤ` sends the zero map to the
identity of `ℤ`. -/
theorem not_mem_constInt : ¬ AdditiveCat.homClass.mem constInt := by
  intro (h : constInt.toFunctor.Additive)
  have h0 : constInt.toFunctor.map (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) = 0 :=
    constInt.toFunctor.map_zero _ _
  have h1 : (𝟙 (ModuleCat.of ℤ ℤ) : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) = 0 := h0
  have h2 := congrArg (fun φ : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => φ.hom (1 : ℤ)) h1
  simp at h2

/-- The zero functor is a 1-morphism. -/
theorem mem_constZero : AdditiveCat.homClass.mem constZero :=
  (homClass_mem_iff_map_add constZero).2 fun _ _ _ _ =>
    (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ PUnit)).eq_of_src _ _

/-- Restriction of scalars from `ℚ`-vector spaces to `ℤ`-modules is a 1-morphism. -/
theorem mem_restrictScalars :
    AdditiveCat.homClass.mem (a := ratMod) (b := intMod)
      (Functor.toCatHom (ModuleCat.restrictScalars (algebraMap ℤ ℚ))) :=
  inferInstanceAs (ModuleCat.restrictScalars (algebraMap ℤ ℚ)).Additive

/-- The 1-morphisms of the 2-category are the additive functors. -/
def homEquiv (A B : AdditiveCat.{v, u}) :
    (A ⟶ B) ≃ {F : A.carrier ⥤ B.carrier // F.Additive} where
  toFun f := ⟨f.hom.toFunctor, f.mem⟩
  invFun F := ⟨F.1.toCatHom, F.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every 1-morphism has an additive underlying functor. -/
theorem additive_hom {A B : AdditiveCat.{v, u}} (f : A ⟶ B) : f.hom.toFunctor.Additive :=
  f.mem

/-- The 2-morphisms between 1-morphisms are the natural transformations. -/
def hom₂Equiv {A B : AdditiveCat.{v, u}} (f g : A ⟶ B) :
    (f ⟶ g) ≃ (f.hom.toFunctor ⟶ g.hom.toFunctor) where
  toFun η := η.hom.toNatTrans
  invFun η := ⟨η.toCatHom₂⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The identity 1-morphism is the identity functor. -/
theorem id_toFunctor (A : AdditiveCat.{v, u}) : (𝟙 A : A ⟶ A).hom.toFunctor = 𝟭 A.carrier :=
  rfl

/-- Composition of 1-morphisms is composition of functors. -/
theorem comp_toFunctor {A B C : AdditiveCat.{v, u}} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom.toFunctor = f.hom.toFunctor ⋙ g.hom.toFunctor :=
  rfl

/-- Vertical composition of 2-morphisms is composition of natural transformations. -/
theorem hom₂Equiv_comp {A B : AdditiveCat.{v, u}} {f g h : A ⟶ B} (η : f ⟶ g) (θ : g ⟶ h) :
    hom₂Equiv f h (η ≫ θ) = hom₂Equiv f g η ≫ hom₂Equiv g h θ :=
  rfl

/-- The identity 2-morphism is the identity natural transformation. -/
theorem hom₂Equiv_id {A B : AdditiveCat.{v, u}} (f : A ⟶ B) :
    hom₂Equiv f f (𝟙 f) = 𝟙 f.hom.toFunctor :=
  rfl

/-- Left whiskering is whiskering of natural transformations. -/
theorem hom₂Equiv_whiskerLeft {A B C : AdditiveCat.{v, u}} (f : A ⟶ B) {g h : B ⟶ C}
    (η : g ⟶ h) :
    hom₂Equiv (f ≫ g) (f ≫ h) (f ◁ η) = Functor.whiskerLeft f.hom.toFunctor (hom₂Equiv g h η) :=
  rfl

/-- Right whiskering is whiskering of natural transformations. -/
theorem hom₂Equiv_whiskerRight {A B C : AdditiveCat.{v, u}} {f g : A ⟶ B} (η : f ⟶ g)
    (h : B ⟶ C) :
    hom₂Equiv (f ≫ h) (g ≫ h) (η ▷ h) = Functor.whiskerRight (hom₂Equiv f g η) h.hom.toFunctor :=
  rfl

/-! ### The objects of `Add` and its 2-morphisms -/

/-- An additive category has a zero object. -/
theorem hasZeroObject (A : AdditiveCat.{v, u}) : HasZeroObject A.carrier :=
  hasZeroObject_of_hasFiniteBiproducts A.carrier

/-- An additive category has the biproduct of any two objects. -/
theorem hasBinaryBiproducts (A : AdditiveCat.{v, u}) : HasBinaryBiproducts A.carrier :=
  hasBinaryBiproducts_of_finite_biproducts A.carrier

/-- In an additive category composition is bilinear. -/
theorem comp_bilinear (A : AdditiveCat.{v, u}) {X Y Z : A.carrier} (f f' : X ⟶ Y)
    (g g' : Y ⟶ Z) : (f + f') ≫ g = f ≫ g + f' ≫ g ∧ f ≫ (g + g') = f ≫ g + f ≫ g' :=
  ⟨Preadditive.add_comp _ _ _ f f' g, Preadditive.comp_add _ _ _ f g g'⟩

/-- In an additive category there is a morphism between any two objects. -/
theorem nonempty_hom (A : AdditiveCat.{v, u}) (X Y : A.carrier) : Nonempty (X ⟶ Y) :=
  ⟨0⟩

/-- Something that is not an additive category: the discrete category on two objects has no
morphism between its two objects. -/
theorem isEmpty_hom_discrete :
    IsEmpty ((Discrete.mk false : Discrete Bool) ⟶ Discrete.mk true) :=
  ⟨fun f => Bool.false_ne_true (Discrete.eq_of_hom f)⟩

/-- Something that is not an additive category: the ring `ℤ`, as a category with one object, is
preadditive but has no zero object. -/
theorem not_hasZeroObject_singleObj : ¬ HasZeroObject (SingleObj ℤ) := by
  rintro ⟨Z, hZ⟩
  have h : (𝟙 Z : Z ⟶ Z) = 0 := hZ.eq_of_src _ _
  exact one_ne_zero (α := ℤ) h

/-- Multiplication by `2` on `ℤ` is a monomorphism of `ℤ`-modules that does not split. -/
theorem not_isSplitMono_two :
    Mono (2 • 𝟙 (ModuleCat.of ℤ ℤ)) ∧ ¬ IsSplitMono (2 • 𝟙 (ModuleCat.of ℤ ℤ)) := by
  refine ⟨(ModuleCat.mono_iff_injective _).2 fun x y h => ?_, fun ⟨⟨r, hr⟩⟩ => ?_⟩
  · have h' : 2 * (x : ℤ) = 2 * y := by simpa using h
    exact mul_left_cancel₀ two_ne_zero h'
  · have h1 := congrArg (fun φ : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => φ.hom (1 : ℤ)) hr
    have h2 : 2 * (r.hom (1 : ℤ) : ℤ) = 1 := by simpa using h1
    exact absurd (Dvd.intro _ h2 : (2 : ℤ) ∣ 1) (by decide)

/-- Twice the identity, as a natural transformation of the identity functor of the category
of `ℤ`-modules. -/
def doubleNatTrans : 𝟭 (ModuleCat.{0} ℤ) ⟶ 𝟭 (ModuleCat.{0} ℤ) where
  app X := 2 • 𝟙 X
  naturality _ _ f := by
    change f ≫ (2 • 𝟙 _) = (2 • 𝟙 _) ≫ f
    rw [Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.comp_id, Category.id_comp]

/-- The page's example: twice the identity, a 2-morphism of `Add` from the identity 1-morphism
of the category of `ℤ`-modules to itself. -/
def double : (𝟙 intMod : intMod ⟶ intMod) ⟶ 𝟙 intMod :=
  ⟨doubleNatTrans.toCatHom₂⟩

/-- The 2-morphisms of `Add` are all natural transformations, not only the invertible ones:
twice the identity is not invertible. -/
theorem not_isIso_double : ¬ IsIso double := by
  intro h
  have h1 := congrArg (fun η : (𝟙 intMod : intMod ⟶ intMod) ⟶ 𝟙 intMod =>
    (LocallyInduced.Hom₂.hom η).toNatTrans.app (ModuleCat.of ℤ ℤ)) (IsIso.hom_inv_id double)
  have h2 : (2 • 𝟙 (ModuleCat.of ℤ ℤ)) ≫
      (LocallyInduced.Hom₂.hom (inv double)).toNatTrans.app (ModuleCat.of ℤ ℤ) =
        𝟙 (ModuleCat.of ℤ ℤ) := h1
  exact not_isSplitMono_two.2 ⟨⟨_, h2⟩⟩

end CategoryTheory.AdditiveCatSanity

namespace CategoryTheory.Bicategory.LocallyInducedSanity

open CategoryTheory.Bicategory

universe w v u u₁

section General

variable {B : Type u₁} {C : Type u} [Bicategory.{w, v} C] {F : B → C}

/-- The class of all 1-morphisms. -/
def allHoms (F : B → C) : InducedHomClass F where
  mem _ := True
  id_mem _ := trivial
  comp_mem _ _ := trivial

/-- The 1-morphisms of `LocallyInduced W` from `X` to `Y` are the 1-morphisms `F X ⟶ F Y` of the
ambient bicategory that belong to the class `W`. -/
def homEquiv (W : InducedHomClass F) (X Y : LocallyInduced W) :
    (X ⟶ Y) ≃ {f : F X ⟶ F Y // W.mem f} where
  toFun f := ⟨f.hom, f.mem⟩
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A 1-morphism is determined by its underlying 1-morphism of the ambient bicategory. -/
theorem hom_injective (W : InducedHomClass F) (X Y : LocallyInduced W) :
    Function.Injective (LocallyInduced.Hom.hom : (X ⟶ Y) → (F X ⟶ F Y)) :=
  fun _ _ h => LocallyInduced.Hom.ext h

/-- The underlying 1-morphisms of the 1-morphisms of `LocallyInduced W` are exactly the members
of `W`. -/
theorem range_hom (W : InducedHomClass F) (X Y : LocallyInduced W) :
    Set.range (LocallyInduced.Hom.hom : (X ⟶ Y) → (F X ⟶ F Y)) = {f | W.mem f} := by
  ext f
  exact ⟨fun ⟨g, hg⟩ => hg ▸ g.mem, fun hf => ⟨⟨f, hf⟩, rfl⟩⟩

/-- The 2-morphisms between two 1-morphisms are all the 2-morphisms of the ambient bicategory
between the underlying 1-morphisms. -/
def hom₂Equiv {W : InducedHomClass F} {X Y : LocallyInduced W} (f g : X ⟶ Y) :
    (f ⟶ g) ≃ (f.hom ⟶ g.hom) where
  toFun η := η.hom
  invFun η := ⟨η⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Vertical composition is that of the ambient bicategory. -/
theorem hom₂Equiv_comp {W : InducedHomClass F} {X Y : LocallyInduced W} {f g h : X ⟶ Y}
    (η : f ⟶ g) (θ : g ⟶ h) :
    hom₂Equiv f h (η ≫ θ) = hom₂Equiv f g η ≫ hom₂Equiv g h θ :=
  rfl

/-- Identity 2-morphisms are those of the ambient bicategory. -/
theorem hom₂Equiv_id {W : InducedHomClass F} {X Y : LocallyInduced W} (f : X ⟶ Y) :
    hom₂Equiv f f (𝟙 f) = 𝟙 f.hom :=
  rfl

/-- Identity 1-morphisms and composition of 1-morphisms are those of the ambient bicategory. -/
theorem id_hom_comp_hom {W : InducedHomClass F} {X Y Z : LocallyInduced W} (f : X ⟶ Y)
    (g : Y ⟶ Z) : (𝟙 X : X ⟶ X).hom = 𝟙 (F X) ∧ (f ≫ g).hom = f.hom ≫ g.hom :=
  ⟨rfl, rfl⟩

/-- Whiskering is that of the ambient bicategory. -/
theorem hom₂Equiv_whisker {W : InducedHomClass F} {X Y Z : LocallyInduced W} (f : X ⟶ Y)
    {g h : Y ⟶ Z} (η : g ⟶ h) (k : Z ⟶ X) :
    hom₂Equiv (f ≫ g) (f ≫ h) (f ◁ η) = f.hom ◁ hom₂Equiv g h η ∧
      hom₂Equiv (g ≫ k) (h ≫ k) (η ▷ k) = hom₂Equiv g h η ▷ k.hom :=
  ⟨rfl, rfl⟩

/-- The associator and the unitors are those of the ambient bicategory. -/
theorem associator_unitors {W : InducedHomClass F} {X Y Z T : LocallyInduced W} (f : X ⟶ Y)
    (g : Y ⟶ Z) (h : Z ⟶ T) :
    (α_ f g h).hom.hom = (α_ f.hom g.hom h.hom).hom ∧ (λ_ f).hom.hom = (λ_ f.hom).hom ∧
      (ρ_ f).hom.hom = (ρ_ f.hom).hom :=
  ⟨rfl, rfl, rfl⟩

/-- A 2-morphism is invertible exactly when its underlying 2-morphism is. -/
theorem isIso_iff {W : InducedHomClass F} {X Y : LocallyInduced W} {f g : X ⟶ Y} (η : f ⟶ g) :
    IsIso η ↔ IsIso η.hom := by
  constructor
  · rintro ⟨θ, h₁, h₂⟩
    exact ⟨θ.hom, congrArg LocallyInduced.Hom₂.hom h₁, congrArg LocallyInduced.Hom₂.hom h₂⟩
  · rintro ⟨θ, h₁, h₂⟩
    exact ⟨⟨θ⟩, LocallyInduced.Hom₂.ext h₁, LocallyInduced.Hom₂.ext h₂⟩

/-- Every isomorphism between 1-morphisms of `LocallyInduced W` comes from exactly one
isomorphism between the underlying 1-morphisms. -/
theorem isoMk_bijective {W : InducedHomClass F} {X Y : LocallyInduced W} (f g : X ⟶ Y) :
    Function.Bijective (LocallyInduced.isoMk : (f.hom ≅ g.hom) → (f ≅ g)) := by
  constructor
  · intro e e' h
    ext
    exact congrArg (fun i : f ≅ g => i.hom.hom) h
  · intro i
    refine ⟨⟨i.hom.hom, i.inv.hom, congrArg LocallyInduced.Hom₂.hom i.hom_inv_id,
      congrArg LocallyInduced.Hom₂.hom i.inv_hom_id⟩, ?_⟩
    ext
    rfl

/-- `isoMk` sends identities to identities, composites to composites and inverses to
inverses. -/
theorem isoMk_refl_trans_symm {W : InducedHomClass F} {X Y : LocallyInduced W} {f g h : X ⟶ Y}
    (e : f.hom ≅ g.hom) (e' : g.hom ≅ h.hom) :
    LocallyInduced.isoMk (f := f) (g := f) (Iso.refl f.hom) = Iso.refl f ∧
      LocallyInduced.isoMk (f := f) (g := h) (e ≪≫ e') =
        LocallyInduced.isoMk e ≪≫ LocallyInduced.isoMk e' ∧
      LocallyInduced.isoMk (f := g) (g := f) e.symm = (LocallyInduced.isoMk e).symm :=
  ⟨rfl, rfl, rfl⟩

/-- An object of `B`, as an object of `LocallyInduced W`. -/
def ofObj (W : InducedHomClass F) (X : B) : LocallyInduced W := X

/-- With the class of all 1-morphisms and the identity on objects, one gets back the ambient
bicategory: same 1-morphisms. -/
def allHomsEquiv (X Y : C) :
    (ofObj (allHoms (id : C → C)) X ⟶ ofObj (allHoms (id : C → C)) Y) ≃ (X ⟶ Y) where
  toFun f := f.hom
  invFun f := ⟨f, trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl

end General

section Cat

/-- The page's example: fully faithful functors as a class of 1-morphisms of `Cat`. -/
def fullyFaithful : InducedHomClass (id : Cat.{v, u} → Cat.{v, u}) where
  mem f := f.toFunctor.Full ∧ f.toFunctor.Faithful
  id_mem a := ⟨inferInstanceAs (𝟭 a).Full, inferInstanceAs (𝟭 a).Faithful⟩
  comp_mem {_ _ _ f g} := fun ⟨_, _⟩ ⟨_, _⟩ =>
    ⟨inferInstanceAs (f.toFunctor ⋙ g.toFunctor).Full,
      inferInstanceAs (f.toFunctor ⋙ g.toFunctor).Faithful⟩

/-- The functor from the discrete category on two objects to the category with one object and
one morphism. -/
def collapse : Cat.of (Discrete Bool) ⟶ Cat.of (Discrete PUnit.{1}) :=
  ((Functor.const (Discrete Bool)).obj (Discrete.mk PUnit.unit)).toCatHom

/-- A functor that is not a 1-morphism for the class of fully faithful functors: the collapse of
two objects to one is not full. -/
theorem not_mem_collapse : ¬ fullyFaithful.mem collapse := by
  rintro ⟨h, -⟩
  obtain ⟨f, -⟩ := h.map_surjective (X := Discrete.mk false) (Y := Discrete.mk true)
    (𝟙 (Discrete.mk PUnit.unit))
  exact Bool.false_ne_true (Discrete.eq_of_hom f)

/-- The collapse underlies no 1-morphism of the bicategory of categories and fully faithful
functors, although it is a 1-morphism of `Cat`. -/
theorem collapse_notMem_range :
    collapse ∉ Set.range (LocallyInduced.Hom.hom :
      (ofObj fullyFaithful.{0, 0} (Cat.of (Discrete Bool)) ⟶
        ofObj fullyFaithful.{0, 0} (Cat.of (Discrete PUnit.{1}))) → _) :=
  fun ⟨f, hf⟩ => not_mem_collapse (hf ▸ f.mem)

/-- Something that is not a class of 1-morphisms: the functors that are not faithful do not
contain the identities. -/
theorem not_exists_class_not_faithful :
    ¬ ∃ W : InducedHomClass (id : Cat.{0, 0} → Cat.{0, 0}),
      ∀ (a b : Cat.{0, 0}) (f : a ⟶ b), W.mem f ↔ ¬ f.toFunctor.Faithful := by
  rintro ⟨W, hW⟩
  exact (hW _ _ _).1 (W.id_mem (Cat.of (Discrete PUnit.{1})))
    (inferInstanceAs (𝟭 (Discrete PUnit.{1})).Faithful)

/-- The class of functors from a category to itself that consists of the identity functor
alone. -/
def onlyId (D : Cat.{v, u}) : InducedHomClass (fun _ : PUnit.{1} => D) where
  mem f := f = 𝟙 D
  id_mem _ := rfl
  comp_mem {_ _ _ f g} hf hg := by
    rw [show f = 𝟙 D from hf, show g = 𝟙 D from hg]
    rfl

/-- The exchange of the two objects of the category with two objects and exactly one morphism
between any two of them. -/
def swap : Cat.of (Codiscrete Bool) ⟶ Cat.of (Codiscrete Bool) :=
  (Codiscrete.functorOfFun Bool.not).toCatHom

/-- A class of 1-morphisms need not be closed under isomorphism of 1-morphisms: the exchange of
two uniquely isomorphic objects is isomorphic to the identity functor, and the class of the
identity functor alone does not contain it. -/
theorem exists_iso_id_not_mem :
    ∃ (W : InducedHomClass (fun _ : PUnit.{1} => Cat.of (Codiscrete Bool)))
      (f : Cat.of (Codiscrete Bool) ⟶ Cat.of (Codiscrete Bool)),
      Nonempty (𝟙 (Cat.of (Codiscrete Bool)) ≅ f) ∧
        ¬ W.mem (a := PUnit.unit) (b := PUnit.unit) f := by
  refine ⟨onlyId _, swap, ⟨Cat.Hom.isoMk Codiscrete.natIso⟩, fun h => ?_⟩
  have h' : swap.toFunctor.obj (Codiscrete.mk false) = Codiscrete.mk false := by
    rw [show swap = 𝟙 (Cat.of (Codiscrete Bool)) from h]; rfl
  exact Bool.noConfusion (congrArg Codiscrete.as h')

/-- The two objects of the ordered set `0 < 1`, as functors from the one-object category. -/
def pick (i : Fin 2) :
    ofObj (allHoms (id : Cat.{0, 0} → Cat.{0, 0})) (Cat.of (Discrete PUnit.{1})) ⟶
      ofObj (allHoms (id : Cat.{0, 0} → Cat.{0, 0})) (Cat.of (Fin 2)) :=
  ⟨((Functor.const (Discrete PUnit.{1})).obj i).toCatHom, trivial⟩

/-- 2-morphisms point the way they do in the ambient bicategory: there is a 2-morphism from the
functor picking `0` to the functor picking `1`, and none back. -/
theorem nonempty_pick_zero_one : Nonempty (pick 0 ⟶ pick 1) ∧ IsEmpty (pick 1 ⟶ pick 0) := by
  refine ⟨⟨⟨NatTrans.toCatHom₂ ((Functor.const (Discrete PUnit.{1})).map
    (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))⟩⟩, ⟨fun η => ?_⟩⟩
  have f : (1 : Fin 2) ⟶ 0 := (LocallyInduced.Hom₂.hom η).toNatTrans.app (Discrete.mk PUnit.unit)
  exact absurd (leOfHom f) (by decide)

/-- A 2-morphism need not be invertible. -/
theorem exists_not_isIso : ∃ η : pick 0 ⟶ pick 1, ¬ IsIso η := by
  obtain ⟨⟨η⟩, h⟩ := nonempty_pick_zero_one
  exact ⟨η, fun _ => h.false (inv η)⟩

/-- The objects of `LocallyInduced W` are the elements of the indexing type, not their images in
the ambient bicategory: the constant family of two copies of the one-object category gives a
bicategory with two objects. -/
theorem card_locallyInduced_const :
    Nat.card (LocallyInduced (allHoms fun _ : ULift.{1} Bool => Cat.of (Discrete PUnit.{1}))) =
      2 :=
  (Nat.card_eq_fintype_card (α := ULift.{1} Bool)).trans
    (Fintype.card_ulift.{0, 1} Bool |>.trans Fintype.card_bool)

/-- The functor from the one-object category with one morphism to the one-object category of the
permutations of three letters, as a 1-morphism of the bicategory of categories. -/
def pickPerm :
    ofObj (allHoms (id : Cat.{0, 0} → Cat.{0, 0})) (Cat.of (Discrete PUnit.{1})) ⟶
      ofObj (allHoms (id : Cat.{0, 0} → Cat.{0, 0})) (Cat.of (SingleObj (Equiv.Perm (Fin 3)))) :=
  ⟨((Functor.const (Discrete PUnit.{1})).obj (SingleObj.star (Equiv.Perm (Fin 3)))).toCatHom,
    trivial⟩

/-- A permutation of three letters, as an automorphism of the only object of the one-object
category of the permutations. -/
def starIso (σ : Equiv.Perm (Fin 3)) :
    SingleObj.star (Equiv.Perm (Fin 3)) ≅ SingleObj.star (Equiv.Perm (Fin 3)) where
  hom := SingleObj.toEnd _ σ
  inv := SingleObj.toEnd _ σ⁻¹
  hom_inv_id := (SingleObj.comp_as_mul _ _ _).trans (inv_mul_cancel σ)
  inv_hom_id := (SingleObj.comp_as_mul _ _ _).trans (mul_inv_cancel σ)

/-- A permutation of three letters, as an automorphism of the functor underlying `pickPerm`. -/
def permIso (σ : Equiv.Perm (Fin 3)) : pickPerm.hom ≅ pickPerm.hom :=
  Cat.Hom.isoMk (NatIso.ofComponents (fun _ => starIso σ) (fun _ =>
    (Category.id_comp (starIso σ).hom).trans (Category.comp_id (starIso σ).hom).symm))

/-- The automorphisms of the functor underlying `pickPerm` do not commute: two transpositions
give different composites in the two orders. -/
theorem permIso_trans_ne :
    permIso (Equiv.swap 0 1) ≪≫ permIso (Equiv.swap 1 2) ≠
      permIso (Equiv.swap 1 2) ≪≫ permIso (Equiv.swap 0 1) := by
  intro h
  have h1 : (starIso (Equiv.swap 0 1)).hom ≫ (starIso (Equiv.swap 1 2)).hom =
      (starIso (Equiv.swap 1 2)).hom ≫ (starIso (Equiv.swap 0 1)).hom :=
    congrArg (fun e : pickPerm.hom ≅ pickPerm.hom =>
      e.hom.toNatTrans.app (Discrete.mk PUnit.unit)) h
  rw [SingleObj.comp_as_mul, SingleObj.comp_as_mul] at h1
  have h2 : Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 =
      Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 := h1
  exact absurd h2 (by decide)

/-- `isoMk` is covariant: it carries the composite of two automorphisms of the functor underlying
`pickPerm`, which need not commute, to the composite of their images in the same order. -/
theorem isoMk_trans_pickPerm (e e' : pickPerm.hom ≅ pickPerm.hom) :
    LocallyInduced.isoMk (f := pickPerm) (g := pickPerm) (e ≪≫ e') =
      LocallyInduced.isoMk (f := pickPerm) (g := pickPerm) e ≪≫
        LocallyInduced.isoMk (f := pickPerm) (g := pickPerm) e' :=
  rfl

end Cat

end CategoryTheory.Bicategory.LocallyInducedSanity

namespace CategoryTheory.AbelianCatSanity

open Limits CategoryTheory.Bicategory Opposite

universe v u

/-- The page's example: `ℤ`-modules as an object of `Ab`. -/
def intMod : AbelianCat.{0, 1} where
  carrier := Cat.of (ModuleCat.{0} ℤ)
  abelian := inferInstanceAs (Abelian (ModuleCat.{0} ℤ))

/-- The page's example: `ℚ`-vector spaces as an object of `Ab`. -/
def ratMod : AbelianCat.{0, 1} where
  carrier := Cat.of (ModuleCat.{0} ℚ)
  abelian := inferInstanceAs (Abelian (ModuleCat.{0} ℚ))

/-- Abelian groups as an object of `Ab`. -/
def ab : AbelianCat.{0, 1} where
  carrier := Cat.of AddCommGrpCat.{0}
  abelian := inferInstanceAs (Abelian AddCommGrpCat.{0})

/-- An abelian category is additive. -/
def toAdditiveCat (A : AbelianCat.{v, u}) : AdditiveCat.{v, u} where
  carrier := A.carrier
  hasFiniteBiproducts := Abelian.hasFiniteBiproducts

/-- An abelian category has kernels and cokernels. -/
theorem hasKernels_hasCokernels (A : AbelianCat.{v, u}) :
    HasKernels A.carrier ∧ HasCokernels A.carrier :=
  ⟨inferInstance, inferInstance⟩

/-- In an abelian category a morphism that is both a monomorphism and an epimorphism is an
isomorphism. -/
theorem isIso_of_mono_of_epi (A : AbelianCat.{v, u}) {X Y : A.carrier} (f : X ⟶ Y) (hm : Mono f)
    (he : Epi f) : IsIso f :=
  CategoryTheory.isIso_of_mono_of_epi f

/-- Something that is not an abelian category: in the ring `ℤ`, seen as a preadditive category
with one object, the morphism `2` is a monomorphism and an epimorphism but not an
isomorphism. -/
theorem singleObj_two :
    Mono (SingleObj.toEnd ℤ 2) ∧ Epi (SingleObj.toEnd ℤ 2) ∧ ¬ IsIso (SingleObj.toEnd ℤ 2) := by
  refine ⟨⟨fun {Z} g h e => ?_⟩, ⟨fun {Z} g h e => ?_⟩, ?_⟩
  · let g' : ℤ := g
    let h' : ℤ := h
    have e' : 2 * g' = 2 * h' := e
    exact (mul_left_cancel₀ two_ne_zero e' : g' = h')
  · let g' : ℤ := g
    let h' : ℤ := h
    have e' : g' * 2 = h' * 2 := e
    exact (mul_right_cancel₀ two_ne_zero e' : g' = h')
  · rintro ⟨g, hg, -⟩
    let g' : ℤ := g
    have hg' : g' * 2 = 1 := hg
    omega

/-- A functor is a 1-morphism of `Ab` exactly when it is exact: additive and sending short exact
sequences to short exact sequences. -/
theorem homClass_mem_iff {a b : AbelianCat.{v, u}} (f : a.carrier ⟶ b.carrier) :
    AbelianCat.homClass.mem f ↔
      ∃ _ : f.toFunctor.Additive,
        ∀ S : ShortComplex a.carrier, S.ShortExact → (S.map f.toFunctor).ShortExact := by
  constructor
  · rintro ⟨hl, hc⟩
    have : f.toFunctor.Additive := Functor.additive_of_preserves_binary_products _
    exact ⟨this, ((Functor.exact_tfae f.toFunctor).out 3 0).1
      (⟨hl, hc⟩ : PreservesFiniteLimits f.toFunctor ∧ PreservesFiniteColimits f.toFunctor)⟩
  · rintro ⟨_, h⟩
    exact ((Functor.exact_tfae f.toFunctor).out 0 3).1 h

/-- The page's example: restriction of scalars from `ℚ`-vector spaces to `ℤ`-modules is a
1-morphism of `Ab`. -/
theorem mem_restrictScalars :
    AbelianCat.homClass.mem (a := ratMod) (b := intMod)
      (Functor.toCatHom (ModuleCat.restrictScalars (algebraMap ℤ ℚ))) :=
  ⟨inferInstanceAs (PreservesFiniteLimits (ModuleCat.restrictScalars (algebraMap ℤ ℚ))),
    inferInstanceAs (PreservesFiniteColimits (ModuleCat.restrictScalars (algebraMap ℤ ℚ)))⟩

/-- The functor of homomorphisms out of `ℤ/2`, from `ℤ`-modules to abelian groups. -/
def homTwo : intMod.carrier ⟶ ab.carrier :=
  Functor.toCatHom (preadditiveCoyoneda.obj (op (ModuleCat.of ℤ (ZMod 2))))

/-- Homomorphisms out of `ℤ/2` preserve finite limits. -/
theorem preservesFiniteLimits_homTwo : PreservesFiniteLimits homTwo.toFunctor :=
  inferInstanceAs
    (PreservesFiniteLimits (preadditiveCoyoneda.obj (op (ModuleCat.of ℤ (ZMod 2)))))

/-- A functor that preserves finite limits and is additive, but is not a 1-morphism of `Ab`:
homomorphisms out of `ℤ/2` do not send the surjection `ℤ → ℤ/2` to a surjection. -/
theorem not_mem_homTwo : ¬ AbelianCat.homClass.mem homTwo := by
  rintro ⟨-, hc⟩
  have hc : PreservesFiniteColimits (preadditiveCoyoneda.obj (op (ModuleCat.of ℤ (ZMod 2)))) := hc
  let π : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod 2) :=
    ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap
  have hπ : Epi π := (ModuleCat.epi_iff_surjective π).2 (fun y => by
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective (n := 2) y
    exact ⟨a, ha⟩)
  have : Epi ((preadditiveCoyoneda.obj (op (ModuleCat.of ℤ (ZMod 2)))).map π) :=
    preserves_epi_of_preservesColimit _ π
  obtain ⟨g, hg⟩ := (AddCommGrpCat.epi_iff_surjective _).1 this (𝟙 (ModuleCat.of ℤ (ZMod 2)))
  let g' : ModuleCat.of ℤ (ZMod 2) ⟶ ModuleCat.of ℤ ℤ := g
  have hg' : g' ≫ π = 𝟙 (ModuleCat.of ℤ (ZMod 2)) := hg
  have h0 : g' = 0 := by
    ext x
    have h2 : (2 : ℤ) • g'.hom x = 0 := by
      rw [← map_smul]
      have : (2 : ℤ) • x = 0 := by revert x; decide
      rw [this, map_zero]
    simpa using h2
  rw [h0, zero_comp] at hg'
  have h1 := congrArg (fun φ : ModuleCat.of ℤ (ZMod 2) ⟶ ModuleCat.of ℤ (ZMod 2) =>
    φ.hom (1 : ZMod 2)) hg'
  exact absurd h1 (by decide)

/-- The 1-morphisms of `Ab` are the exact functors. -/
def homEquiv (A B : AbelianCat.{v, u}) :
    (A ⟶ B) ≃
      {F : A.carrier ⥤ B.carrier // PreservesFiniteLimits F ∧ PreservesFiniteColimits F} where
  toFun f := ⟨f.hom.toFunctor, f.mem⟩
  invFun F := ⟨F.1.toCatHom, F.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The 2-morphisms of `Ab` are the natural transformations. -/
def hom₂Equiv {A B : AbelianCat.{v, u}} (f g : A ⟶ B) :
    (f ⟶ g) ≃ (f.hom.toFunctor ⟶ g.hom.toFunctor) where
  toFun η := η.hom.toNatTrans
  invFun η := ⟨η.toCatHom₂⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Composition of 1-morphisms of `Ab` is composition of functors, and the identity is the
identity functor. -/
theorem comp_toFunctor {A B C : AbelianCat.{v, u}} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom.toFunctor = f.hom.toFunctor ⋙ g.hom.toFunctor ∧
      (𝟙 A : A ⟶ A).hom.toFunctor = 𝟭 A.carrier :=
  ⟨rfl, rfl⟩

end CategoryTheory.AbelianCatSanity

namespace CategoryTheory.TriangulatedCatSanity

open Limits Pretriangulated CategoryTheory.Bicategory ZeroObject

universe v u

/-- The page's example: the homotopy category of cochain complexes of `ℤ`-modules. -/
noncomputable def kInt : TriangulatedCat.{0, 1} where
  carrier := Cat.of (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ))
  preadditive := inferInstanceAs (Preadditive (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)))
  hasZeroObject :=
    inferInstanceAs (HasZeroObject (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)))
  hasShift := inferInstanceAs (HasShift (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) ℤ)
  shiftFunctor_additive := fun n => inferInstanceAs
    (shiftFunctor (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) n).Additive
  pretriangulated :=
    inferInstanceAs (Pretriangulated (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)))
  isTriangulated :=
    inferInstanceAs (IsTriangulated (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)))

/-- The homotopy category of cochain complexes of `ℚ`-vector spaces. -/
noncomputable def kRat : TriangulatedCat.{0, 1} where
  carrier := Cat.of (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ))
  preadditive := inferInstanceAs (Preadditive (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)))
  hasZeroObject :=
    inferInstanceAs (HasZeroObject (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)))
  hasShift := inferInstanceAs (HasShift (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)) ℤ)
  shiftFunctor_additive := fun n => inferInstanceAs
    (shiftFunctor (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)) n).Additive
  pretriangulated :=
    inferInstanceAs (Pretriangulated (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)))
  isTriangulated :=
    inferInstanceAs (IsTriangulated (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)))

/-- The page's example: restriction of scalars from `ℚ` to `ℤ`, applied degreewise. -/
noncomputable def triRes : kRat ⟶ kInt where
  hom := ((ModuleCat.restrictScalars.{0} (algebraMap ℤ ℚ)).mapHomotopyCategory
    (ComplexShape.up ℤ)).toCatHom
  commShift := inferInstanceAs (((ModuleCat.restrictScalars.{0} (algebraMap ℤ ℚ)).mapHomotopyCategory
    (ComplexShape.up ℤ)).CommShift ℤ)
  isTriangulated := inferInstanceAs ((ModuleCat.restrictScalars.{0} (algebraMap ℤ ℚ)).mapHomotopyCategory
    (ComplexShape.up ℤ)).IsTriangulated

/-- In a triangulated category every morphism is the first morphism of a distinguished
triangle. -/
theorem exists_distinguished (T : TriangulatedCat.{v, u}) {X Y : T.carrier} (f : X ⟶ Y) :
    ∃ (Z : T.carrier) (g : Y ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang T.carrier :=
  distinguished_cocone_triangle f

/-- In a triangulated category a triangle is distinguished exactly when its rotation is. -/
theorem rotate_mem_iff (T : TriangulatedCat.{v, u}) (t : Triangle T.carrier) :
    t ∈ distTriang T.carrier ↔ t.rotate ∈ distTriang T.carrier :=
  rotate_distinguished_triangle t

/-- In a distinguished triangle consecutive morphisms compose to zero. -/
theorem comp_eq_zero (T : TriangulatedCat.{v, u}) (t : Triangle T.carrier)
    (ht : t ∈ distTriang T.carrier) : t.mor₁ ≫ t.mor₂ = 0 ∧ t.mor₂ ≫ t.mor₃ = 0 :=
  ⟨comp_distTriang_mor_zero₁₂ t ht, comp_distTriang_mor_zero₂₃ t ht⟩

/-- In a triangulated category every monomorphism splits. -/
theorem isSplitMono_of_mono (T : TriangulatedCat.{v, u}) {X Y : T.carrier} (f : X ⟶ Y)
    (hf : Mono f) : IsSplitMono f :=
  CategoryTheory.isSplitMono_of_mono f

/-- Something that is not a triangulated category: in the category of `ℤ`-modules,
multiplication by `2` on `ℤ` is a monomorphism that does not split. -/
theorem not_isSplitMono_two :
    Mono (2 • 𝟙 (ModuleCat.of ℤ ℤ)) ∧ ¬ IsSplitMono (2 • 𝟙 (ModuleCat.of ℤ ℤ)) :=
  AdditiveCatSanity.not_isSplitMono_two

/-- A 1-morphism of `Tri` is an additive functor. -/
theorem additive_hom {A B : TriangulatedCat.{v, u}} (F : A ⟶ B) : F.hom.toFunctor.Additive :=
  inferInstance

/-- A 1-morphism `(F, φ)` of `Tri` sends a distinguished triangle `X → Y → Z → X⟦1⟧` with last
morphism `w` to a distinguished triangle `F X → F Y → F Z → (F X)⟦1⟧` with last morphism
`φ_X ∘ F w`. -/
theorem map_distinguished {A B : TriangulatedCat.{v, u}} (F : A ⟶ B) {X Y Z : A.carrier}
    (f : X ⟶ Y) (g : Y ⟶ Z) (w : Z ⟶ X⟦(1 : ℤ)⟧)
    (h : Triangle.mk f g w ∈ distTriang A.carrier) :
    Triangle.mk (F.hom.toFunctor.map f) (F.hom.toFunctor.map g)
      (F.hom.toFunctor.map w ≫ (F.hom.toFunctor.commShiftIso (1 : ℤ)).hom.app X) ∈
        distTriang B.carrier :=
  F.hom.toFunctor.map_distinguished _ h

/-- The identity 1-morphism is the identity functor with the identity as isomorphism `φ`. -/
theorem id_hom (A : TriangulatedCat.{v, u}) (X : A.carrier) :
    (𝟙 A : A ⟶ A).hom.toFunctor = 𝟭 A.carrier ∧
      ((𝟙 A : A ⟶ A).hom.toFunctor.commShiftIso (1 : ℤ)).hom.app X = 𝟙 (X⟦(1 : ℤ)⟧) :=
  ⟨rfl, Functor.commShiftIso_id_hom_app A.carrier (1 : ℤ) X⟩

/-- The composite of `(F, φ)` and `(G, ψ)` is `(G ∘ F, ψ_F ∘ G(φ))`. -/
theorem comp_hom {A B C : TriangulatedCat.{v, u}} (F : A ⟶ B) (G : B ⟶ C) (X : A.carrier) :
    (F ≫ G).hom.toFunctor = F.hom.toFunctor ⋙ G.hom.toFunctor ∧
      ((F ≫ G).hom.toFunctor.commShiftIso (1 : ℤ)).hom.app X =
        G.hom.toFunctor.map ((F.hom.toFunctor.commShiftIso (1 : ℤ)).hom.app X) ≫
          (G.hom.toFunctor.commShiftIso (1 : ℤ)).hom.app (F.hom.toFunctor.obj X) :=
  ⟨rfl, Functor.commShiftIso_comp_hom_app F.hom.toFunctor G.hom.toFunctor (1 : ℤ) X⟩

/-- A functor that underlies no 1-morphism of `Tri`: a constant functor at an object that is
not zero. -/
theorem not_exists_hom_const (A B : TriangulatedCat.{v, u}) (X : B.carrier) (hX : ¬ IsZero X) :
    ¬ ∃ F : A ⟶ B, F.hom.toFunctor = (Functor.const A.carrier).obj X := by
  rintro ⟨F, hF⟩
  have h0 : F.hom.toFunctor.map (0 : (0 : A.carrier) ⟶ 0) = 0 := F.hom.toFunctor.map_zero _ _
  rw [hF] at h0
  exact hX ((IsZero.iff_id_eq_zero X).2 h0)

/-- A 2-morphism `θ : (F, φ) ⟶ (G, ψ)` of `Tri` satisfies `ψ_X ∘ θ_{X⟦1⟧} = θ_X⟦1⟧ ∘ φ_X`. -/
theorem hom₂_shift {A B : TriangulatedCat.{v, u}} {F G : A ⟶ B} (θ : F ⟶ G) (X : A.carrier) :
    (F.hom.toFunctor.commShiftIso (1 : ℤ)).hom.app X ≫ (θ.hom.toNatTrans.app X)⟦(1 : ℤ)⟧' =
      θ.hom.toNatTrans.app (X⟦(1 : ℤ)⟧) ≫ (G.hom.toFunctor.commShiftIso (1 : ℤ)).hom.app X :=
  NatTrans.shift_app_comm θ.hom.toNatTrans (1 : ℤ) X

/-- The 2-morphisms of `Tri` are the natural transformations that commute with the shifts. -/
def hom₂Equiv {A B : TriangulatedCat.{v, u}} (F G : A ⟶ B) :
    (F ⟶ G) ≃ {θ : F.hom.toFunctor ⟶ G.hom.toFunctor // NatTrans.CommShift θ ℤ} where
  toFun θ := ⟨θ.hom.toNatTrans, θ.commShift⟩
  invFun θ := { hom := θ.1.toCatHom₂, commShift := θ.2 }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Vertical composition and identities of 2-morphisms are those of natural transformations. -/
theorem hom₂Equiv_comp_id {A B : TriangulatedCat.{v, u}} {F G H : A ⟶ B} (θ : F ⟶ G)
    (κ : G ⟶ H) :
    (hom₂Equiv F H (θ ≫ κ)).1 = (hom₂Equiv F G θ).1 ≫ (hom₂Equiv G H κ).1 ∧
      (hom₂Equiv F F (𝟙 F)).1 = 𝟙 F.hom.toFunctor :=
  ⟨rfl, rfl⟩

/-- Whiskering of 2-morphisms is whiskering of natural transformations. -/
theorem hom₂Equiv_whisker {A B C : TriangulatedCat.{v, u}} (F : A ⟶ B) {G H : B ⟶ C} (θ : G ⟶ H)
    (K : C ⟶ A) :
    (hom₂Equiv (F ≫ G) (F ≫ H) (F ◁ θ)).1 =
        Functor.whiskerLeft F.hom.toFunctor (hom₂Equiv G H θ).1 ∧
      (hom₂Equiv (G ≫ K) (H ≫ K) (θ ▷ K)).1 =
        Functor.whiskerRight (hom₂Equiv G H θ).1 K.hom.toFunctor :=
  ⟨rfl, rfl⟩

/-- The page's example: the identity 2-morphism of restriction of scalars. -/
theorem id_triRes : (hom₂Equiv triRes triRes (𝟙 triRes)).1 = 𝟙 triRes.hom.toFunctor :=
  rfl

/-- A 2-morphism is determined by its underlying natural transformation. -/
theorem hom₂_injective {A B : TriangulatedCat.{v, u}} (F G : A ⟶ B) :
    Function.Injective fun θ : F ⟶ G => θ.hom.toNatTrans :=
  fun _ _ h => TriangulatedCat.Hom₂.ext (Cat.Hom₂.ext h)

/-- Every isomorphism between 1-morphisms of `Tri` comes from exactly one natural isomorphism
commuting with the shifts. -/
theorem isoMk_surjective {A B : TriangulatedCat.{v, u}} {F G : A ⟶ B} (i : F ≅ G) :
    ∃ (e : F.hom ≅ G.hom) (_ : NatTrans.CommShift e.hom.toNatTrans ℤ),
      i = TriangulatedCat.isoMk e :=
  ⟨⟨i.hom.hom, i.inv.hom, congrArg TriangulatedCat.Hom₂.hom i.hom_inv_id,
    congrArg TriangulatedCat.Hom₂.hom i.inv_hom_id⟩, i.hom.commShift, by ext; rfl⟩

/-- The isomorphism built by `isoMk` has the given natural isomorphism and its inverse as
underlying natural transformations. -/
theorem isoMk_hom_inv {A B : TriangulatedCat.{v, u}} {F G : A ⟶ B} (e : F.hom ≅ G.hom)
    [NatTrans.CommShift e.hom.toNatTrans ℤ] :
    (hom₂Equiv F G (TriangulatedCat.isoMk e).hom).1 = e.hom.toNatTrans ∧
      (hom₂Equiv G F (TriangulatedCat.isoMk e).inv).1 = e.inv.toNatTrans :=
  ⟨rfl, rfl⟩

/-- `isoMk` is injective. -/
theorem isoMk_injective {A B : TriangulatedCat.{v, u}} {F G : A ⟶ B} (e e' : F.hom ≅ G.hom)
    [NatTrans.CommShift e.hom.toNatTrans ℤ] [NatTrans.CommShift e'.hom.toNatTrans ℤ]
    (h : TriangulatedCat.isoMk e = TriangulatedCat.isoMk e') : e = e' := by
  ext1
  exact congrArg (fun i : F ≅ G => i.hom.hom) h

/-- The field `ℚ` in degree `0`, as an object of the homotopy category of complexes of
`ℚ`-vector spaces. -/
noncomputable def ratZero : HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) :=
  (HomotopyCategory.quotient (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)).obj
    ((HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).obj (ModuleCat.of ℚ ℚ))

/-- `ℚ` in degree `0` is not a zero object of the homotopy category: its homology in degree `0`
is `ℚ`. -/
theorem id_ratZero_ne_zero : 𝟙 ratZero ≠ 0 := by
  intro h
  have h' := congrArg
    (HomotopyCategory.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).map h
  rw [Functor.map_id, Functor.map_zero] at h'
  have e : (HomotopyCategory.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).obj ratZero ≅
      ModuleCat.of ℚ ℚ :=
    (HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).app _ ≪≫
      HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ)
  have hz : IsZero (ModuleCat.of ℚ ℚ) := ((IsZero.iff_id_eq_zero _).2 h').of_iso e.symm
  have : Subsingleton ℚ := ModuleCat.isZero_iff_subsingleton.1 hz
  exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)

/-- Multiplication by `2`, an automorphism of the identity functor of the homotopy category of
complexes of `ℚ`-vector spaces, with inverse multiplication by `1/2`. -/
noncomputable def twoIso : (𝟙 kRat : kRat ⟶ kRat).hom ≅ (𝟙 kRat : kRat ⟶ kRat).hom :=
  Cat.Hom.isoMk (C := HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ))
    (D := HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)) (F := 𝟭 _) (G := 𝟭 _)
    { hom := { app := fun X => 𝟙 X + 𝟙 X }
      inv := { app := fun X => (2⁻¹ : ℚ) • 𝟙 X }
      hom_inv_id := by
        ext X
        change (𝟙 X + 𝟙 X) ≫ ((2⁻¹ : ℚ) • 𝟙 X) = 𝟙 X
        rw [Linear.comp_smul, Category.comp_id, smul_add, ← add_smul]
        norm_num
      inv_hom_id := by
        ext X
        change ((2⁻¹ : ℚ) • 𝟙 X) ≫ (𝟙 X + 𝟙 X) = 𝟙 X
        rw [Linear.smul_comp, Category.id_comp, smul_add, ← add_smul]
        norm_num }

/-- Multiplication by `2` on the homotopy category commutes with the shift functors. -/
theorem shift_two_comm (n : ℤ) (X : HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)) :
    ((𝟭 (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ))).commShiftIso n).hom.app X ≫
        (𝟙 X + 𝟙 X)⟦n⟧' =
      (𝟙 (X⟦n⟧) + 𝟙 (X⟦n⟧)) ≫
        ((𝟭 (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ))).commShiftIso n).hom.app X := by
  rw [Functor.commShiftIso_id_hom_app, Functor.map_add, Functor.map_id]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- Multiplication by `2` commutes with the shifts. -/
instance twoIso_commShift : NatTrans.CommShift twoIso.hom.toNatTrans ℤ where
  shift_comm n := by
    ext X
    exact shift_two_comm n X

/-- A concrete isomorphism of 1-morphisms of `Tri` built by `isoMk`: on the identity of the
homotopy category of complexes of `ℚ`-vector spaces, the isomorphism built from multiplication
by `2` is multiplication by `2` on every object, and not multiplication by `1/2`. -/
theorem isoMk_twoIso_app (X : kRat.carrier) :
    (TriangulatedCat.isoMk (F := 𝟙 kRat) (G := 𝟙 kRat) twoIso).hom.hom.toNatTrans.app X =
      𝟙 X + 𝟙 X :=
  rfl

/-- The isomorphism of the identity 1-morphism built from multiplication by `2` is not the
identity isomorphism. -/
theorem isoMk_twoIso_ne_refl :
    TriangulatedCat.isoMk (F := 𝟙 kRat) (G := 𝟙 kRat) twoIso ≠ Iso.refl (𝟙 kRat) := by
  intro h
  have h1 : 𝟙 ratZero + 𝟙 ratZero = 𝟙 ratZero :=
    congrArg (fun i : (𝟙 kRat : kRat ⟶ kRat) ≅ 𝟙 kRat => i.hom.hom.toNatTrans.app ratZero) h
  exact id_ratZero_ne_zero (by simpa using h1)

/-- The zero transformation of the identity functor of the homotopy category of complexes of
`ℚ`-vector spaces commutes with the shift functors. -/
theorem shift_zero_comm (n : ℤ) (X : HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)) :
    ((𝟭 (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ))).commShiftIso n).hom.app X ≫
        (0 : X ⟶ X)⟦n⟧' =
      (0 : X⟦n⟧ ⟶ X⟦n⟧) ≫
        ((𝟭 (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ))).commShiftIso n).hom.app X := by
  rw [Functor.map_zero, comp_zero, zero_comp]

/-- The zero transformation of the identity functor of the homotopy category of complexes of
`ℚ`-vector spaces, a 2-morphism of `Tri` from the identity 1-morphism to itself. -/
noncomputable def zeroCell : (𝟙 kRat : kRat ⟶ kRat) ⟶ 𝟙 kRat where
  hom := NatTrans.toCatHom₂ (F := 𝟭 (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)))
    (G := 𝟭 (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ))) { app := fun X => 0 }
  commShift := ⟨fun n => by
    ext X
    exact shift_zero_comm n X⟩

/-- A 2-morphism of `Tri` need not be invertible: the zero transformation of the identity
1-morphism of the homotopy category of complexes of `ℚ`-vector spaces is not, since `ℚ` in
degree `0` is not a zero object. -/
theorem exists_hom₂_not_isIso : ∃ θ : (𝟙 kRat : kRat ⟶ kRat) ⟶ 𝟙 kRat, ¬ IsIso θ := by
  refine ⟨zeroCell, fun h => ?_⟩
  have h1 : (0 : ratZero ⟶ ratZero) ≫ (inv zeroCell).hom.toNatTrans.app ratZero = 𝟙 ratZero :=
    congrArg (fun κ : (𝟙 kRat : kRat ⟶ kRat) ⟶ 𝟙 kRat => κ.hom.toNatTrans.app ratZero)
      (IsIso.hom_inv_id zeroCell)
  exact id_ratZero_ne_zero (h1.symm.trans zero_comp)

/-- The zero functor of the category of `ℚ`-vector spaces: the constant functor at the zero
vector space. -/
noncomputable def zeroFunctor : ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℚ :=
  (Functor.const (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ PUnit)

/-- The zero functor is additive. -/
instance zeroFunctor_additive : zeroFunctor.Additive where
  map_add := (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℚ PUnit)).eq_of_src _ _

/-- A 1-morphism of `Tri` that is not an equivalence: the zero functor of the homotopy category
of complexes of `ℚ`-vector spaces, induced degreewise by the zero functor of `ℚ`-vector
spaces. -/
noncomputable def triZero : kRat ⟶ kRat where
  hom := (zeroFunctor.mapHomotopyCategory (ComplexShape.up ℤ)).toCatHom
  commShift := inferInstanceAs ((zeroFunctor.mapHomotopyCategory (ComplexShape.up ℤ)).CommShift ℤ)
  isTriangulated :=
    inferInstanceAs (zeroFunctor.mapHomotopyCategory (ComplexShape.up ℤ)).IsTriangulated

/-- The zero 1-morphism sends the identity of `ℚ` in degree `0` and its zero endomorphism to the
same morphism. -/
theorem triZero_map_id_ratZero :
    triZero.hom.toFunctor.map (𝟙 ratZero) = triZero.hom.toFunctor.map (0 : ratZero ⟶ ratZero) := by
  have h : (zeroFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (𝟙 ((HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of ℚ ℚ))) =
      (zeroFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).map 0 := by
    ext i : 1
    rfl
  have h1 : 𝟙 ratZero = (HomotopyCategory.quotient (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)).map
      (𝟙 ((HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of ℚ ℚ))) := (Functor.map_id _ _).symm
  have h0 : (0 : ratZero ⟶ ratZero) =
      (HomotopyCategory.quotient (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)).map
        (0 : (HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).obj
          (ModuleCat.of ℚ ℚ) ⟶ _) := (Functor.map_zero _ _ _).symm
  rw [h1, h0]
  exact congrArg (HomotopyCategory.quotient (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)).map h

/-- A 1-morphism of `Tri` need not be faithful, so it need not be an equivalence of categories:
the zero 1-morphism of the homotopy category of complexes of `ℚ`-vector spaces sends the
identity of `ℚ` in degree `0`, which is not zero, to the image of the zero morphism. -/
theorem exists_hom_not_faithful : ∃ F : kRat ⟶ kRat, ¬ F.hom.toFunctor.Faithful :=
  ⟨triZero, fun h => id_ratZero_ne_zero (h.map_injective triZero_map_id_ratZero)⟩

end CategoryTheory.TriangulatedCatSanity
