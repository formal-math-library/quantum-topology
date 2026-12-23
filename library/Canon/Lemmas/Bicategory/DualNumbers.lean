/-
Bicategories with dual number coefficients for their 2-morphisms.
-/
import Canon.CategoryTheory.Bicategory.Linear.PresemisimpleTwoCategory
import Canon.CategoryTheory.Bicategory.Linear.Additive
import Canon.Lemmas.Bicategory.FiniteSemisimpleCategories.Objects

/-!
# Dual number coefficients

The category of 1-morphisms of a bicategory can be given morphisms `x + ε y` with `ε ^ 2 = 0`.
The objects and 1-morphisms stay the same, and so do their adjoints, equivalences and direct sums,
but a non-zero category of 1-morphisms is no longer semisimple.

## Main definitions

* `CategoryTheory.DualNumberCat C`: the category of morphisms of `C` with dual number coefficients.
* `CategoryTheory.Bicategory.DualNumberBicat B`: the bicategory of 2-morphisms of `B` with dual
  number coefficients.

## Main results

* `CategoryTheory.DualNumberCat.not_isPresemisimple`
* `CategoryTheory.Bicategory.DualNumberBicat.monadSplitting`: a monad splits if its part without
  `ε` does and the rest is a coboundary.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory

/-- The objects of `C`, for the category of its morphisms with dual number coefficients. -/
@[ext]
structure DualNumberCat (C : Type u) where
  /-- The underlying object. -/
  as : C

namespace DualNumberCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A morphism with dual number coefficients is a sum `re + ε eps` of two morphisms, where
`ε ^ 2 = 0`. -/
@[ext]
structure Hom (X Y : DualNumberCat C) where
  /-- The value at `ε = 0`. -/
  re : X.as ⟶ Y.as
  /-- The coefficient of `ε`. -/
  eps : X.as ⟶ Y.as

instance category : Category (DualNumberCat C) where
  Hom := Hom
  id X := ⟨𝟙 X.as, 0⟩
  comp f g := ⟨f.re ≫ g.re, f.re ≫ g.eps + f.eps ≫ g.re⟩
  id_comp f := by simp
  comp_id f := by simp
  assoc f g h := by simp [add_assoc]

variable {X Y Z : DualNumberCat C}

@[ext]
theorem hom_ext {f g : X ⟶ Y} (h₁ : f.re = g.re) (h₂ : f.eps = g.eps) : f = g :=
  Hom.ext h₁ h₂

@[simp] theorem id_re (X : DualNumberCat C) : Hom.re (𝟙 X) = 𝟙 X.as := rfl
@[simp] theorem id_eps (X : DualNumberCat C) : Hom.eps (𝟙 X) = 0 := rfl
@[simp] theorem comp_re (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).re = f.re ≫ g.re := rfl
@[simp] theorem comp_eps (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).eps = f.re ≫ g.eps + f.eps ≫ g.re := rfl

/-- A morphism as the pair of its coefficients. -/
def homEquiv (X Y : DualNumberCat C) : (X ⟶ Y) ≃ (X.as ⟶ Y.as) × (X.as ⟶ Y.as) where
  toFun f := (f.re, f.eps)
  invFun p := ⟨p.1, p.2⟩

instance (X Y : DualNumberCat C) : AddCommGroup (X ⟶ Y) :=
  (homEquiv X Y).addCommGroup

@[simp] theorem add_re (f g : X ⟶ Y) : (f + g).re = f.re + g.re := rfl
@[simp] theorem add_eps (f g : X ⟶ Y) : (f + g).eps = f.eps + g.eps := rfl
@[simp] theorem zero_re (X Y : DualNumberCat C) : Hom.re (0 : X ⟶ Y) = 0 := rfl
@[simp] theorem zero_eps (X Y : DualNumberCat C) : Hom.eps (0 : X ⟶ Y) = 0 := rfl

instance : Preadditive (DualNumberCat C) where
  add_comp _ _ _ f f' g := hom_ext (by simp) (by simp; abel)
  comp_add _ _ _ f g g' := hom_ext (by simp) (by simp; abel)

instance {k : Type*} [Semiring k] [Linear k C] (X Y : DualNumberCat C) : Module k (X ⟶ Y) :=
  (homEquiv X Y).module k

@[simp] theorem smul_re {k : Type*} [Semiring k] [Linear k C] (r : k) (f : X ⟶ Y) :
    (r • f).re = r • f.re := rfl
@[simp] theorem smul_eps {k : Type*} [Semiring k] [Linear k C] (r : k) (f : X ⟶ Y) :
    (r • f).eps = r • f.eps := rfl

instance {k : Type*} [Semiring k] [Linear k C] : Linear k (DualNumberCat C) where
  smul_comp _ _ _ r f g := hom_ext (by simp) (by simp)
  comp_smul _ _ _ f r g := hom_ext (by simp) (by simp)

/-- A morphism of `C`, as one without a term in `ε`. -/
def ofHom (f : X.as ⟶ Y.as) : X ⟶ Y := ⟨f, 0⟩

@[simp] theorem ofHom_re (f : X.as ⟶ Y.as) : (ofHom f : X ⟶ Y).re = f := rfl
@[simp] theorem ofHom_eps (f : X.as ⟶ Y.as) : (ofHom f : X ⟶ Y).eps = 0 := rfl

theorem ofHom_comp (f : X.as ⟶ Y.as) (g : Y.as ⟶ Z.as) :
    (ofHom (f ≫ g) : X ⟶ Z) = ofHom f ≫ (ofHom g : Y ⟶ Z) :=
  hom_ext rfl (by simp)

/-- An isomorphism of `C`, as one without a term in `ε`. -/
@[simps]
def isoMk (e : X.as ≅ Y.as) : X ≅ Y where
  hom := ofHom e.hom
  inv := ofHom e.inv
  hom_inv_id := hom_ext (by simp) (by simp)
  inv_hom_id := hom_ext (by simp) (by simp)

/-- The value at `ε = 0` of an isomorphism. -/
@[simps]
def reIso (e : X ≅ Y) : X.as ≅ Y.as where
  hom := e.hom.re
  inv := e.inv.re
  hom_inv_id := congrArg Hom.re e.hom_inv_id
  inv_hom_id := congrArg Hom.re e.inv_hom_id

theorem sum_re {J : Type*} (s : Finset J) (f : J → (X ⟶ Y)) :
    (∑ j ∈ s, f j).re = ∑ j ∈ s, (f j).re :=
  map_sum (AddMonoidHom.mk' (fun f : X ⟶ Y => f.re) fun _ _ => rfl) f s

theorem sum_eps {J : Type*} (s : Finset J) (f : J → (X ⟶ Y)) :
    (∑ j ∈ s, f j).eps = ∑ j ∈ s, (f j).eps :=
  map_sum (AddMonoidHom.mk' (fun f : X ⟶ Y => f.eps) fun _ _ => rfl) f s

/-- Finite biproducts of `C` are biproducts with dual number coefficients. -/
theorem hasFiniteBiproducts [HasFiniteBiproducts C] : HasFiniteBiproducts (DualNumberCat C) :=
  ⟨fun n => ⟨fun F => HasBiproduct.mk ⟨{
      pt := ⟨⨁ fun i => (F i).as⟩
      π := fun i => ofHom (biproduct.π (fun i => (F i).as) i)
      ι := fun i => ofHom (biproduct.ι (fun i => (F i).as) i)
      ι_π := fun i j => by
        refine hom_ext ?_ ?_
        · by_cases h : i = j
          · subst h; simp
          · simp [h, biproduct.ι_π_ne _ h]
        · by_cases h : i = j
          · subst h; simp
          · simp [h] },
    isBilimitOfTotal _ (hom_ext (by simp [sum_re, biproduct.total]) (by simp [sum_eps]))⟩⟩⟩

/-- A binary biproduct, with dual number coefficients. -/
@[simps]
def binaryBicone (b : BinaryBicone X.as Y.as) : BinaryBicone X Y where
  pt := ⟨b.pt⟩
  fst := ofHom b.fst
  snd := ofHom b.snd
  inl := ofHom b.inl
  inr := ofHom b.inr
  inl_fst := hom_ext b.inl_fst (by simp)
  inl_snd := hom_ext b.inl_snd (by simp)
  inr_fst := hom_ext b.inr_fst (by simp)
  inr_snd := hom_ext b.inr_snd (by simp)

/-- It is a biproduct with dual number coefficients. -/
def isBilimitBinaryBicone {b : BinaryBicone X.as Y.as} (h : b.IsBilimit) :
    (binaryBicone b).IsBilimit :=
  isBinaryBilimitOfTotal _ (hom_ext (IsBilimit.binary_total h) (by
    change b.fst ≫ (0 : X.as ⟶ b.pt) + (0 : b.pt ⟶ X.as) ≫ b.inl +
      (b.snd ≫ (0 : Y.as ⟶ b.pt) + (0 : b.pt ⟶ Y.as) ≫ b.inr) = 0
    simp))

/-- Simple objects with dual number coefficients are simple. -/
theorem simple_as {X : DualNumberCat C} (hX : Simple X) : Simple X.as where
  mono_isIso_iff_nonzero {Y} f _ := by
    let f' : (⟨Y⟩ : DualNumberCat C) ⟶ X := ofHom f
    have hm : Mono f' := Preadditive.mono_of_cancel_zero _ fun g hg => hom_ext
      (zero_of_comp_mono f (congrArg Hom.re hg))
      (zero_of_comp_mono f (by simpa [f'] using congrArg Hom.eps hg))
    have key := hX.mono_isIso_iff_nonzero f'
    constructor
    · rintro h rfl
      exact key.1 (isoMk (X := ⟨Y⟩) (Y := X) (asIso 0)).isIso_hom rfl
    · intro h
      have := key.2 fun h0 => h (congrArg Hom.re h0)
      exact (reIso (asIso f')).isIso_hom

/-- A category with a non-zero object is not semisimple with dual number coefficients. -/
theorem not_isPresemisimple (hX : ¬IsZero X.as) : ¬IsPresemisimple (DualNumberCat C) := fun h => by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := h.isSemisimpleObject X
  let t : ∀ Y : DualNumberCat C, Y ⟶ Y := fun Y => ⟨0, 𝟙 Y.as⟩
  have ht : ∀ {Y Z : DualNumberCat C} (f : Y ⟶ Z), t Y ≫ f = f ≫ t Z := fun f =>
    hom_ext (by simp [t]) (by simp [t])
  have h0 : ∀ i, t (S i) = 0 := fun i => by
    by_contra hi
    have := hS i
    exact h.comp_ne_zero hi hi (hom_ext (by simp [t]) (by simp [t]))
  have hpt : t b.pt = 0 := by
    rw [← Category.id_comp (t b.pt), ← IsBilimit.total hb, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Category.assoc, ← ht, h0, zero_comp, comp_zero]
  have hX0 : t X = 0 := by
    rw [← Category.id_comp (t X), ← e.inv_hom_id, Category.assoc, ← ht, hpt, zero_comp, comp_zero]
  exact hX ((IsZero.iff_id_eq_zero X.as).2 (congrArg Hom.eps hX0))

/-- Zero objects stay zero with dual number coefficients. -/
theorem isZero_of_as (hX : IsZero X.as) : IsZero X :=
  (IsZero.iff_id_eq_zero X).2 (hom_ext ((IsZero.iff_id_eq_zero X.as).1 hX) rfl)

end DualNumberCat

namespace Bicategory

variable (B : Type u) [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]

/-- The objects of `B`, for the bicategory of its 2-morphisms with dual number coefficients. -/
structure DualNumberBicat where
  /-- The underlying object. -/
  as : B

variable {B}

namespace DualNumberBicat

open DualNumberCat

instance : CategoryStruct (DualNumberBicat B) where
  Hom a b := DualNumberCat (a.as ⟶ b.as)
  id a := ⟨𝟙 a.as⟩
  comp f g := ⟨f.as ≫ g.as⟩

section Category

/-- The category of 1-morphisms. -/
@[reducible]
def homCategory (a b : DualNumberBicat B) : Category (a ⟶ b) := DualNumberCat.category

attribute [local instance] homCategory

variable {a b : DualNumberBicat B} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h)

theorem hom₂_comp_re : Hom.re (η ≫ θ) = Hom.re η ≫ Hom.re θ := rfl

theorem hom₂_comp_eps :
    Hom.eps (η ≫ θ) = Hom.re η ≫ Hom.eps θ + Hom.eps η ≫ Hom.re θ := rfl

end Category

variable [IsLocallyAdditive B]

theorem whiskerLeft_zero {a b c : B} (f : a ⟶ b) (g h : b ⟶ c) : f ◁ (0 : g ⟶ h) = 0 := by
  simpa using IsLocallyAdditive.whiskerLeft_add f (0 : g ⟶ h) 0

theorem zero_whiskerRight {a b c : B} (f g : a ⟶ b) (h : b ⟶ c) : (0 : f ⟶ g) ▷ h = 0 := by
  simpa using IsLocallyAdditive.add_whiskerRight (0 : f ⟶ g) 0 h

theorem whiskerLeft_neg {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    f ◁ (-η) = -(f ◁ η) :=
  map_neg (AddMonoidHom.mk' (f ◁ ·) (IsLocallyAdditive.whiskerLeft_add f)) η

theorem neg_whiskerRight {a b c : B} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    (-η) ▷ h = -(η ▷ h) :=
  map_neg (AddMonoidHom.mk' (· ▷ h) fun η θ => IsLocallyAdditive.add_whiskerRight η θ h) η

instance : Bicategory (DualNumberBicat B) where
  homCategory := homCategory
  whiskerLeft f _ _ η := ⟨f.as ◁ Hom.re η, f.as ◁ Hom.eps η⟩
  whiskerRight η h := ⟨Hom.re η ▷ h.as, Hom.eps η ▷ h.as⟩
  associator f g h := isoMk (α_ f.as g.as h.as)
  leftUnitor f := isoMk (λ_ f.as)
  rightUnitor f := isoMk (ρ_ f.as)
  whiskerLeft_id f g := hom_ext (whiskerLeft_id _ _) (whiskerLeft_zero _ _ _)
  whiskerLeft_comp f _ _ _ η θ := hom_ext (whiskerLeft_comp _ _ _) (by
    simp [hom₂_comp_eps, IsLocallyAdditive.whiskerLeft_add])
  id_whiskerLeft η := hom_ext (id_whiskerLeft _)
    ((id_whiskerLeft (Hom.eps η)).trans (by simp [hom₂_comp_re, hom₂_comp_eps]))
  comp_whiskerLeft f g _ _ η := hom_ext (comp_whiskerLeft _ _ _)
    ((comp_whiskerLeft _ _ (Hom.eps η)).trans (by simp [hom₂_comp_re, hom₂_comp_eps]))
  id_whiskerRight f g := hom_ext (id_whiskerRight _ _) (zero_whiskerRight _ _ _)
  comp_whiskerRight η θ i := hom_ext (comp_whiskerRight _ _ _) (by
    simp [hom₂_comp_eps, IsLocallyAdditive.add_whiskerRight])
  whiskerRight_id η := hom_ext (whiskerRight_id _)
    ((whiskerRight_id (Hom.eps η)).trans (by simp [hom₂_comp_re, hom₂_comp_eps]))
  whiskerRight_comp η g h := hom_ext (whiskerRight_comp _ _ _)
    ((whiskerRight_comp (Hom.eps η) _ _).trans (by simp [hom₂_comp_re, hom₂_comp_eps]))
  whisker_assoc f _ _ η h := hom_ext (whisker_assoc _ _ _) (by
    simp [hom₂_comp_re, hom₂_comp_eps])
  whisker_exchange η θ := hom_ext (whisker_exchange _ _) (by
    simp [hom₂_comp_eps, whisker_exchange, add_comm])
  pentagon f g h i := hom_ext (pentagon _ _ _ _) (by
    simp [hom₂_comp_re, hom₂_comp_eps, whiskerLeft_zero, zero_whiskerRight])
  triangle f g := hom_ext (triangle _ _) (by
    simp [hom₂_comp_eps, whiskerLeft_zero, zero_whiskerRight])

variable {a b c d : DualNumberBicat B}

@[simp] theorem associator_eq (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    α_ f g h = isoMk (α_ f.as g.as h.as) := rfl
@[simp] theorem leftUnitor_eq (f : a ⟶ b) : λ_ f = isoMk (λ_ f.as) := rfl
@[simp] theorem rightUnitor_eq (f : a ⟶ b) : ρ_ f = isoMk (ρ_ f.as) := rfl
@[simp] theorem whiskerLeft_re (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    Hom.re (f ◁ η) = f.as ◁ Hom.re η := rfl
@[simp] theorem whiskerLeft_eps (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    Hom.eps (f ◁ η) = f.as ◁ Hom.eps η := rfl
@[simp] theorem whiskerRight_re {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    Hom.re (η ▷ h) = Hom.re η ▷ h.as := rfl
@[simp] theorem whiskerRight_eps {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    Hom.eps (η ▷ h) = Hom.eps η ▷ h.as := rfl

instance (a b : DualNumberBicat B) : Preadditive (a ⟶ b) :=
  inferInstanceAs (Preadditive (DualNumberCat (a.as ⟶ b.as)))

instance : IsLocallyAdditive (DualNumberBicat B) where
  homBiproducts a b :=
    haveI := IsLocallyAdditive.homBiproducts a.as b.as
    DualNumberCat.hasFiniteBiproducts (C := a.as ⟶ b.as)
  whiskerLeft_add _ _ _ _ _ := hom_ext (IsLocallyAdditive.whiskerLeft_add _ _ _)
    (IsLocallyAdditive.whiskerLeft_add _ _ _)
  add_whiskerRight _ _ _ := hom_ext (IsLocallyAdditive.add_whiskerRight _ _ _)
    (IsLocallyAdditive.add_whiskerRight _ _ _)

section Linear

variable {k : Type*} [Field k] [∀ a b : B, Linear k (a ⟶ b)]

instance (a b : DualNumberBicat B) : Linear k (a ⟶ b) :=
  inferInstanceAs (Linear k (DualNumberCat (a.as ⟶ b.as)))

instance [LocallyLinear k B] : LocallyLinear k (DualNumberBicat B) where
  homFinite a b := ⟨fun f g => by
    have := (LocallyLinear.homFinite (k := k) a.as b.as).finiteDimensional_hom f.as g.as
    exact Module.Finite.equiv ((homEquiv f g).linearEquiv k).symm⟩
  whiskerLeft_add := IsLocallyAdditive.whiskerLeft_add
  whiskerLeft_smul _ _ _ _ _ := hom_ext (LocallyLinear.whiskerLeft_smul _ _ _)
    (LocallyLinear.whiskerLeft_smul _ _ _)
  add_whiskerRight := IsLocallyAdditive.add_whiskerRight
  smul_whiskerRight _ _ _ := hom_ext (LocallyLinear.smul_whiskerRight _ _ _)
    (LocallyLinear.smul_whiskerRight _ _ _)

end Linear

/-- An adjunction of 1-morphisms, with dual number coefficients. -/
def adjunction {f : a ⟶ b} {g : b ⟶ a} (adj : Bicategory.Adjunction f.as g.as) :
    Bicategory.Adjunction f g where
  unit := ofHom (Y := f ≫ g) adj.unit
  counit := ofHom (X := g ≫ f) adj.counit
  left_triangle := by
    have h := adj.left_triangle
    rw [FinSemisimpleLinCat.leftZigzag_eq] at h ⊢
    exact hom_ext h (by simp [hom₂_comp_re, hom₂_comp_eps, whiskerLeft_zero, zero_whiskerRight])
  right_triangle := by
    have h := adj.right_triangle
    rw [FinSemisimpleLinCat.rightZigzag_eq] at h ⊢
    exact hom_ext h (by simp [hom₂_comp_re, hom₂_comp_eps, whiskerLeft_zero, zero_whiskerRight])

/-- A 1-morphism with adjoints on both sides has them with dual number coefficients. -/
theorem hasAdjoints {f : a ⟶ b} (h : HasAdjoints f.as) : HasAdjoints f :=
  let ⟨⟨r, ⟨adj⟩⟩, ⟨l, ⟨adj'⟩⟩⟩ := h
  ⟨⟨⟨r⟩, ⟨adjunction adj⟩⟩, ⟨⟨l⟩, ⟨adjunction adj'⟩⟩⟩

/-- An equivalence of objects, with dual number coefficients. -/
noncomputable def equivalence (e : Bicategory.Equivalence a.as b.as) : Bicategory.Equivalence a b :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := ⟨e.hom⟩) (g := ⟨e.inv⟩)
    (isoMk e.unit) (isoMk e.counit)

/-- A direct sum of two objects, with dual number coefficients. -/
def binaryDirectSum (S : BinaryDirectSum a.as b.as) : BinaryDirectSum a b where
  pt := ⟨S.pt⟩
  ι₁ := ⟨S.ι₁⟩
  ι₂ := ⟨S.ι₂⟩
  π₁ := ⟨S.π₁⟩
  π₂ := ⟨S.π₂⟩
  ιπ₁ := isoMk S.ιπ₁
  ιπ₂ := isoMk S.ιπ₂
  isZero_ι₁_π₂ := isZero_of_as S.isZero_ι₁_π₂
  isZero_ι₂_π₁ := isZero_of_as S.isZero_ι₂_π₁
  bicone := binaryBicone S.bicone
  isBilimit := isBilimitBinaryBicone S.isBilimit
  biconeIso := isoMk S.biconeIso

/-- Direct sums of objects are direct sums with dual number coefficients. -/
theorem hasFiniteDirectSums (h : HasFiniteDirectSums B) : HasFiniteDirectSums (DualNumberBicat B) where
  exists_isZero := h.exists_isZero.elim fun Z hZ => ⟨⟨Z⟩, isZero_of_as hZ⟩
  nonempty_binaryDirectSum a b := (h.nonempty_binaryDirectSum a.as b.as).map binaryDirectSum

section Splitting

variable (p : a ⟶ a) [MonObj p]

/-- The value at `ε = 0` of a monad. -/
@[reducible]
def reMonObj : MonObj (C := EndMonoidal a.as) p.as where
  one := Hom.re (monadUnit p)
  mul := Hom.re (monadMul p)
  one_mul := congrArg Hom.re (MonObj.one_mul p)
  mul_one := congrArg Hom.re (MonObj.mul_one p)
  mul_assoc := congrArg Hom.re (MonObj.mul_assoc p)

attribute [local instance] reMonObj

/-- The value at `ε = 0` of a separable monad is separable. -/
theorem isSeparableMonad_re (hp : IsSeparableMonad p) : IsSeparableMonad p.as :=
  let ⟨c, h₁, h₂, h₃⟩ := hp
  ⟨Hom.re c, congrArg Hom.re h₁, congrArg Hom.re h₂, congrArg Hom.re h₃⟩

variable {p} {l : a ⟶ b} {r : b ⟶ a}

/-- A splitting at `ε = 0` of a monad whose deformation is a coboundary gives a splitting. -/
def monadSplitting (S : MonadSplitting p.as l.as r.as) (φ : p.as ⟶ p.as)
    (hmul : monadMul p.as ≫ φ =
      p.as ◁ φ ≫ monadMul p.as + φ ▷ p.as ≫ monadMul p.as + Hom.eps (monadMul p))
    (hunit : monadUnit p.as ≫ φ = Hom.eps (monadUnit p)) : MonadSplitting p l r where
  adj := adjunction S.adj
  ψ :=
    { hom := (⟨S.ψ.hom, S.ψ.hom ≫ φ⟩ : DualNumberCat.Hom (l ≫ r) p)
      inv := (⟨S.ψ.inv, -(φ ≫ S.ψ.inv)⟩ : DualNumberCat.Hom p (l ≫ r))
      hom_inv_id := hom_ext S.ψ.hom_inv_id (by
        change S.ψ.hom ≫ (-(φ ≫ S.ψ.inv)) + (S.ψ.hom ≫ φ) ≫ S.ψ.inv = 0
        simp)
      inv_hom_id := hom_ext S.ψ.inv_hom_id (by
        change S.ψ.inv ≫ S.ψ.hom ≫ φ + (-(φ ≫ S.ψ.inv)) ≫ S.ψ.hom = 0
        simp) }
  unit_ψ := hom_ext S.unit_ψ (by
    change S.adj.unit ≫ S.ψ.hom ≫ φ + (0 : _ ⟶ l.as ≫ r.as) ≫ S.ψ.hom = _
    rw [zero_comp, add_zero, ← Category.assoc, S.unit_ψ, hunit])
  mul_ψ := hom_ext S.mul_ψ (by
    refine Eq.trans (b := (S.ψ.hom ▷ (l.as ≫ r.as) ≫ p.as ◁ S.ψ.hom ≫ monadMul p.as) ≫ φ) ?_ ?_
    · rw [← S.mul_ψ]
      simp [hom₂_comp_re, hom₂_comp_eps, adjunction, whiskerLeft_zero, zero_whiskerRight]
      rfl
    · change _ = S.ψ.hom ▷ (l.as ≫ r.as) ≫ (p.as ◁ S.ψ.hom ≫ Hom.eps (monadMul p) +
        p.as ◁ (S.ψ.hom ≫ φ) ≫ monadMul p.as) +
          (S.ψ.hom ≫ φ) ▷ (l.as ≫ r.as) ≫ p.as ◁ S.ψ.hom ≫ monadMul p.as
      rw [comp_whiskerRight, whiskerLeft_comp]
      simp only [Category.assoc]
      rw [← whisker_exchange_assoc φ S.ψ.hom, hmul]
      simp only [Preadditive.comp_add]
      abel)

end Splitting

end DualNumberBicat

end Bicategory

end CategoryTheory
