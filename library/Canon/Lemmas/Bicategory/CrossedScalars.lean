/-
Tests and counter-proofs of linear monoidal 2-categories evaluate the tensor product in this model.
-/
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Canon.Lemmas.Bicategory.DiscDeloop
import Mathlib.Algebra.Ring.Action.Basic

/-!
# A monoid of objects that acts on the scalars

For a monoid `G` that acts on a commutative ring `R` by ring homomorphisms, the bicategory
`CrossedScalars G R` has the elements of `G` as objects, exactly one 1-cell from each object to
itself and none between distinct objects, and the elements of `R` as 2-cells of each 1-cell;
2-cells are composed by multiplication.  The tensor product multiplies objects, and the tensor
product of a 2-cell `r` over the object `a` with a 2-cell `s` is `r * (a • s)`; all coherence cells
are `1`.

When `R` is a field `k` this is a linear 2-category, and its tensor product is linear in the first
variable and additive in the second; it is linear in the second exactly when `G` acts trivially.

* `CrossedScalars.monoidalBicategory G R`: the monoidal structure.
* `CrossedScalars.locallyLinear`: the 2-category is linear.
-/

universe u w u₁ w₁ v₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

/-- The objects of `CrossedScalars G R`: the elements of `G`. -/
@[ext] structure CrossedScalars (G : Type u) (R : Type w) : Type u where
  /-- The element of `G`. -/
  pt : G

namespace CrossedScalars

variable {G : Type u} {R : Type w}

/-- The 1-cells from `a` to `b`: a single one when `a = b`, none otherwise. -/
structure Cell (a b : CrossedScalars G R) : Type where
  /-- Source and target agree. -/
  eq : a = b

variable [CommRing R]

/-- The 2-cells between two parallel 1-cells are the elements of `R`, composed by multiplication. -/
instance (a b : CrossedScalars G R) : Category.{w} (Cell a b) where
  Hom _ _ := R
  id _ := (1 : R)
  comp x y := (x * y : R)
  id_comp x := one_mul (x : R)
  comp_id x := mul_one (x : R)
  assoc x y z := mul_assoc (x : R) y z

/-- The bicategory `CrossedScalars G R`: whiskering does not change a 2-cell, and the associator
and the unitors are `1`. -/
instance : Bicategory.{w, 0} (CrossedScalars G R) where
  Hom a b := Cell a b
  id _ := ⟨rfl⟩
  comp f g := ⟨f.eq.trans g.eq⟩
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intro _ _ _ _ η; exact ((one_mul _).trans (mul_one (η : R))).symm
  comp_whiskerLeft := by
    intro _ _ _ _ _ _ _ _ η; exact ((one_mul _).trans (mul_one (η : R))).symm
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intro _ _ _ _ η; exact ((one_mul _).trans (mul_one (η : R))).symm
  whiskerRight_comp := by
    intro _ _ _ _ _ _ η _ _; exact ((one_mul _).trans (mul_one (η : R))).symm
  whisker_assoc := by
    intro _ _ _ _ _ _ _ η _; exact ((one_mul _).trans (mul_one (η : R))).symm
  whisker_exchange := by intro _ _ _ _ _ _ _ η θ; exact mul_comm (θ : R) η
  pentagon := by intros; exact congrArg (fun a : R => (1 : R) * a) (mul_one (1 : R))
  triangle := by intros; exact mul_one (1 : R)

variable {x y z t : CrossedScalars G R}

variable (R) in
/-- The element of `R` that a 2-cell is. -/
def val (a : R) : R := a

/-- The 2-cell that an element of `R` is. -/
def cell {f g : x ⟶ y} (a : R) : f ⟶ g := a

/-- The invertible 2-cell `1`. -/
def isoOne {f g : x ⟶ y} : f ≅ g where
  hom := cell 1
  inv := cell 1
  hom_inv_id := mul_one (1 : R)
  inv_hom_id := mul_one (1 : R)

/-- Two parallel 2-cells with the same value are equal. -/
theorem val_injective {f g : x ⟶ y} {η θ : f ⟶ g} (h : val R η = val R θ) : η = θ := h

@[simp] theorem val_cell {f g : x ⟶ y} (a : R) : val R (cell a : f ⟶ g) = a := rfl

@[simp] theorem val_isoOne_hom {f g : x ⟶ y} : val R (isoOne : f ≅ g).hom = 1 := rfl

@[simp] theorem val_id (f : x ⟶ y) : val R (𝟙 f) = 1 := rfl

@[simp↓, simp] theorem val_comp {f g h : x ⟶ y} (η : f ⟶ g) (θ : g ⟶ h) :
    val R (η ≫ θ) = val R η * val R θ := rfl

@[simp↓, simp] theorem val_whiskerLeft (f : x ⟶ y) {g h : y ⟶ z} (η : g ⟶ h) :
    val R (f ◁ η) = val R η := rfl

@[simp↓, simp] theorem val_whiskerRight {f g : x ⟶ y} (η : f ⟶ g) (h : y ⟶ z) :
    val R (η ▷ h) = val R η := rfl

@[simp] theorem val_associator_hom (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ t) :
    val R (α_ f g h).hom = 1 := rfl

@[simp] theorem val_leftUnitor_hom (f : x ⟶ y) : val R (λ_ f).hom = 1 := rfl

@[simp] theorem val_rightUnitor_hom (f : x ⟶ y) : val R (ρ_ f).hom = 1 := rfl

@[simp] theorem val_eqToHom {f g : x ⟶ y} (h : f = g) : val R (eqToHom h) = 1 := by
  cases h; rfl

/-- The inverse of an invertible 2-cell has the inverse value. -/
@[simp] theorem val_inv {f g : x ⟶ y} (e : f ≅ g) : val R e.inv = Ring.inverse (val R e.hom) :=
  (Ring.inverse_unit (⟨val R e.hom, val R e.inv, e.hom_inv_id, e.inv_hom_id⟩ : Rˣ)).symm

section Transformations

variable {X : Type u₁} [Bicategory.{w₁, v₁} X] {F F' : X ⥤ᵖ CrossedScalars G R}

/-- The strong transformation between two homomorphisms into `CrossedScalars G R` that agree on
objects and have the same values on 2-cells and on their constraints: its naturality 2-cells
are `1`. -/
def transOfEq (hc : ∀ a, F.obj a = F'.obj a)
    (h₂ : ∀ {a b : X} {f g : a ⟶ b} (η : f ⟶ g), val R (F.map₂ η) = val R (F'.map₂ η))
    (hid : ∀ a : X, val R (F.mapId a).hom = val R (F'.mapId a).hom)
    (hcomp : ∀ {a b c : X} (f : a ⟶ b) (g : b ⟶ c),
      val R (F.mapComp f g).hom = val R (F'.mapComp f g).hom) : F ⟶ F' where
  app a := ⟨hc a⟩
  naturality _ := isoOne
  naturality_naturality η := val_injective (by simp [h₂ η])
  naturality_id a := val_injective (by simp [hid a])
  naturality_comp f g := val_injective (by simp [hcomp f g])

@[simp] theorem val_transOfEq_naturality_hom (hc : ∀ a, F.obj a = F'.obj a)
    (h₂ : ∀ {a b : X} {f g : a ⟶ b} (η : f ⟶ g), val R (F.map₂ η) = val R (F'.map₂ η))
    (hid : ∀ a : X, val R (F.mapId a).hom = val R (F'.mapId a).hom)
    (hcomp : ∀ {a b c : X} (f : a ⟶ b) (g : b ⟶ c),
      val R (F.mapComp f g).hom = val R (F'.mapComp f g).hom) {a b : X} (f : a ⟶ b) :
    val R ((transOfEq hc h₂ hid hcomp).naturality f).hom = 1 := rfl

@[simp] theorem val_id_naturality_hom {a b : X} (f : a ⟶ b) :
    val R ((𝟙 F : F ⟶ F).naturality f).hom = 1 := by
  simp

@[simp↓] theorem val_comp_naturality_hom {H : X ⥤ᵖ CrossedScalars G R} (η : F ⟶ F') (θ : F' ⟶ H)
    {a b : X} (f : a ⟶ b) :
    val R ((η ≫ θ).naturality f).hom =
      val R (η.naturality f).hom * val R (θ.naturality f).hom := by
  show val R ((α_ _ _ _).inv ≫ (η.naturality f).hom ▷ θ.app b ≫ (α_ _ _ _).hom ≫
    η.app a ◁ (θ.naturality f).hom ≫ (α_ _ _ _).inv) = _
  simp

/-- The adjoint equivalence with forward transformation `transOfEq`. -/
def equivOfEq (F F' : X ⥤ᵖ CrossedScalars G R) (hc : ∀ a, F.obj a = F'.obj a)
    (h₂ : ∀ {a b : X} {f g : a ⟶ b} (η : f ⟶ g), val R (F.map₂ η) = val R (F'.map₂ η))
    (hid : ∀ a : X, val R (F.mapId a).hom = val R (F'.mapId a).hom)
    (hcomp : ∀ {a b c : X} (f : a ⟶ b) (g : b ⟶ c),
      val R (F.mapComp f g).hom = val R (F'.mapComp f g).hom) : Bicategory.Equivalence F F' :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := transOfEq hc h₂ hid hcomp)
    (g := transOfEq (fun a => (hc a).symm) (fun η => (h₂ η).symm) (fun a => (hid a).symm)
      fun f g => (hcomp f g).symm)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => isoOne) fun _ => val_injective (by simp))
    (Pseudofunctor.StrongTrans.isoMk (fun _ => isoOne) fun _ => val_injective (by simp))

end Transformations

section Tensor

variable [Monoid G] [MulSemiringAction G R]

variable (G R) in
/-- The tensor homomorphism: the product of `G` on objects, and the product of `R` on 2-cells, the
second twisted by the object of the first. -/
def tensor : CrossedScalars G R × CrossedScalars G R ⥤ᵖ CrossedScalars G R where
  obj p := ⟨p.1.pt * p.2.pt⟩
  map f := ⟨by rw [f.1.eq, f.2.eq]⟩
  map₂ {p _ _ _} θ := cell (val R θ.1 * p.1.pt • val R θ.2)
  map₂_id _ := val_injective (by simp)
  map₂_comp η θ := val_injective (by simp [smul_mul', mul_mul_mul_comm])
  mapId _ := isoOne
  mapComp _ _ := isoOne
  map₂_whisker_left := by
    rintro p q s ⟨⟨h⟩, _⟩ g h' η
    exact val_injective (by simp [h])
  map₂_whisker_right := by intros; exact val_injective (by simp)
  map₂_associator := by intros; exact val_injective (by simp)
  map₂_left_unitor := by intros; exact val_injective (by simp)
  map₂_right_unitor := by intros; exact val_injective (by simp)

@[simp] theorem val_tensor_map₂ {p q : CrossedScalars G R × CrossedScalars G R} {f g : p ⟶ q}
    (θ : f ⟶ g) : val R ((tensor G R).map₂ θ) = val R θ.1 * p.1.pt • val R θ.2 := rfl

@[simp] theorem val_tensor_mapId_hom (p : CrossedScalars G R × CrossedScalars G R) :
    val R ((tensor G R).mapId p).hom = 1 := rfl

@[simp] theorem val_tensor_mapComp_hom {p q s : CrossedScalars G R × CrossedScalars G R} (f : p ⟶ q)
    (g : q ⟶ s) : val R ((tensor G R).mapComp f g).hom = 1 := rfl

variable (G R) in
/-- The tensor of `CrossedScalars G R` with its associator, whose components are the 1-cells of the
equations `(a * b) * c = a * (b * c)`. -/
def tensorAssociator : TensorAssociator (CrossedScalars G R) :=
  ⟨tensor G R, equivOfEq _ _ (fun _ => CrossedScalars.ext (mul_assoc _ _ _))
    (fun {p _ _ _} η => by
      show (val R η.1.1 * p.1.1.pt • val R η.1.2) * (p.1.1.pt * p.1.2.pt) • val R η.2 =
        val R η.1.1 * p.1.1.pt • (val R η.1.2 * p.1.2.pt • val R η.2)
      rw [smul_mul', mul_smul, mul_assoc])
    (fun p => by
      show (1 * (p.1.1.pt * p.1.2.pt) • (1 : R)) * 1 =
        (1 * p.1.1.pt • (1 * p.1.2.pt • (1 : R))) * ((1 * p.1.1.pt • (1 : R)) * 1)
      simp)
    fun {p _ _} _ _ => by
      show (1 * (p.1.1.pt * p.1.2.pt) • (1 : R)) * 1 =
        (1 * p.1.1.pt • (1 * p.1.2.pt • (1 : R))) * ((1 * p.1.1.pt • (1 : R)) * 1)
      simp⟩

variable (G R) in
/-- The unit object `1` with its unitors, whose components are the 1-cells of the equations
`1 * a = a` and `a * 1 = a`. -/
def tensorUnit : TensorUnit (tensorAssociator G R) :=
  ⟨⟨1⟩,
    equivOfEq _ _ (fun _ => CrossedScalars.ext (one_mul _))
      (fun η => by
        show (1 : R) * (1 : G) • val R η = val R η
        rw [one_smul, one_mul])
      (fun _ => by
        show (1 * (1 : G) • (1 : R)) * 1 = 1
        simp)
      fun _ _ => by
        show (1 * (1 : G) • (1 : R)) * 1 = 1
        simp,
    equivOfEq _ _ (fun _ => CrossedScalars.ext (mul_one _))
      (fun {p _ _ _} η => by
        show val R η * p.pt • (1 : R) = val R η
        rw [smul_one, mul_one])
      (fun p => by
        show (1 * p.pt • (1 : R)) * 1 = 1
        simp)
      fun {p _ _} _ _ => by
        show (1 * p.pt • (1 : R)) * 1 = 1
        simp⟩

open TensorAssociator TensorUnit

variable {X X' Y Y' Z Z' : CrossedScalars G R}

@[simp] theorem val_tensorHomIso_hom {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} (e₁ : f ≅ f')
    (e₂ : g ≅ g') :
    val R ((tensorAssociator G R).tensorHomIso e₁ e₂).hom = val R e₁.hom * X.pt • val R e₂.hom :=
  rfl

@[simp] theorem val_tensorator_hom {a a' a'' b b' b'' : CrossedScalars G R} (f : a ⟶ a')
    (f' : a' ⟶ a'') (g : b ⟶ b') (g' : b' ⟶ b'') :
    val R (tensorator (tensorAssociator G R).tensor f f' g g').hom = 1 := rfl

@[simp] theorem val_tensorIdIso_hom (X Y : CrossedScalars G R) :
    val R ((tensorAssociator G R).tensorIdIso X Y).hom = 1 := rfl

@[simp] theorem val_assocNat_hom (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    val R ((tensorAssociator G R).assocNat f g h).hom = 1 := rfl

@[simp] theorem val_lNat_hom (f : X ⟶ X') : val R ((tensorUnit G R).lNat f).hom = 1 := rfl

@[simp] theorem val_rNat_hom (f : X ⟶ X') : val R ((tensorUnit G R).rNat f).hom = 1 := rfl

variable (G R) in
/-- The pentagonator with components `1`. -/
def pentagonator : Pentagonator (tensorAssociator G R) where
  app _ _ _ _ := isoOne
  naturality := by
    intro a b c d a' b' c' d' p q r s
    obtain ⟨rfl⟩ := p
    obtain ⟨rfl⟩ := q
    obtain ⟨rfl⟩ := r
    obtain ⟨rfl⟩ := s
    apply val_injective
    simp [pentagonTargetNat, pentagonSourceNat, pasteNat, tensorNat, idNat]

variable (G R) in
/-- The 2-unitors with components `1`. -/
def twoUnitors : TwoUnitors (tensorUnit G R) :=
  TwoUnitors.ofInverse
    (leftApp := fun _ _ => isoOne)
    (left_naturality := by
      intro a b a' b' p q
      obtain ⟨rfl⟩ := p
      obtain ⟨rfl⟩ := q
      exact val_injective (by simp [pasteNat, tensorNat, idNat]))
    (middleApp := fun _ _ => isoOne)
    (middle_naturality := by
      intro a b a' b' p q
      obtain ⟨rfl⟩ := p
      obtain ⟨rfl⟩ := q
      exact val_injective (by simp [pasteNat, tensorNat, idNat]))
    (rightApp := fun _ _ => isoOne)
    (right_naturality := by
      intro a b a' b' p q
      obtain ⟨rfl⟩ := p
      obtain ⟨rfl⟩ := q
      exact val_injective (by simp [pasteNat, tensorNat, idNat]))

@[simp] theorem val_pentagonator_app_hom (a b c d : CrossedScalars G R) :
    val R ((pentagonator G R).app a b c d).hom = 1 := rfl

@[simp] theorem val_twoUnitors_leftApp_hom (a b : CrossedScalars G R) :
    val R ((twoUnitors G R).leftApp a b).hom = 1 := rfl

@[simp] theorem val_twoUnitors_middleApp_hom (a b : CrossedScalars G R) :
    val R ((twoUnitors G R).middleApp a b).hom = 1 := rfl

@[simp] theorem val_twoUnitors_rightApp_hom (a b : CrossedScalars G R) :
    val R ((twoUnitors G R).rightApp a b).hom = 1 := rfl

variable (G R) in
/-- The monoidal bicategory of a monoid `G` that acts on the scalars `R`. -/
def monoidalBicategory : MonoidalBicategory (CrossedScalars G R) where
  toTensorAssociator := tensorAssociator G R
  pentagonator := pentagonator G R
  associahedron _ _ _ _ _ := val_injective (by simp [bicategoricalComp, tensorIso3])
  tensorUnit := tensorUnit G R
  twoUnitors := twoUnitors G R
  unitPrism₂ _ _ _ := val_injective (by simp [bicategoricalComp])
  unitPrism₃ _ _ _ := val_injective (by simp [bicategoricalComp])

end Tensor

section Linear

variable {k : Type w} [Field k]

/-- The sum of two 2-cells is the sum of the scalars. -/
instance (a b : CrossedScalars G k) : Preadditive (a ⟶ b) where
  homGroup _ _ := inferInstanceAs (AddCommGroup k)
  add_comp _ _ _ r s t := add_mul (r : k) s t
  comp_add _ _ _ r s t := mul_add (r : k) s t

/-- The scalars act on the 2-cells by multiplication. -/
instance (a b : CrossedScalars G k) : Linear k (a ⟶ b) where
  homModule _ _ := inferInstanceAs (Module k k)
  smul_comp _ _ _ c r s := mul_assoc c (r : k) s
  comp_smul _ _ _ r c s := mul_left_comm (r : k) c s

variable (G k) in
/-- The 2-category `CrossedScalars G k` is linear. -/
theorem locallyLinear : LocallyLinear k (CrossedScalars G k) where
  homFinite _ _ := ⟨fun _ _ => inferInstanceAs (FiniteDimensional k k)⟩
  whiskerLeft_add _ _ _ _ _ := rfl
  whiskerLeft_smul _ _ _ _ _ := rfl
  add_whiskerRight _ _ _ := rfl
  smul_whiskerRight _ _ _ := rfl

end Linear

end CrossedScalars

end CategoryTheory.Bicategory
