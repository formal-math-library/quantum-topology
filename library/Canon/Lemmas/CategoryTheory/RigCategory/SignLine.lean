import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Sign lines over the residues modulo four

`SignLine` is a small category: its objects are the residues modulo `4`, every object has the
group `ℤ/2` of signs as automorphisms (written additively) and there are no morphisms between
different objects.  The product and the sum of residues make it a category with two strict
monoidal structures, the product acting on signs by `f ⊗ g = f · b + a · g` (reduced modulo `2`)
and the sum by `f ⊕ g = f + g`.

Besides the trivial symmetries it carries a second symmetry of the sum, the Koszul sign
`a ⊕ b ≅ b ⊕ a` with sign `a · b`, and a second symmetry of the product, with sign
`D a · D b` for the map `D` that is `1` at the residue `3` and `0` elsewhere.  They serve as
models in which single coherence conditions between two monoidal structures fail.
-/

open CategoryTheory MonoidalCategory

namespace CategoryTheory

/-- The objects of the category of sign lines: the residues modulo `4`. -/
def SignLine : Type := ZMod 4

namespace SignLine

/-- The commutative ring structure of the residues modulo `4` on `SignLine`. -/
instance : CommRing SignLine := inferInstanceAs (CommRing (ZMod 4))

/-- The type `SignLine` is finite, with four elements. -/
instance : Fintype SignLine := inferInstanceAs (Fintype (ZMod 4))

/-- Equality in `SignLine` is decidable. -/
instance : DecidableEq SignLine := inferInstanceAs (DecidableEq (ZMod 4))

/-- The reduction modulo `2` of a residue modulo `4`. -/
def bar (a : SignLine) : ZMod 2 := ((ZMod.val (n := 4) a : ℕ) : ZMod 2)

/-- The map that is `1` at the residue `3` and `0` elsewhere: it satisfies the product rule
`D (a * b) = D a * bar b + bar a * D b` and is not additive. -/
def deriv (a : SignLine) : ZMod 2 := if a = 3 then 1 else 0

/-- A morphism of sign lines: the two objects agree, and a sign. -/
structure Hom (a b : SignLine) where
  /-- Source and target agree. -/
  eq : a = b
  /-- The sign. -/
  val : ZMod 2

/-- Two morphisms of sign lines between the same objects are equal when their signs are equal. -/
theorem Hom.ext' {a b : SignLine} {f g : Hom a b} (h : f.val = g.val) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- The category of sign lines: an identity has the sign `0`, and the sign of a composite is the sum
of the signs. -/
instance : Category SignLine where
  Hom := Hom
  id _ := ⟨rfl, 0⟩
  comp f g := ⟨f.eq.trans g.eq, f.val + g.val⟩
  id_comp _ := Hom.ext' (zero_add _)
  comp_id _ := Hom.ext' (add_zero _)
  assoc _ _ _ := Hom.ext' (add_assoc _ _ _)

/-- The sign of a morphism of sign lines. -/
def sign {a b : SignLine} (f : a ⟶ b) : ZMod 2 := Hom.val f

/-- Two parallel morphisms of sign lines with equal signs are equal. -/
theorem hom_ext {a b : SignLine} {f g : a ⟶ b} (h : sign f = sign g) : f = g :=
  Hom.ext' h

/-- The identity morphism of a sign line has the sign `0`. -/
@[simp] theorem sign_id (a : SignLine) : sign (𝟙 a) = 0 := rfl

/-- The sign of a composite of morphisms of sign lines is the sum of their signs. -/
@[simp] theorem sign_comp {a b c : SignLine} (f : a ⟶ b) (g : b ⟶ c) :
    sign (f ≫ g) = sign f + sign g := rfl

/-- The isomorphism between equal objects with a given sign. -/
def isoOfEq {a b : SignLine} (h : a = b) (v : ZMod 2) : a ≅ b where
  hom := ⟨h, v⟩
  inv := ⟨h.symm, v⟩
  hom_inv_id := Hom.ext' (show v + v = 0 by revert v; decide)
  inv_hom_id := Hom.ext' (show v + v = 0 by revert v; decide)

/-- The morphism of the isomorphism `isoOfEq h v` has the sign `v`. -/
@[simp] theorem sign_isoOfEq_hom {a b : SignLine} (h : a = b) (v : ZMod 2) :
    sign (isoOfEq h v).hom = v := rfl

/-- The inverse of the isomorphism `isoOfEq h v` has the sign `v`. -/
@[simp] theorem sign_isoOfEq_inv {a b : SignLine} (h : a = b) (v : ZMod 2) :
    sign (isoOfEq h v).inv = v := rfl

/-- The multiplicative monoidal structure on sign lines: the product of residues, strict, with
`f ⊗ g = f · b + a · g` on signs. -/
instance : MonoidalCategory SignLine where
  tensorObj a b := a * b
  tensorUnit := 1
  tensorHom {a _ b _} f g := ⟨congrArg₂ (· * ·) f.eq g.eq, f.val * bar b + bar a * g.val⟩
  whiskerLeft a _ _ g := ⟨congrArg (a * ·) g.eq, bar a * g.val⟩
  whiskerRight {_ _} f b := ⟨congrArg (· * b) f.eq, f.val * bar b⟩
  associator a b c := isoOfEq (mul_assoc a b c) 0
  leftUnitor a := isoOfEq (one_mul a) 0
  rightUnitor a := isoOfEq (mul_one a) 0
  tensorHom_def := by
    rintro a a' b b' ⟨rfl, f⟩ ⟨rfl, g⟩
    exact Hom.ext' (by decide +revert)
  id_tensorHom_id := by
    intro a b
    exact Hom.ext' (by decide +revert)
  tensorHom_comp_tensorHom := by
    rintro a a' a'' b b' b'' ⟨rfl, f⟩ ⟨rfl, g⟩ ⟨rfl, f'⟩ ⟨rfl, g'⟩
    exact Hom.ext' (by decide +revert)
  whiskerLeft_id := by
    intro a b
    exact Hom.ext' (by decide +revert)
  id_whiskerRight := by
    intro a b
    exact Hom.ext' (by decide +revert)
  associator_naturality := by
    rintro a b c a' b' c' ⟨rfl, f⟩ ⟨rfl, g⟩ ⟨rfl, h⟩
    exact Hom.ext' (by decide +revert)
  leftUnitor_naturality := by
    rintro a a' ⟨rfl, f⟩
    exact Hom.ext' (by decide +revert)
  rightUnitor_naturality := by
    rintro a a' ⟨rfl, f⟩
    exact Hom.ext' (by decide +revert)
  pentagon := by
    intro a b c d
    exact Hom.ext' (by decide +revert)
  triangle := by
    intro a b
    exact Hom.ext' (by decide +revert)

/-- The product `f ⊗ₘ g` of two morphisms `f : a ⟶ a'` and `g : b ⟶ b'` of sign lines has the sign
`sign f * bar b + bar a * sign g`. -/
@[simp] theorem sign_tensorHom {a a' b b' : SignLine} (f : a ⟶ a') (g : b ⟶ b') :
    sign (f ⊗ₘ g) = sign f * bar b + bar a * sign g := rfl

/-- The left whiskering `a ◁ g` of a morphism of sign lines has the sign `bar a * sign g`. -/
@[simp] theorem sign_whiskerLeft (a : SignLine) {b b' : SignLine} (g : b ⟶ b') :
    sign (a ◁ g) = bar a * sign g := rfl

/-- The right whiskering `f ▷ b` of a morphism of sign lines has the sign `sign f * bar b`. -/
@[simp] theorem sign_whiskerRight {a a' : SignLine} (f : a ⟶ a') (b : SignLine) :
    sign (f ▷ b) = sign f * bar b := rfl

/-- The associator of the product of sign lines has the sign `0`. -/
@[simp] theorem sign_associator_hom (a b c : SignLine) : sign (α_ a b c).hom = 0 := rfl

/-- The inverse of the associator of the product of sign lines has the sign `0`. -/
@[simp] theorem sign_associator_inv (a b c : SignLine) : sign (α_ a b c).inv = 0 := rfl

/-- The left unitor of the product of sign lines has the sign `0`. -/
@[simp] theorem sign_leftUnitor_hom (a : SignLine) : sign (λ_ a).hom = 0 := rfl

/-- The right unitor of the product of sign lines has the sign `0`. -/
@[simp] theorem sign_rightUnitor_hom (a : SignLine) : sign (ρ_ a).hom = 0 := rfl

/-- The additive monoidal structure on sign lines: the sum of residues, strict, with
`f ⊕ g = f + g` on signs. -/
@[instance_reducible]
def addMonoidal : MonoidalCategory SignLine where
  tensorObj a b := a + b
  tensorUnit := 0
  tensorHom {_ _ _ _} f g := ⟨congrArg₂ (· + ·) f.eq g.eq, f.val + g.val⟩
  whiskerLeft a _ _ g := ⟨congrArg (a + ·) g.eq, g.val⟩
  whiskerRight {_ _} f b := ⟨congrArg (· + b) f.eq, f.val⟩
  associator a b c := isoOfEq (add_assoc a b c) 0
  leftUnitor a := isoOfEq (zero_add a) 0
  rightUnitor a := isoOfEq (add_zero a) 0
  tensorHom_def := by
    rintro a a' b b' ⟨rfl, f⟩ ⟨rfl, g⟩
    exact Hom.ext' (by decide +revert)
  id_tensorHom_id := by
    intro a b
    exact Hom.ext' (by decide +revert)
  tensorHom_comp_tensorHom := by
    rintro a a' a'' b b' b'' ⟨rfl, f⟩ ⟨rfl, g⟩ ⟨rfl, f'⟩ ⟨rfl, g'⟩
    exact Hom.ext' (by decide +revert)
  whiskerLeft_id := by
    intro a b
    exact Hom.ext' (by decide +revert)
  id_whiskerRight := by
    intro a b
    exact Hom.ext' (by decide +revert)
  associator_naturality := by
    rintro a b c a' b' c' ⟨rfl, f⟩ ⟨rfl, g⟩ ⟨rfl, h⟩
    exact Hom.ext' (by decide +revert)
  leftUnitor_naturality := by
    rintro a a' ⟨rfl, f⟩
    exact Hom.ext' (by decide +revert)
  rightUnitor_naturality := by
    rintro a a' ⟨rfl, f⟩
    exact Hom.ext' (by decide +revert)
  pentagon := by
    intro a b c d
    exact Hom.ext' (by decide +revert)
  triangle := by
    intro a b
    exact Hom.ext' (by decide +revert)

/-- The product of two objects in the additive monoidal structure on sign lines is their sum. -/
@[simp] theorem addMonoidal_tensorObj (a b : SignLine) : addMonoidal.tensorObj a b = a + b := rfl

/-- The unit object of the additive monoidal structure on sign lines is the residue `0`. -/
@[simp] theorem addMonoidal_tensorUnit : addMonoidal.tensorUnit = (0 : SignLine) := rfl

/-- The product of two morphisms in the additive monoidal structure on sign lines has the sum of
their signs as its sign. -/
@[simp] theorem sign_addMonoidal_tensorHom {a a' b b' : SignLine} (f : a ⟶ a') (g : b ⟶ b') :
    sign (addMonoidal.tensorHom f g) = sign f + sign g := rfl

/-- Left whiskering in the additive monoidal structure on sign lines keeps the sign. -/
@[simp] theorem sign_addMonoidal_whiskerLeft (a : SignLine) {b b' : SignLine} (g : b ⟶ b') :
    sign (addMonoidal.whiskerLeft a g) = sign g := rfl

/-- Right whiskering in the additive monoidal structure on sign lines keeps the sign. -/
@[simp] theorem sign_addMonoidal_whiskerRight {a a' : SignLine} (f : a ⟶ a') (b : SignLine) :
    sign (addMonoidal.whiskerRight f b) = sign f := rfl

/-- The associator of the sum of sign lines has the sign `0`. -/
@[simp] theorem sign_addMonoidal_associator_hom (a b c : SignLine) :
    sign (addMonoidal.associator a b c).hom = 0 := rfl

/-- The inverse of the associator of the sum of sign lines has the sign `0`. -/
@[simp] theorem sign_addMonoidal_associator_inv (a b c : SignLine) :
    sign (addMonoidal.associator a b c).inv = 0 := rfl

/-- The left unitor of the sum of sign lines has the sign `0`. -/
@[simp] theorem sign_addMonoidal_leftUnitor_hom (a : SignLine) :
    sign (addMonoidal.leftUnitor a).hom = 0 := rfl

/-- The right unitor of the sum of sign lines has the sign `0`. -/
@[simp] theorem sign_addMonoidal_rightUnitor_hom (a : SignLine) :
    sign (addMonoidal.rightUnitor a).hom = 0 := rfl

/-- A symmetry of the sum of sign lines with signs `s a b`, for a sign function `s` that is
additive in each variable and satisfies `s a b + s b a = 0`. -/
@[instance_reducible]
def addSymmOfSign (s : SignLine → SignLine → ZMod 2)
    (hl : ∀ a b c, s (a + b) c = s a c + s b c) (hr : ∀ a b c, s a (b + c) = s a b + s a c)
    (hs : ∀ a b, s a b + s b a = 0) :
    @SymmetricCategory SignLine _ addMonoidal :=
  @SymmetricCategory.mk SignLine _ addMonoidal
    (@BraidedCategory.mk SignLine _ addMonoidal (fun a b => isoOfEq (add_comm a b) (s a b))
      (by
        rintro a b b' ⟨rfl, g⟩
        exact Hom.ext' (add_comm _ _))
      (by
        rintro a a' ⟨rfl, f⟩ b
        exact Hom.ext' (add_comm _ _))
      (by
        intro a b c
        refine Hom.ext' ?_
        show (0 : ZMod 2) + (s a (b + c) + 0) = s a b + (0 + s a c)
        rw [hr, zero_add, add_zero, zero_add])
      (by
        intro a b c
        refine Hom.ext' ?_
        show (0 : ZMod 2) + (s (a + b) c + 0) = s b c + (0 + s a c)
        rw [hl, zero_add, add_zero, zero_add, add_comm]))
    (by
      intro a b
      exact Hom.ext' (hs a b))

/-- The braiding of the symmetry `addSymmOfSign s hl hr hs` of the sum at the objects `a` and `b`
has the sign `s a b`. -/
@[simp] theorem sign_addSymmOfSign_braiding_hom (s : SignLine → SignLine → ZMod 2)
    (hl : ∀ a b c, s (a + b) c = s a c + s b c) (hr : ∀ a b c, s a (b + c) = s a b + s a c)
    (hs : ∀ a b, s a b + s b a = 0) (a b : SignLine) :
    sign (@BraidedCategory.braiding SignLine _ addMonoidal
      (addSymmOfSign s hl hr hs).toBraidedCategory a b).hom = s a b := rfl

/-- The trivial symmetry of the sum of sign lines: all signs are `0`. -/
@[instance_reducible]
def addSymm : @SymmetricCategory SignLine _ addMonoidal :=
  addSymmOfSign (fun _ _ => 0) (by decide) (by decide) (by decide)

/-- The Koszul symmetry of the sum of sign lines: `a ⊕ b ≅ b ⊕ a` has the sign `a · b`. -/
@[instance_reducible]
def addSymmKoszul : @SymmetricCategory SignLine _ addMonoidal :=
  addSymmOfSign (fun a b => bar a * bar b) (by decide) (by decide) (by decide)

/-- A symmetry of the product of sign lines with signs `t a b`, for a sign function `t` that
satisfies the product rule in each variable and `t a b + t b a = 0`. -/
@[instance_reducible]
def symmOfSign (t : SignLine → SignLine → ZMod 2)
    (hl : ∀ a b c, t (a * b) c = bar a * t b c + t a c * bar b)
    (hr : ∀ a b c, t a (b * c) = t a b * bar c + bar b * t a c)
    (hs : ∀ a b, t a b + t b a = 0) : SymmetricCategory SignLine :=
  @SymmetricCategory.mk SignLine _ _
    (@BraidedCategory.mk SignLine _ _ (fun a b => isoOfEq (mul_comm a b) (t a b))
      (by
        rintro a b b' ⟨rfl, g⟩
        exact Hom.ext' (show bar a * g + t a b = t a b + g * bar a by
          rw [add_comm, mul_comm]))
      (by
        rintro a a' ⟨rfl, f⟩ b
        exact Hom.ext' (show f * bar b + t a b = t a b + bar b * f by
          rw [add_comm, mul_comm]))
      (by
        intro a b c
        refine Hom.ext' ?_
        show (0 : ZMod 2) + (t a (b * c) + 0) = t a b * bar c + (0 + bar b * t a c)
        rw [hr, zero_add, add_zero, zero_add])
      (by
        intro a b c
        refine Hom.ext' ?_
        show (0 : ZMod 2) + (t (a * b) c + 0) = bar a * t b c + (0 + t a c * bar b)
        rw [hl, zero_add, add_zero, zero_add]))
    (by
      intro a b
      exact Hom.ext' (hs a b))

/-- The braiding of the symmetry `symmOfSign t hl hr hs` of the product at the objects `a` and `b`
has the sign `t a b`. -/
@[simp] theorem sign_symmOfSign_braiding_hom (t : SignLine → SignLine → ZMod 2)
    (hl : ∀ a b c, t (a * b) c = bar a * t b c + t a c * bar b)
    (hr : ∀ a b c, t a (b * c) = t a b * bar c + bar b * t a c)
    (hs : ∀ a b, t a b + t b a = 0) (a b : SignLine) :
    sign (@BraidedCategory.braiding SignLine _ _
      (symmOfSign t hl hr hs).toBraidedCategory a b).hom = t a b := rfl

/-- The trivial symmetry of the product of sign lines: all signs are `0`. -/
@[instance_reducible]
def symm : SymmetricCategory SignLine :=
  symmOfSign (fun _ _ => 0) (by decide) (by decide) (by decide)

/-- The twisted symmetry of the product of sign lines: `a ⊗ b ≅ b ⊗ a` has the sign
`deriv a · deriv b`, which is `1` exactly when `a = b = 3`. -/
@[instance_reducible]
def symmDeriv : SymmetricCategory SignLine :=
  symmOfSign (fun a b => deriv a * deriv b) (by decide) (by decide) (by decide)

end SignLine

end CategoryTheory
