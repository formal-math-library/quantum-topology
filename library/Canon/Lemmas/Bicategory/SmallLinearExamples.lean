import Canon.Lemmas.Bicategory.Examples
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Scalars and maps of small bicategories

* `ArrowBicat.linearOfScalars φ`: the scalars of `R` act on the 2-morphisms of `ArrowBicat R`
  between 1-morphisms from `a` to `b` through the ring endomorphism `φ a b`.
* `ArrowBicat.toPow R p`: the pseudofunctor from `ArrowBicat R` to `PowBicat R p p` that keeps the
  2-morphisms over the identities and raises those over the arrow to the power `p + 1`.
* `RingBicat.mapMonoidHom φ`: the pseudofunctor between the bicategories of two rings given on
  2-morphisms by a multiplicative map `φ`, which need not be additive.
-/

namespace CategoryTheory.Bicategory

universe u

namespace ArrowBicat

variable {R : Type u} [CommRing R]

/-- The linear structure on the categories of 1-morphisms of `ArrowBicat R` in which a scalar
acts through `φ a b`. -/
@[instance_reducible]
def linearOfScalars (φ : ArrowBicat R → ArrowBicat R → R →+* R) (a b : ArrowBicat R) :
    Linear R (a ⟶ b) where
  homModule _ _ := Module.compHom R (φ a b)
  smul_comp _ _ _ r x y := @mul_assoc R _ (φ a b r) x y
  comp_smul _ _ _ x r y := @mul_left_comm R _ x (φ a b r) y

/-- The identity on the endomorphism categories and `σ` on the arrow. -/
def onArrow (σ : R →+* R) (a b : ArrowBicat R) : R →+* R :=
  bif !a.isSecond && b.isSecond then σ else RingHom.id R

/-- The number of steps from `a` to `b`: one from the first object to the second, else none. -/
def steps (a b : ArrowBicat R) : ℕ :=
  bif !a.isSecond && b.isSecond then 1 else 0

/-- The steps of composable 1-morphisms add up. -/
theorem steps_comp {a b c : ArrowBicat R} (f : a ⟶ b) (g : b ⟶ c) :
    steps a c = steps a b + steps b c := by
  have hf := f.imp
  have hg := g.imp
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨c⟩ := c
  revert hf hg
  cases a <;> cases b <;> cases c <;> simp [steps]

/-- The pseudofunctor that keeps the 2-morphisms over the identities and raises those over the arrow
to the power `p + 1`. -/
def toPow (R : Type u) [CommRing R] (p : ℕ) : Pseudofunctor (ArrowBicat R) (PowBicat R p p) where
  obj _ := PowBicat.star R p p
  map {a b} _ := PowBicat.num R p p (steps a b)
  map₂ {a b _ _} x := PowBicat.cell p p (steps a b) ((x : R) ^ (p + 1) ^ steps a b)
  map₂_id _ := Subtype.ext (one_pow _)
  map₂_comp x y := Subtype.ext (mul_pow (x : R) y _)
  mapId a := PowBicat.oneIso _ _ (by obtain ⟨⟨⟩⟩ := a <;> rfl)
  mapComp f g := PowBicat.oneIso _ _ (steps_comp f g)
  map₂_whisker_left {a b c} f _ _ x := Subtype.ext (by
    show (x : R) ^ (p + 1) ^ steps a c =
      1 * (((x : R) ^ (p + 1) ^ steps b c) ^ (p + 1) ^ steps a b * 1)
    rw [one_mul, mul_one, ← pow_mul, ← pow_add, steps_comp f ‹_›, Nat.add_comm (steps a b)])
  map₂_whisker_right {a b c} _ _ x h := Subtype.ext (by
    show (x : R) ^ (p + 1) ^ steps a c =
      1 * (((x : R) ^ (p + 1) ^ steps a b) ^ (p + 1) ^ steps b c * 1)
    rw [one_mul, mul_one, ← pow_mul, ← pow_add, steps_comp ‹_› h])
  map₂_associator _ _ _ := Subtype.ext (by
    show (1 : R) ^ _ = 1 * (1 ^ _ * (1 * (1 ^ _ * 1)))
    simp only [one_pow, mul_one])
  map₂_left_unitor _ := Subtype.ext (by
    show (1 : R) ^ _ = 1 * (1 ^ _ * 1)
    simp only [one_pow, mul_one])
  map₂_right_unitor _ := Subtype.ext (by
    show (1 : R) ^ _ = 1 * (1 ^ _ * 1)
    simp only [one_pow, mul_one])

end ArrowBicat

namespace RingBicat

variable {R S : Type u} [CommRing R] [CommRing S]

/-- A multiplicative map of rings as a pseudofunctor of their one-object bicategories. -/
def mapMonoidHom (φ : R →* S) : Pseudofunctor (RingBicat R) (RingBicat S) where
  obj _ := star S
  map _ := one S
  map₂ x := φ x
  map₂_id _ := φ.map_one
  map₂_comp x y := φ.map_mul x y
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left _ _ _ η := ((one_mul (φ η * 1 : S)).trans (mul_one (φ η : S))).symm
  map₂_whisker_right η _ := ((one_mul (φ η * 1 : S)).trans (mul_one (φ η : S))).symm
  map₂_associator _ _ _ := φ.map_one.trans
    (show (1 : S) = 1 * (1 * (1 * (1 * 1))) by simp only [mul_one])
  map₂_left_unitor _ := φ.map_one.trans (show (1 : S) = 1 * (1 * 1) by simp only [mul_one])
  map₂_right_unitor _ := φ.map_one.trans (show (1 : S) = 1 * (1 * 1) by simp only [mul_one])

/-- A pair of bits goes to its conjunction, repeated twice. -/
def conjunction : ZMod 2 × ZMod 2 →* ZMod 2 × ZMod 2 where
  toFun x := (x.1 * x.2, x.1 * x.2)
  map_one' := by decide
  map_mul' := by decide

end RingBicat

end CategoryTheory.Bicategory
