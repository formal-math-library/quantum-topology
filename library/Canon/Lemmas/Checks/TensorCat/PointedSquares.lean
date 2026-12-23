/-
The squares of the toric code and of the three-fermion theory are ribbon equivalent.
-/
import Canon.Lemmas.TensorCat.Equivalence.Ribbon
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.TensorCat.RibbonEquivalence

/-!
# Two pointed ribbon categories with the same square

Rowell and Wang remark that the factors of a modular category are not unique: the squares of the
pointed modular categories `SO(16)₁` and `SO(8)₁` coincide.  Their simple objects are those of the
toric code and of the three-fermion theory, two categories that are not ribbon equivalent.

* `Checks.isRibbonEquivalent_of_comparison`: an isomorphism of groups gives a ribbon equivalence of
  the pointed categories of two bicharacters that differ by an alternating one, not only of two
  equal ones; the comparisons of the monoidal functor are then not identities.
* `Checks.isRibbonEquivalent_square`: the square of the toric code is ribbon equivalent to the
  square of the three-fermion theory.
-/

open CategoryTheory MonoidalCategory TensorCat

universe u v

namespace Checks

section Comparison

variable {G H : Type u} {R : Type v} [AddCommGroup G] [AddCommGroup H] [CommRing R]
  (b : Bicharacter G R) (b' : Bicharacter H R) (φ : G ≃+ H)

/-- The functor of an isomorphism of groups is monoidal with the comparisons `F x ⊗ F y ⟶ F (x ⊗ y)`
of scalar `ψ (x, y)`, for every bicharacter `ψ`. -/
@[instance_reducible]
def comparisonMonoidal (ψ : Bicharacter G R) : (Pointed.mapAddEquiv b b' φ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Pointed.isoOfUnit 1 (map_zero φ).symm
      μIso := fun x y => Pointed.isoOfUnit (ψ.toFun x.deg y.deg) (map_add φ x.deg y.deg).symm
      μIso_hom_natural_left := fun {x y} f z => Pointed.hom_ext (by
        change Pointed.scalar f * (ψ.toFun y.deg z.deg : R) =
          (ψ.toFun x.deg z.deg : R) * Pointed.scalar f
        by_cases h : x.deg = y.deg
        · rw [h, mul_comm]
        · rw [Pointed.scalar_eq_zero f h, zero_mul, mul_zero])
      μIso_hom_natural_right := fun {x y} z f => Pointed.hom_ext (by
        change Pointed.scalar f * (ψ.toFun z.deg y.deg : R) =
          (ψ.toFun z.deg x.deg : R) * Pointed.scalar f
        by_cases h : x.deg = y.deg
        · rw [h, mul_comm]
        · rw [Pointed.scalar_eq_zero f h, zero_mul, mul_zero])
      associativity := fun x y z => Pointed.hom_ext (by
        change (ψ.toFun x.deg y.deg : R) * ((ψ.toFun (x.deg + y.deg) z.deg : R) * ((1 : Rˣ) : R)) =
          ((1 : Rˣ) : R) * ((ψ.toFun y.deg z.deg : R) * (ψ.toFun x.deg (y.deg + z.deg) : R))
        rw [ψ.map_add_left, ψ.map_add_right]
        push_cast
        ring)
      left_unitality := fun x => Pointed.hom_ext (by
        change ((1 : Rˣ) : R) = ((1 : Rˣ) : R) * ((ψ.toFun 0 x.deg : R) * ((1 : Rˣ) : R))
        rw [Pointed.Bicharacter.zero_left]
        simp)
      right_unitality := fun x => Pointed.hom_ext (by
        change ((1 : Rˣ) : R) = ((1 : Rˣ) : R) * ((ψ.toFun x.deg 0 : R) * ((1 : Rˣ) : R))
        rw [Pointed.Bicharacter.zero_right]
        simp) }

end Comparison

/-- Let `φ` be an isomorphism of groups that carries the bicharacter `b` to `b'` up to the
commutator `ψ (x, y) / ψ (y, x)` of a bicharacter `ψ`.  Then the pointed categories of `b` and `b'`,
with the twists of their quadratic forms, are ribbon equivalent. -/
theorem isRibbonEquivalent_of_comparison {G H : Type u} {k : Type v} [AddCommGroup G]
    [AddCommGroup H] [Field k] (b : Bicharacter G k) (b' : Bicharacter H k) (φ : G ≃+ H)
    (ψ : Bicharacter G k)
    (h : ∀ x y, ψ.toFun x y * b.toFun x y = b'.toFun (φ x) (φ y) * ψ.toFun y x) :
    IsRibbonEquivalent k (Pointed.quadraticTwist b) (Pointed.quadraticTwist b') := by
  let _ : (Pointed.mapAddEquiv b b' φ).Braided :=
    { comparisonMonoidal b b' φ ψ with
      braided := fun x y => Pointed.hom_ext (congrArg Units.val (h x.deg y.deg)) }
  refine ⟨Pointed.isRibbon_quadraticTwist b, Pointed.isRibbon_quadraticTwist b',
    Pointed.mapAddEquiv b b' φ, inferInstance, IsTensorFunctor.of_isEquivalence _, inferInstance,
    Pointed.mapAddEquiv_map_autOfUnits b b' φ _ _ fun x => ?_⟩
  have h' := h x x
  rw [mul_comm] at h'
  exact (mul_right_cancel h').symm

/-- The square of a bicharacter: the bicharacter `b (x, y) * b (x', y')` on pairs.  Its pointed
category consists of the products of two simple objects of the category of `b`. -/
def squareBicharacter {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R]
    (b : Bicharacter G R) : Bicharacter (G × G) R where
  toFun x y := b.toFun x.1 y.1 * b.toFun x.2 y.2
  map_add_left x y z := by
    rw [Prod.fst_add, Prod.snd_add, b.map_add_left, b.map_add_left, mul_mul_mul_comm]
  map_add_right x y z := by
    rw [Prod.fst_add, Prod.snd_add, b.map_add_right, b.map_add_right, mul_mul_mul_comm]

/-- The isomorphism of the groups of simple objects of the two squares. -/
def squareEquiv :
    (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) ≃+ (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) where
  toFun x := ((x.1.1 + x.2.1 + x.2.2, x.1.2 + x.2.1 + x.2.2),
    (x.1.1 + x.1.2 + x.2.2, x.2.1 + x.2.2))
  invFun y := ((y.1.1 + y.2.2, y.1.2 + y.2.2),
    (y.1.1 + y.1.2 + y.2.1 + y.2.2, y.1.1 + y.1.2 + y.2.1))
  left_inv := by decide
  right_inv := by decide
  map_add' := by decide

/-- The comparison of the two squares: the signs `(-1)^(x₁ y₂ + x₁ y₃ + x₂ y₄ + x₃ y₄)`. -/
def squareSign (x y : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) : ℤˣ :=
  Pointed.superSign x.1.1 (y.1.2 + y.2.1) * Pointed.superSign (x.1.2 + x.2.1) y.2.2

/-- The bicharacter of the comparison of the two squares. -/
def squareComparison (k : Type v) [CommRing k] :
    Bicharacter ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) k :=
  have h₁ : ∀ x y z : ZMod 2,
      Pointed.superSign (x + y) z = Pointed.superSign x z * Pointed.superSign y z := by decide
  have h₂ : ∀ x y z : ZMod 2,
      Pointed.superSign x (y + z) = Pointed.superSign x y * Pointed.superSign x z := by decide
  Bicharacter.ofSign k squareSign
    (fun x y z => by
      simp only [squareSign, Prod.fst_add, Prod.snd_add, h₁, h₂]
      ac_rfl)
    (fun x y z => by
      simp only [squareSign, Prod.fst_add, Prod.snd_add, h₁, h₂]
      ac_rfl)

/-- **The squares coincide.** The square of the toric code is ribbon equivalent to the square of the
three-fermion theory. -/
theorem isRibbonEquivalent_square (k : Type v) [Field k] :
    IsRibbonEquivalent k (Pointed.quadraticTwist (squareBicharacter (Pointed.toricBicharacter k)))
      (Pointed.quadraticTwist (squareBicharacter (Pointed.threeFermionBicharacter k))) := by
  refine isRibbonEquivalent_of_comparison _ _ squareEquiv (squareComparison k) fun x y => ?_
  have h : ∀ x y : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2),
      squareSign x y * (Pointed.toricSign x.1 y.1 * Pointed.toricSign x.2 y.2) =
        Pointed.threeFermionSign (squareEquiv x).1 (squareEquiv y).1 *
          Pointed.threeFermionSign (squareEquiv x).2 (squareEquiv y).2 * squareSign y x := by
    decide
  have h' := congrArg (Units.map (Int.castRingHom k : ℤ →* k)) (h x y)
  simp only [map_mul] at h'
  exact h'

end Checks
