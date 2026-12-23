import Canon.BraidRep.HomRep
import Canon.Lemmas.BraidRep.HomRep
import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.FusionMat.Braiding
import Canon.Lemmas.FusionMat.Fibonacci
import Canon.Lemmas.FusionMat.FibonacciComplex
import Canon.Lemmas.GradedLines.Basic

/-!
# Tests for the braid group representations on morphism spaces

The action on `Hom(A, X^{⊗m})` is computed on generators and products, related to the action on
`X^{⊗m}`, and evaluated for graded lines, where a generator multiplies a morphism by `χ(a, a)`,
and for the Fibonacci categories, where the two generators of `B_3` act on the two-dimensional
space `Hom(τ, τ^{⊗3})` by the matrices of the braiding scalars and of the F-matrix, with
infinite image; over the complex numbers the braiding scalars are `e^{-4πi/5}` and `e^{3πi/5}`.
-/

namespace BraidRep.HomRepSanity

open CategoryTheory MonoidalCategory GradedLines

universe w v u

section General

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- A braid acts on a morphism by composition with its automorphism of the tensor power. -/
theorem homRep_eq_comp (A X : C) (m : ℕ) (b : Braid.BraidGroup m) (f : A ⟶ tensorPow X m) :
    homRep k A X m b f = f ≫ (rep X m b).hom :=
  homRep_apply k A X m b f

/-- A product of braids acts with the right factor first. -/
theorem homRep_mul (A X : C) (m : ℕ) (b c : Braid.BraidGroup m) (f : A ⟶ tensorPow X m) :
    homRep k A X m (b * c) f = homRep k A X m b (homRep k A X m c f) := by
  rw [map_mul]
  rfl

/-- On two strands, with `X^{⊗2}` read as `X ⊗ X`, the generator acts by composition with the
braiding `c_{X,X}`. -/
theorem homRep_two (A X : C) (f : A ⟶ tensorPow X 2) :
    homRep k A X 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1)) f ≫ X ◁ (ρ_ X).hom =
      (f ≫ X ◁ (ρ_ X).hom) ≫ (β_ X X).hom := by
  calc homRep k A X 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1)) f ≫ X ◁ (ρ_ X).hom
      = f ≫ ((rep X 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1))).hom ≫ X ◁ (ρ_ X).hom) :=
        Category.assoc _ _ _
    _ = f ≫ (X ◁ (ρ_ X).hom ≫ (β_ X X).hom) := congrArg (f ≫ ·) (rep_two_σ_hom X)
    _ = (f ≫ X ◁ (ρ_ X).hom) ≫ (β_ X X).hom := (Category.assoc _ _ _).symm

/-- On the first three strands the generator `σ 0` acts by composition with the braiding of the
first two factors. -/
theorem homRep_σ_zero (A X : C) (n : ℕ) (f : A ⟶ tensorPow X (n + 2)) :
    homRep k A X (n + 2) (Braid.BraidGroup.σ (n := n + 2) (0 : Fin (n + 1))) f =
      f ≫ (α_ X X (tensorPow X n)).inv ≫ (β_ X X).hom ▷ tensorPow X n ≫
        (α_ X X (tensorPow X n)).hom := by
  rw [homRep_apply, rep_σ_zero_hom X n]
  rfl

/-- The action is natural in the source object. -/
theorem homRep_natural {A A' : C} (X : C) (m : ℕ) (b : Braid.BraidGroup m) (g : A ⟶ A')
    (f : A' ⟶ tensorPow X m) : homRep k A X m b (g ≫ f) = g ≫ homRep k A' X m b f :=
  homRep_comp k X m b g f

/-- On the identity of `X^{⊗m}` a braid gives back its automorphism of `X^{⊗m}`. -/
theorem homRep_identity (X : C) (m : ℕ) (b : Braid.BraidGroup m) :
    homRep k (tensorPow X m) X m b (𝟙 _) = (rep X m b).hom :=
  homRep_id k X m b

/-- On at most one strand the representation is trivial. -/
theorem homRep_trivial_of_le_one (A X : C) {m : ℕ} (h : m ≤ 1) (b : Braid.BraidGroup m) :
    homRep k A X m b = 1 := by
  have := Braid.BraidGroup.subsingleton_of_le_one h
  rw [Subsingleton.elim b 1, map_one]

/-- The image on `Hom(X^{⊗m}, X^{⊗m})` is finite exactly when the image in the automorphisms of
`X^{⊗m}` is finite. -/
theorem homRep_finite_iff (X : C) (m : ℕ) :
    (Set.range (homRep k (tensorPow X m) X m)).Finite ↔ (Set.range (rep X m)).Finite :=
  (finite_range_rep_iff_homRep_self k X m).symm

/-- The action is natural in the object `X`: the tensor powers of a morphism `X ⟶ Y` intertwine
the representations on `Hom(A, X^{⊗m})` and on `Hom(A, Y^{⊗m})`. -/
theorem homRep_natural_obj (A : C) {X Y : C} (f : X ⟶ Y) (m : ℕ) (b : Braid.BraidGroup m)
    (g : A ⟶ tensorPow X m) :
    homRep k A Y m b (g ≫ tensorPowMap f m) = homRep k A X m b g ≫ tensorPowMap f m :=
  homRep_comp_tensorPowMap k A f m b g

/-- For a retract `Y` of `X`, a finite image on the endomorphisms of `X^{⊗m}` gives finite images
on all the spaces `Hom(A, Y^{⊗m})`. -/
theorem homRep_finite_of_retract {X Y : C} (i : Y ⟶ X) (p : X ⟶ Y) (h : i ≫ p = 𝟙 Y) (m : ℕ)
    (hX : (Set.range (homRep k (tensorPow X m) X m)).Finite) (A : C) :
    (Set.range (homRep k A Y m)).Finite :=
  finite_range_homRep_of_retract k i p h m hX A

end General

section Symmetric

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [SymmetricCategory C]

/-- In a symmetric category every generator acts as an involution. -/
theorem homRep_σ_σ_of_symmetric (A X : C) (n : ℕ) (i : Fin n) (f : A ⟶ tensorPow X (n + 1)) :
    homRep k A X (n + 1) (Braid.BraidGroup.σ (n := n + 1) i)
      (homRep k A X (n + 1) (Braid.BraidGroup.σ (n := n + 1) i) f) = f := by
  rw [homRep_apply, homRep_apply, rep_σ X n i, Category.assoc]
  have h := congrArg (fun a : Aut (tensorPow X (n + 1)) => a.hom) (gen_mul_self X n i)
  change (gen X n i).hom ≫ (gen X n i).hom = 𝟙 _ at h
  rw [h, Category.comp_id]

/-- In a symmetric category the representations on morphism spaces have finite image. -/
theorem homRep_finite_of_symmetric (A X : C) (m : ℕ) :
    (Set.range (homRep k A X m)).Finite :=
  finite_range_homRep k A X m (finite_range_rep_of_symmetric X m)

end Symmetric

section Lines

variable {A : Type u} [AddCommMonoid A] {k : Type w} [CommRing k] (χ : A →+ A →+ Additive kˣ)

/-- For graded lines every generator multiplies a morphism into a tensor power of the line of
degree `a` by the scalar `χ(a, a)`. -/
theorem homRep_lines_scalar (a : A) (n : ℕ) (i : Fin n) (Y : Lines χ)
    (f : Y ⟶ tensorPow (Lines.of χ a) (n + 1)) :
    Lines.scalar (homRep k Y (Lines.of χ a) (n + 1) (Braid.BraidGroup.σ (n := n + 1) i) f) =
      Lines.scalar f * braidUnit χ a a := by
  rw [homRep_apply, Lines.scalar_comp, rep_σ]
  congr 1
  exact Lines.scalar_gen _ n i

/-- With braiding `2 ^ (a * b)` the generator of `B_2` sends the identity of the square of the
line of degree `1` to twice the identity. -/
theorem homRep_lines_two :
    Lines.scalar (homRep ℚ (tensorPow (Lines.of (intBichar ratTwo) 1) 2)
      (Lines.of (intBichar ratTwo) 1) 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1)) (𝟙 _)) = 2 := by
  rw [homRep_lines_scalar]
  simp

/-- With braiding `2 ^ (a * b)` the image of `B_2` on the endomorphisms of the square of the line
of degree `1` is infinite. -/
theorem homRep_lines_two_infinite :
    (Set.range (homRep ℚ (tensorPow (Lines.of (intBichar ratTwo) 1) 2)
      (Lines.of (intBichar ratTwo) 1) 2)).Infinite := by
  intro h
  rw [← finite_range_rep_iff_homRep_self,
    Lines.finite_range_rep_iff (Lines.of (intBichar ratTwo) 1) 0] at h
  simp only [braidUnit_intBichar, mul_one, zpow_one] at h
  exact not_isOfFinOrder_ratTwo h

/-- With the sign braiding `(-1) ^ (a * b)` all images are finite. -/
theorem homRep_lines_sign_finite (Y : Lines (intBichar ratNegOne)) (a : ℤ) (n : ℕ) :
    (Set.range (homRep ℚ Y (Lines.of (intBichar ratNegOne) a) (n + 2))).Finite := by
  apply finite_range_homRep
  rw [Lines.finite_range_rep_iff]
  exact isOfFinOrder_ratNegOne_zpow _

end Lines

section Fibonacci

open FSymbol.Fibonacci

variable {k : Type v} [Field k] (d : Datum k) [BraidedCategory (Fib d)]

/-- The representation of `B_3` on `Hom(τ, τ^{⊗3})` in a Fibonacci category, with simple objects
`𝟙` and `τ`, `τ ⊗ τ ≅ 𝟙 ⊕ τ` and F-matrix `[[a, b], [b, -a]]`, whatever the braiding: the space
has a basis `T 0`, `T 1` in which the first generator is diagonal with entries `q²`, `q` for a
root `q` of `x² + a x + 1` (over the complex numbers `q = e^{± 3πi/5}`, a primitive tenth root of
unity), and the second generator is the conjugate of this diagonal matrix by the F-matrix. -/
theorem homRep_fib_generators (τ : Fib d) (hτ : τ = Fib.obj d 1) :
    ∃ (q : k) (T : Fin 2 → (τ ⟶ tensorPow τ 3)),
      q * q + d.a * q + 1 = 0 ∧ LinearIndependent k T ∧ Submodule.span k (Set.range T) = ⊤ ∧
      homRep k τ τ 3 (Braid.BraidGroup.σ (n := 3) (0 : Fin 2)) (T 0) = (q * q) • T 0 ∧
      homRep k τ τ 3 (Braid.BraidGroup.σ (n := 3) (0 : Fin 2)) (T 1) = q • T 1 ∧
      homRep k τ τ 3 (Braid.BraidGroup.σ (n := 3) (1 : Fin 2)) (T 0) =
        (d.a * d.a * (q * q) + d.a * q) • T 0 + (d.a * d.b * (q * q - q)) • T 1 ∧
      homRep k τ τ 3 (Braid.BraidGroup.σ (n := 3) (1 : Fin 2)) (T 1) =
        (d.a * d.b * (q * q - q)) • T 0 + (d.a * (q * q) + d.a * d.a * q) • T 1 := by
  subst hτ
  let R := Fib.realization d
  have hp := Fibonacci.v_braiding R 1 1 0
  have hq := Fibonacci.v_braiding R 1 1 1
  generalize R.coeff 0 (R.v 1 1 0 ≫ (β_ (R.X 1) (R.X 1)).hom ≫ R.w 1 1 0) = p at hp
  generalize R.coeff 1 (R.v 1 1 1 ≫ (β_ (R.X 1) (R.X 1)).hom ≫ R.w 1 1 1) = q at hq
  have hF := Fib.realization_fSymbol d
  obtain ⟨hq2, rfl⟩ := Fibonacci.braiding_scalars_of_isUnital R (Fib.realization_isUnital d)
    d.a_mul_self_add d.b_mul_self hF hp hq
  exact ⟨q, _, hq2, Fibonacci.linearIndependent_leftTree R, Fibonacci.span_leftTree R,
    Fibonacci.homRep_σ_zero_leftTree R 0 hp, Fibonacci.homRep_σ_zero_leftTree R 1 hq,
    Fibonacci.homRep_σ_one_leftTree_zero R d.a_mul_self_add d.b_mul_self hF hp hq,
    Fibonacci.homRep_σ_one_leftTree_one R d.a_mul_self_add d.b_mul_self hF hp hq⟩

/-- In a Fibonacci category over a field of characteristic zero the braid group on three strands
acts on the two-dimensional space `Hom(τ, τ^{⊗3})` through infinitely many maps, whatever the
braiding. -/
theorem homRep_fib_infinite [CharZero k] :
    (Set.range (homRep k (Fib.obj d 1) (Fib.obj d 1) 3)).Infinite :=
  Fibonacci.not_finite_range_homRep (Fib.realization d) d.a_mul_self_add d.b_mul_self
    (Fib.realization_fSymbol d)

/-- The Fibonacci category over the complex numbers with its braiding at `e^{πi/5}`: on the
basis of fusion trees of `Hom(τ, τ^{⊗3})` the first generator of `B_3` has the eigenvalues
`e^{-4πi/5}`, on the tree through the unit, and `e^{3πi/5}`, on the tree through `τ`. -/
theorem homRep_fib_complex :
    ∃ T : Fin 2 → (Fib.obj complexDatum 1 ⟶ tensorPow (Fib.obj complexDatum 1) 3),
      LinearIndependent ℂ T ∧ Submodule.span ℂ (Set.range T) = ⊤ ∧
      homRep ℂ (Fib.obj complexDatum 1) (Fib.obj complexDatum 1) 3
          (Braid.BraidGroup.σ (n := 3) (0 : Fin 2)) (T 0) =
        Complex.exp (-(4 * Real.pi * Complex.I / 5)) • T 0 ∧
      homRep ℂ (Fib.obj complexDatum 1) (Fib.obj complexDatum 1) 3
          (Braid.BraidGroup.σ (n := 3) (0 : Fin 2)) (T 1) =
        Complex.exp (3 * Real.pi * Complex.I / 5) • T 1 := by
  let R := Fib.realization complexDatum
  have h3 : zeta ^ 3 = Complex.exp (3 * Real.pi * Complex.I / 5) := by
    rw [zeta, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h6 : zeta ^ 6 = Complex.exp (-(4 * Real.pi * Complex.I / 5)) := by
    rw [zeta, ← Complex.exp_nat_mul]
    have h : ((6 : ℕ) : ℂ) * (Real.pi * Complex.I / 5) =
        -(4 * Real.pi * Complex.I / 5) + 2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hp := Fib.realization_v_braiding complexDatum zeta zeta_cyclotomic rfl 1 1 0
  have hq := Fib.realization_v_braiding complexDatum zeta zeta_cyclotomic rfl 1 1 1
  have h0 : rSymbol (zeta ^ 6) (zeta ^ 3) 1 1 0 = zeta ^ 6 := by simp [rSymbol, fusion]
  have h1 : rSymbol (zeta ^ 6) (zeta ^ 3) 1 1 1 = zeta ^ 3 := by simp [rSymbol, fusion]
  rw [h0, h6] at hp
  rw [h1, h3] at hq
  exact ⟨_, Fibonacci.linearIndependent_leftTree R, Fibonacci.span_leftTree R,
    Fibonacci.homRep_σ_zero_leftTree R 0 hp, Fibonacci.homRep_σ_zero_leftTree R 1 hq⟩

/-- On the Fibonacci category over the complex numbers with its braiding at `e^{πi/5}` the
braid group on three strands acts on `Hom(τ, τ^{⊗3})` through infinitely many maps. -/
theorem homRep_fib_complex_infinite :
    (Set.range (homRep ℂ (Fib.obj complexDatum 1) (Fib.obj complexDatum 1) 3)).Infinite :=
  homRep_fib_infinite complexDatum

end Fibonacci

end BraidRep.HomRepSanity
