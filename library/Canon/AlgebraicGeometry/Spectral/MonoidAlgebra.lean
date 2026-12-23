import Canon.AlgebraicGeometry.Spectral.FlatRingMap
import Canon.FurtherTheory.StolzTeichner.HomotopyRing
import Mathlib.Algebra.Category.MonCat.Basic
import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# Monoid algebras over ring spectra

The points of the space `A₀` of a commutative ring spectrum `A` form a commutative monoid. The
monoid algebra `R[M]` of a commutative monoid `M` over a ring spectrum `R` is a ring spectrum under
`R` with a homomorphism from `M` to this monoid, whose homotopy groups are the sums `∑ aₘ m` of
elements of `M` with coefficients in the homotopy groups of `R`. Its completion along an element `q`
of `M` has convergent series of this form as homotopy groups.

## Main definitions

* `ComplementaryLemmas.SpectralScheme.strictPoints`: the monoid of points of the space `A₀`.
* `ComplementaryLemmas.SpectralScheme.IsMonoidAlgebra`: monoid algebras over ring spectra.
* `ComplementaryLemmas.SpectralScheme.IsCompletedMonoidAlgebra`: their completions.
* `ComplementaryLemmas.SpectralScheme.PowerSeriesRing`: power series over ring spectra.
-/

open CategoryTheory DirectSum FurtherNotions FurtherTheory

noncomputable section

namespace ComplementaryLemmas.SpectralScheme

open HomotopyPiece StableConjugation

/-- The points of the space `A₀` of a commutative ring spectrum `A` form a commutative monoid. -/
abbrev pointMonoid (A : CommutativeRingSpectrum) : CommMonoid (A.obj.X 0) where
  mul := A.obj.μ 0 0 0 rfl
  one := A.obj.ι
  mul_assoc := A.obj.μ_assoc 0 0 0 0 0 rfl rfl
  one_mul x := (A.obj.μ_unit 0 x).1
  mul_one x := (A.obj.μ_unit 0 x).2
  mul_comm x y := (A.property 0 0 0 rfl rfl x y).trans
    ((congrArg (A.obj.act 0 · _) (Subsingleton.elim _ 1)).trans (A.obj.act_one 0 _))

/-- The functor that sends a commutative ring spectrum `A` to the monoid of points of `A₀`. -/
def strictPoints : CommutativeRingSpectrum ⥤ CommMonCat.{0} where
  obj A := @CommMonCat.of (A.obj.X 0) (pointMonoid A)
  map {A B} φ := letI := pointMonoid A; letI := pointMonoid B; CommMonCat.ofHom
    { toFun := φ.hom.f 0
      map_one' := φ.hom.f_ι
      map_mul' := φ.hom.f_μ 0 0 0 rfl }

/-- The class in `π₀A` of a point of `A₀`. -/
def pointClass {A : CommutativeRingSpectrum} (x : strictPoints.obj A) : HomotopyPiece A.obj 0 :=
  let p : GenLoop (Fin 0) (A.obj.X 0) (A.obj.base 0) := ⟨.const _ x, fun _ ⟨i, _⟩ => i.elim0⟩
  ofLoop (zero_add _).symm le_rfl (stabilize A.obj.toMatrixGroupSpectrum
    (stabilize A.obj.toMatrixGroupSpectrum p))

variable {R B : CommutativeRingSpectrum} (φ : R ⟶ B) {M : Type*} [CommMonoid M]
  (χ : M →* strictPoints.obj B)

/-- The element `∑ aₘ m` of `π_kB` for elements `aₘ` of `π_kR`, finitely many of which are not
zero. -/
def monoidSum (k : ℤ) (a : M →₀ HomotopyPiece R.obj k) : HomotopyPiece B.obj k :=
  a.sum fun m x => pointClass (χ m) • homotopyPieceMap φ k x

/-- The ring spectrum `B` is the monoid algebra `R[M]`, by a map `R → B` of ring spectra and a
homomorphism from `M` to the monoid of points of `B₀`: the elements of `π_kB` are the sums `∑ aₘ m`
with coefficients in `π_kR`, each in a single way.

See more: lurie-elliptic-survey p.32, lurie-elliptic-survey p.33
Convention: the elements of `M` are points of the space `B₀`, whose products are strict; up to equivalence every monoid algebra has this form. -/
def IsMonoidAlgebra : Prop :=
  ∀ k, Function.Bijective (monoidSum φ χ k)

/-- The ring spectrum `B` is the completion of the monoid algebra `R[M]` along an element `q` of
`M`: its homotopy groups are complete for the powers of `q`, and up to multiples of `qⁿ` their
elements are the sums `∑ aₘ m` over the elements `m` of `M` that `qⁿ` does not divide, each in a
single way.

See more: lurie-elliptic-survey p.33
Convention: the completion is the one of the homotopy groups, which is right if `q` is no zero divisor in `R[M]`. -/
def IsCompletedMonoidAlgebra (q : M) : Prop :=
  ∀ k, IsAdicComplete (Ideal.span {pointClass (χ q)}) (HomotopyPiece B.obj k) ∧ ∀ n : ℕ,
    (∀ y, ∃ a z, y = monoidSum φ χ k a + pointClass (χ q) ^ n • z) ∧
    ∀ a z, monoidSum φ χ k a = pointClass (χ q) ^ n • z → ∀ m ∈ a.support, q ^ n ∣ m

/-- The ring spectrum `R⟦q⟧` of power series over `R`: the completion of the monoid algebra
`R[q] = R[{1, q, q², …}]` along `q`.

See more: lurie-elliptic-survey p.33 -/
structure PowerSeriesRing (R : CommutativeRingSpectrum) where
  /-- The ring spectrum `R⟦q⟧`. -/
  ring : CommutativeRingSpectrum
  /-- The map from `R`. -/
  ofBase : R ⟶ ring
  /-- The parameter `q`. -/
  parameter : strictPoints.obj ring
  isCompletedMonoidAlgebra :
    IsCompletedMonoidAlgebra ofBase (powersHom _ parameter) (Multiplicative.ofAdd 1)

/-- The class of `q` in the ring `π₀R⟦q⟧`. -/
def PowerSeriesRing.parameterClass {R : CommutativeRingSpectrum} (D : PowerSeriesRing R) :
    FurtherNotions.homotopyRing.obj D.ring :=
  (homotopyGroupEquiv D.ring 0).symm (pointClass D.parameter)

end ComplementaryLemmas.SpectralScheme
