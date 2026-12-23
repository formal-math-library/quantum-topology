import Canon.Lemmas.ComplementaryLemmas.LocalCohomology.Stages

/-!
# Quasi-coherent sheaves with support in a formal affine scheme

Let `f₁, …, fₘ` be functions on `Spec R`, the affine derived scheme of a commutative dg algebra `R`
over a field of characteristic zero, and let `Y` be the formal completion of `Spec R` along their
common zeros: the union of the zero loci `Yₙ` of the powers `fᵢⁿ`. Sheaves on `Spec R` are modules
over `R`, and sheaves on `Y` are the sheaves on `Spec R` whose restriction to the complement of the
common zeros is zero.

## Main definitions

* `AlgebraicGeometry.FormalAffineScheme.sectionsSupported f`: sections with support in `Y`, the
  functor `(i∞)^!`.
* `AlgebraicGeometry.FormalAffineScheme.upperShriek f h`: the functor `i^!` from sheaves on `Y` to
  sheaves on an affine scheme over `Y`, such as `Yₙ`.
-/

universe u

open CategoryTheory Opposite Simplicial CommDGAlgCat DerivedGeometry
open ComplementaryLemmas.LocalCohomology

noncomputable section

namespace AlgebraicGeometry.FormalAffineScheme

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {m : ℕ}
  (f : Fin m → zeroCycles R.1)

/-- The sheaves on `Spec R` with support in the common zeros of `f₁, …, fₘ`: the full subcategory of
the modules over `R` that restrict to zero on the complement, that is, become acyclic over every
algebra in which the `fᵢ` generate the unit ideal. -/
def supportedOn : (moduleCategory R).Subcomplex :=
  InfinityCat.fullSubcomplex (moduleCategory R) (moduleObject R ''
    {M | ∀ (S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      Ideal.span (Set.range fun i => toZeroHomology S.1 (zeroCyclesMap φ (f i))) = ⊤ →
        ∀ n, (M.baseChange φ.hom).toDGModule.HomologyVanishes n})

/-- *Sections with support* in the common zeros of `f₁, …, fₘ`: the right adjoint `(i∞)^!` of the
inclusion of the sheaves with support there in all sheaves on `Spec R`.

See more: agkrrv-restricted-variation p.84
Convention: sheaves on the derived scheme Spec(R) are the modules over a semifree commutative dg algebra R, in characteristic zero; a right adjoint is chosen, it is unique up to equivalence. -/
def sectionsSupported : moduleCategory R ⟶ supportedOn f :=
  (exists_isLeftAdjoint_supported f (moduleObject_mem_image_iff f)).choose

variable {S : {R : CommDGAlgCat.{u} k // IsSemifree R}} {φ : R.1 ⟶ S.1}
  (h : ∀ i, IsNilpotent (toZeroHomology S.1 (zeroCyclesMap φ (f i))))

/-- The direct image along a map `Spec S → Y`: restriction of scalars from `S` to `R`, whose values
have support in the common zeros of `f₁, …, fₘ`. -/
def pushforward : moduleCategory S ⟶ supportedOn f :=
  (exists_restriction_supported f h (moduleObject_mem_image_iff f)).choose

/-- The functor `i^!` from sheaves on `Y` to sheaves on `Spec S`, for a map `i : Spec S → Y`: the
right adjoint of the direct image. For the zero locus `Yₙ` of the powers `fᵢⁿ` it is `(i_{n,∞})^!`.

See more: agkrrv-restricted-variation p.85
Convention: stated for every affine scheme Spec(S) over Y, where the f_i are nilpotent, in place of Y_n; sheaves on Y are the sheaves on Spec(R) with support in Y, as in 7.1.6; a right adjoint is chosen, it is unique up to equivalence. -/
def upperShriek : (supportedOn f : SSet.{u + 1}) ⟶ moduleCategory S :=
  (exists_isLeftAdjoint_restriction (pushforward f h)
    (exists_restriction_supported f h (moduleObject_mem_image_iff f)).choose_spec).choose

end AlgebraicGeometry.FormalAffineScheme
