/-
The algebra of cords and meridians of a braid as the algebra of a free product of monoids.
-/
import Canon.Lemmas.KnotContact.HomologyAction
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.NoncommPiCoprod

/-!
# The monomials in cords and meridians

The algebra `Ã⁰_n` is generated freely by the ring of Laurent polynomials in `n` meridians together
with the cords. Written out, its monomials are the elements of the free product of the group `ℤⁿ`
with the free monoid on the cords, and they are a basis.

* `Checks.CordAlgebra.exists_algEquiv`: the isomorphism with the algebra of that free product.
* `Checks.CordAlgebra.laurentHom_injective`, `Checks.CordAlgebra.existsUnique_extension`: the ring
  of Laurent polynomials is contained in `Ã⁰_n`, and a homomorphism on it extends with any values on
  the cords in exactly one way.
-/

noncomputable section

namespace Checks.CordAlgebra

open KnotContact Monoid Multiplicative

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The monomials in the meridians: `ℤⁿ`, written multiplicatively. -/
abbrev Exponents : Type := Fin n → Multiplicative ℤ

/-- The monomials: words in the cords and in the elements of `ℤⁿ`. -/
abbrev Monomials : Type := Coprod (Exponents n) (FreeMonoid {p : Fin n × Fin n // p.1 ≠ p.2})

variable {n}

/-- The meridian of a strand as an element of `ℤⁿ`. -/
def meridianExponent (i : Fin n) : Exponents n := Pi.mulSingle i (ofAdd 1)

variable (n)

/-- The powers of two meridians commute. -/
theorem commute_powers : Pairwise fun i j : Fin n => ∀ x y : Multiplicative ℤ,
    Commute (zpowersHom _ (meridian R i) x) (zpowersHom _ (meridian R j) y) := fun i j _ x y =>
  Commute.zpow_zpow (show Commute (meridian R i) (meridian R j) from meridian_mul_comm i j)
    x.toAdd y.toAdd

/-- The monomials in the meridians, as units of `Ã⁰_n`. -/
def exponentsHom : Exponents n →* (HomologyCordAlgebra R n)ˣ :=
  MonoidHom.noncommPiCoprod _ (commute_powers R n)

variable {n}

/-- The variable of a strand goes to its meridian. -/
theorem exponentsHom_meridianExponent (i : Fin n) :
    exponentsHom R n (meridianExponent i) = meridian R i := by
  rw [exponentsHom, meridianExponent, MonoidHom.noncommPiCoprod_mulSingle]
  simp

/-- Two homomorphisms on `ℤⁿ` with the same values on the meridians are equal. -/
theorem exponents_hom_ext {M : Type*} [Monoid M] {f g : Exponents n →* M}
    (h : ∀ i, f (meridianExponent i) = g (meridianExponent i)) : f = g :=
  MonoidHom.noncommPiCoprodEquiv.symm.injective
    (Subtype.ext (funext fun i => MonoidHom.ext_mint (h i)))

/-- The isomorphism with the algebra of the free product, from the right. -/
def ofMonomials (n : ℕ) : MonoidAlgebra R (Monomials n) →ₐ[R] HomologyCordAlgebra R n :=
  MonoidAlgebra.lift R _ _ (Coprod.lift ((Units.coeHom _).comp (exponentsHom R n))
    (FreeMonoid.lift fun p => homologyCord R p.1.1 p.1.2))

/-- The isomorphism with the algebra of the free product. -/
def toMonomials (n : ℕ) : HomologyCordAlgebra R n →ₐ[R] MonoidAlgebra R (Monomials n) :=
  homologyLift (fun p => MonoidAlgebra.of R _ (Coprod.inr (FreeMonoid.of p)))
    (fun i => Units.map (MonoidAlgebra.of R _) (Units.map Coprod.inl
      (toUnits (meridianExponent i)))) fun i j => by
      simp only [← map_mul, mul_comm]

/-- `Ã⁰_n` is the algebra of the free product of `ℤⁿ`, with the meridians as its basis, and the free
monoid on the cords. -/
theorem exists_algEquiv : ∃ e : HomologyCordAlgebra R n ≃ₐ[R] MonoidAlgebra R (Monomials n),
    (∀ i, e (meridian R i) = MonoidAlgebra.of R _ (Coprod.inl (meridianExponent i))) ∧
      ∀ p : {p : Fin n × Fin n // p.1 ≠ p.2},
        e (homologyCord R p.1.1 p.1.2) = MonoidAlgebra.of R _ (Coprod.inr (FreeMonoid.of p)) := by
  have hm (i : Fin n) : toMonomials R n (meridian R i) =
      MonoidAlgebra.of R _ (Coprod.inl (meridianExponent i)) := homologyLift_meridian _ _ _ i
  have hc (p : {p : Fin n × Fin n // p.1 ≠ p.2}) : toMonomials R n (homologyCord R p.1.1 p.1.2) =
      MonoidAlgebra.of R _ (Coprod.inr (FreeMonoid.of p)) := homologyLift_cord _ _ _ p.2
  refine ⟨AlgEquiv.ofAlgHom (toMonomials R n) (ofMonomials R n) ?_ ?_, hm, hc⟩
  · refine (MonoidAlgebra.lift R _ _).symm.injective (Coprod.hom_ext ?_ ?_)
    · refine exponents_hom_ext fun i => ?_
      simp [ofMonomials, exponentsHom_meridianExponent, hm]
    · refine FreeMonoid.hom_eq fun p => ?_
      simp [ofMonomials, hc]
  · refine homologyHom_ext (fun i j h => ?_) fun i => ?_
    · simp [hc ⟨(i, j), h⟩, ofMonomials]
    · simp [hm, ofMonomials, exponentsHom_meridianExponent]

/-- The ring of Laurent polynomials in the meridians, mapped to `Ã⁰_n`. -/
def laurentHom (n : ℕ) : MonoidAlgebra R (Exponents n) →ₐ[R] HomologyCordAlgebra R n :=
  MonoidAlgebra.lift R _ _ ((Units.coeHom _).comp (exponentsHom R n))

/-- The variables go to the meridians. -/
theorem laurentHom_of (i : Fin n) :
    laurentHom R n (MonoidAlgebra.of R _ (meridianExponent i)) = meridian R i := by
  simp [laurentHom, exponentsHom_meridianExponent]

variable {R}

/-- `Ã⁰_n` is generated freely by the ring of Laurent polynomials and the cords: a homomorphism on
the ring and values on the cords extend to it in exactly one way. -/
theorem existsUnique_extension {S : Type*} [Ring S] [Algebra R S]
    (g : MonoidAlgebra R (Exponents n) →ₐ[R] S) (a : {p : Fin n × Fin n // p.1 ≠ p.2} → S) :
    ∃! f : HomologyCordAlgebra R n →ₐ[R] S, f.comp (laurentHom R n) = g ∧
      ∀ p, f (homologyCord R p.1.1 p.1.2) = a p := by
  have hl {f : HomologyCordAlgebra R n →ₐ[R] S} : f.comp (laurentHom R n) = g ↔
      ∀ i, f (meridian R i) = g (MonoidAlgebra.of R _ (meridianExponent i)) := by
    refine ⟨fun h i => by rw [← h, AlgHom.comp_apply, laurentHom_of], fun h => ?_⟩
    refine (MonoidAlgebra.lift R _ _).symm.injective (exponents_hom_ext fun i => ?_)
    exact (congrArg f (laurentHom_of R i)).trans (h i)
  refine ⟨homologyLift a (fun i => Units.map g (Units.map (MonoidAlgebra.of R _)
    (toUnits (meridianExponent i)))) fun i j => by simp only [← map_mul, mul_comm],
    ⟨hl.2 fun i => homologyLift_meridian _ _ _ i, fun p => homologyLift_cord _ _ _ p.2⟩,
    fun f hf => homologyHom_ext (fun i j h => ?_) fun i => ?_⟩
  · rw [hf.2 ⟨(i, j), h⟩, homologyLift_cord _ _ _ h]
  · rw [hl.1 hf.1, homologyLift_meridian]
    rfl

/-- The ring of Laurent polynomials is contained in `Ã⁰_n`. -/
theorem laurentHom_injective : Function.Injective (laurentHom R n) := by
  obtain ⟨f, hf, -⟩ := existsUnique_extension (AlgHom.id R (MonoidAlgebra R (Exponents n))) 0
  exact Function.LeftInverse.injective (g := f) (DFunLike.congr_fun hf.1)

end Checks.CordAlgebra
