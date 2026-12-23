/-
The action of braids on the cord algebra and the matrices `Φ^L`, `Φ^R`.
-/
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Eqns

/-!
# The braid action on cords

A letter of a braid word acts on the algebra `Ã⁰_n` of the cords `a i j`, `i ≠ j`, and of a meridian
for each strand, which commutes with no cord. When all meridians are one central unit, it induces an
action on the cords alone. A letter has two matrices, read off its action on the cords to and from an
extra strand. A word acts by the composite and has the matrices of the composite.

* `KnotContact.HomologyCordAlgebra R n`: the algebra `Ã⁰_n`.
* `KnotContact.braidAction R n w`: the action of the word `w`, with the one on the cords alone.
* `KnotContact.leftMatrix R n w`, `KnotContact.rightMatrix R n w`: the matrices `Φ^L` and `Φ^R` over the
  cords alone.
* `KnotContact.homologyBraidAction R n w`, `KnotContact.homologyLeftMatrix`,
  `KnotContact.homologyRightMatrix`: the action on `Ã⁰_n` alone and its matrices.
-/

noncomputable section

namespace KnotContact

/-- The algebra of cords on the strands `ι`: free on the ordered pairs of different strands. -/
abbrev CordAlgebra (R : Type*) [CommRing R] (ι : Type*) : Type _ :=
  FreeAlgebra R {p : ι × ι // p.1 ≠ p.2}

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]

/-- The cord from `i` to `j`, and `0` for `i = j`. -/
def cord (R : Type*) [CommRing R] (i j : ι) : CordAlgebra R ι :=
  if h : i = j then 0 else FreeAlgebra.ι R ⟨(i, j), h⟩

/-- The action on the cord from `i` to `j` of the generator that crosses the neighbours `k`,
`l`. -/
def crossingImage (R : Type*) [CommRing R] (k l i j : ι) : CordAlgebra R ι :=
  if i = k ∧ j = l then -cord R l k
  else if i = l ∧ j = k then -cord R k l
  else if j = l then cord R i k
  else if i = l then cord R k j
  else if j = k then cord R i l - cord R i k * cord R k l
  else if i = k then cord R l j - cord R l k * cord R k j
  else cord R i j

/-- The action on the cord from `i` to `j` of the inverse of the generator that crosses the
neighbours `k`, `l`. -/
def inverseCrossingImage (R : Type*) [CommRing R] (k l i j : ι) : CordAlgebra R ι :=
  if i = k ∧ j = l then -cord R l k
  else if i = l ∧ j = k then -cord R k l
  else if j = k then cord R i l
  else if i = k then cord R l j
  else if j = l then cord R i k - cord R i l * cord R l k
  else if i = l then cord R k j - cord R k l * cord R l j
  else cord R i j

/-- The square matrix that is the block `(x y; z w)` in the places `k`, `l` and the identity
elsewhere. -/
def blockMatrix {S : Type*} [Zero S] [One S] (k l : ι) (x y z w : S) : Matrix ι ι S := fun i j =>
  if i = k ∧ j = k then x else if i = k ∧ j = l then y
  else if i = l ∧ j = k then z else if i = l ∧ j = l then w
  else if i = j then 1 else 0

/-- The first of the two strands of a letter. -/
def letterFst {n : ℕ} (k : Fin (n - 1)) : Fin n := ⟨k, by omega⟩

/-- The second of the two strands of a letter. -/
def letterSnd {n : ℕ} (k : Fin (n - 1)) : Fin n := ⟨k + 1, by omega⟩

/-- The action of a letter of a braid word. -/
def letterAction (R : Type*) [CommRing R] (n : ℕ) :
    Fin (n - 1) × Bool → (CordAlgebra R (Fin n) →ₐ[R] CordAlgebra R (Fin n))
  | (k, true) =>
    FreeAlgebra.lift R fun p => crossingImage R (letterFst k) (letterSnd k) p.1.1 p.1.2
  | (k, false) =>
    FreeAlgebra.lift R fun p => inverseCrossingImage R (letterFst k) (letterSnd k) p.1.1 p.1.2

/-- The matrix `Φ^L` of a letter. -/
def letterLeft (R : Type*) [CommRing R] (n : ℕ) :
    Fin (n - 1) × Bool → Matrix (Fin n) (Fin n) (CordAlgebra R (Fin n))
  | (k, true) =>
    blockMatrix (letterFst k) (letterSnd k) (-cord R (letterSnd k) (letterFst k)) 1 1 0
  | (k, false) =>
    blockMatrix (letterFst k) (letterSnd k) 0 1 1 (-cord R (letterFst k) (letterSnd k))

/-- The matrix `Φ^R` of a letter. -/
def letterRight (R : Type*) [CommRing R] (n : ℕ) :
    Fin (n - 1) × Bool → Matrix (Fin n) (Fin n) (CordAlgebra R (Fin n))
  | (k, true) =>
    blockMatrix (letterFst k) (letterSnd k) (-cord R (letterFst k) (letterSnd k)) 1 1 0
  | (k, false) =>
    blockMatrix (letterFst k) (letterSnd k) 0 1 1 (-cord R (letterSnd k) (letterFst k))

section Homology

variable {n : ℕ}

/-- The symbols of the algebra with homology variables: the cords, and for each strand `i` its
meridian `(i, true)` and the inverse `(i, false)`. -/
abbrev HomologySymbol (n : ℕ) : Type :=
  {p : Fin n × Fin n // p.1 ≠ p.2} ⊕ (Fin n × Bool)

/-- The relations between the meridian symbols: each is inverse to its partner, and two meridians
commute. Nothing relates them to the cords. -/
def MeridianRel (R : Type*) [CommRing R] (n : ℕ)
    (x y : FreeAlgebra R (HomologySymbol n)) : Prop :=
  (∃ (i : Fin n) (b : Bool),
      x = FreeAlgebra.ι R (.inr (i, b)) * FreeAlgebra.ι R (.inr (i, !b)) ∧ y = 1) ∨
    ∃ i j : Fin n,
      x = FreeAlgebra.ι R (.inr (i, true)) * FreeAlgebra.ι R (.inr (j, true)) ∧
        y = FreeAlgebra.ι R (.inr (j, true)) * FreeAlgebra.ι R (.inr (i, true))

/-- The algebra `Ã⁰_n` of a braid on `n` strands: it is generated freely by the commutative ring of
Laurent polynomials in the meridians `μ̃ i`, one for each strand, and by the cords `a i j`,
`i ≠ j`. The meridians commute with each other and with no cord.

See more: eens-knot-contact-homology p.4 -/
def HomologyCordAlgebra (R : Type*) [CommRing R] (n : ℕ) : Type _ :=
  RingQuot (MeridianRel R n)

/-- The ring structure of the quotient. -/
instance instRingHomologyCordAlgebra : Ring (HomologyCordAlgebra R n) :=
  inferInstanceAs (Ring (RingQuot (MeridianRel R n)))

/-- The algebra structure of the quotient. -/
instance instAlgebraHomologyCordAlgebra : Algebra R (HomologyCordAlgebra R n) :=
  inferInstanceAs (Algebra R (RingQuot (MeridianRel R n)))

/-- The quotient map from the free algebra on the symbols. -/
def homologyMk (R : Type*) [CommRing R] (n : ℕ) :
    FreeAlgebra R (HomologySymbol n) →ₐ[R] HomologyCordAlgebra R n :=
  RingQuot.mkAlgHom R (MeridianRel R n)

/-- The cord from `i` to `j` in the algebra with homology variables, and `0` for `i = j`. -/
def homologyCord (R : Type*) [CommRing R] (i j : Fin n) : HomologyCordAlgebra R n :=
  if h : i = j then 0
  else homologyMk R n (FreeAlgebra.ι R (.inl ⟨(i, j), h⟩))

/-- The meridian `μ̃ i` as a unit. -/
def meridian (R : Type*) [CommRing R] (i : Fin n) : (HomologyCordAlgebra R n)ˣ where
  val := homologyMk R n (FreeAlgebra.ι R (.inr (i, true)))
  inv := homologyMk R n (FreeAlgebra.ι R (.inr (i, false)))
  val_inv := by
    rw [← map_mul, ← map_one (homologyMk R n)]
    exact RingQuot.mkAlgHom_rel R (Or.inl ⟨i, true, rfl, rfl⟩)
  inv_val := by
    rw [← map_mul, ← map_one (homologyMk R n)]
    exact RingQuot.mkAlgHom_rel R (Or.inl ⟨i, false, rfl, rfl⟩)

/-- Two meridians commute. -/
theorem meridian_mul_comm (i j : Fin n) : meridian R i * meridian R j = meridian R j * meridian R i := by
  apply Units.ext
  simp only [Units.val_mul, meridian]
  rw [← map_mul, ← map_mul]
  exact RingQuot.mkAlgHom_rel R (Or.inr ⟨i, j, rfl, rfl⟩)

/-- The map of algebras out of `Ã⁰_n` with given values on the cords and commuting units as
values of the meridians. -/
def homologyLift {S : Type*} [Ring S] [Algebra R S] (f : {p : Fin n × Fin n // p.1 ≠ p.2} → S)
    (u : Fin n → Sˣ) (hu : ∀ i j, u i * u j = u j * u i) : HomologyCordAlgebra R n →ₐ[R] S :=
  RingQuot.liftAlgHom R
    ⟨FreeAlgebra.lift R (Sum.elim f fun x => ((if x.2 then u x.1 else (u x.1)⁻¹ : Sˣ) : S)),
      fun {x y} h => by
        rcases h with ⟨i, b, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩
        · cases b <;> simp
        · simpa using congrArg Units.val (hu i j)⟩

/-- The image of the cord from `i` to `j` under the generator that crosses the neighbours `k`,
`l`, with the meridians. -/
def homologyCrossingImage (R : Type*) [CommRing R] (k l i j : Fin n) : HomologyCordAlgebra R n :=
  let a := homologyCord R (n := n)
  let c := meridian R k * a k l * ↑(meridian R l)⁻¹
  if i = k ∧ j = l then -a l k
  else if i = l ∧ j = k then -c
  else if j = l then a i k
  else if i = l then a k j
  else if j = k then (if i < k then a i l - a i k * a k l else a i l - a i k * c)
  else if i = k then a l j - a l k * a k j
  else a i j

/-- The image of the cord from `i` to `j` under the inverse of the generator that crosses the
neighbours `k`, `l`, with the meridians. -/
def homologyInverseCrossingImage (R : Type*) [CommRing R] (k l i j : Fin n) :
    HomologyCordAlgebra R n :=
  let a := homologyCord R (n := n)
  let c := ↑(meridian R l)⁻¹ * a l k * meridian R k
  if i = k ∧ j = l then -c
  else if i = l ∧ j = k then -a k l
  else if j = k then a i l
  else if i = k then a l j
  else if j = l then (if i < k then a i k - a i l * c else a i k - a i l * a l k)
  else if i = l then a k j - a k l * a l j
  else a i j

/-- The action of a letter on `Ã⁰_n`: the two meridians of the crossing are exchanged. -/
def homologyLetterAction (R : Type*) [CommRing R] (n : ℕ) (g : Fin (n - 1) × Bool) :
    HomologyCordAlgebra R n →ₐ[R] HomologyCordAlgebra R n :=
  homologyLift
    (fun p => if g.2 then homologyCrossingImage R (letterFst g.1) (letterSnd g.1) p.1.1 p.1.2
      else homologyInverseCrossingImage R (letterFst g.1) (letterSnd g.1) p.1.1 p.1.2)
    (fun i => meridian R (Equiv.swap (letterFst g.1) (letterSnd g.1) i))
    (fun _ _ => meridian_mul_comm _ _)

/-- A map out of `Ã⁰_n` on a symbol. -/
theorem homologyLift_symbol {S : Type*} [Ring S] [Algebra R S]
    (f : {p : Fin n × Fin n // p.1 ≠ p.2} → S) (u : Fin n → Sˣ) (hu : ∀ i j, u i * u j = u j * u i)
    (x : HomologySymbol n) :
    homologyLift (R := R) f u hu (homologyMk R n (FreeAlgebra.ι R x)) =
      Sum.elim f (fun y => ((if y.2 then u y.1 else (u y.1)⁻¹ : Sˣ) : S)) x :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- The map to the cords alone that makes all meridians the one central unit `μ`, as for a knot whose
homology variables commute with the cords. -/
def toCords (n : ℕ) (μ : Rˣ) : HomologyCordAlgebra R n →ₐ[R] CordAlgebra R (Fin n) :=
  homologyLift (fun p => FreeAlgebra.ι R p)
    (fun _ => Units.map (algebraMap R (CordAlgebra R (Fin n)) : R →* _) μ) (fun _ _ => rfl)

/-- The map to the cords on a cord. -/
theorem toCords_cord (μ : Rˣ) (i j : Fin n) :
    toCords n μ (homologyCord R i j) = cord R i j := by
  by_cases h : i = j <;> simp [homologyCord, cord, h, toCords, homologyLift_symbol]

/-- A central unit drops out of a conjugate. -/
theorem toCords_conj (μ : Rˣ) (i j : Fin n) (x : CordAlgebra R (Fin n)) :
    toCords n μ (meridian R i) * x * toCords n μ ↑(meridian R j)⁻¹ = x ∧
      toCords n μ ↑(meridian R j)⁻¹ * x * toCords n μ (meridian R i) = x := by
  have h : toCords n μ (meridian R i) = algebraMap R _ (μ : R) ∧
      toCords n μ ↑(meridian R j)⁻¹ = algebraMap R _ ((μ⁻¹ : Rˣ) : R) :=
    ⟨homologyLift_symbol _ _ _ (.inr (i, true)), homologyLift_symbol _ _ _ (.inr (j, false))⟩
  rw [h.1, h.2]
  constructor <;> rw [Algebra.commutes, mul_assoc, ← map_mul] <;> simp

/-- The action of a letter descends to the cords. -/
theorem toCords_comp_letter (μ : Rˣ) (g : Fin (n - 1) × Bool) :
    (toCords n μ).comp (homologyLetterAction R n g) =
      (letterAction R n g).comp (toCords n μ) := by
  refine RingQuot.ringQuot_ext' R _ _ (FreeAlgebra.hom_ext (funext fun x => ?_))
  change toCords n μ (homologyLetterAction R n g (homologyMk R n (FreeAlgebra.ι R x))) =
    letterAction R n g (toCords n μ (homologyMk R n (FreeAlgebra.ι R x)))
  rw [homologyLetterAction, homologyLift_symbol]
  obtain ⟨k, c⟩ := g
  rcases x with ⟨⟨i, j⟩, hij⟩ | ⟨i, b⟩
  · have h : toCords n μ (homologyMk R n (FreeAlgebra.ι R (.inl ⟨(i, j), hij⟩))) =
        FreeAlgebra.ι R ⟨(i, j), hij⟩ := homologyLift_symbol _ _ _ _
    rw [h]
    cases c <;>
      simp [homologyCrossingImage, homologyInverseCrossingImage, apply_ite (toCords n μ),
        toCords_cord, toCords_conj, letterAction, crossingImage, inverseCrossingImage]
  · have h : ∀ i, toCords n μ (homologyMk R n (FreeAlgebra.ι R (.inr (i, b)))) =
        algebraMap R _ ((if b then μ else μ⁻¹ : Rˣ) : R) := fun i => by
      cases b <;> exact homologyLift_symbol _ _ _ _
    cases b <;> exact (h _).trans ((congrArg _ (h i)).trans (AlgHom.commutes _ _)).symm

/-- The endomorphism of the cords alone that an endomorphism of `Ã⁰_n` induces: each cord goes to its
image, with all meridians made the one central unit `μ`. -/
def inducedEnd (μ : Rˣ) (φ : HomologyCordAlgebra R n →ₐ[R] HomologyCordAlgebra R n) :
    CordAlgebra R (Fin n) →ₐ[R] CordAlgebra R (Fin n) :=
  FreeAlgebra.lift R fun p => toCords n μ (φ (homologyCord R p.1.1 p.1.2))

/-- The identity induces the identity. -/
theorem inducedEnd_id (μ : Rˣ) :
    inducedEnd μ (AlgHom.id R (HomologyCordAlgebra R n)) = AlgHom.id R _ :=
  FreeAlgebra.hom_ext (funext fun p => by simp [inducedEnd, toCords_cord, cord, p.2])

/-- A letter after an endomorphism induces its action on the cords after the induced one. -/
theorem inducedEnd_letter_comp (μ : Rˣ) (g : Fin (n - 1) × Bool)
    (φ : HomologyCordAlgebra R n →ₐ[R] HomologyCordAlgebra R n) :
    inducedEnd μ ((homologyLetterAction R n g).comp φ) =
      (letterAction R n g).comp (inducedEnd μ φ) :=
  FreeAlgebra.hom_ext (funext fun p => by
    simpa [inducedEnd] using AlgHom.congr_fun (toCords_comp_letter μ g) (φ _))

/-- The endomorphisms of `Ã⁰_n` that induce the same endomorphism of the cords alone at every central
unit `μ`, each recorded with that one. -/
def InducingEnd (R : Type*) [CommRing R] (n : ℕ) : Type _ :=
  {φ : (HomologyCordAlgebra R n →ₐ[R] HomologyCordAlgebra R n) ×
      (CordAlgebra R (Fin n) →ₐ[R] CordAlgebra R (Fin n)) // ∀ μ : Rˣ, φ.2 = inducedEnd μ φ.1}

/-- The induced endomorphism of the cords. -/
instance : CoeOut (InducingEnd R n) (CordAlgebra R (Fin n) →ₐ[R] CordAlgebra R (Fin n)) :=
  ⟨fun φ => φ.1.2⟩

/-- The induced endomorphism of the cords as a function. -/
instance : CoeFun (InducingEnd R n) fun _ => CordAlgebra R (Fin n) → CordAlgebra R (Fin n) :=
  ⟨fun φ => φ.1.2⟩

end Homology

/-- The braid representation `φ` for a braid word `w` on `n` strands, on the algebra `Ã⁰_n` of cords and
meridians. With `l = k + 1` the generator `σ_k` exchanges `μ̃ k` and `μ̃ l` and sends `a k l ↦ -a l k`,
`a l k ↦ -μ̃ k a k l (μ̃ l)⁻¹` and, for another strand `i`, `a i l ↦ a i k`, `a l i ↦ a k i`,
`a k i ↦ a l i - a l k a k i` and `a i k ↦ a i l - a i k a k l` if `i < k`,
`a i k ↦ a i l - a i k μ̃ k a k l (μ̃ l)⁻¹` if `i > l`. It fixes the other cords and meridians. A word
acts by the composite, the first letter outermost, so through its braid alone.

When all meridians are one central unit, they drop out, and `φ` induces a map of the cords alone.
`braidAction R n w` is recorded with this map and stands for it where a map of the cords is meant.

See more: eens-knot-contact-homology p.4
See more: Ng, A topological introduction to knot contact homology (2014), Appendix
See more: eens-knot-contact-homology p.6
Convention: sources differ in signs: EENS p.4's are taken, as in AENV and Ng's survey, not Ng's first ones, which are these up to cord and strand signs (EENS p.6, test `oldAction_eq`). Cords alone: EENS's `φ` at one central `μ` (p.5), knot closures (links outside). `(k, true)` is `σ_k`; words: the composite. -/
def braidAction (R : Type*) [CommRing R] (n : ℕ) :
    List (Fin (n - 1) × Bool) → InducingEnd R n
  | [] => ⟨(AlgHom.id R _, AlgHom.id R _), fun μ => (inducedEnd_id μ).symm⟩
  | g :: w => ⟨((homologyLetterAction R n g).comp (braidAction R n w).1.1,
      (letterAction R n g).comp (braidAction R n w).1.2), fun μ => by
        rw [(braidAction R n w).2 μ, inducedEnd_letter_comp]⟩

section Homology

/-- The action `φ` of a braid word on `Ã⁰_n`, with the meridians `μ̃` where the source has them.
With `l = k + 1` the generator `σ_k` exchanges `μ̃ k` and `μ̃ l` and sends `a k l ↦ -a l k`,
`a l k ↦ -μ̃ k a k l (μ̃ l)⁻¹` and, for another strand `i`, `a i l ↦ a i k`, `a l i ↦ a k i`,
`a k i ↦ a l i - a l k a k i` and `a i k ↦ a i l - a i k a k l` if `i < k`,
`a i k ↦ a i l - a i k μ̃ k a k l (μ̃ l)⁻¹` if `i > l`. A word acts by the composite, the first
letter outermost.

See more: eens-knot-contact-homology p.4
Convention: the letter `(k, true)` is `σ_k` and `(k, false)` its inverse; the word acts through its braid. -/
def homologyBraidAction (R : Type*) [CommRing R] (n : ℕ) :
    List (Fin (n - 1) × Bool) → (HomologyCordAlgebra R n →ₐ[R] HomologyCordAlgebra R n)
  | [] => AlgHom.id R _
  | g :: w => (homologyLetterAction R n g).comp (homologyBraidAction R n w)

/-- The matrix `Φ^L` of a letter with the meridians. -/
def homologyLetterLeft (R : Type*) [CommRing R] (n : ℕ) :
    Fin (n - 1) × Bool → Matrix (Fin n) (Fin n) (HomologyCordAlgebra R n)
  | (k, true) =>
    blockMatrix (letterFst k) (letterSnd k) (-homologyCord R (letterSnd k) (letterFst k)) 1 1 0
  | (k, false) =>
    blockMatrix (letterFst k) (letterSnd k) 0 1 1 (-homologyCord R (letterFst k) (letterSnd k))

/-- The matrix `Φ^R` of a letter with the meridians. -/
def homologyLetterRight (R : Type*) [CommRing R] (n : ℕ) :
    Fin (n - 1) × Bool → Matrix (Fin n) (Fin n) (HomologyCordAlgebra R n)
  | (k, true) =>
    blockMatrix (letterFst k) (letterSnd k) (-homologyCord R (letterFst k) (letterSnd k)) 1 1 0
  | (k, false) =>
    blockMatrix (letterFst k) (letterSnd k) 0 1 1
      (-(↑(meridian R (letterSnd k))⁻¹ * homologyCord R (letterSnd k) (letterFst k) *
        meridian R (letterFst k)))

/-- The matrix `Φ^L` over `Ã⁰_n`: for an extra strand `0` in front of the others, which the braid
leaves alone, `φ (a i 0) = ∑ j, Φ^L i j * a j 0`.

See more: eens-knot-contact-homology p.5
Convention: given by the chain rule along the word, with the same coefficients. -/
def homologyLeftMatrix (R : Type*) [CommRing R] (n : ℕ) :
    List (Fin (n - 1) × Bool) → Matrix (Fin n) (Fin n) (HomologyCordAlgebra R n)
  | [] => 1
  | g :: w => (homologyLeftMatrix R n w).map (homologyLetterAction R n g) * homologyLetterLeft R n g

/-- The matrix `Φ^R` over `Ã⁰_n`: for an extra strand `0` in front of the others, which the braid
leaves alone, `φ (a 0 j) = ∑ i, a 0 i * Φ^R i j`.

See more: eens-knot-contact-homology p.5
Convention: given by the chain rule along the word, with the same coefficients. -/
def homologyRightMatrix (R : Type*) [CommRing R] (n : ℕ) :
    List (Fin (n - 1) × Bool) → Matrix (Fin n) (Fin n) (HomologyCordAlgebra R n)
  | [] => 1
  | g :: w =>
    homologyLetterRight R n g * (homologyRightMatrix R n w).map (homologyLetterAction R n g)

end Homology

end KnotContact

namespace FurtherTheory.BraidMatrix

open KnotContact

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The matrices of a letter with the meridians become those without when all meridians are one central
unit. -/
theorem toCords_homologyLetter (μ : Rˣ) (g : Fin (n - 1) × Bool) :
    (homologyLetterLeft R n g).map (toCords n μ) = letterLeft R n g ∧
      (homologyLetterRight R n g).map (toCords n μ) = letterRight R n g := by
  obtain ⟨k, b⟩ := g
  constructor <;> ext i j <;> cases b <;>
    simp [homologyLetterLeft, letterLeft, homologyLetterRight, letterRight, blockMatrix,
      apply_ite (toCords n μ), toCords_cord, toCords_conj]

/-- The matrix of cords alone that a matrix over `Ã⁰_n` becomes when all meridians are one central unit
`μ`, provided that it is the same for every `μ`. -/
def InducedMatrix (M : Matrix (Fin n) (Fin n) (HomologyCordAlgebra R n)) : Type _ :=
  {N : Matrix (Fin n) (Fin n) (CordAlgebra R (Fin n)) // ∀ μ : Rˣ, N = M.map (toCords n μ)}

variable {M : Matrix (Fin n) (Fin n) (HomologyCordAlgebra R n)}

/-- The identity becomes the identity. -/
theorem one_eq_map_toCords (μ : Rˣ) :
    1 = (1 : Matrix (Fin n) (Fin n) (HomologyCordAlgebra R n)).map (toCords n μ) :=
  (Matrix.map_one _ (map_zero _) (map_one _)).symm

/-- The action of a letter on a matrix over `Ã⁰_n` becomes its action on the cords. -/
theorem InducedMatrix.map_letter (N : InducedMatrix M) (g : Fin (n - 1) × Bool) (μ : Rˣ) :
    N.1.map (braidAction R n [g]) = (M.map (homologyLetterAction R n g)).map (toCords n μ) := by
  rw [N.2 μ]
  exact Matrix.ext fun i j => (AlgHom.congr_fun (toCords_comp_letter μ g) (M i j)).symm

/-- The chain rule for `Φ^L` over `Ã⁰_n` becomes that over the cords. -/
theorem InducedMatrix.mul_letterLeft (N : InducedMatrix M) (g : Fin (n - 1) × Bool) (μ : Rˣ) :
    N.1.map (braidAction R n [g]) * letterLeft R n g =
      (M.map (homologyLetterAction R n g) * homologyLetterLeft R n g).map (toCords n μ) := by
  rw [Matrix.map_mul, (toCords_homologyLetter μ g).1, N.map_letter g μ]

/-- The chain rule for `Φ^R` over `Ã⁰_n` becomes that over the cords. -/
theorem InducedMatrix.letterRight_mul (N : InducedMatrix M) (g : Fin (n - 1) × Bool) (μ : Rˣ) :
    letterRight R n g * N.1.map (braidAction R n [g]) =
      (homologyLetterRight R n g * M.map (homologyLetterAction R n g)).map (toCords n μ) := by
  rw [Matrix.map_mul, (toCords_homologyLetter μ g).2, N.map_letter g μ]

/-- The matrix of cords alone that `Φ^L` over `Ã⁰_n` becomes, letter by letter. -/
def inducedLeftMatrix (R : Type*) [CommRing R] (n : ℕ) :
    (w : List (Fin (n - 1) × Bool)) → InducedMatrix (homologyLeftMatrix R n w)
  | [] => ⟨1, one_eq_map_toCords⟩
  | g :: w => ⟨(inducedLeftMatrix R n w).1.map (braidAction R n [g]) * letterLeft R n g,
      (inducedLeftMatrix R n w).mul_letterLeft g⟩

/-- The matrix of cords alone that `Φ^R` over `Ã⁰_n` becomes, letter by letter. -/
def inducedRightMatrix (R : Type*) [CommRing R] (n : ℕ) :
    (w : List (Fin (n - 1) × Bool)) → InducedMatrix (homologyRightMatrix R n w)
  | [] => ⟨1, one_eq_map_toCords⟩
  | g :: w => ⟨letterRight R n g * (inducedRightMatrix R n w).1.map (braidAction R n [g]),
      (inducedRightMatrix R n w).letterRight_mul g⟩

end FurtherTheory.BraidMatrix

namespace KnotContact

open FurtherTheory.BraidMatrix

/-- The matrix `Φ^L` of a braid word over the cords alone: the square matrix with
`φ (a i *) = ∑ j, Φ^L i j * a j *` for an extra strand `*` that the braid leaves alone. It is what
`homologyLeftMatrix R n w` becomes when all meridians are one central unit.

See more: eens-knot-contact-homology p.5
See more: Ng, A topological introduction to knot contact homology (2014), Appendix
See more: eens-knot-contact-homology p.6
See more: ng-framed-knot-contact p.7
Convention: sources differ in signs: as in `braidAction`, EENS's are taken (`a k l ↦ -a l k`), not Ng's first ones (`a k l ↦ a l k`), the same up to signs (test `oldMatrices_eq`). Cords alone, no `μ̃`: EENS's matrix at one central `μ`, knots only. By the chain rule along the word, with the same coefficients. -/
def leftMatrix (R : Type*) [CommRing R] (n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    Matrix (Fin n) (Fin n) (CordAlgebra R (Fin n)) :=
  (inducedLeftMatrix R n w).1

/-- The matrix `Φ^R` of a braid word over the cords alone: the square matrix with
`φ (a * j) = ∑ i, a * i * Φ^R i j` for an extra strand `*` that the braid leaves alone. It is what
`homologyRightMatrix R n w` becomes when all meridians are one central unit.

See more: eens-knot-contact-homology p.5
See more: Ng, A topological introduction to knot contact homology (2014), Appendix
See more: eens-knot-contact-homology p.6
See more: ng-framed-knot-contact p.7
Convention: sources differ in signs: as in `braidAction`, EENS's are taken (`a k l ↦ -a l k`), not Ng's first ones (`a k l ↦ a l k`), the same up to signs (test `oldMatrices_eq`). Cords alone, no `μ̃`: EENS's matrix at one central `μ`, knots only. By the chain rule along the word, with the same coefficients. -/
def rightMatrix (R : Type*) [CommRing R] (n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    Matrix (Fin n) (Fin n) (CordAlgebra R (Fin n)) :=
  (inducedRightMatrix R n w).1

end KnotContact

namespace FurtherTheory.BraidMatrix

open KnotContact

variable {R : Type*} [CommRing R] {n : ℕ} (g : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool))

/-- The values that the matrices are built from. -/
@[simp ↓]
theorem inducedMatrix_nil :
    (inducedLeftMatrix R n (no_index [])).1 = 1 ∧ (inducedRightMatrix R n (no_index [])).1 = 1 :=
  ⟨rfl, rfl⟩

/-- The chain rule for the induced matrix. -/
@[simp ↓]
theorem inducedLeftMatrix_cons : (inducedLeftMatrix R n (no_index (g :: w))).1 =
    (inducedLeftMatrix R n w).1.map (letterAction R n g) * letterLeft R n g :=
  rfl

/-- The chain rule for the induced matrix. -/
@[simp ↓]
theorem inducedRightMatrix_cons : (inducedRightMatrix R n (no_index (g :: w))).1 =
    letterRight R n g * (inducedRightMatrix R n w).1.map (letterAction R n g) :=
  rfl

/-- `Φ^L` of the empty word. -/
theorem leftMatrix_nil : leftMatrix R n [] = 1 :=
  rfl

/-- The chain rule for `Φ^L`. -/
theorem leftMatrix_cons :
    leftMatrix R n (g :: w) = (leftMatrix R n w).map (letterAction R n g) * letterLeft R n g :=
  rfl

/-- `Φ^R` of the empty word. -/
theorem rightMatrix_nil : rightMatrix R n [] = 1 :=
  rfl

/-- The chain rule for `Φ^R`. -/
theorem rightMatrix_cons :
    rightMatrix R n (g :: w) = letterRight R n g * (rightMatrix R n w).map (letterAction R n g) :=
  rfl

attribute [eqns leftMatrix_nil leftMatrix_cons] leftMatrix

attribute [eqns rightMatrix_nil rightMatrix_cons] rightMatrix

end FurtherTheory.BraidMatrix
