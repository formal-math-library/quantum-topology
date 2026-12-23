/-
Ng's framed knot differential graded algebra with the variables `λ`, `μ`, `U`, `V`, and that of a
link.
-/
import Canon.Braid.ExponentSum
import Canon.Braid.Perm
import Canon.KnotContact.BraidAction
import Canon.Lemmas.NgDGA.Graded
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The knot differential graded algebra of a braid

* `KnotContact.Generator ι`: the generators, with their degrees `KnotContact.Generator.degree`.
* `KnotContact.differential`: the differential of the algebra of a braid word that closes to a knot.
* `KnotContact.linkDifferential`: that of a braid word that closes to a link, with a pair of
  variables `λ`, `μ` for each component.
-/

noncomputable section

namespace KnotContact

/-- The generators of the knot DGA on the strands `ι`: `a i j` of degree `0` and `b i j` of degree
`1` for `i ≠ j`, `c i j` and `d i j` of degree `1`, `e i j` and `f i j` of degree `2`.

See more: ng-knot-braid-invariants p.13
See more: aenv-topological-strings-d p.27
See more: Ng, A topological introduction to knot contact homology (2014), Appendix
Convention: the six families of Ng's modified knot DGA, also those of the appendix of his survey, to which AENV p.27 refers for the generators it leaves unlisted; Ng's framed algebra of 2004 and that of Ekholm, Etnyre, Ng and Sullivan, both without `U` and `V`, have fewer. -/
inductive Generator (ι : Type*) where
  /-- A cord, of degree `0`. -/
  | a (p : {p : ι × ι // p.1 ≠ p.2})
  /-- A generator `b`, of degree `1`. -/
  | b (p : {p : ι × ι // p.1 ≠ p.2})
  /-- A generator `c`, of degree `1`. -/
  | c (i j : ι)
  /-- A generator `d`, of degree `1`. -/
  | d (i j : ι)
  /-- A generator `e`, of degree `2`. -/
  | e (i j : ι)
  /-- A generator `f`, of degree `2`. -/
  | f (i j : ι)

/-- The degree of a generator of the knot DGA: `0` for `a`, `1` for `b`, `c`, `d`, `2` for `e` and
`f`.

See more: ng-knot-braid-invariants p.13
See more: aenv-topological-strings-d p.27
See more: Ng, A topological introduction to knot contact homology (2014), Appendix
Convention: the six families of Ng's modified knot DGA and of his survey, to which AENV p.27 refers; degrees are natural numbers, all being at least `0`. -/
def Generator.degree {ι : Type*} : Generator ι → ℕ
  | .a _ => 0
  | .b _ => 1
  | .c _ _ => 1
  | .d _ _ => 1
  | .e _ _ => 2
  | .f _ _ => 2

variable {R : Type*} [CommRing R]

/-- The square matrix with the entries `above • v i j` above the diagonal, `below • v i j` below it
and `diag` on it. -/
def triangleMatrix {S : Type*} [Ring S] [Algebra R S] {n : ℕ} (above below diag : R)
    (v : {p : Fin n × Fin n // p.1 ≠ p.2} → S) : Matrix (Fin n) (Fin n) S := fun i j =>
  if h : i = j then algebraMap R S diag else (if i < j then above else below) • v ⟨(i, j), h⟩

/-- The diagonal of the matrix `Λ`: `λ μ ^ e (U / V) ^ (-(e - n + 1) / 2)` on the first strand, `1`
on the others, `e` being the exponent sum; for a braid that closes to a knot `e - n + 1` is
even. -/
def longitudeDiagonal (n : ℕ) (lam μ U V : Rˣ) (w : List (Fin (n - 1) × Bool)) (i : Fin n) : Rˣ :=
  if (i : ℕ) = 0 then
    let e : ℤ := Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)))
    lam * μ ^ e * (U * V⁻¹) ^ (-((e - n + 1) / 2))
  else 1

/-- The inclusion of the cords as the generators `a`. -/
def ofCord {ι : Type*} : CordAlgebra R ι →ₐ[R] FreeAlgebra R (Generator ι) :=
  FreeAlgebra.lift R fun p => FreeAlgebra.ι R (.a p)

/-- The values of the differential on the generators. -/
def differentialGen (n : ℕ) (lam μ U V : Rˣ) (w : List (Fin (n - 1) × Bool)) :
    Generator (Fin n) → FreeAlgebra R (Generator (Fin n)) :=
  let S := FreeAlgebra R (Generator (Fin n))
  let c := longitudeDiagonal n lam μ U V w
  let Λ : Matrix (Fin n) (Fin n) S := Matrix.diagonal fun i => algebraMap R S (c i : R)
  let Λ' : Matrix (Fin n) (Fin n) S := Matrix.diagonal fun i => algebraMap R S ((c i)⁻¹ : Rˣ)
  let L : Matrix (Fin n) (Fin n) S := Λ * (leftMatrix R n w).map ofCord
  let R' : Matrix (Fin n) (Fin n) S := (rightMatrix R n w).map ofCord * Λ'
  let A : Matrix (Fin n) (Fin n) S :=
    triangleMatrix (1 : R) (-((V : R) * μ)) (1 - (V : R) * μ) fun p => FreeAlgebra.ι R (.a p)
  let A' : Matrix (Fin n) (Fin n) S :=
    triangleMatrix (U : R) (-(μ : R)) ((U : R) - μ) fun p => FreeAlgebra.ι R (.a p)
  let B : Matrix (Fin n) (Fin n) S :=
    triangleMatrix (1 : R) (-((V : R) * μ)) 0 fun p => FreeAlgebra.ι R (.b p)
  let B' : Matrix (Fin n) (Fin n) S :=
    triangleMatrix (U : R) (-(μ : R)) 0 fun p => FreeAlgebra.ι R (.b p)
  let C : Matrix (Fin n) (Fin n) S := fun i j => FreeAlgebra.ι R (.c i j)
  let D : Matrix (Fin n) (Fin n) S := fun i j => FreeAlgebra.ι R (.d i j)
  fun
  | .a _ => 0
  | .b p => FreeAlgebra.ι R (.a p) -
      ((c p.1.1 * (c p.1.2)⁻¹ : Rˣ) : R) • ofCord (braidAction R n w (FreeAlgebra.ι R p))
  | .c i j => (A' - L * A : Matrix (Fin n) (Fin n) S) i j
  | .d i j => (A - A' * R' : Matrix (Fin n) (Fin n) S) i j
  | .e i j => (B' - C - L * D : Matrix (Fin n) (Fin n) S) i j
  | .f i j => (B - D - C * R' : Matrix (Fin n) (Fin n) S) i j

/-- The differential of the framed knot DGA of the braid word `w` on `n` strands, with units
`λ`, `μ`, `U`, `V` of the coefficients: the signed derivation of the free algebra on the
generators with, in matrices, `∂A = 0`, `∂B = A - Λ φ(A) Λ⁻¹`, `∂C = Â - Λ Φ^L A`,
`∂D = A - Â Φ^R Λ⁻¹`, `∂E = B̂ - C - Λ Φ^L D` and `∂F = B - D - C Φ^R Λ⁻¹`. Here `A` has
the entries `a i j` above and `-V μ a i j` below the diagonal and `1 - V μ` on it, `Â` has
`U a i j`, `-μ a i j` and `U - μ`, the matrices `B`, `B̂` have the same weights and zero diagonal,
and `Λ` is `λ μ ^ e (U/V) ^ (-(e - n + 1)/2)` followed by ones.

See more: Ng, A topological introduction to knot contact homology (2014), Appendix
See more: Ng, Combinatorial knot contact homology and transverse knots (2011), Section 2
See more: aenv-topological-strings-d p.27
Convention: the knot formulas of Ng's survey, to which AENV p.27 refers without stating them: commuting coefficients, framing `0`, one pair `λ`, `μ`; `V = 1` is AENV's form with `Q = U`; on a word whose closure is no knot this is only a formula; one strand gives `U - λ - μ + λ μ V`. -/
def differential (n : ℕ) (lam μ U V : Rˣ) (w : List (Fin (n - 1) × Bool)) :
    FreeAlgebra R (Generator (Fin n)) →ₗ[R] FreeAlgebra R (Generator (Fin n)) :=
  NgDGA.signedDer Generator.degree (differentialGen n lam μ U V w)

section Link

variable {n : ℕ}

/-- The strands `i` and `j` of a braid word lie in one component of its closure. -/
abbrev SameComponent (w : List (Fin (n - 1) × Bool)) (i j : Fin n) : Prop :=
  (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w))).SameCycle i j

/-- The strands that come first in their components, in increasing order: one for each
component. -/
def firstStrands (n : ℕ) (w : List (Fin (n - 1) × Bool)) : List (Fin n) :=
  (List.finRange n).filter fun i => ∀ j, SameComponent w i j → i ≤ j

/-- The first strand of the component of the strand `i`. -/
def _root_.FurtherTheory.LinkAugmentation.firstStrand (w : List (Fin (n - 1) × Bool)) (i : Fin n) :
    Fin n :=
  (Finset.univ.filter (SameComponent w i)).min' ⟨i, by simpa using .refl _ _⟩

open FurtherTheory.LinkAugmentation

@[simp]
theorem _root_.FurtherTheory.LinkAugmentation.firstStrand_zero [NeZero n]
    (w : List (Fin (n - 1) × Bool)) : firstStrand w 0 = 0 :=
  le_antisymm (Finset.min'_le _ _ (by simpa using .refl _ _)) (Fin.zero_le _)

/-- On two strands, a word with an odd number of letters closes to a knot. -/
@[simp]
theorem _root_.FurtherTheory.LinkAugmentation.firstStrand_one (w : List (Fin (2 - 1) × Bool)) :
    firstStrand (n := 2) w 1 = if w.length % 2 = 0 then 1 else 0 := by
  have h : Braid.BraidGroup.toPerm 2 (Braid.BraidGroup.mk 2 (FreeGroup.mk w)) =
      if w.length % 2 = 0 then 1 else Equiv.swap 0 1 := by
    change (w.map fun g => cond g.2 _ _).prod = _
    induction w with
    | nil => rfl
    | cons g w ih =>
      rw [List.map_cons, List.prod_cons, ih, List.length_cons, Nat.add_mod]
      rcases Nat.mod_two_eq_zero_or_one w.length with h | h <;> rw [h] <;> revert g <;> decide
  have key : ∀ (π : Equiv.Perm (Fin 2)) (h : (Finset.univ.filter (π.SameCycle 1)).Nonempty),
      (Finset.univ.filter (π.SameCycle 1)).min' h = if π = 1 then 1 else 0 := by decide
  refine (key _ _).trans ?_
  rw [h]
  split_ifs <;> simp_all

/-- The writhe of a component with itself: the exponent sum of the letters whose two strands both
lie in the cycle of `i` under `π`, the strands being followed along the word by `τ`. -/
def selfWrithe (π : Equiv.Perm (Fin n)) :
    List (Fin (n - 1) × Bool) → Equiv.Perm (Fin n) → Fin n → ℤ
  | [], _, _ => 0
  | (k, b) :: w, τ, i =>
    (if π.SameCycle i (τ (letterFst k)) ∧ π.SameCycle i (τ (letterSnd k)) then
        if b then 1 else -1
      else 0) + selfWrithe π w (τ * Equiv.swap (letterFst k) (letterSnd k)) i

/-- The diagonal of the matrix `Λ` of a link: on the first strand of a component with `m` strands
and self-writhe `e` it is `λ μ ^ e Q ^ (-(e - m + 1)/2)` in the variables of that component, and `1`
on the other strands. -/
def linkLongitude (w : List (Fin (n - 1) × Bool)) (lam μ : Fin n → Rˣ) (Q : Rˣ) (i : Fin n) : Rˣ :=
  if i ∈ firstStrands n w then
    let e : ℤ :=
      selfWrithe (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w))) w 1 i
    let m : ℕ := Nat.card {j // SameComponent w i j}
    lam i * μ i ^ e * Q ^ (-((e - m + 1) / 2))
  else 1

/-- The square matrix with the entries `above • v i j` above the diagonal, `-μ j • v i j` below it
and `diag i` on it. -/
def linkMatrix {S : Type*} [Ring S] [Algebra R S] (above : R) (μ : Fin n → Rˣ) (diag : Fin n → R)
    (v : {p : Fin n × Fin n // p.1 ≠ p.2} → S) : Matrix (Fin n) (Fin n) S := fun i j =>
  if h : i = j then algebraMap R S (diag i)
  else (if i < j then above else -(μ j : R)) • v ⟨(i, j), h⟩

/-- The inclusion of the cords as the generators `a`, the meridians taking the values `μ`. -/
def ofLinkCord (μ : Fin n → Rˣ) :
    HomologyCordAlgebra R n →ₐ[R] FreeAlgebra R (Generator (Fin n)) :=
  homologyLift (fun p => FreeAlgebra.ι R (.a p))
    (fun i => Units.map (algebraMap R (FreeAlgebra R (Generator (Fin n))) : R →* _) (μ i))
    fun i j => by rw [← map_mul, mul_comm, map_mul]

/-- The values of the differential of the DGA of a link on the generators. The variables `λ`, `μ` of
a component are the values of `lam`, `μ` on its first strand. -/
def linkDifferentialGen (n : ℕ) (w : List (Fin (n - 1) × Bool)) (lam μ : Fin n → Rˣ) (Q : Rˣ) :
    Generator (Fin n) → FreeAlgebra R (Generator (Fin n)) :=
  let S := FreeAlgebra R (Generator (Fin n))
  let c := linkLongitude w lam μ Q
  let Λ : Matrix (Fin n) (Fin n) S := Matrix.diagonal fun i => algebraMap R S (c i : R)
  let Λ' : Matrix (Fin n) (Fin n) S := Matrix.diagonal fun i => algebraMap R S ((c i)⁻¹ : Rˣ)
  let m := μ ∘ firstStrand w
  let L : Matrix (Fin n) (Fin n) S := Λ * (homologyLeftMatrix R n w).map (ofLinkCord m)
  let R' : Matrix (Fin n) (Fin n) S := (homologyRightMatrix R n w).map (ofLinkCord m) * Λ'
  let A := linkMatrix (1 : R) m (fun i => 1 - m i) fun p => FreeAlgebra.ι R (.a p)
  let A' := linkMatrix (Q : R) m (fun i => Q - m i) fun p => FreeAlgebra.ι R (.a p)
  let B := linkMatrix (1 : R) m 0 fun p => FreeAlgebra.ι R (.b p)
  let B' := linkMatrix (Q : R) m 0 fun p => FreeAlgebra.ι R (.b p)
  let C : Matrix (Fin n) (Fin n) S := fun i j => FreeAlgebra.ι R (.c i j)
  let D : Matrix (Fin n) (Fin n) S := fun i j => FreeAlgebra.ι R (.d i j)
  fun
  | .a _ => 0
  | .b p => FreeAlgebra.ι R (.a p) - ((c p.1.1 * (c p.1.2)⁻¹ : Rˣ) : R) •
      ofLinkCord m (homologyBraidAction R n w (homologyCord R p.1.1 p.1.2))
  | .c i j => (A' - L * A : Matrix (Fin n) (Fin n) S) i j
  | .d i j => (A - A' * R' : Matrix (Fin n) (Fin n) S) i j
  | .e i j => (B' - C - L * D : Matrix (Fin n) (Fin n) S) i j
  | .f i j => (B - D - C * R' : Matrix (Fin n) (Fin n) S) i j

/-- The differential of the DGA of the link that the braid word `w` closes to, with values of its
variables: for each component units `λ`, `μ`, the values of `lam` and `μ` on its first strand, and a
unit `Q`. It is the signed derivation with, in matrices, `∂A = 0`, `∂B = A - Λ φ(A) Λ⁻¹`,
`∂C = Â - Λ Φ^L A`, `∂D = A - Â Φ^R Λ⁻¹`, `∂E = B̂ - C - Λ Φ^L D` and `∂F = B - D - C Φ^R Λ⁻¹`. With
`m i` for the `μ` of the component of the strand `i`, the meridians in `φ`, `Φ^L`, `Φ^R` take the
values `m`, `A` has the entries `a i j` above and `-m j a i j` below the diagonal and `1 - m i` on
it, `Â` has `Q a i j`, `-m j a i j` and `Q - m i`, and `B`, `B̂` have the same weights and zero
diagonal.

See more: aenv-topological-strings-d p.27
See more: Ng, A topological introduction to knot contact homology (2014), Appendix
Convention: the link formulas of Ng's survey, to which AENV p.27 refers without stating them, at `V = 1`, `U = Q`, framing `0`, the variables of a component repeated on its strands from the first; AENV's Hopf example has `-b₁₂` for `b₁₂` and prints `a₁₂ a₂₁` in `∂c₂₂`, where `∂² = 0` needs `a₂₁ a₁₂`. -/
def linkDifferential (n : ℕ) (w : List (Fin (n - 1) × Bool)) (lam μ : Fin n → Rˣ) (Q : Rˣ) :
    FreeAlgebra R (Generator (Fin n)) →ₗ[R] FreeAlgebra R (Generator (Fin n)) :=
  NgDGA.signedDer Generator.degree (linkDifferentialGen n w lam μ Q)

end Link

end KnotContact
