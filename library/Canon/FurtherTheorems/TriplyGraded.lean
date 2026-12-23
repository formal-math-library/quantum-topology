import Canon.KhovanovRozansky.Rasmussen
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Soergel.CartanRouquier
import Canon.Soergel.RootRealization

/-!
# Two triply graded homologies of a closed braid

Khovanov and Rozansky attach to a braid word a triply graded vector space, built from matrix
factorizations over a polynomial ring with a variable `a` and one variable for every mark of the
closed braid. Only `a` and the differences of the marks enter, and with the ring that these generate
in place of the whole ring one obtains the reduced homology. Khovanov found the same vector space
as the Hochschild homology of a complex of Soergel bimodules.

## Main definitions

* `FurtherTheorems.TriplyGraded.rouquierComplex m σ`: the Rouquier complex `F(σ)` of a braid word `σ`
  on `m` strands, with Khovanov's conventions.
* `FurtherTheorems.TriplyGraded.reducedHomology m σ i j k`: the part of tridegree `(i, j, k)` of the
  reduced homology of Khovanov and Rozansky.

The cube of resolutions is written for crossings `j` in the positions `p j`, where `b j` tells the
generators from their inverses, and over any commutative ring with chosen values of the variables.
-/

namespace FurtherTheorems.TriplyGraded

open MvPolynomial
open KhovanovRozansky.Rasmussen (contract leftPos rightPos wedge writhe)

noncomputable section

/-- The Rouquier complex `F(σ)` of a braid word `σ` on `m` strands: a complex of graded bimodules
over the ring `R = ℚ[x₁ - x₂, …, xₘ₋₁ - xₘ]`. It is the tensor product over `R`, in the order of the
word, of the complexes of the letters (`FurtherTheorems.TriplyGraded.homotopyEquivalent_cons`):
`R{2} → B_i` for a generator `σ_i`, written `(i, true)`
(`FurtherTheorems.TriplyGraded.exists_equiv_generator`), and `B_i{-2} → R{-2}` for its inverse, written
`(i, false)` (`FurtherTheorems.TriplyGraded.exists_equiv_inverse`). The variable of index `i` of `R` is
the difference of the variables of the strands `i` and `i + 1`, `B_i` is `R ⊗ R` over the
polynomials that do not change when these strands are exchanged, in cohomological degree zero, and
`{r}` raises degrees by `r`.

See more: khovanov-triply-graded p.5
Convention: `Soergel.rouquierCartan` gives these complexes, up to a shift of the internal degree, to the letters with the opposite sign. -/
def rouquierComplex (m : ℕ) (σ : List (Fin (m - 1) × Bool)) : Soergel.BimoduleComplex ℚ (m - 1) :=
  (Soergel.rouquierCartan ℚ ((QuantumGroup.CartanDatum.typeA (m - 1)).rootRealization ℚ)
    (σ.map fun l => (l.1, !l.2))).shift (writhe σ) 0

/-- The marks of a closed braid with `L` crossings on `m` strands: a level, from `0` above the first
crossing to `L` below the last, and a position. They are ordered by the level first. -/
abbrev Mark (L m : ℕ) : Type := Fin (L + 1) ×ₗ Fin m

/-- The space of the cube of resolutions over the ring `A`. A resolution `ε` puts a wide edge in
place of the crossings `j` with `ε j = true` and two arcs in place of the others. To every
resolution belongs the exterior algebra over `A` on the marks, written by the coefficients at the
sets of marks. -/
abbrev Cube (L m : ℕ) (A : Type*) : Type _ := (Fin L → Bool) → Finset (Mark L m) → A

variable {L m : ℕ} (p : Fin L → Fin (m - 1)) (b : Fin L → Bool)

section Cube

variable {A : Type*} [CommRing A] (a : A) (x : Mark L m → A)

/-- The Koszul pair of the piece of the resolution `ε` that ends at the mark `r`. An arc that runs
from the mark `y` to the mark `x` has the pair `(a; x - y)`; the arcs that end at level `0` close
the braid. A crossing with the marks `x₁`, `x₂` below it (left, right) and `x₃`, `x₄` above it
(right, left) has two pairs: `(a; x₁ + x₂ - x₃ - x₄)`, and `(0; x₂ - x₃)` for two arcs or
`(0; (x₄ - x₂) (x₂ - x₃))` for a wide edge. -/
def koszulPair (ε : Fin L → Bool) (r : Mark L m) : A × A :=
  let s := (ofLex r).2
  Fin.cases (motive := fun _ => A × A)
    (a, x (toLex (0, s)) - x (toLex (Fin.last L, s)))
    (fun j =>
      let x₁ := x (toLex (j.succ, leftPos (p j)))
      let x₂ := x (toLex (j.succ, rightPos (p j)))
      let x₃ := x (toLex (j.castSucc, rightPos (p j)))
      let x₄ := x (toLex (j.castSucc, leftPos (p j)))
      if s = leftPos (p j) then (a, x₁ + x₂ - x₃ - x₄)
      else if s = rightPos (p j) then (0, if ε j then (x₄ - x₂) * (x₂ - x₃) else x₂ - x₃)
      else (a, x (toLex (j.succ, s)) - x (toLex (j.castSucc, s))))
    (ofLex r).1

/-- The differential of the matrix factorizations of the resolutions: the exterior multiplication
by the first entries of the Koszul pairs plus the contraction with the second entries. -/
def factorizationDiff : Cube L m A →ₗ[A] Cube L m A :=
  LinearMap.pi fun ε =>
    (wedge (fun r => (koszulPair p a x ε r).1) + contract fun r => (koszulPair p a x ε r).2) ∘ₗ
      LinearMap.proj ε

/-- The differential between the resolutions: the signed sum, over the crossings `j`, of the maps
between the two resolutions of `j`. The map goes from two arcs to a wide edge at a generator and the
other way at an inverse. On the coefficients at the sets that contain the mark below the crossing on
its right, the first map is the identity and the second multiplies by `x₄ - x₂`; on the others it is
the other way round. -/
def cubeDiff : Cube L m A →ₗ[A] Cube L m A where
  toFun u ε I := ∑ j, if ε j = b j then
      (-1) ^ (Finset.univ.filter fun l => l < j ∧ ε l).card *
        (if decide (toLex (j.succ, rightPos (p j)) ∈ I) = b j then 1
          else x (toLex (j.castSucc, leftPos (p j))) - x (toLex (j.succ, rightPos (p j)))) *
        u (Function.update ε j (!b j)) I
    else 0
  map_add' u v := by
    ext ε I
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
  map_smul' c u := by
    ext ε I
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by split_ifs <;> ring

end Cube

/-- The polynomial ring over `ℚ` in the variable `a`, of index `none`, and the variables of the
marks. -/
abbrev MarkRing (L m : ℕ) : Type := MvPolynomial (Option (Mark L m)) ℚ

/-- The ring generated by `a` and the differences of the variables of the marks. -/
def differenceRing (L m : ℕ) : Subalgebra ℚ (MarkRing L m) :=
  Algebra.adjoin ℚ (insert (X none)
    (Set.range fun r : Mark L m × Mark L m => X (some r.1) - X (some r.2)))

/-- The third degree of a resolution: a wide edge counts `0`, two arcs count `-1` at a generator
and `1` at an inverse. -/
def resolutionDegree (ε : Fin L → Bool) : ℤ :=
  ∑ j, if ε j then 0 else if b j then -1 else 1

/-- What the crossings add to the second degree of the coefficient at the resolution `ε` and the set
`I`: two arcs count `2` at a generator, both resolutions count `-2` at an inverse, and a wide edge
counts two more if its second Koszul pair is used. -/
def degreeShift (ε : Fin L → Bool) (I : Finset (Mark L m)) : ℤ :=
  ∑ j, ((if b j then if ε j then 0 else 2 else -2) +
    if ε j ∧ toLex (j.succ, rightPos (p j)) ∈ I then 2 else 0)

/-- The elements of tridegree `(i, j, k)` of the cube of resolutions whose coefficients lie in the
ring `S`. The variable `a` has bidegree `(2, 0)`, the variables of the marks have bidegree `(0, 2)`,
and every exterior generator adds `(-1, 1)`. -/
def piece (S : Subalgebra ℚ (MarkRing L m)) (i j k : ℤ) : Submodule ℚ (Cube L m (MarkRing L m)) :=
  Submodule.pi Set.univ fun ε => Submodule.pi Set.univ fun I =>
    if resolutionDegree b ε = k then
      Subalgebra.toSubmodule S ⊓ weightedHomogeneousSubmodule ℚ
        (fun v => v.elim ((2, 0) : ℤ × ℤ) fun _ => (0, 2))
        (i + I.card, j - I.card - degreeShift p b ε I)
    else ⊥

/-- The differential of the matrix factorizations over the polynomial ring. -/
def dFactorization : Cube L m (MarkRing L m) →ₗ[ℚ] Cube L m (MarkRing L m) :=
  (factorizationDiff p (X none) fun r => X (some r)).restrictScalars ℚ

/-- The differential between the resolutions over the polynomial ring. -/
def dCube : Cube L m (MarkRing L m) →ₗ[ℚ] Cube L m (MarkRing L m) :=
  (cubeDiff p b fun r => X (some r)).restrictScalars ℚ

/-- The cocycles of the matrix factorizations in tridegree `(i, j, k)` whose classes are killed by
the differential between the resolutions. -/
def cycles (S : Subalgebra ℚ (MarkRing L m)) (i j k : ℤ) :
    Submodule ℚ (Cube L m (MarkRing L m)) :=
  piece p b S i j k ⊓ LinearMap.ker (dFactorization p) ⊓
    ((piece p b S (i - 1) (j - 1) (k + 1)).map (dFactorization p)).comap (dCube p b)

/-- The sums, in tridegree `(i, j, k)`, of a coboundary of the matrix factorizations and the image
of a cocycle under the differential between the resolutions. -/
def boundaries (S : Subalgebra ℚ (MarkRing L m)) (i j k : ℤ) :
    Submodule ℚ (Cube L m (MarkRing L m)) :=
  (piece p b S (i - 1) (j - 1) k).map (dFactorization p) ⊔
    (piece p b S i j (k - 1) ⊓ LinearMap.ker (dFactorization p)).map (dCube p b)

/-- The part of tridegree `(i, j, k)` of the cohomology, under the differential between the
resolutions, of the cohomology of the matrix factorizations over the ring `S`. -/
def homology (S : Subalgebra ℚ (MarkRing L m)) (i j k : ℤ) : ModuleCat ℚ :=
  ModuleCat.of ℚ (↥(cycles p b S i j k) ⧸ (boundaries p b S i j k).submoduleOf (cycles p b S i j k))

/-- The part of tridegree `(i, j, k)` of the reduced homology `H̄(σ)` that Khovanov and Rozansky
attach to a braid word `σ` on `m` strands. Every crossing of the closed braid of `σ` is resolved by
two arcs or by a wide edge. A resolution has a matrix factorization, the tensor product of those of
its arcs and wide edges, over the ring generated by the variable `a` and the differences of the
variables of the marks. Its potential is zero, and its cohomology is taken first. These cohomology
groups, for all the resolutions, form a complex, and its cohomology is taken next.

This is not Khovanov's `HHH(σ)`, the cohomology of the complex of Hochschild homologies of the terms
of the Rouquier complex, which is `Soergel.tripleHomology (rouquierComplex m σ)`. That the two are
isomorphic is his theorem.

See more: khovanov-triply-graded p.7
See more: khovanov-triply-graded p.8
See more: Khovanov, Rozansky, Matrix factorizations and link homology II (arXiv:math/0505056), Section 1
Convention: this is the reduced homology `H̄(σ)` of matrix factorizations, which p.7 recalls in the proof of Theorem 1, and not `HHH(σ)` of the same page, which is `Soergel.tripleHomology`; marks at every level between the letters; the second entry of a wide edge is `x₁ x₂ - x₃ x₄` up to a change of basis of the Koszul pairs; the three degrees are those of Khovanov and Rozansky, with the unknot in `(-1, 1, 0)`; a generator has two arcs in degree `-1`, moved by `{0, 2}`, and a wide edge in degree `0`, an inverse a wide edge in degree `0` and two arcs in degree `1`, both moved by `{0, -2}`. -/
def reducedHomology (m : ℕ) (σ : List (Fin (m - 1) × Bool)) (i j k : ℤ) : ModuleCat ℚ :=
  homology (fun j => (σ.get j).1) (fun j => (σ.get j).2) (differenceRing σ.length m) i j k

end

end FurtherTheorems.TriplyGraded
