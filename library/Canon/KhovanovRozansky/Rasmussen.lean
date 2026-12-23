import Canon.Homology.PageInftyModule
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Prod.Lex
import Mathlib.Order.Fin.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Canon.KhovanovRozansky.Potential
import Canon.Homology.SpectralSequence

/-!
# Rasmussen's filtered complex of a closed braid and its spectral sequence

For a braid word `w` on `m` strands and an integer `n`, Rasmussen refines the matrix
factorization that Khovanov and Rozansky attach to the closed braid of `w`: each resolution of
the diagram is a Koszul factorization whose two halves are kept apart as two differentials `d₊`
and `d₋`, and the maps between resolutions give a third differential `d_v`. The homology `H⁺`
of `d₊` carries the differential induced by `d_v + d₋` and three gradings; filtered by one of
them it gives a spectral sequence from the triply graded homology to the `sl(n)` homology.

The closed braid is marked at the levels `0, …, w.length` between its letters, at each of the
`m` positions; level `0` is the top, the strands run down, and the closing arc of position `s`
runs from the mark at the last level to the mark at level `0`. The pieces of the diagram, and
the Koszul pairs, are named by the mark at which they end. The cube of resolutions and its
three differentials are written over any commutative ring with chosen values of the marks; the
complex itself uses the polynomial ring over `ℚ` on the marks.

## Main definitions

* `KhovanovRozansky.Rasmussen.homologyPlus`: the homology `H⁺` of `d₊`.
* `KhovanovRozansky.Rasmussen.differential`: the differential induced on it by `d_v + d₋`.
* `KhovanovRozansky.Rasmussen.IsInducedDifferential`: the property of an endomorphism of `H⁺`
  that it is induced by `d_v + d₋`; the differential is the only endomorphism that has it.
* `KhovanovRozansky.Rasmussen.filtration`: the filtration of each bigraded piece.
* `KhovanovRozansky.Rasmussen.page`, `KhovanovRozansky.Rasmussen.pageInfty`: the bigraded
  terms of the spectral sequence.
* `KhovanovRozansky.Rasmussen.homology`: the bigraded homology of the complex.
-/

namespace KhovanovRozansky
namespace Rasmussen

section Koszul

variable {ι : Type*} [LinearOrder ι] {A : Type*} [CommRing A]

/-- The sign `(-1)^c`, where `c` is the number of elements of `I` that precede `r`. -/
def koszulSign (r : ι) (I : Finset ι) : A :=
  (-1) ^ (I.filter (· < r)).card

/-- Exterior multiplication by the vector `a` on the exterior algebra of the free module with
the ordered basis `ι`, written on coefficients: the coefficient of the product at a set `I` is
the sum over `r` in `I` of `a r` times the coefficient at `I` without `r`, with the sign of the
position of `r` in `I`. -/
def wedge (a : ι → A) : (Finset ι → A) →ₗ[A] (Finset ι → A) :=
  LinearMap.pi fun I => ∑ r ∈ I, (koszulSign r I * a r) • LinearMap.proj (I.erase r)

/-- Contraction with the covector `b` on the exterior algebra of the free module with the
ordered basis `ι`, written on coefficients: the coefficient of the contraction at a set `I` is
the sum over `r` outside `I` of `b r` times the coefficient at `I` with `r` added, with the sign
of the position of `r`. -/
def contract [Fintype ι] (b : ι → A) : (Finset ι → A) →ₗ[A] (Finset ι → A) :=
  LinearMap.pi fun I => ∑ r ∈ Iᶜ, (koszulSign r I * b r) • LinearMap.proj (insert r I)

end Koszul

section Rows

variable {A : Type*} [CommRing A]

/-- The Koszul pair `(π(x, y); x - y)` of an arc that runs from the mark `y` to the mark `x`. -/
def arcRow (n : ℕ) (x y : A) : A × A :=
  (arcPoly n x y, x - y)

/-- The first Koszul pair of a crossing with marks `x₁`, `x₂` below it (left, right) and `x₃`,
`x₄` above it (right, left): the pair `(u₁ + x₂ u₂; x₁ + x₂ - x₃ - x₄)`, the same for both
resolutions. -/
noncomputable def firstRow (n : ℕ) (x₁ x₂ x₃ x₄ : A) : A × A :=
  (wideEdgeU₁ n x₁ x₂ x₃ x₄ + x₂ * wideEdgeU₂ n x₁ x₂ x₃ x₄, x₁ + x₂ - x₃ - x₄)

/-- The second Koszul pair of a crossing: `(u₂ (x₄ - x₂); x₂ - x₃)` for the oriented resolution
(`e = false`) and `(u₂; (x₄ - x₂) (x₂ - x₃))` for the resolution with a wide edge
(`e = true`). -/
noncomputable def secondRow (n : ℕ) (e : Bool) (x₁ x₂ x₃ x₄ : A) : A × A :=
  if e then (wideEdgeU₂ n x₁ x₂ x₃ x₄, (x₄ - x₂) * (x₂ - x₃))
  else (wideEdgeU₂ n x₁ x₂ x₃ x₄ * (x₄ - x₂), x₂ - x₃)

end Rows

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The position on the left of the two strands that the letter `i` crosses. -/
def leftPos (i : Fin (m - 1)) : Fin m :=
  ⟨i.val, by have := i.isLt; omega⟩

/-- The position on the right of the two strands that the letter `i` crosses. -/
def rightPos (i : Fin (m - 1)) : Fin m :=
  ⟨i.val + 1, by have := i.isLt; omega⟩

/-- The marks of the closed braid of `w`: pairs of a level and a position, ordered by the level
first. -/
abbrev Mark : Type :=
  Fin (w.length + 1) ×ₗ Fin m

/-- The mark at the position `s` just above the `j`-th letter. -/
def above (j : Fin w.length) (s : Fin m) : Mark w :=
  toLex (j.castSucc, s)

/-- The mark at the position `s` just below the `j`-th letter. -/
def below (j : Fin w.length) (s : Fin m) : Mark w :=
  toLex (j.succ, s)

/-- The mark at which the second Koszul pair of the `j`-th crossing ends: the mark below the
crossing at its right position. -/
def secondMark (j : Fin w.length) : Mark w :=
  below w j (rightPos (w.get j).1)

section Cube

variable {A : Type*} [CommRing A] (x : Mark w → A)

/-- The Koszul pair `(a; b)` of the piece of the closed braid that ends at the mark `r`, in the
resolution `ε` of the crossings (`ε j = true`: a wide edge at the `j`-th letter), for the values
`x` of the marks. At level `0` the piece is a closing arc. Below the `j`-th letter it is the
first pair of the crossing at the left position of the letter, the second pair at the right
position, and an arc from the mark above at every other position. -/
noncomputable def rowPair (ε : Fin w.length → Bool) (r : Mark w) : A × A :=
  Fin.cases (motive := fun _ => A × A)
    (arcRow n (x (toLex (0, (ofLex r).2))) (x (toLex (Fin.last w.length, (ofLex r).2))))
    (fun j =>
      if (ofLex r).2 = leftPos (w.get j).1 then
        firstRow n (x (below w j (leftPos (w.get j).1))) (x (below w j (rightPos (w.get j).1)))
          (x (above w j (rightPos (w.get j).1))) (x (above w j (leftPos (w.get j).1)))
      else if (ofLex r).2 = rightPos (w.get j).1 then
        secondRow n (ε j) (x (below w j (leftPos (w.get j).1)))
          (x (below w j (rightPos (w.get j).1))) (x (above w j (rightPos (w.get j).1)))
          (x (above w j (leftPos (w.get j).1)))
      else arcRow n (x (below w j (ofLex r).2)) (x (above w j (ofLex r).2)))
    (ofLex r).1

variable (A) in
/-- The space of the cube of resolutions of the closed braid of `w` over the ring `A`: for
every resolution `ε` of the crossings, the exterior algebra on the marks over `A`, written by
its coefficients at the sets `I` of marks. -/
abbrev CubeSpace : Type _ :=
  (Fin w.length → Bool) → Finset (Mark w) → A

/-- The coefficient of an element of the cube of resolutions at the resolution `ε` and the set
`I`, as a linear map. -/
def coeff (ε : Fin w.length → Bool) (I : Finset (Mark w)) : CubeSpace w A →ₗ[A] A :=
  (LinearMap.proj I : (Finset (Mark w) → A) →ₗ[A] A) ∘ₗ
    (LinearMap.proj ε : CubeSpace w A →ₗ[A] (Finset (Mark w) → A))

/-- The differential `d₊` of the cube of resolutions: in every resolution, the contraction with
the second entries `b` of the Koszul pairs. It lowers the exterior degree by one. -/
noncomputable def dPlus : CubeSpace w A →ₗ[A] CubeSpace w A :=
  LinearMap.pi fun ε => (contract fun r => (rowPair n w x ε r).2) ∘ₗ LinearMap.proj ε

/-- The differential `d₋` of the cube of resolutions: in every resolution, the exterior
multiplication by the first entries `a` of the Koszul pairs. It raises the exterior degree by
one. -/
noncomputable def dMinus : CubeSpace w A →ₗ[A] CubeSpace w A :=
  LinearMap.pi fun ε => (wedge fun r => (rowPair n w x ε r).1) ∘ₗ LinearMap.proj ε

/-- The element `x₄ - x₂` of the `j`-th crossing: the value of the mark above it on the left
minus the value of the mark below it on the right. The two maps between the resolutions of the
crossing compose to the multiplication by it. -/
def chiFactor (j : Fin w.length) : A :=
  x (above w j (leftPos (w.get j).1)) - x (secondMark w j)

/-- The differential `d_v` of the cube of resolutions: the signed sum over the crossings `j` of
the maps between the two resolutions of `j`. The map of `j` goes from the wide edge to the
oriented resolution when the letter is a generator and the other way when it is an inverse. It
multiplies by `chiFactor w x j` the coefficients at the sets `I` that contain `secondMark w j`
in the first case, that do not contain it in the second case, and leaves the other coefficients
as they are. The sign is `(-1)^(c + e)`, with `c` the number of elements of `I` and `e` the
number of wide edges at the crossings before `j`. -/
def dVert : CubeSpace w A →ₗ[A] CubeSpace w A :=
  LinearMap.pi fun ε => LinearMap.pi fun I => ∑ j : Fin w.length,
    if ε j = !(w.get j).2 then
      ((-1) ^ (I.card + (Finset.univ.filter fun l : Fin w.length => l < j ∧ ε l = true).card) *
        (if decide (secondMark w j ∈ I) = (w.get j).2 then chiFactor w x j else 1)) •
        coeff w (Function.update ε j (w.get j).2) I
    else 0

end Cube

/-- The writhe of the closed braid of `w`: the number of letters that are generators minus the
number of letters that are inverses of generators. -/
def writhe : ℤ :=
  (w.countP fun a => a.2) - (w.countP fun a => !a.2)

/-- The homological degree of a resolution: a wide edge counts `-1` at a generator and `+1` at
the inverse of a generator. -/
def cubeDegree (ε : Fin w.length → Bool) : ℤ :=
  ∑ j : Fin w.length, if ε j then (if (w.get j).2 then -1 else 1) else 0

/-- The `q`-exponent of the generator of the cube of resolutions at the resolution `ε` and the
set `I`: twice the number of wide edges whose second mark lies in `I`, minus twice the number of
wide edges at inverses of generators, minus the writhe, plus the number of strands. -/
def qShift (ε : Fin w.length → Bool) (I : Finset (Mark w)) : ℤ :=
  2 * ((Finset.univ.filter fun j : Fin w.length => ε j = true ∧ secondMark w j ∈ I).card : ℤ)
    - 2 * ((Finset.univ.filter fun j : Fin w.length => ε j = true ∧ (w.get j).2 = false).card : ℤ)
    - writhe w + m

/-- The elements of the cube of resolutions over the polynomial ring on the marks that have
homological degree `i`, quantum degree `j` and filtration degree at least `p`. The coefficient
at the resolution `ε` and the set `I`, with `c` elements, has `a`-exponent `writhe w + m - 2 c`,
filtration degree minus that, homological degree `cubeDegree w ε + c - m`, and when it is a
polynomial of degree `d` (every variable of degree two) its `q`-exponent is `d + qShift w ε I`
and its quantum degree is the `q`-exponent plus `n` times the `a`-exponent. -/
noncomputable def cubePiece (i j p : ℤ) :
    Submodule ℚ (CubeSpace w (MvPolynomial (Mark w) ℚ)) :=
  ⨅ ε : Fin w.length → Bool, ⨅ I : Finset (Mark w),
    Submodule.comap ((coeff w ε I).restrictScalars ℚ)
      (if cubeDegree w ε + I.card - m = i ∧ p ≤ 2 * (I.card : ℤ) - writhe w - m then
        MvPolynomial.weightedHomogeneousSubmodule ℚ (fun _ => (2 : ℤ))
          (j - n * (writhe w + m - 2 * (I.card : ℤ)) - qShift w ε I)
      else ⊥)

/-- The differential `d₊` of the cube of resolutions over the polynomial ring on the marks, the
marks taking as values their variables, as a map of rational vector spaces. -/
noncomputable def dPlusPoly : CubeSpace w (MvPolynomial (Mark w) ℚ) →ₗ[ℚ]
    CubeSpace w (MvPolynomial (Mark w) ℚ) :=
  (dPlus n w MvPolynomial.X).restrictScalars ℚ

/-- The sum `d₋ + d_v` on the cube of resolutions over the polynomial ring on the marks, the
marks taking as values their variables, as a map of rational vector spaces. -/
noncomputable def dTotalPoly : CubeSpace w (MvPolynomial (Mark w) ℚ) →ₗ[ℚ]
    CubeSpace w (MvPolynomial (Mark w) ℚ) :=
  (dMinus n w MvPolynomial.X + dVert w MvPolynomial.X).restrictScalars ℚ

noncomputable section

variable (k i j : ℤ)

/-- The homology `H⁺(D)` of the differential `d₊` on the cube of resolutions of the closed
braid `D` of the word `w`, as a rational vector space: the kernel of `d₊` modulo its image. It
is the underlying space of Rasmussen's complex `C(n, D)`.

See more: Rasmussen, Some differentials on Khovanov-Rozansky homology (arXiv:math/0607544), Section 2
Convention: the braid is marked at every level between its letters; `firstRow`, `secondRow` are a change of basis of the Koszul pairs of Khovanov and Rozansky; a letter `(i, true)` is a generator, positive in the usual sense, which they call negative: its map goes from the wide edge to the oriented resolution. -/
def homologyPlus : ModuleCat ℚ :=
  ModuleCat.of ℚ (↥(LinearMap.ker (dPlusPoly n w)) ⧸
    (LinearMap.range (dPlusPoly n w)).submoduleOf (LinearMap.ker (dPlusPoly n w)))

/-- The differential of Rasmussen's complex `C(n, D)`: the endomorphism of `H⁺(D)` induced by
`d₋ + d_v`. It is the only endomorphism with the property `IsInducedDifferential`.

See more: Rasmussen, Some differentials on Khovanov-Rozansky homology (arXiv:math/0607544), Section 5
Convention: the sum `d₋ + d_v` anticommutes with `d₊`, so it maps the kernel and the image of `d₊` into themselves; the induced map is formed under this condition, and the value is zero if the condition failed. -/
noncomputable def differential : homologyPlus n w →ₗ[ℚ] homologyPlus n w :=
  @dite _ ((∀ z ∈ LinearMap.ker (dPlusPoly n w), dTotalPoly n w z ∈ LinearMap.ker (dPlusPoly n w)) ∧
      ∀ z ∈ LinearMap.range (dPlusPoly n w), dTotalPoly n w z ∈ LinearMap.range (dPlusPoly n w))
    (Classical.propDecidable _)
    (fun h => Submodule.mapQ _ _ ((dTotalPoly n w).restrict h.1) (fun z hz => h.2 z hz))
    (fun _ => 0)

/-- An endomorphism `f` of `H⁺(D)` is induced by `d₋ + d_v` when, for every cycle `z` of `d₊`,
the element `(d₋ + d_v) z` is again a cycle of `d₊` and `f` maps the class of `z` to the class of
`(d₋ + d_v) z`. At most one endomorphism has this property, and one has it exactly when
`d₋ + d_v` maps the cycles of `d₊` to cycles and its boundaries to boundaries; it is then the
differential `d₋* + d_v*` of Rasmussen's complex `C(n, D)`.

See more: Rasmussen, Some differentials on Khovanov-Rozansky homology (arXiv:math/0607544), Section 5
Convention: the map induced by `d₋ + d_v`, in this order of the names and with no further sign; that `(d₋ + d_v) z` is a cycle of `d₊` is part of the property. -/
def IsInducedDifferential (f : homologyPlus n w →ₗ[ℚ] homologyPlus n w) : Prop :=
  ∀ z : ↥(LinearMap.ker (dPlusPoly n w)),
    ∃ h : dTotalPoly n w z ∈ LinearMap.ker (dPlusPoly n w),
      f (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨dTotalPoly n w z, h⟩

/-- The filtration of Rasmussen's complex `C(n, D)`: the classes in `H⁺(D)` of the cycles of
`d₊` of homological degree `i`, quantum degree `j` and filtration degree at least `p`. The
filtration degree is minus the `a`-exponent; `d_v` preserves it and `d₋` raises it by two.

See more: Rasmussen, Some differentials on Khovanov-Rozansky homology (arXiv:math/0607544), Section 5
Convention: decreasing filtration by minus the `a`-exponent `writhe w + m - 2 c` of exterior degree `c`; homological degree `cubeDegree + c - m`; quantum degree the `q`-exponent plus `n` times the `a`-exponent; the unknot has `a q^(2k+1)` and `a⁻¹ q^(2k+1)`. -/
noncomputable def filtration (i j p : ℤ) : Submodule ℚ (homologyPlus n w) :=
  ((cubePiece n w i j p).submoduleOf (LinearMap.ker (dPlusPoly n w))).map (Submodule.mkQ _)

/-- The page of index `k` of the spectral sequence of Rasmussen's filtered complex `C(n, D)` of
the closed braid `D` of `w`, in homological degree `i` and quantum degree `j`: the direct sum
over the filtration degrees `p` of the terms `E_k^p` of the spectral sequence of the filtered
complex at the bidegree `(i, j)`. The filtration degree of `filtration` is minus the
`a`-exponent, Rasmussen's horizontal grading in his doubled normalisation, and moves in steps of
two. So the pages agree in pairs: the pages `1` and `2` are both the homology of `d_v`, and the
page `2k - 1` is isomorphic to the page `2k` for every `k ≥ 1`; these two are the term that
Rasmussen, who filters in steps of one, calls `E_k`.

See more: Rasmussen, Some differentials on Khovanov-Rozansky homology (arXiv:math/0607544), Theorem 2
Convention: the filtration degree is minus the `a`-exponent, Rasmussen's doubled horizontal grading, in steps of two: the pages `2k - 1` and `2k` are isomorphic and are his `E_k`, so the page `2` is the homology of `d_v`; for `k ≤ 0` the formula gives the page `0`, the graded pieces. -/
def page (k i j : ℤ) : ModuleCat ℚ :=
  ModuleCat.of ℚ (DirectSum ℤ fun p =>
    FilteredComplex.page (differential n w) (differential n w)
      (filtration n w (i - 1) j) (filtration n w i j) (filtration n w (i + 1) j) k p)

/-- The limit term of Rasmussen's spectral sequence of the closed braid of `w`, in homological
degree `i` and quantum degree `j`: the direct sum over the filtration degrees `p` of the limit
terms of the spectral sequence of the filtered complex `C(n, D)` at the bidegree `(i, j)`.

See more: Rasmussen, Some differentials on Khovanov-Rozansky homology (arXiv:math/0607544), Theorem 2 -/
def pageInfty (i j : ℤ) : ModuleCat ℚ :=
  ModuleCat.of ℚ (DirectSum ℤ fun p =>
    FilteredComplex.pageInfty (differential n w) (differential n w)
      (filtration n w (i - 1) j) (filtration n w i j) (filtration n w (i + 1) j) p)

/-- The homology of Rasmussen's complex `C(n, D)` in homological degree `i` and quantum degree
`j`: the cycles of the differential in the piece of bidegree `(i, j)` modulo the image of the
piece of bidegree `(i - 1, j)`. The piece of a bidegree is the union of its filtration.

See more: Rasmussen, Some differentials on Khovanov-Rozansky homology (arXiv:math/0607544), Section 5 -/
def homology (i j : ℤ) : ModuleCat ℚ :=
  ModuleCat.of ℚ (↥((⨆ p : ℤ, filtration n w i j p) ⊓ LinearMap.ker (differential n w)) ⧸
    ((⨆ p : ℤ, filtration n w (i - 1) j p).map (differential n w)).submoduleOf
      ((⨆ p : ℤ, filtration n w i j p) ⊓ LinearMap.ker (differential n w)))

end

end Rasmussen
end KhovanovRozansky
