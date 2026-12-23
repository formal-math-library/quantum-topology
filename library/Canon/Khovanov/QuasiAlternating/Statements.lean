/-
Khovanov homology of quasi-alternating and of alternating links: statements.
-/
import Canon.Diagram.Presents
import Canon.Khovanov.Homology
import Canon.Khovanov.Rasmussen
import Canon.Khovanov.Reduced
import Canon.Knot.Alternating
import Canon.Knot.LinkingNumber
import Canon.Knot.QuasiAlternating
import Canon.Knot.Signature
import Canon.Knot.SplitLink
import Canon.LinkPoly.Jones

/-!
# Khovanov homology of quasi-alternating and of alternating links

For a quasi-alternating link the reduced Khovanov homology over the integers is free and lies on
the diagonal fixed by the signature, so that the Jones polynomial and the signature determine it.
For a non-split alternating link the unreduced homology lies on two diagonals, and over the
rationals it is determined by the Jones polynomial, the signature and the linking numbers.

A link is a parametrized link of `ℝ³`, so that every orientation of a link is a link.  The groups
are those of the diagrams `(D, o)` of the link, and the marked point is any arc `p` of the
diagram.  The signature `Knot.IsSignature` is that of `A + Aᵀ`, negative for positive links.
-/

open scoped Manifold

namespace KhovanovB

/-- **Reduced Khovanov homology of a quasi-alternating link is torsion-free.**  For every
quasi-alternating link `L`, with any orientation, every diagram `(D, o)` of `L` and every marked
arc `p` of the diagram, each group of reduced Khovanov homology over the integers is a finitely
generated free abelian group.

Catalogue: qt-thm-w-reduced-integral-khovanov-homology-of-quasi-alte
First proved or stated (we believe): Manolescu, Ozsváth (2007), On the Khovanov and knot Floer homologies of quasi-alternating links. -/
theorem free_reducedHomology_of_isQuasiAlternating {n : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hL : L.IsQuasiAlternating)
    (D : Diagram.PD) (o : D.Orientation) (hD : D.IsDiagramOf o L) (p : D.Edge) (i j : ℤ) :
    Module.Free ℤ (reducedHomology ℤ D o p i j) ∧
      Module.Finite ℤ (reducedHomology ℤ D o p i j) :=
  sorry

/-- **Quasi-alternating links are thin.**  A quasi-alternating link `L`, with any orientation,
has a signature, and for every signature `s` of `L`, every diagram `(D, o)` of `L` and every
marked arc `p`, the reduced Khovanov homology over the integers is zero in every bidegree
`(i, j)` with `j - 2 i ≠ -s`.

Catalogue: qt-thm-w-quasi-alternating-links-are-sigma-thin-in-reduce
First proved or stated (we believe): Manolescu, Ozsváth (2007), On the Khovanov and knot Floer homologies of quasi-alternating links. -/
theorem sub_two_mul_eq_neg_signature_of_isQuasiAlternating {n : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hL : L.IsQuasiAlternating) :
    (∃ s, Knot.IsSignature L s) ∧
      ∀ s, Knot.IsSignature L s → ∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o L →
        ∀ (p : D.Edge) (i j : ℤ), Nontrivial (reducedHomology ℤ D o p i j) → j - 2 * i = -s :=
  sorry

/-- **The Jones polynomial and the signature determine the reduced homology of quasi-alternating
links.**  Let `L` and `L'` be quasi-alternating oriented links with diagrams `(D, o)` and
`(D', o')` that have the same Jones polynomial, and let `s` be a signature of both.  Then for
all marked arcs the reduced Khovanov homology groups over the integers of the two diagrams are
isomorphic in every bidegree.

Catalogue: qt-thm-w-jones-polynomial-and-signature-determine-reduced
First proved or stated (we believe): Manolescu, Ozsváth (2007), On the Khovanov and knot Floer homologies of quasi-alternating links. -/
theorem nonempty_reducedHomology_addEquiv_of_isQuasiAlternating {n n' : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n')
    (hL : L.IsQuasiAlternating) (hL' : L'.IsQuasiAlternating)
    (D : Diagram.PD) (o : D.Orientation) (hD : D.IsDiagramOf o L)
    (D' : Diagram.PD) (o' : D'.Orientation) (hD' : D'.IsDiagramOf o' L')
    (hV : LinkPoly.jones D o = LinkPoly.jones D' o')
    (s : ℤ) (hs : Knot.IsSignature L s) (hs' : Knot.IsSignature L' s)
    (p : D.Edge) (p' : D'.Edge) (i j : ℤ) :
    Nonempty (reducedHomology ℤ D o p i j ≃+ reducedHomology ℤ D' o' p' i j) :=
  sorry

/-- **Lee's theorem on alternating links.**  Write `σ = -s` for a signature `s` of a link, so
that the right-handed trefoil has `σ = 2`.

(a) A non-split alternating oriented link `L` with at least one component has a signature, and
for every signature `s` and every diagram `(D, o)` of `L` the Khovanov homology over the integers
is zero in every bidegree `(i, j)` in which `j - 2 i` is neither `-s - 1` nor `-s + 1`.

(b) Two non-split alternating oriented links with the same Jones polynomial and a common
signature have rational Khovanov homology of the same dimension in every bidegree, provided that
for each integer `c` they have as many sublinks whose linking number with the complementary
sublink is `c`, as Lee's degrees require.

(c) For an alternating knot Rasmussen's invariant is `σ = -s`, and the rational Poincaré polynomial
has Bar-Natan's form `q ^ σ * (q + q⁻¹) + (1 + t * q ^ 4) * Q` with `Q` nonnegative, so that it
fills both diagonals.

Catalogue: qt-thm-w-lee-s-theorem-khovanov-homology-of-non-split-alt
Convention: links are nonempty; (b) also assumes Lee's count of sublinks by lk with the rest (automatic for knots), as it is else false: σ₁²σ₂⁻¹σ₁²σ₂⁻³ and its mirror share σ = 0 and a palindromic V, but lk 1, 1, -2 against -1, -1, 2 puts their Lee classes, hence homology, in different degrees.
First proved or stated (we believe): Lee (2002), The support of the Khovanov's invariants for alternating knots [rational support]; Lee (2002), An endomorphism of the Khovanov invariant [pairing, determination over the rationals]; Asaeda, Przytycki (2004), Khovanov homology: torsion and thickness [integral support]. -/
theorem lee_nonSplit_alternating :
    (∀ (n : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n), 0 < n → ¬L.IsSplitLink →
      L.IsAlternating →
        (∃ s, Knot.IsSignature L s) ∧
          ∀ s, Knot.IsSignature L s → ∀ (D : Diagram.PD) (o : D.Orientation),
            D.IsDiagramOf o L → ∀ i j : ℤ, Nontrivial (homology ℤ D o i j) →
              j - 2 * i = -s - 1 ∨ j - 2 * i = -s + 1) ∧
      (∀ (n n' : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
        (L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n'), 0 < n → 0 < n' →
        ¬L.IsSplitLink → ¬L'.IsSplitLink → L.IsAlternating → L'.IsAlternating →
          ∀ (D : Diagram.PD) (o : D.Orientation) (D' : Diagram.PD) (o' : D'.Orientation),
            D.IsDiagramOf o L → D'.IsDiagramOf o' L' →
            LinkPoly.jones D o = LinkPoly.jones D' o' →
            ∀ s, Knot.IsSignature L s → Knot.IsSignature L' s →
            (∀ c : ℤ, Nat.card {S : Finset (Fin n) // ∑ a ∈ S, ∑ b ∈ Sᶜ, L.linkingNumber a b = c} =
              Nat.card {S : Finset (Fin n') // ∑ a ∈ S, ∑ b ∈ Sᶜ, L'.linkingNumber a b = c}) →
            ∀ i j : ℤ, Module.finrank ℚ (homology ℚ D o i j) =
              Module.finrank ℚ (homology ℚ D' o' i j)) ∧
      ∀ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1), K.IsAlternating →
        ∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o K →
          ∀ s, Knot.IsSignature K s → rasmussenS D o = -s ∧
            ∃ Q : ℤ → ℤ → ℕ, ∀ i j : ℤ, Module.finrank ℚ (homology ℚ D o i j) =
              (if i = 0 ∧ (j = -s - 1 ∨ j = -s + 1) then 1 else 0) + Q i j + Q (i - 1) (j - 4) :=
  sorry

end KhovanovB
