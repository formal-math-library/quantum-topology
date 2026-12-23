import Canon.BMW.Braid
import Canon.BMW.Tower
import Canon.Braid.ClosureDiagram
import Canon.Braid.ExponentSum
import Canon.LinkPoly.Kauffman

/-!
# The Markov trace on the Birman–Murakami–Wenzl algebras

Over every commutative ring with units `a` and `z` for which the value `δ` of a closed loop is
invertible, such as the field of rational functions in two indeterminates `a` and `z`, the
Birman–Murakami–Wenzl algebras form a tower of inclusions with conditional expectations, and the
tower carries exactly one family of linear forms that is normalised, compatible with the tower, a
trace, and has the Markov properties for the last crossing generator, its inverse and the last
cup–cap generator.  On the images of braids it computes Kauffman's two-variable polynomial of the
closure.
-/

/-- The conditional expectations and the Markov trace on the tower of Birman–Murakami–Wenzl
algebras, and the relation of the trace to the Kauffman polynomial.

Let `R` be a commutative ring, let `a` and `z` be units of `R`, and suppose that
`δ = (a + a⁻¹) / z - 1` is a unit of `R`.  This holds in the field of rational functions over `ℚ`
in two indeterminates `a` and `z`.  Then:

* the standard map from the algebra on `n` strands to the algebra on `n + 1` strands is injective;
* there are linear maps `ε n` from the algebra on `n + 1` strands to the algebra on `n` strands,
  and `tr n` from the algebra on `n + 1` strands to `R`, such that `e x e = δ ε(x) e` for `x` in
  the algebra on `n + 1` strands and the last cup–cap generator `e` on `n + 2` strands, `ε n` is a
  map of bimodules over the algebra on `n` strands and the identity on it, and `tr` takes the same
  value at `x` and at `ε(x)`;
* a family `tr'` of linear maps from the algebras on `n + 1` strands to `R` is equal to `tr` if and
  only if it has the following properties:
  `tr' 0 1 = 1`; `tr' (n + 1)` restricts to `tr' n` along the inclusion of the algebra on `n + 1`
  strands in the algebra on `n + 2` strands; `tr' n (x * y) = tr' n (y * x)`; for `x` in the
  algebra on `n + 1` strands, `tr' (n + 1)` takes the value `a δ⁻¹ tr' n x` at the product of `x`
  with the last crossing generator, `a⁻¹ δ⁻¹ tr' n x` at the product with its inverse, and
  `δ⁻¹ tr' n x` at the product with the last cup–cap generator;
* for every braid word `w` on `n + 1` strands, the writhe of its closure diagram, oriented along
  the braid, is the exponent sum of the braid of `w`;
* there is a function on link diagrams which is Kauffman's invariant of regular isotopy with
  parameters `a` and `z`, and the value of every such function on the closure diagram of every
  braid word `w` on `n + 1` strands is `δ ^ n` times the value of `tr n` at the image of the braid
  of `w`;
* there is a function on oriented link diagrams which is the Kauffman polynomial with parameters
  `a` and `z`, and the value of every such function on the closure diagram of `w`, oriented along
  the braid, is that number multiplied by `a` to the power minus the exponent sum.

Catalogue: qt-thm-existence-of-the-markov-trace-on-the-birman-wenzl-algebras
Convention: `tr n` is the trace on `n + 1` strands, so the family starts with one strand; a braid is given by a word in the generators and their inverses, and is closed as that word; the Kauffman polynomial is any function with Kauffman's defining properties: one exists, and the formulas hold for each.
First proved or stated (we believe): Birman, Wenzl (1989), Braids, link polynomials and a new algebra; Murakami (1987), The Kauffman polynomial of links and representation theory; Morton, Wassermann (1989), A basis for the Birman–Wenzl algebra [injectivity, conditional expectations over general rings]. -/
theorem BMWAlgebraB.existsUnique_markovTrace {R : Type*} [CommRing R] (a z δ : Rˣ)
    (hδ : (δ : R) = ((a : R) + (a⁻¹ : Rˣ)) * (z⁻¹ : Rˣ) - 1) :
    (∀ n : ℕ, Function.Injective (BMWAlgebraB.incl (R := R) a z (Nat.le_succ n))) ∧
    ∃ (ε : ∀ n : ℕ, BMWAlgebraB R a z (n + 1) →ₗ[R] BMWAlgebraB R a z n)
      (tr : ∀ n : ℕ, BMWAlgebraB R a z (n + 1) →ₗ[R] R),
      (∀ (n : ℕ) (x : BMWAlgebraB R a z (n + 1)),
        (BMWAlgebraB.e a z (Fin.last n) : BMWAlgebraB R a z (n + 1 + 1)) *
            BMWAlgebraB.incl a z (Nat.le_succ (n + 1)) x * BMWAlgebraB.e a z (Fin.last n) =
          (δ : R) • (BMWAlgebraB.incl a z (Nat.le_add_right n 2) (ε n x) *
            BMWAlgebraB.e a z (Fin.last n))) ∧
      (∀ (n : ℕ) (u v : BMWAlgebraB R a z n) (x : BMWAlgebraB R a z (n + 1)),
        ε n (BMWAlgebraB.incl a z (Nat.le_succ n) u * x *
          BMWAlgebraB.incl a z (Nat.le_succ n) v) = u * ε n x * v) ∧
      (∀ (n : ℕ) (u : BMWAlgebraB R a z n), ε n (BMWAlgebraB.incl a z (Nat.le_succ n) u) = u) ∧
      (∀ (n : ℕ) (x : BMWAlgebraB R a z (n + 1 + 1)), tr n (ε (n + 1) x) = tr (n + 1) x) ∧
      (∀ tr' : ∀ n : ℕ, BMWAlgebraB R a z (n + 1) →ₗ[R] R,
        (tr' 0 1 = 1 ∧
          (∀ (n : ℕ) (x : BMWAlgebraB R a z (n + 1)),
            tr' (n + 1) (BMWAlgebraB.incl a z (Nat.le_succ (n + 1)) x) = tr' n x) ∧
          (∀ (n : ℕ) (x y : BMWAlgebraB R a z (n + 1)), tr' n (x * y) = tr' n (y * x)) ∧
          (∀ (n : ℕ) (x : BMWAlgebraB R a z (n + 1)),
            tr' (n + 1) (BMWAlgebraB.incl a z (Nat.le_succ (n + 1)) x *
                (BMWAlgebraB.g a z (Fin.last n) : (BMWAlgebraB R a z (n + 1 + 1))ˣ)) =
              (a : R) * (δ⁻¹ : Rˣ) * tr' n x ∧
            tr' (n + 1) (BMWAlgebraB.incl a z (Nat.le_succ (n + 1)) x *
                ((BMWAlgebraB.g a z (Fin.last n))⁻¹ : (BMWAlgebraB R a z (n + 1 + 1))ˣ)) =
              (a⁻¹ : Rˣ) * (δ⁻¹ : Rˣ) * tr' n x) ∧
          (∀ (n : ℕ) (x : BMWAlgebraB R a z (n + 1)),
            tr' (n + 1) (BMWAlgebraB.incl a z (Nat.le_succ (n + 1)) x *
                (BMWAlgebraB.e a z (Fin.last n) : BMWAlgebraB R a z (n + 1 + 1))) =
              (δ⁻¹ : Rˣ) * tr' n x)) ↔ tr' = tr) ∧
      (∀ (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)),
        (Braid.closureDiagram w).writhe (Braid.closureOrientation w) =
          Multiplicative.toAdd (Braid.BraidGroup.exponentSum (n + 1)
            (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w)))) ∧
      (∃ Λ : Diagram.PD → R, LinkPoly.IsKauffmanLambda a (z : R) Λ) ∧
      (∀ Λ : Diagram.PD → R, LinkPoly.IsKauffmanLambda a (z : R) Λ →
        ∀ (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)),
          Λ (Braid.closureDiagram w) =
            (δ : R) ^ n * tr n (BMWAlgebraB.ofBraid a z (n + 1)
              (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w)) : (BMWAlgebraB R a z (n + 1))ˣ)) ∧
      (∃ F : (Σ D : Diagram.PD, D.Orientation) → R, LinkPoly.IsKauffmanF a (z : R) F) ∧
      ∀ F : (Σ D : Diagram.PD, D.Orientation) → R, LinkPoly.IsKauffmanF a (z : R) F →
        ∀ (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)),
          F ⟨Braid.closureDiagram w, Braid.closureOrientation w⟩ =
            (a ^ (-Multiplicative.toAdd (Braid.BraidGroup.exponentSum (n + 1)
              (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w)))) : Rˣ) * ((δ : R) ^ n *
              tr n (BMWAlgebraB.ofBraid a z (n + 1)
                (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w)) : (BMWAlgebraB R a z (n + 1))ˣ)) :=
  sorry
