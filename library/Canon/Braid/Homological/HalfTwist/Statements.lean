import Canon.Braid.Homological.HalfTwist
import Canon.Braid.Homological.Representation
import Canon.LawrenceKrammer.Matrix
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The matrices of the homological Lawrence–Krammer representation

Bigelow's Theorem 4.1: the second homology of the covering space of the space of unordered pairs
of points of the disc with `n` punctures is a free module of rank `n (n - 1) / 2` over the ring
of Laurent polynomials in `q` and `t`, and over the field of fractions it has a basis on which
the half twists act by the matrices `LawrenceKrammer.genMatrix`.
-/

namespace Braid

/-- **The matrices of the Lawrence–Krammer representation** (Bigelow). Let `n ≥ 1`, let the
disc carry its `n` standard punctures, and let `Λ` be the ring of Laurent polynomials in `q` and
`t` with integer coefficients, here the group ring of `ℤ × ℤ` over `ℤ`, with `q` and `t` the
group elements `(1, 0)` and `(0, 1)`. Let `H` be the second homology of the covering space of
the space of unordered pairs of points of the punctured disc; it is a `Λ`-module on which the
braid group of the punctured disc acts by `Λ`-linear automorphisms. Then

* `H` is a free `Λ`-module of rank `n (n - 1) / 2`;
* over the field of fractions `K` of `Λ`, the vector space `K ⊗ H`, on which each braid acts
  by the extension of scalars of its automorphism of `H`, has a basis `v_{j,k}`, indexed by the
  pairs `(j, k)` with `j < k < n`, in which the half twist `σ i` exchanging the punctures `i`
  and `i + 1` has, for every `i`, the matrix `LawrenceKrammer.genMatrix q t n i`: its column
  `(j, k)` holds the coefficients of `σ i (v_{j,k})` given by the six cases of the formula.

Catalogue: qt-thm-lawrence-krammer-representation-matrix-formula
First proved or stated (we believe): Lawrence (1990), Homological representations of the Hecke algebra [matrices over ℂ]; Krammer (2000), The braid group B4 is linear [matrices, found independently]; Bigelow (2001), Braid groups are linear [action on homology over a field]. -/
theorem coverHomologyRep_halfTwist (n : ℕ) (hn : 0 < n) :
    Module.Free (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
        (coverHomology (standardPunctures n) 2) ∧
      Module.rank (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
        (coverHomology (standardPunctures n) 2) = (n.choose 2 : Cardinal) ∧
      ∃ v : Module.Basis {p : Fin n × Fin n // p.1 < p.2}
          (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))))
          (TensorProduct (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
            (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))))
            (coverHomology (standardPunctures n) 2)),
        ∀ i : Fin (n - 1),
          LinearMap.toMatrix v v
              (LinearMap.baseChange (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))))
                (coverHomologyRep (standardPunctures n) 2
                  (QuotientGroup.mk (halfTwist n i))).val) =
            LawrenceKrammer.genMatrix
              (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
                (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))))
                (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0))))
              (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
                (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))))
                (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1))))
              n i :=
  sorry

end Braid
