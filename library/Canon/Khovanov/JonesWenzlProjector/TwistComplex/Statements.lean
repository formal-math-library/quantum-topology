/-
Statement: the complexes of the powers of the full twist converge to a categorified Jones–Wenzl
projector.
-/
import Canon.Khovanov.JonesWenzlProjector.TwistComplex
import Canon.Khovanov.JonesWenzlProjector.UniversalProjector
import Canon.FurtherTheorems.SequenceLimit

/-!
# The infinite twist is the categorified Jones–Wenzl projector

The complexes are over Bar-Natan's category of crossingless `(n, n)`-tangles with integer
coefficients; their differentials raise the degree.
-/

open CategoryTheory FurtherTheorems.SequenceLimit

namespace BarNatan

/-- **Rozansky's torus-braid limit is the categorified Jones–Wenzl projector.**  Let `n ≥ 1` and
let `C_k` be the normalised complex of the `k`-th power of the full twist on `n` strands; its one
summand of the identity tangle, the resolution of all crossings into vertical strands, has
bidegree `(0, 0)`, and every `C_k` is zero in positive degrees.  The `C_k` converge: there are
chain maps `C_0 ⟶ C_1 ⟶ C_2 ⟶ ⋯`, isomorphisms on the identity tangle in degree `0`, the cone of
`C_k ⟶ C_{k+1}` having homological order at least `2 k (n - 1) + 1`, and a complex `P`, bounded
above, that is the limit of this sequence.  So the `C_k` map to `P`, compatibly up to homotopy, and
for every `m` and all large `k` the cone of `C_k ⟶ P` is homotopy equivalent to a complex that is
zero in all degrees from `m` on; every other limit is homotopy equivalent to `P`.  This `P` is a
categorified Jones–Wenzl projector, the unshifted identity being its only summand in degree `0` and
the summands in negative degrees turning back, which turnbacks stacked above or below make
contractible, and `P ⊗ P` is homotopy equivalent to `P`.

Catalogue: qt-thm-w-rozansky-s-torus-braid-limit-is-the-categorified

First proved or stated (we believe): Rozansky (2014), An infinite torus braid yields a categorified Jones–Wenzl projector.
See more: rozansky-infinite-torus-braid p.8
Convention: the text has the convergence and the projector; the maps between the `C_k`, the order of their cones, the uniqueness of the limit and `P ⊗ P ≃ P` are claims of the page. -/
theorem twistComplex_tendsto_projector (n : ℕ) (hn : 1 ≤ n) :
    (∀ k : ℕ, ∃! x : Σ p, ((twistComplex ℤ n k).X p).ι,
      IsIdentityTangle (((twistComplex ℤ n k).X x.1).X x.2)) ∧
    (∀ (k : ℕ) (x : Σ p, ((twistComplex ℤ n k).X p).ι),
      IsIdentityTangle (((twistComplex ℤ n k).X x.1).X x.2) →
        x.1 = 0 ∧ (((twistComplex ℤ n k).X x.1).X x.2).shift = 0) ∧
    (∀ (k : ℕ) (p : ℤ), 0 < p → Limits.IsZero ((twistComplex ℤ n k).X p)) ∧
    ∃ (f : ∀ k : ℕ, twistComplex ℤ n k ⟶ twistComplex ℤ n (k + 1 : ℕ))
      (P : CochainComplex (Mat_ (ShiftedDotted ℤ (n + n))) ℤ) (hP : boundedAbove P),
      (∀ k, IsIso ((f k).f 0) ∧ ((2 * k * (n - 1) + 1 : ℤ) : WithBot (WithTop ℤ)) ≤
        homologicalOrder (CochainComplex.mappingCone (f k))) ∧
      IsSequenceLimit (fun k : ℕ => twistComplex ℤ n k) f P ∧
      (∀ L, IsSequenceLimit (fun k : ℕ => twistComplex ℤ n k) f L →
        Nonempty (HomotopyEquiv L P)) ∧
      IsCategorifiedProjector (Or.inl rfl) P ∧ Subsingleton (P.X 0).ι ∧
      Nonempty (HomotopyEquiv (stackComplex (Or.inl rfl) P P hP hP) P) ∧
      ∀ (i : ℕ) (h : i + 1 < n),
        IsContractibleComplex
            (stackComplex (Or.inl rfl) (turnbackComplex ℤ _ i h) P
              (boundedAbove_turnbackComplex _ i h) hP) ∧
          IsContractibleComplex
            (stackComplex (Or.inl rfl) P (turnbackComplex ℤ _ i h) hP
              (boundedAbove_turnbackComplex _ i h)) :=
  sorry

end BarNatan
