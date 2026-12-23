/-
Statement: the limit of the complexes of the full twists is idempotent.
-/
import Canon.Khovanov.JonesWenzlProjector.TwistComplex
import Canon.Khovanov.JonesWenzlProjector.UniversalProjector
import Canon.FurtherTheorems.SequenceLimit

/-!
# The limit of the torus braids

The complexes are over Bar-Natan's category of crossingless `(n, n)`-tangles with integer
coefficients; their differentials raise the degree.
-/

open CategoryTheory BarNatan FurtherTheorems.SequenceLimit

namespace FurtherTheorems.TwistLimit

/-- **The limit of the torus braids is idempotent.**  Let `C m` be the Khovanov–Bar-Natan complex of
`m` full twists on `n` strands, so shifted that its object in degree `0` is the unshifted identity
tangle.  There are special chain maps `f m : C m ⟶ C (m + 1)`: they carry the identity tangle in
degree `0` isomorphically to the identity tangle, and the cone of `f m` has homological order at
least `2 m (n - 1) + 1`.  For every sequence of such maps, `C 0 ⟶ C 1 ⟶ ⋯` has a limit `P` that is
bounded above, and every such limit is contractible when a cap is put on top of it or a cup below,
and idempotent for the composition of tangles: `P ⊗ P` is homotopy equivalent to `P`.

Catalogue: qt-thm-w-part-categorified-jones-wenzl-1
See more: rozansky-infinite-torus-braid p.8
Convention: quantum degrees are minus the source's; the connecting maps are any that are isomorphisms in degree `0` and meet the source's bound on the orders of their cones, as the source's special ones do. -/
theorem twistLimit_idempotent (n : ℕ) :
    (∃ f : ∀ m : ℕ, twistComplex ℤ n m ⟶ twistComplex ℤ n (m + 1 : ℕ), ∀ m, IsIso ((f m).f 0) ∧
      ((2 * m * (n - 1) + 1 : ℤ) : WithBot (WithTop ℤ)) ≤
        homologicalOrder (CochainComplex.mappingCone (f m))) ∧
    ∀ f : ∀ m : ℕ, twistComplex ℤ n m ⟶ twistComplex ℤ n (m + 1 : ℕ),
      (∀ m, IsIso ((f m).f 0) ∧ ((2 * m * (n - 1) + 1 : ℤ) : WithBot (WithTop ℤ)) ≤
        homologicalOrder (CochainComplex.mappingCone (f m))) →
      (∃ P, boundedAbove P ∧ IsSequenceLimit (fun m : ℕ => twistComplex ℤ n m) f P) ∧
      ∀ (P : CochainComplex (Mat_ (ShiftedDotted ℤ (n + n))) ℤ) (hP : boundedAbove P),
        IsSequenceLimit (fun m : ℕ => twistComplex ℤ n m) f P →
          IsContractibleUnderTurnbacks (Or.inl rfl) P hP ∧
          Nonempty (HomotopyEquiv (stackComplex (Or.inl rfl) P P hP hP) P) :=
  sorry

end FurtherTheorems.TwistLimit
