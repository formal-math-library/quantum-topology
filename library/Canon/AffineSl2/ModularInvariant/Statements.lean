import Canon.AffineSl2.ModularInvariant

/-!
# The modular invariants of affine `sl₂`

The list of Cappelli, Itzykson and Zuber: its members are modular invariants, and there are no
others.
-/

namespace AffineSl2

/-- **Type A.** At every positive level the identity matrix is a modular invariant, that of type
`A_{k+1}`.

Catalogue: qt-thm-w-a-series-diagonal-sl-2-modular-invariant
First proved or stated (we believe): Standard [no single first source]. -/
theorem isModularInvariant_one (k : ℕ) (hk : 1 ≤ k) :
    IsModularInvariant k (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) := sorry

/-- **Type D.** At every positive even level the matrix of type `D_{k/2+2}` is a modular invariant.

Catalogue: qt-thm-w-d-series-sl-2-modular-invariants-at-even-level
First proved or stated (we believe): Gepner, Witten (1986), String theory on group manifolds; Gepner (1987), On the spectrum of 2D conformal field theories. -/
theorem isModularInvariant_dSeriesMatrix (k : ℕ) (hk : 2 ≤ k) (heven : Even k) :
    IsModularInvariant k (dSeriesMatrix k) := sorry

/-- **Type E.** At the levels `10`, `16` and `28` the exceptional matrices are modular invariants,
and none of them is the identity or the matrix of type D of its level.

Catalogue: qt-thm-w-exceptional-e6-e7-e8-modular-invariants-of-sl-2
First proved or stated (we believe): Gepner (1987), On the spectrum of 2D conformal field theories [E6 and E7, also Kac, Zuber]; Cappelli, Itzykson, Zuber (1987), Modular invariant partition functions in two dimensions [E8]. -/
theorem isModularInvariant_exceptional :
    (IsModularInvariant 10 exceptionalE6 ∧ exceptionalE6 ≠ 1 ∧
        exceptionalE6 ≠ dSeriesMatrix 10) ∧
      (IsModularInvariant 16 exceptionalE7 ∧ exceptionalE7 ≠ 1 ∧
        exceptionalE7 ≠ dSeriesMatrix 16) ∧
      IsModularInvariant 28 exceptionalE8 ∧ exceptionalE8 ≠ 1 ∧
        exceptionalE8 ≠ dSeriesMatrix 28 := sorry

/-- **Completeness.** A modular invariant at positive level `k` is the identity, the matrix of type
`D_{k/2+2}` for even `k`, or the exceptional matrix of type `E₆`, `E₇` or `E₈` when `k` is `10`,
`16` or `28`.

Catalogue: qt-thm-w-completeness-of-the-cappelliitzyksonzuber-ade-li
First proved or stated (we believe): Cappelli, Itzykson, Zuber (1987), The A-D-E classification of minimal and A_1^(1) conformal invariant theories; Kato (1987), Classification of modular invariant partition functions in two dimensions; Gepner, Qiu (1987), Modular invariant partition functions for parafermionic field theories (the commutant step). -/
theorem isModularInvariant_classification (k : ℕ) (hk : 1 ≤ k)
    (Z : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (hZ : IsModularInvariant k Z) :
    Z = 1 ∨ (Even k ∧ Z = dSeriesMatrix k) ∨
      (∃ h : k = 10, Z = exceptionalE6.submatrix (Fin.cast (congrArg (· + 1) h))
        (Fin.cast (congrArg (· + 1) h))) ∨
      (∃ h : k = 16, Z = exceptionalE7.submatrix (Fin.cast (congrArg (· + 1) h))
        (Fin.cast (congrArg (· + 1) h))) ∨
      ∃ h : k = 28, Z = exceptionalE8.submatrix (Fin.cast (congrArg (· + 1) h))
        (Fin.cast (congrArg (· + 1) h)) := sorry

end AffineSl2
