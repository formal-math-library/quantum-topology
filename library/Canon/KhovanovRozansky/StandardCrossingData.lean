import Canon.KhovanovRozansky.Complex

/-!
# The standard crossing data of a marked diagram

Khovanov and Rozansky attach to a crossing `p` of a marked diagram the factorizations `C(Γ⁰)` and
`C(Γ¹)` of its two resolutions and the two maps `χ₀ : C(Γ⁰) → C(Γ¹)` and `χ₁ : C(Γ¹) → C(Γ⁰)`
of degree `1` between them, all written in the variables `x₁`, `x₂`, `x₃`, `x₄` of the marks
next to `p`: `x₁` and `x₂` on the strands that leave `p`, `x₃` and `x₄` on the strands that
enter it.  The ring of the crossing is the polynomial ring over `ℚ` in these marks; marks that
coincide, as on a kink, give one variable.

## Main definitions

* `MatrixFactorization.GradedFactorization.HomOfDegree`: the maps of a given degree between two
  graded factorizations.
* `KhovanovRozansky.chiZeroMap`, `KhovanovRozansky.chiOneMap`: the maps `χ₀` and `χ₁` of a
  crossing with given marks, as maps of degree `1`.
* `KhovanovRozansky.Marking.CrossingVar`: the marks next to a crossing of a marked diagram, and
  `KhovanovRozansky.Marking.crossingVar₁`, …, `KhovanovRozansky.Marking.crossingVar₄`: the four
  marks `x₁`, `x₂`, `x₃`, `x₄` among them.
* `KhovanovRozansky.standardCrossingData`: the data `(C(Γ⁰), C(Γ¹), χ₀, χ₁)` of a crossing of a
  marked diagram, over the polynomial ring in the marks next to the crossing.
-/

open MatrixFactorization

namespace MatrixFactorization.GradedFactorization

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}

/-- The maps of degree `k` from the graded factorization `M` to the graded factorization `N` of
the same potential: the linear maps `M⁰ ⊕ M¹ → N⁰ ⊕ N¹` that preserve the parity, raise the
degree by `k` and commute with the differentials.  For `k = 0` these are the homomorphisms. -/
def HomOfDegree (M N : GradedFactorization ι n w) (k : ℤ) : Type :=
  {f : M.carrier →ₗ[MvPolynomial ι ℚ] N.carrier //
    IsGradedMap M.basis M.parity M.deg N.basis N.parity N.deg f 0 k ∧ f ∘ₗ M.d = N.d ∘ₗ f}

end MatrixFactorization.GradedFactorization

namespace KhovanovRozansky

variable {ι : Type}

/-- The map `χ₀ : C(Γ⁰) → C(Γ¹)` of Khovanov and Rozansky preserves the parity and raises the
degree by `1`, for every value of its parameter. -/
theorem isGradedMap_chiZeroB (n : ℕ) (μ : ℤ) (i₁ i₂ i₃ i₄ : ι) :
    IsGradedMap (resolutionZero n i₁ i₂ i₃ i₄).basis (resolutionZero n i₁ i₂ i₃ i₄).parity
      (resolutionZero n i₁ i₂ i₃ i₄).deg (resolutionOne n i₁ i₂ i₃ i₄).basis
      (resolutionOne n i₁ i₂ i₃ i₄).parity (resolutionOne n i₁ i₂ i₃ i₄).deg
      (chiZeroB n μ i₁ i₂ i₃ i₄).1 0 1 := fun g h =>
  ⟨((chiZeroB n μ i₁ i₂ i₃ i₄).2.1 g h).1,
    (((chiZeroB n μ i₁ i₂ i₃ i₄).2.1 g h).2).congr (by
      show (resolutionZero n i₁ i₂ i₃ i₄).deg g + (1 - (n : ℤ)) + 0
          - ((resolutionOne n i₁ i₂ i₃ i₄).deg h + -(n : ℤ))
        = (resolutionZero n i₁ i₂ i₃ i₄).deg g + 1 - (resolutionOne n i₁ i₂ i₃ i₄).deg h
      ring)⟩

/-- The map `χ₁ : C(Γ¹) → C(Γ⁰)` of Khovanov and Rozansky preserves the parity and raises the
degree by `1`, for every value of its parameter. -/
theorem isGradedMap_chiOneB (n : ℕ) (l : ℤ) (i₁ i₂ i₃ i₄ : ι) :
    IsGradedMap (resolutionOne n i₁ i₂ i₃ i₄).basis (resolutionOne n i₁ i₂ i₃ i₄).parity
      (resolutionOne n i₁ i₂ i₃ i₄).deg (resolutionZero n i₁ i₂ i₃ i₄).basis
      (resolutionZero n i₁ i₂ i₃ i₄).parity (resolutionZero n i₁ i₂ i₃ i₄).deg
      (chiOneB n l i₁ i₂ i₃ i₄).1 0 1 := fun g h =>
  ⟨((chiOneB n l i₁ i₂ i₃ i₄).2.1 g h).1,
    (((chiOneB n l i₁ i₂ i₃ i₄).2.1 g h).2).congr (by
      show (resolutionOne n i₁ i₂ i₃ i₄).deg g + (n : ℤ) + 0
          - ((resolutionZero n i₁ i₂ i₃ i₄).deg h + ((n : ℤ) - 1))
        = (resolutionOne n i₁ i₂ i₃ i₄).deg g + 1 - (resolutionZero n i₁ i₂ i₃ i₄).deg h
      ring)⟩

/-- The map `χ₀ : C(Γ⁰) → C(Γ¹)` of a crossing whose marks are `i₁`, `i₂` on the strands that
leave it and `i₃`, `i₄` on the strands that enter it, taken with the parameter `μ = 0`, as a map
of degree `1`. -/
noncomputable def chiZeroMap (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    (resolutionZero n i₁ i₂ i₃ i₄).HomOfDegree (resolutionOne n i₁ i₂ i₃ i₄) 1 :=
  ⟨(chiZeroB n 0 i₁ i₂ i₃ i₄).1, isGradedMap_chiZeroB n 0 i₁ i₂ i₃ i₄,
    (chiZeroB n 0 i₁ i₂ i₃ i₄).2.2⟩

/-- The map `χ₁ : C(Γ¹) → C(Γ⁰)` of a crossing whose marks are `i₁`, `i₂` on the strands that
leave it and `i₃`, `i₄` on the strands that enter it, taken with the parameter `λ = 0`, as a map
of degree `1`. -/
noncomputable def chiOneMap (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    (resolutionOne n i₁ i₂ i₃ i₄).HomOfDegree (resolutionZero n i₁ i₂ i₃ i₄) 1 :=
  ⟨(chiOneB n 0 i₁ i₂ i₃ i₄).1, isGradedMap_chiOneB n 0 i₁ i₂ i₃ i₄,
    (chiOneB n 0 i₁ i₂ i₃ i₄).2.2⟩

variable {a b : ℕ}

/-- The marks next to the crossing `c` of a marked oriented diagram: the marks that are nearest
to `c` along one of the four strands at `c`.  There are at most four of them, and fewer when one
mark is nearest to `c` along two strands. -/
def Marking.CrossingVar {D : TangleB.PD a b} (m : Marking D) (o : D.Orientation)
    (c : D.Crossing) : Type :=
  {x : m.Mark o // x = (complex.crossingMarks D o m c).1 ∨ x = (complex.crossingMarks D o m c).2.1
    ∨ x = (complex.crossingMarks D o m c).2.2.1 ∨ x = (complex.crossingMarks D o m c).2.2.2}

/-- The mark `x₁` next to the crossing `c`, as a variable of the ring of the crossing: the mark
nearest to `c` on the first of the two strands that leave `c`, the upper left one when both
strands point upwards. -/
def Marking.crossingVar₁ {D : TangleB.PD a b} (m : Marking D) (o : D.Orientation)
    (c : D.Crossing) : m.CrossingVar o c :=
  ⟨(complex.crossingMarks D o m c).1, by simp⟩

/-- The mark `x₂` next to the crossing `c`, as a variable of the ring of the crossing: the mark
nearest to `c` on the second of the two strands that leave `c`, the upper right one when both
strands point upwards. -/
def Marking.crossingVar₂ {D : TangleB.PD a b} (m : Marking D) (o : D.Orientation)
    (c : D.Crossing) : m.CrossingVar o c :=
  ⟨(complex.crossingMarks D o m c).2.1, by simp⟩

/-- The mark `x₃` next to the crossing `c`, as a variable of the ring of the crossing: the mark
nearest to `c` on the strand that enters `c` at the end opposite to the strand of `x₁`, the lower
right one when both strands point upwards. -/
def Marking.crossingVar₃ {D : TangleB.PD a b} (m : Marking D) (o : D.Orientation)
    (c : D.Crossing) : m.CrossingVar o c :=
  ⟨(complex.crossingMarks D o m c).2.2.1, by simp⟩

/-- The mark `x₄` next to the crossing `c`, as a variable of the ring of the crossing: the mark
nearest to `c` on the strand that enters `c` at the end opposite to the strand of `x₂`, the lower
left one when both strands point upwards. -/
def Marking.crossingVar₄ {D : TangleB.PD a b} (m : Marking D) (o : D.Orientation)
    (c : D.Crossing) : m.CrossingVar o c :=
  ⟨(complex.crossingMarks D o m c).2.2.2, by simp⟩

/-- The standard crossing data of a marked oriented diagram `D` at its crossing `c`.  Let `x₁`,
`x₂`, `x₃`, `x₄` be the marks nearest to `c` along its four strands, `x₁` and `x₂` on the
strands that leave `c`, `x₃` and `x₄` on the strands that enter it; they need not be different.
Over the polynomial ring `R` over `ℚ` in these marks, one variable of degree `2` for each
different mark, and for the potential `w_t = x₁ⁿ⁺¹ + x₂ⁿ⁺¹ - x₃ⁿ⁺¹ - x₄ⁿ⁺¹`, the data are the
quadruple `(C(Γ⁰), C(Γ¹), χ₀, χ₁)` of

* the graded factorization `C(Γ⁰) = L¹₄ ⊗ L²₃` of the oriented resolution of `c`, with one arc
  from the mark `x₄` to `x₁` and one from `x₃` to `x₂`;
* the graded factorization `C(Γ¹)` of the resolution with a wide edge, which is the factorization
  of the wide edge in the variables `x₁`, `x₂`, `x₃`, `x₄`;
* the maps `χ₀ : C(Γ⁰) → C(Γ¹)` and `χ₁ : C(Γ¹) → C(Γ⁰)` of Khovanov and Rozansky, as maps of
  degree `1` that commute with the differentials.

See more: khovanov-rozansky-matrix-factorizations-i p.81
See more: khovanov-rozansky-matrix-factorizations-i p.9
See more: khovanov-rozansky-matrix-factorizations-i p.8
See more: khovanov-rozansky-matrix-factorizations-i p.81
See more: khovanov-rozansky-matrix-factorizations-i p.9
Convention: the diagram is a code of a tangle diagram with a direction of its strands, a link diagram being one without end points, and end points count as marks; `χ₀` and `χ₁` are the maps with the parameters `μ = 0` and `λ = 0` of the source, other values giving homotopic maps; `n = 0` is allowed. -/
noncomputable def standardCrossingData (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation)
    (m : Marking D) (c : D.Crossing) :
    Σ M N : GradedFactorization (m.CrossingVar o c) n
        (crossingPotential n (m.crossingVar₁ o c) (m.crossingVar₂ o c) (m.crossingVar₃ o c)
          (m.crossingVar₄ o c)),
      M.HomOfDegree N 1 × N.HomOfDegree M 1 :=
  ⟨resolutionZero n (m.crossingVar₁ o c) (m.crossingVar₂ o c) (m.crossingVar₃ o c)
      (m.crossingVar₄ o c),
    resolutionOne n (m.crossingVar₁ o c) (m.crossingVar₂ o c) (m.crossingVar₃ o c)
      (m.crossingVar₄ o c),
    chiZeroMap n (m.crossingVar₁ o c) (m.crossingVar₂ o c) (m.crossingVar₃ o c)
      (m.crossingVar₄ o c),
    chiOneMap n (m.crossingVar₁ o c) (m.crossingVar₂ o c) (m.crossingVar₃ o c)
      (m.crossingVar₄ o c)⟩

end KhovanovRozansky
