/-
Tests for the standard crossing data of a marked diagram.
-/
import Canon.KhovanovRozansky.StandardCrossingData
import Canon.KhovanovRozansky.Complex.Sanity
import Canon.KhovanovRozansky.Resolution.Sanity
import Canon.Lemmas.KhovanovRozansky.ChiConstantTerm
import Canon.Lemmas.KhovanovRozansky.Moves.RenamePiece

/-!
# Tests for the standard crossing data of a marked diagram

The marks of a crossing.  The variables `x₁`, `x₂` are the marks next to the crossing on the
strands that leave it and `x₃`, `x₄` those on the strands that enter it, and the ring of the
crossing has no other variable.  For a crossing of two strands with no mark added the four marks
are the four end points, all different; for the diagram of the Hopf link with one mark on each
segment they are the four marks of the diagram; for a curl the marks `x₂` and `x₃` are one mark,
the ring has three variables and the potential is `x₁ⁿ⁺¹ - x₄ⁿ⁺¹`.

The two factorizations.  `C(Γ⁰)` is the tensor product `L¹₄ ⊗ L²₃` of the factorizations of the
arcs from `x₄` to `x₁` and from `x₃` to `x₂`, and `C(Γ¹)` is the factorization of the wide edge;
both are given with the matrices of their differentials and the degrees of their basis elements,
and for `n ≥ 2` they are not isomorphic up to homotopy.  The coefficients are polynomials in the
four marks next to the crossing, and for a crossing of two strands the entry `x₂ - x₃` of the
differential of `C(Γ⁰)` is the right top end point minus the right bottom end point.

The two maps.  `χ₀` and `χ₁` are given by their matrices, they are the differentials of the
complexes of a positive and of a negative crossing, they are not zero and for `n ≥ 2` not
null-homotopic, `χ₀` is not of degree `0`, their composites are homotopic to the multiplication by
`x₁ - x₃`, and other values of the parameters give homotopic maps.

The ring of all marks.  Renaming the variables of the ring of a crossing to the marks of the
whole diagram takes the complex built from the crossing data to the tensor factor of the crossing
in the complex of the diagram.

The components of the data `C = standardCrossingData n D o m c` are written `C.1` for `C(Γ⁰)`,
`C.2.1` for `C(Γ¹)`, `C.2.2.1` for `χ₀` and `C.2.2.2` for `χ₁`; the linear maps underlying `χ₀`
and `χ₁` are `C.2.2.1.1` and `C.2.2.2.1`.
-/

namespace KhovanovRozansky

open TangleB.PD.Example MatrixFactorization CategoryTheory MvPolynomial

namespace StandardCrossingDataSanity

variable {a b : ℕ}

/-! ### The marks of a crossing -/

/-- Property. At a crossing of an oriented diagram the strands are directed away from the
crossing at the two ends `(c, j)` and `(c, j + 1)`, for `j` the index `outIndex o c`, and towards
it at the two other ends. -/
theorem out_outIndex (D : TangleB.PD a b) (o : D.Orientation) (c : D.Crossing) :
    o.out (Sum.inl (c, outIndex o c)) = true ∧ o.out (Sum.inl (c, outIndex o c + 1)) = true
      ∧ o.out (Sum.inl (c, outIndex o c + 2)) = false
      ∧ o.out (Sum.inl (c, outIndex o c + 3)) = false := by
  have h2 : o.out (Sum.inl (c, 2)) = !o.out (Sum.inl (c, 0)) := o.out_opp (c, 0)
  have h3 : o.out (Sum.inl (c, 3)) = !o.out (Sum.inl (c, 1)) := o.out_opp (c, 1)
  unfold outIndex
  cases h0 : o.out (Sum.inl (c, 0)) <;> cases h1 : o.out (Sum.inl (c, 1)) <;>
    simp only [h0, h1, Bool.not_false, Bool.not_true] at h2 h3 <;>
    simp only [Bool.false_eq_true, if_false, if_true]
  · exact ⟨h2, h3, h0, h1⟩
  · exact ⟨h1, h2, h3, h0⟩
  · exact ⟨h3, h0, h1, h2⟩
  · exact ⟨h0, h1, h2, h3⟩

/-- Value. The variables `x₁`, `x₂` of the ring of a crossing are the marks next to the crossing
on the two strands that leave it, and `x₃`, `x₄` the marks next to it on the two strands that
enter it; the arc of the oriented resolution that ends at `x₁` starts at `x₄`, and `x₃` is at
the end of the crossing opposite to `x₁`, as `x₄` is at the end opposite to `x₂`. -/
theorem crossingVar_val (D : TangleB.PD a b) (o : D.Orientation) (m : Marking D)
    (c : D.Crossing) :
    (m.crossingVar₁ o c).1 = m.nearMark o (Sum.inl (c, outIndex o c + 1))
      ∧ (m.crossingVar₂ o c).1 = m.nearMark o (Sum.inl (c, outIndex o c))
      ∧ (m.crossingVar₃ o c).1 = m.nearMark o (Sum.inl (D.opp (c, outIndex o c + 1)))
      ∧ (m.crossingVar₄ o c).1 = m.nearMark o (Sum.inl (D.opp (c, outIndex o c))) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · show m.nearMark o (Sum.inl (c, outIndex o c + 3))
      = m.nearMark o (Sum.inl (c, outIndex o c + 1 + 2))
    rw [add_assoc]
    rfl
  · rfl

/-- Property. The ring of a crossing has no other variable than the four marks next to the
crossing. -/
theorem crossingVar_eq (D : TangleB.PD a b) (o : D.Orientation) (m : Marking D) (c : D.Crossing)
    (x : m.CrossingVar o c) :
    x = m.crossingVar₁ o c ∨ x = m.crossingVar₂ o c ∨ x = m.crossingVar₃ o c
      ∨ x = m.crossingVar₄ o c := by
  obtain ⟨x, h⟩ := x
  rcases h with h | h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))

/-- Example. A crossing of two strands directed upwards, with no mark added: the four marks next
to the crossing are the four end points of the diagram, `x₁`, `x₂` the left and right top end
points and `x₃`, `x₄` the right and left bottom end points. -/
theorem crossingVar_crossing (ov : Bool) :
    ((Marking.minimal (crossing ov)).crossingVar₁ (crossingOrient ov true) 0).1
        = (Marking.minimal _).boundaryMark _ (Sum.inr 0)
      ∧ ((Marking.minimal (crossing ov)).crossingVar₂ (crossingOrient ov true) 0).1
        = (Marking.minimal _).boundaryMark _ (Sum.inr 1)
      ∧ ((Marking.minimal (crossing ov)).crossingVar₃ (crossingOrient ov true) 0).1
        = (Marking.minimal _).boundaryMark _ (Sum.inl 1)
      ∧ ((Marking.minimal (crossing ov)).crossingVar₄ (crossingOrient ov true) 0).1
        = (Marking.minimal _).boundaryMark _ (Sum.inl 0) := by
  have h := complex.crossingMarks_crossing ov
  exact ⟨congrArg (·.1) h, congrArg (·.2.1) h, congrArg (·.2.2.1) h, congrArg (·.2.2.2) h⟩

/-- Example. For a crossing of two strands directed upwards, with no mark added, the four marks
next to the crossing are all different, so that the ring of the crossing is the polynomial ring
in four variables. -/
theorem nodup_crossingVar_crossing (ov : Bool) :
    [(Marking.minimal (crossing ov)).crossingVar₁ (crossingOrient ov true) 0,
      (Marking.minimal (crossing ov)).crossingVar₂ (crossingOrient ov true) 0,
      (Marking.minimal (crossing ov)).crossingVar₃ (crossingOrient ov true) 0,
      (Marking.minimal (crossing ov)).crossingVar₄ (crossingOrient ov true) 0].Nodup := by
  obtain ⟨h1, h2, h3, h4⟩ := crossingVar_crossing ov
  have key : ∀ (x y : (Marking.minimal (crossing ov)).CrossingVar (crossingOrient ov true) 0)
      (p q : Fin 2 ⊕ Fin 2), x.1 = (Marking.minimal _).boundaryMark _ p →
      y.1 = (Marking.minimal _).boundaryMark _ q → p ≠ q → x ≠ y := by
    intro x y p q hx hy hpq e
    rw [e, hy] at hx
    exact hpq (Sum.inl.inj hx).symm
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true]
  exact ⟨⟨key _ _ _ _ h1 h2 (by decide), key _ _ _ _ h1 h3 (by decide),
    key _ _ _ _ h1 h4 (by decide)⟩, ⟨key _ _ _ _ h2 h3 (by decide), key _ _ _ _ h2 h4 (by decide)⟩,
    key _ _ _ _ h3 h4 (by decide)⟩

/-- Example. The curl directed upwards, with the fewest marks: one mark is nearest to the crossing
along two strands, the strand that leaves the crossing at its upper right end and the strand
that enters it at its lower right end.  So `x₂ = x₃` in the ring of the crossing, the marks
`x₁`, `x₂`, `x₄` are different, and the ring of the crossing is a polynomial ring in three
variables. -/
theorem crossingVar_curl (ov : Bool) :
    (Marking.minimal (curl ov)).crossingVar₂ (curlUp ov) 0
        = (Marking.minimal (curl ov)).crossingVar₃ (curlUp ov) 0
      ∧ [(Marking.minimal (curl ov)).crossingVar₁ (curlUp ov) 0,
        (Marking.minimal (curl ov)).crossingVar₂ (curlUp ov) 0,
        (Marking.minimal (curl ov)).crossingVar₄ (curlUp ov) 0].Nodup := by
  have h := complex.crossingMarks_curl ov
  have h1 : ((Marking.minimal (curl ov)).crossingVar₁ (curlUp ov) 0).1
      = (Marking.minimal _).boundaryMark _ (Sum.inr 0) := congrArg (·.1) h
  have h2 : ((Marking.minimal (curl ov)).crossingVar₂ (curlUp ov) 0).1
      = (Marking.minimal _).arcMark (curlUp ov) ⟨Sum.inl (0, 1), rfl⟩ ⟨0, Nat.one_pos⟩ :=
    congrArg (·.2.1) h
  have h3 : ((Marking.minimal (curl ov)).crossingVar₃ (curlUp ov) 0).1
      = (Marking.minimal _).arcMark (curlUp ov) ⟨Sum.inl (0, 1), rfl⟩ ⟨0, Nat.one_pos⟩ :=
    congrArg (·.2.2.1) h
  have h4 : ((Marking.minimal (curl ov)).crossingVar₄ (curlUp ov) 0).1
      = (Marking.minimal _).boundaryMark _ (Sum.inl 0) := congrArg (·.2.2.2) h
  refine ⟨Subtype.ext (h2.trans h3.symm), ?_⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true]
  refine ⟨⟨fun e => ?_, fun e => ?_⟩, fun e => ?_⟩ <;> have e' := congrArg Subtype.val e
  · rw [h1, h2] at e'
    exact Sum.inl_ne_inr e'
  · rw [h1, h4] at e'
    exact absurd (Sum.inl.inj e') (by decide)
  · rw [h2, h4] at e'
    exact Sum.inr_ne_inl e'

set_option synthInstance.maxSize 8192 in
/-- Example. The diagram of the Hopf link with both components directed upwards and one mark on
each of its four segments, a marked diagram of an oriented link: the marks next to the first
crossing are four different marks, and the marks on the strands that leave one crossing are the
marks on the strands that enter the other. -/
theorem crossingVar_hopf :
    [(Marking.minimal hopf).crossingVar₁ hopfUp 0, (Marking.minimal hopf).crossingVar₂ hopfUp 0,
        (Marking.minimal hopf).crossingVar₃ hopfUp 0,
        (Marking.minimal hopf).crossingVar₄ hopfUp 0].Nodup
      ∧ ((Marking.minimal hopf).crossingVar₁ hopfUp 0).1
        = ((Marking.minimal hopf).crossingVar₄ hopfUp 1).1
      ∧ ((Marking.minimal hopf).crossingVar₂ hopfUp 0).1
        = ((Marking.minimal hopf).crossingVar₃ hopfUp 1).1
      ∧ ((Marking.minimal hopf).crossingVar₃ hopfUp 0).1
        = ((Marking.minimal hopf).crossingVar₂ hopfUp 1).1
      ∧ ((Marking.minimal hopf).crossingVar₄ hopfUp 0).1
        = ((Marking.minimal hopf).crossingVar₁ hopfUp 1).1 := by
  have h : complex.crossingMarks hopf hopfUp (Marking.minimal _) 0
        = ((Marking.minimal _).arcMark hopfUp ⟨Sum.inl (0, 2), rfl⟩ ⟨0, Nat.one_pos⟩,
          (Marking.minimal _).arcMark hopfUp ⟨Sum.inl (0, 1), rfl⟩ ⟨0, Nat.one_pos⟩,
          (Marking.minimal _).arcMark hopfUp ⟨Sum.inl (1, 1), rfl⟩ ⟨0, Nat.one_pos⟩,
          (Marking.minimal _).arcMark hopfUp ⟨Sum.inl (1, 2), rfl⟩ ⟨0, Nat.one_pos⟩)
      ∧ complex.crossingMarks hopf hopfUp (Marking.minimal _) 1
        = ((Marking.minimal _).arcMark hopfUp ⟨Sum.inl (1, 2), rfl⟩ ⟨0, Nat.one_pos⟩,
          (Marking.minimal _).arcMark hopfUp ⟨Sum.inl (1, 1), rfl⟩ ⟨0, Nat.one_pos⟩,
          (Marking.minimal _).arcMark hopfUp ⟨Sum.inl (0, 1), rfl⟩ ⟨0, Nat.one_pos⟩,
          (Marking.minimal _).arcMark hopfUp ⟨Sum.inl (0, 2), rfl⟩ ⟨0, Nat.one_pos⟩) := by
    decide
  have h1 : ((Marking.minimal hopf).crossingVar₁ hopfUp 0).1 = _ := congrArg (·.1) h.1
  have h2 : ((Marking.minimal hopf).crossingVar₂ hopfUp 0).1 = _ := congrArg (·.2.1) h.1
  have h3 : ((Marking.minimal hopf).crossingVar₃ hopfUp 0).1 = _ := congrArg (·.2.2.1) h.1
  have h4 : ((Marking.minimal hopf).crossingVar₄ hopfUp 0).1 = _ := congrArg (·.2.2.2) h.1
  have k1 : ((Marking.minimal hopf).crossingVar₁ hopfUp 1).1 = _ := congrArg (·.1) h.2
  have k2 : ((Marking.minimal hopf).crossingVar₂ hopfUp 1).1 = _ := congrArg (·.2.1) h.2
  have k3 : ((Marking.minimal hopf).crossingVar₃ hopfUp 1).1 = _ := congrArg (·.2.2.1) h.2
  have k4 : ((Marking.minimal hopf).crossingVar₄ hopfUp 1).1 = _ := congrArg (·.2.2.2) h.2
  refine ⟨?_, h1.trans k4.symm, h2.trans k3.symm, h3.trans k2.symm, h4.trans k1.symm⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true]
  refine ⟨⟨fun e => ?_, fun e => ?_, fun e => ?_⟩, ⟨fun e => ?_, fun e => ?_⟩, fun e => ?_⟩ <;>
    have e' := congrArg Subtype.val e
  · rw [h1, h2] at e'
    exact absurd e' (by decide)
  · rw [h1, h3] at e'
    exact absurd e' (by decide)
  · rw [h1, h4] at e'
    exact absurd e' (by decide)
  · rw [h2, h3] at e'
    exact absurd e' (by decide)
  · rw [h2, h4] at e'
    exact absurd e' (by decide)
  · rw [h3, h4] at e'
    exact absurd e' (by decide)

variable (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation) (m : Marking D) (c : D.Crossing)

/-- Value. The potential of the data of a crossing is `x₁ⁿ⁺¹ + x₂ⁿ⁺¹ - x₃ⁿ⁺¹ - x₄ⁿ⁺¹`. -/
theorem potential_eq :
    crossingPotential n (m.crossingVar₁ o c) (m.crossingVar₂ o c) (m.crossingVar₃ o c)
        (m.crossingVar₄ o c)
      = X (m.crossingVar₁ o c) ^ (n + 1) + X (m.crossingVar₂ o c) ^ (n + 1)
        - X (m.crossingVar₃ o c) ^ (n + 1) - X (m.crossingVar₄ o c) ^ (n + 1) :=
  rfl

/-- Example. For the curl directed upwards the potential of the data of the crossing is
`x₁ⁿ⁺¹ - x₄ⁿ⁺¹`: the terms of the mark that is nearest to the crossing along two strands
cancel. -/
theorem potential_curl (ov : Bool) :
    crossingPotential n ((Marking.minimal (curl ov)).crossingVar₁ (curlUp ov) 0)
        ((Marking.minimal (curl ov)).crossingVar₂ (curlUp ov) 0)
        ((Marking.minimal (curl ov)).crossingVar₃ (curlUp ov) 0)
        ((Marking.minimal (curl ov)).crossingVar₄ (curlUp ov) 0)
      = X ((Marking.minimal (curl ov)).crossingVar₁ (curlUp ov) 0) ^ (n + 1)
        - X ((Marking.minimal (curl ov)).crossingVar₄ (curlUp ov) 0) ^ (n + 1) := by
  rw [potential_eq, (crossingVar_curl ov).1]
  ring

/-! ### The two factorizations -/

/-- Value. The first factorization of the data of a crossing is `C(Γ⁰) = L¹₄ ⊗ L²₃`: the tensor
product of the factorizations of the arc from the mark `x₄` to `x₁` and of the arc from `x₃` to
`x₂`. -/
theorem nonempty_resZero_iso_tensor
    (h : (X (m.crossingVar₁ o c) ^ (n + 1) - X (m.crossingVar₄ o c) ^ (n + 1)
        + (X (m.crossingVar₂ o c) ^ (n + 1) - X (m.crossingVar₃ o c) ^ (n + 1)) :
        MvPolynomial (m.CrossingVar o c) ℚ)
      = crossingPotential n (m.crossingVar₁ o c) (m.crossingVar₂ o c) (m.crossingVar₃ o c)
        (m.crossingVar₄ o c)) :
    Nonempty ((standardCrossingData n D o m c).1
      ≅ ((arcFactorizationB n (m.crossingVar₁ o c) (m.crossingVar₄ o c)).tensor
        (arcFactorizationB n (m.crossingVar₂ o c) (m.crossingVar₃ o c))).ofEq h) :=
  nonempty_resolutionZero_iso_tensor n _ _ _ _ h

/-- Value. The second factorization of the data of a crossing is `C(Γ¹)`, the factorization of
the wide edge in the variables `x₁`, `x₂`, `x₃`, `x₄`. -/
theorem resOne_eq :
    (standardCrossingData n D o m c).2.1
      = resolutionOne n (m.crossingVar₁ o c) (m.crossingVar₂ o c) (m.crossingVar₃ o c)
        (m.crossingVar₄ o c) :=
  rfl

/-- Value. The factorization `C(Γ⁰)` of the data of a crossing has two even basis elements, of
degrees `0` and `2 - 2 n`, and two odd ones, both of degree `1 - n`. -/
theorem resZero_parity_deg :
    (standardCrossingData n D o m c).1.parity (Sum.inl 0) = 0
      ∧ (standardCrossingData n D o m c).1.deg (Sum.inl 0) = 0
      ∧ (standardCrossingData n D o m c).1.parity (Sum.inl 1) = 0
      ∧ (standardCrossingData n D o m c).1.deg (Sum.inl 1) = 2 - 2 * n
      ∧ (standardCrossingData n D o m c).1.parity (Sum.inr 0) = 1
      ∧ (standardCrossingData n D o m c).1.deg (Sum.inr 0) = 1 - n
      ∧ (standardCrossingData n D o m c).1.parity (Sum.inr 1) = 1
      ∧ (standardCrossingData n D o m c).1.deg (Sum.inr 1) = 1 - n :=
  resolutionZero_parity_deg n _ _ _ _

/-- Value. The factorization `C(Γ¹)` of the data of a crossing has two even basis elements, of
degrees `-1` and `3 - 2 n`, and two odd ones, of degrees `-n` and `2 - n`. -/
theorem resOne_parity_deg :
    (standardCrossingData n D o m c).2.1.parity (Sum.inl 0) = 0
      ∧ (standardCrossingData n D o m c).2.1.deg (Sum.inl 0) = -1
      ∧ (standardCrossingData n D o m c).2.1.parity (Sum.inl 1) = 0
      ∧ (standardCrossingData n D o m c).2.1.deg (Sum.inl 1) = 3 - 2 * n
      ∧ (standardCrossingData n D o m c).2.1.parity (Sum.inr 0) = 1
      ∧ (standardCrossingData n D o m c).2.1.deg (Sum.inr 0) = -n
      ∧ (standardCrossingData n D o m c).2.1.parity (Sum.inr 1) = 1
      ∧ (standardCrossingData n D o m c).2.1.deg (Sum.inr 1) = 2 - n :=
  resolutionOne_parity_deg n _ _ _ _

/-- Value. The differential of `C(Γ⁰)` on its basis: the columns of the matrices
`P₀ = (π₁₄, x₂ - x₃; π₂₃, x₄ - x₁)` and `P₁ = (x₁ - x₄, x₂ - x₃; π₂₃, -π₁₄)`, where
`π_{ij} = ∑ₖ xᵢᵏ xⱼⁿ⁻ᵏ`. -/
theorem resZero_d :
    let x₁ : MvPolynomial (m.CrossingVar o c) ℚ := X (m.crossingVar₁ o c)
    let x₂ : MvPolynomial (m.CrossingVar o c) ℚ := X (m.crossingVar₂ o c)
    let x₃ : MvPolynomial (m.CrossingVar o c) ℚ := X (m.crossingVar₃ o c)
    let x₄ : MvPolynomial (m.CrossingVar o c) ℚ := X (m.crossingVar₄ o c)
    let π₁₄ := ∑ k ∈ Finset.range (n + 1), x₁ ^ k * x₄ ^ (n - k)
    let π₂₃ := ∑ k ∈ Finset.range (n + 1), x₂ ^ k * x₃ ^ (n - k)
    let C := (standardCrossingData n D o m c).1
    let B := C.basis
    C.d (B (Sum.inl 0)) = π₁₄ • B (Sum.inr 0) + π₂₃ • B (Sum.inr 1)
      ∧ C.d (B (Sum.inl 1)) = (x₂ - x₃) • B (Sum.inr 0) + (x₄ - x₁) • B (Sum.inr 1)
      ∧ C.d (B (Sum.inr 0)) = (x₁ - x₄) • B (Sum.inl 0) + π₂₃ • B (Sum.inl 1)
      ∧ C.d (B (Sum.inr 1)) = (x₂ - x₃) • B (Sum.inl 0) - π₁₄ • B (Sum.inl 1) :=
  resolutionZero_d n _ _ _ _

/-- Example. For a crossing of two strands directed upwards, with the marking `m` that adds no
mark, the differential of `C(Γ⁰)` in the data of the crossing takes the second even basis element
to `x₂ - x₃` times the first odd one, plus a multiple of the second: written in the marks of the
diagram, `x₂ - x₃` is the right top end point minus the right bottom end point. -/
theorem resZero_d_crossing (ov : Bool) (m : Marking (crossing ov)) (hm : m = Marking.minimal _) :
    rename Subtype.val
        ((standardCrossingData n (crossing ov) (crossingOrient ov true) m 0).1.basis.repr
          ((standardCrossingData n (crossing ov) (crossingOrient ov true) m 0).1.d
            ((standardCrossingData n (crossing ov) (crossingOrient ov true) m 0).1.basis
              (Sum.inl 1)))
          (Sum.inr 0))
      = X (m.boundaryMark _ (Sum.inr 1)) - X (m.boundaryMark _ (Sum.inl 1)) := by
  subst hm
  obtain ⟨-, h2, h3, -⟩ := crossingVar_crossing ov
  have key : ∀ {R G M : Type} [CommRing R] [AddCommGroup M] [Module R M]
      (B : Module.Basis G R M) (g₀ g₁ : G) (v : M) (p q : R), g₀ ≠ g₁ →
      v = p • B g₀ + q • B g₁ → B.repr v g₀ = p := by
    intro R G M _ _ _ B g₀ g₁ v p q hne hv
    classical
    subst hv
    simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
      mul_one, Finsupp.add_apply, Finsupp.single_apply, if_true, if_neg hne.symm, add_zero]
  have ren : ∀ {σ τ : Type} (f : σ → τ) (i j : σ) (i' j' : τ), f i = i' → f j = j' →
      rename f (X i - X j : MvPolynomial σ ℚ) = X i' - X j' := by
    intro σ τ f i j i' j' hi hj
    rw [map_sub, rename_X, rename_X, hi, hj]
  exact (congrArg (rename Subtype.val) (key
    (standardCrossingData n (crossing ov) (crossingOrient ov true) (Marking.minimal _) 0).1.basis
    (Sum.inr 0) (Sum.inr 1) _ _ _ (fun h => absurd (Sum.inr.inj h) (by decide))
    (resZero_d n (crossing ov) (crossingOrient ov true) (Marking.minimal _) 0).2.1)).trans
    (ren Subtype.val _ _ _ _ h2 h3)

/-- Value. The differential of `C(Γ¹)` on its basis: the columns of the matrices
`Q₁ = (u₁, x₁ x₂ - x₃ x₄; u₂, x₃ + x₄ - x₁ - x₂)` and
`Q₂ = (x₁ + x₂ - x₃ - x₄, x₁ x₂ - x₃ x₄; u₂, -u₁)`, where `u₁` and `u₂` are the two quotients of
the wide edge. -/
theorem resOne_d :
    let x₁ : MvPolynomial (m.CrossingVar o c) ℚ := X (m.crossingVar₁ o c)
    let x₂ : MvPolynomial (m.CrossingVar o c) ℚ := X (m.crossingVar₂ o c)
    let x₃ : MvPolynomial (m.CrossingVar o c) ℚ := X (m.crossingVar₃ o c)
    let x₄ : MvPolynomial (m.CrossingVar o c) ℚ := X (m.crossingVar₄ o c)
    let u₁ := wideEdgeU₁ n x₁ x₂ x₃ x₄
    let u₂ := wideEdgeU₂ n x₁ x₂ x₃ x₄
    let C := (standardCrossingData n D o m c).2.1
    let B := C.basis
    C.d (B (Sum.inl 0)) = u₁ • B (Sum.inr 0) + u₂ • B (Sum.inr 1)
      ∧ C.d (B (Sum.inl 1))
        = (x₁ * x₂ - x₃ * x₄) • B (Sum.inr 0) + (x₃ + x₄ - x₁ - x₂) • B (Sum.inr 1)
      ∧ C.d (B (Sum.inr 0)) = (x₁ + x₂ - x₃ - x₄) • B (Sum.inl 0) + u₂ • B (Sum.inl 1)
      ∧ C.d (B (Sum.inr 1)) = (x₁ * x₂ - x₃ * x₄) • B (Sum.inl 0) - u₁ • B (Sum.inl 1) :=
  resolutionOne_d n _ _ _ _

/-- Property. The ring of the data of a crossing has no other variable than the four marks next
to the crossing: every coefficient of an element of `C(Γ⁰)` in its basis is a polynomial in
`x₁`, `x₂`, `x₃`, `x₄`. -/
theorem repr_mem_supported (v : (standardCrossingData n D o m c).1.carrier)
    (g : (standardCrossingData n D o m c).1.Gen) :
    (standardCrossingData n D o m c).1.basis.repr v g
      ∈ supported ℚ ({m.crossingVar₁ o c, m.crossingVar₂ o c, m.crossingVar₃ o c,
        m.crossingVar₄ o c} : Set (m.CrossingVar o c)) := by
  have h : ({m.crossingVar₁ o c, m.crossingVar₂ o c, m.crossingVar₃ o c,
      m.crossingVar₄ o c} : Set (m.CrossingVar o c)) = Set.univ :=
    Set.eq_univ_of_forall fun x => by
      rcases crossingVar_eq D o m c x with h | h | h | h <;> simp [h]
  rw [h, supported_univ]
  exact Algebra.mem_top

/-- Non-example. For `n ≥ 2` the two factorizations of the data of a crossing are not isomorphic
in the homotopy category. -/
theorem not_nonempty_resZero_iso_resOne (hn : 2 ≤ n) :
    ¬ Nonempty ((toHmfAll _ n _).obj (standardCrossingData n D o m c).1
      ≅ (toHmfAll _ n _).obj (standardCrossingData n D o m c).2.1) :=
  not_nonempty_resolutionZero_iso_resolutionOne n hn _ _ _ _

/-! ### The two maps -/

/-- Property. The maps of degree `0` between two graded factorizations are the homomorphisms. -/
theorem homOfDegree_zero {ι : Type} {w : MvPolynomial ι ℚ} (M N : GradedFactorization ι n w) :
    M.HomOfDegree N 0 = (M ⟶ N) :=
  rfl

/-- Property. The maps `χ₀ : C(Γ⁰) → C(Γ¹)` and `χ₁ : C(Γ¹) → C(Γ⁰)` of the data of a crossing
preserve the parity, have degree `1` and commute with the differentials. -/
theorem chiZero_chiOne_graded :
    (IsGradedMap (standardCrossingData n D o m c).1.basis (standardCrossingData n D o m c).1.parity
          (standardCrossingData n D o m c).1.deg (standardCrossingData n D o m c).2.1.basis
          (standardCrossingData n D o m c).2.1.parity (standardCrossingData n D o m c).2.1.deg
          (standardCrossingData n D o m c).2.2.1.1 0 1
        ∧ (standardCrossingData n D o m c).2.2.1.1 ∘ₗ (standardCrossingData n D o m c).1.d
          = (standardCrossingData n D o m c).2.1.d ∘ₗ (standardCrossingData n D o m c).2.2.1.1)
      ∧ IsGradedMap (standardCrossingData n D o m c).2.1.basis
          (standardCrossingData n D o m c).2.1.parity (standardCrossingData n D o m c).2.1.deg
          (standardCrossingData n D o m c).1.basis (standardCrossingData n D o m c).1.parity
          (standardCrossingData n D o m c).1.deg (standardCrossingData n D o m c).2.2.2.1 0 1
        ∧ (standardCrossingData n D o m c).2.2.2.1 ∘ₗ (standardCrossingData n D o m c).2.1.d
          = (standardCrossingData n D o m c).1.d ∘ₗ (standardCrossingData n D o m c).2.2.2.1 :=
  ⟨(standardCrossingData n D o m c).2.2.1.2, (standardCrossingData n D o m c).2.2.2.2⟩

/-- Value. The map `χ₀` of the data of a crossing is given by the matrices `U₀`, on the even
parts, and `U₁`, on the odd parts: the rows of `U₀` are `(x₄ - x₂, 0)` and `(a₁, 1)` with
`a₁ = -u₂ + (u₁ + x₁ u₂ - π₂₃) / (x₁ - x₄)`, and the rows of `U₁` are `(x₄, -x₂)` and
`(-1, 1)`. -/
theorem chiZero_eq_toLin' :
    (standardCrossingData n D o m c).2.2.1.1 = Matrix.toLin' (Matrix.fromBlocks
      !![X (m.crossingVar₄ o c) - X (m.crossingVar₂ o c), 0;
        crossingQuot n (X (m.crossingVar₁ o c)) (X (m.crossingVar₂ o c)) (X (m.crossingVar₃ o c))
            (X (m.crossingVar₄ o c))
          - wideEdgeU₂ n (X (m.crossingVar₁ o c)) (X (m.crossingVar₂ o c))
            (X (m.crossingVar₃ o c)) (X (m.crossingVar₄ o c)), 1]
      0 0 !![X (m.crossingVar₄ o c), -X (m.crossingVar₂ o c); -1, 1]) := by
  rw [← positiveCrossingMap_eq_toLin', positiveCrossingMap, positiveCrossingHom_eq]
  rfl

/-- Value. The map `χ₁` of the data of a crossing is given by the matrices `V₀`, on the even
parts, and `V₁`, on the odd parts: the rows of `V₀` are `(1, 0)` and `(a₂, x₁ - x₃)` with
`a₂ = (u₁ + x₁ u₂ - π₂₃) / (x₄ - x₁)`, and the rows of `V₁` are `(1, x₃)` and `(1, x₁)`. -/
theorem chiOne_eq_toLin' :
    (standardCrossingData n D o m c).2.2.2.1 = Matrix.toLin' (Matrix.fromBlocks
      !![1, 0;
        -crossingQuot n (X (m.crossingVar₁ o c)) (X (m.crossingVar₂ o c)) (X (m.crossingVar₃ o c))
          (X (m.crossingVar₄ o c)), X (m.crossingVar₁ o c) - X (m.crossingVar₃ o c)]
      0 0 !![1, X (m.crossingVar₃ o c); 1, X (m.crossingVar₁ o c)]) := by
  rw [← negativeCrossingMap_eq_toLin', negativeCrossingMap, negativeCrossingHom_eq]
  rfl

/-- Value. The map `χ₀` of the data of a crossing is the differential of the complex of a
positive crossing with the marks `x₁`, `x₂`, `x₃`, `x₄`. -/
theorem chiZero_eq :
    (standardCrossingData n D o m c).2.2.1.1
      = positiveCrossingMap n (m.crossingVar₁ o c) (m.crossingVar₂ o c) (m.crossingVar₃ o c)
        (m.crossingVar₄ o c) := by
  rw [positiveCrossingMap, positiveCrossingHom_eq]
  rfl

/-- Value. The map `χ₁` of the data of a crossing is the differential of the complex of a
negative crossing with the marks `x₁`, `x₂`, `x₃`, `x₄`. -/
theorem chiOne_eq :
    (standardCrossingData n D o m c).2.2.2.1
      = negativeCrossingMap n (m.crossingVar₁ o c) (m.crossingVar₂ o c) (m.crossingVar₃ o c)
        (m.crossingVar₄ o c) := by
  rw [negativeCrossingMap, negativeCrossingHom_eq]
  rfl

/-- Property. The composite `χ₁ χ₀` is homotopic to the multiplication by `x₁ - x₃` on `C(Γ⁰)`,
by a homotopy of degree `1 - n`. -/
theorem chiOne_comp_chiZero :
    ∃ h : (standardCrossingData n D o m c).1.carrier
        →ₗ[MvPolynomial (m.CrossingVar o c) ℚ] (standardCrossingData n D o m c).1.carrier,
      IsGradedMap (standardCrossingData n D o m c).1.basis
          (standardCrossingData n D o m c).1.parity
          (standardCrossingData n D o m c).1.deg
          (standardCrossingData n D o m c).1.basis
          (standardCrossingData n D o m c).1.parity
          (standardCrossingData n D o m c).1.deg h 1 (1 - n)
        ∧ (standardCrossingData n D o m c).2.2.2.1 ∘ₗ (standardCrossingData n D o m c).2.2.1.1
            - (X (m.crossingVar₁ o c) - X (m.crossingVar₃ o c) :
                MvPolynomial (m.CrossingVar o c) ℚ)
              • (LinearMap.id : (standardCrossingData n D o m c).1.carrier
                →ₗ[MvPolynomial (m.CrossingVar o c) ℚ]
                  (standardCrossingData n D o m c).1.carrier)
          = h ∘ₗ (standardCrossingData n D o m c).1.d
            + (standardCrossingData n D o m c).1.d ∘ₗ h := by
  have h := negativeCrossingMap_comp_positiveCrossingMap n (m.crossingVar₁ o c)
    (m.crossingVar₂ o c) (m.crossingVar₃ o c) (m.crossingVar₄ o c)
  rw [← chiZero_eq n D o m c, ← chiOne_eq n D o m c] at h
  exact h

/-- Property. The composite `χ₀ χ₁` is homotopic to the multiplication by `x₁ - x₃` on `C(Γ¹)`,
by a homotopy of degree `1 - n`. -/
theorem chiZero_comp_chiOne :
    ∃ h : (standardCrossingData n D o m c).2.1.carrier
        →ₗ[MvPolynomial (m.CrossingVar o c) ℚ] (standardCrossingData n D o m c).2.1.carrier,
      IsGradedMap (standardCrossingData n D o m c).2.1.basis
          (standardCrossingData n D o m c).2.1.parity
          (standardCrossingData n D o m c).2.1.deg
          (standardCrossingData n D o m c).2.1.basis
          (standardCrossingData n D o m c).2.1.parity
          (standardCrossingData n D o m c).2.1.deg h 1 (1 - n)
        ∧ (standardCrossingData n D o m c).2.2.1.1 ∘ₗ (standardCrossingData n D o m c).2.2.2.1
            - (X (m.crossingVar₁ o c) - X (m.crossingVar₃ o c) :
                MvPolynomial (m.CrossingVar o c) ℚ)
              • (LinearMap.id : (standardCrossingData n D o m c).2.1.carrier
                →ₗ[MvPolynomial (m.CrossingVar o c) ℚ]
                  (standardCrossingData n D o m c).2.1.carrier)
          = h ∘ₗ (standardCrossingData n D o m c).2.1.d
            + (standardCrossingData n D o m c).2.1.d ∘ₗ h := by
  have h := positiveCrossingMap_comp_negativeCrossingMap n (m.crossingVar₁ o c)
    (m.crossingVar₂ o c) (m.crossingVar₃ o c) (m.crossingVar₄ o c)
  rw [← chiZero_eq n D o m c, ← chiOne_eq n D o m c] at h
  exact h

/-- Property. The choice of the parameter `μ` is harmless: the map `χ₀` of the data of a
crossing, as a homomorphism `C(Γ⁰){1 - n} → C(Γ¹){-n}`, is homotopic to the map of the source
taken with any integer `μ`. -/
theorem homotopic_chiZero (μ : ℤ) :
    ∃ f : (standardCrossingData n D o m c).1.gradingShift (1 - n)
        ⟶ (standardCrossingData n D o m c).2.1.gradingShift (-n),
      f.1 = (standardCrossingData n D o m c).2.2.1.1
        ∧ GradedFactorization.Homotopic f (chiZeroB n μ (m.crossingVar₁ o c) (m.crossingVar₂ o c)
          (m.crossingVar₃ o c) (m.crossingVar₄ o c)) :=
  ⟨positiveCrossingHom n (m.crossingVar₁ o c) (m.crossingVar₂ o c) (m.crossingVar₃ o c)
    (m.crossingVar₄ o c), (chiZero_eq n D o m c).symm,
    homotopic_positiveCrossingHom_chiZero n μ _ _ _ _⟩

/-- Property. The choice of the parameter `λ` is harmless: the map `χ₁` of the data of a
crossing, as a homomorphism `C(Γ¹){n} → C(Γ⁰){n - 1}`, is homotopic to the map of the source
taken with any integer `λ`. -/
theorem homotopic_chiOne (l : ℤ) :
    ∃ f : (standardCrossingData n D o m c).2.1.gradingShift n
        ⟶ (standardCrossingData n D o m c).1.gradingShift (n - 1),
      f.1 = (standardCrossingData n D o m c).2.2.2.1
        ∧ GradedFactorization.Homotopic f (chiOneB n l (m.crossingVar₁ o c) (m.crossingVar₂ o c)
          (m.crossingVar₃ o c) (m.crossingVar₄ o c)) :=
  ⟨negativeCrossingHom n (m.crossingVar₁ o c) (m.crossingVar₂ o c) (m.crossingVar₃ o c)
    (m.crossingVar₄ o c), (chiOne_eq n D o m c).symm,
    homotopic_negativeCrossingHom_chiOne n l _ _ _ _⟩

/-- Non-example. The maps `χ₀` and `χ₁` of the data of a crossing are not zero. -/
theorem chiZero_ne_zero_chiOne_ne_zero :
    (standardCrossingData n D o m c).2.2.1.1 ≠ 0
      ∧ (standardCrossingData n D o m c).2.2.2.1 ≠ 0 := by
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · rw [chiZero_eq_toLin'] at h0
    have h1 := congrFun (LinearMap.congr_fun h0 (Pi.single (Sum.inl 1) 1)) (Sum.inl 1)
    simp only [Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h1
    exact one_ne_zero h1
  · rw [chiOne_eq_toLin'] at h0
    have h1 := congrFun (LinearMap.congr_fun h0 (Pi.single (Sum.inl 0) 1)) (Sum.inl 0)
    simp only [Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one] at h1
    exact one_ne_zero h1

/-- Non-example. For `n ≥ 2` neither of the maps `χ₀` and `χ₁` of the data of a crossing is
null-homotopic: neither is of the form `h d + d h`. -/
theorem chiZero_chiOne_ne_comp_add_comp (hn : 2 ≤ n) :
    (∀ h : (standardCrossingData n D o m c).1.carrier
        →ₗ[MvPolynomial (m.CrossingVar o c) ℚ] (standardCrossingData n D o m c).2.1.carrier,
      (standardCrossingData n D o m c).2.2.1.1 ≠ h ∘ₗ (standardCrossingData n D o m c).1.d
        + (standardCrossingData n D o m c).2.1.d ∘ₗ h)
      ∧ ∀ h : (standardCrossingData n D o m c).2.1.carrier
          →ₗ[MvPolynomial (m.CrossingVar o c) ℚ] (standardCrossingData n D o m c).1.carrier,
        (standardCrossingData n D o m c).2.2.2.1 ≠ h ∘ₗ (standardCrossingData n D o m c).2.1.d
          + (standardCrossingData n D o m c).1.d ∘ₗ h := by
  refine ⟨fun h e => ?_, fun h e => ?_⟩
  · have hU := map_constantCoeff_eq_zero_of_eq_comp_add_comp
      (map_constantCoeff_resolutionZero (by omega) _ _ _ _)
      (map_constantCoeff_resolutionOne hn _ _ _ _) h ((chiZero_eq_toLin' n D o m c).symm.trans e)
    have h1 := congrFun (congrFun hU (Sum.inl 1)) (Sum.inl 1)
    simp at h1
  · have hU := map_constantCoeff_eq_zero_of_eq_comp_add_comp
      (map_constantCoeff_resolutionOne hn _ _ _ _)
      (map_constantCoeff_resolutionZero (by omega) _ _ _ _) h
      ((chiOne_eq_toLin' n D o m c).symm.trans e)
    have h1 := congrFun (congrFun hU (Sum.inl 0)) (Sum.inl 0)
    simp at h1

/-- Non-example. The map `χ₀` of the data of a crossing does not have degree `0`: it takes the
second even basis element of `C(Γ⁰)`, of degree `2 - 2 n`, to the second even basis element of
`C(Γ¹)`, of degree `3 - 2 n`. -/
theorem not_isGradedMap_chiZero_zero :
    ¬ IsGradedMap (standardCrossingData n D o m c).1.basis
      (standardCrossingData n D o m c).1.parity (standardCrossingData n D o m c).1.deg
      (standardCrossingData n D o m c).2.1.basis (standardCrossingData n D o m c).2.1.parity
      (standardCrossingData n D o m c).2.1.deg (standardCrossingData n D o m c).2.2.1.1 0 0 := by
  intro h
  have h1 := (h (Sum.inl 1) (Sum.inl 1)).2
  have e : (standardCrossingData n D o m c).2.1.basis.repr
      ((standardCrossingData n D o m c).2.2.1.1
        ((standardCrossingData n D o m c).1.basis (Sum.inl 1))) (Sum.inl 1) = 1 := by
    show (Pi.basisFun _ _).repr ((standardCrossingData n D o m c).2.2.1.1
      (Pi.basisFun _ _ (Sum.inl 1))) (Sum.inl 1) = 1
    rw [chiZero_eq_toLin']
    exact (basisFun_repr_toLin'_basisFun _ (Sum.inl 1) (Sum.inl 1)).trans (by simp)
  rw [e] at h1
  have h2 : (standardCrossingData n D o m c).1.deg (Sum.inl 1) + 0
      - (standardCrossingData n D o m c).2.1.deg (Sum.inl 1) = -1 := by
    rw [(resZero_parity_deg n D o m c).2.2.2.1, (resOne_parity_deg n D o m c).2.2.2.1]
    ring
  rw [h2] at h1
  have h3 := h1 (d := 0) (by simp)
  rw [map_zero] at h3
  exact absurd h3 (by norm_num)

/-! ### The ring of all marks -/

/-- Property. Renaming the variables of the ring of a crossing to the marks of the whole diagram
takes the complex of a positive or negative crossing with the marks `x₁`, `x₂`, `x₃`, `x₄`,
whose differential is the map `χ₀` or `χ₁` of the data of the crossing, to the tensor factor of
the crossing in the complex of the marked diagram. -/
theorem nonempty_crossingPiece_iso_rename :
    Nonempty (((ofEqFunctor (crossingPotential_rename Subtype.val (m.crossingVar₁ o c)
          (m.crossingVar₂ o c) (m.crossingVar₃ o c)
          (m.crossingVar₄ o c))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (complex.crossingPiece n D o m c).2 ≅
      ((renameFunctor Subtype.val n _).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (crossingComplexB n (complex.isPositive D o c) (m.crossingVar₁ o c) (m.crossingVar₂ o c)
          (m.crossingVar₃ o c) (m.crossingVar₄ o c))) :=
  nonempty_iso_crossingComplexB_rename Subtype.val (complex.isPositive D o c) _ _ _ _

end StandardCrossingDataSanity

end KhovanovRozansky
