/-
Tests for the resolutions of a crossing and the exponent of a resolution.
-/
import Canon.KhovanovRozansky.CrossingExpansion
import Canon.KhovanovRozansky.Crossing
import Canon.Diagram.Skein
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Diagram.HopfProjection
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.Diagram.SkeinWrithe
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.KhovanovRozansky.MirrorState

/-!
# Tests for the resolutions of a crossing and the exponent of a resolution

The coefficients of the resolution of a positive and of a negative crossing are computed; they
satisfy the relation between a positive crossing, a negative crossing and the oriented resolution
that defines the polynomial `Pₙ`, they remove a curl, and the two signs are exchanged by the
substitution of `q⁻¹` for `q`.

The expansion of a crossing of a diagram is computed at a crossing of either sign: its two
pictures, their coefficients, and no other picture.  It is written out for the diagram of the
unknot with one crossing, where the oriented resolution consists of two circles.  The two
expansions satisfy the relation that defines `Pₙ`, they remove a curl, and their coefficients are
those of the resolution of a positive or negative crossing, and the signs and shifts of the two
terms of the complex of factorizations of the crossing.

The exponent of a resolution is expressed through the writhe of the diagram, changes by the local
writhe of a crossing when a wide edge is chosen there, changes sign in the mirror image, and is
computed for the resolutions of the Hopf link, of the two trefoils and of the diagrams of the
unknot with one crossing.  It depends only on the resolution as a graph, it is the exponent of
`q` in the coefficient of the resolution in the product of the expansions of the crossings, and
its signs of crossings are those of the complex of factorizations of the diagram.

The pictures of the expansions are the local parts of the resolutions of the diagram: a picture
of a crossing lies in every resolution that makes the same choice there, and every wide edge and
every arc of a resolution comes from such a picture or is a component without crossings.

The local writhe `Diagram.PD.sign` is taken with the usual, right-handed, rule, for which the
crossings that Khovanov and Rozansky call positive have local writhe `-1`: seen with both strands
pointing upwards, the strand from the lower left to the upper right passes behind.
-/

namespace KhovanovRozansky.CrossingExpansionSanity

open LaurentPolynomial Diagram Diagram.Example

/-- A crossing has local writhe `-1` exactly when, seen with both strands pointing upwards, the
strand from the lower left to the upper right passes behind the other one: this strand leaves the
crossing through the first, in the counterclockwise order, of the two ends at which strands
leave, and it is not in front there. -/
theorem sign_eq_neg_one_iff (D : PD) (o : D.Orientation) (c : D.Crossing) :
    D.sign o c = -1 ↔ D.isOver (c, linkOutIndex D o c) = false := by
  rw [D.isOver_eq]
  unfold linkOutIndex Diagram.PD.sign
  cases o.out (c, 0) <;> cases o.out (c, 1) <;> cases D.oddOver c <;> simp <;> decide

/-- A crossing of local writhe `1` does not have local writhe `-1`. -/
theorem sign_ne_neg_one {D : PD} {o : D.Orientation} {c : D.Crossing} (h : D.sign o c = 1) :
    ¬ D.sign o c = -1 := by
  rw [h]
  decide

/-- The quantum integer `[k] = qᵏ⁻¹ + qᵏ⁻³ + ⋯ + q¹⁻ᵏ`, the value of a circle for `k = n` and of
a wide edge closed up on one side for `k = n - 1` in the calculus of planar graphs. -/
noncomputable def quantumNat (k : ℕ) : LaurentPolynomial ℤ :=
  ∑ i ∈ Finset.range k, T ((k : ℤ) - 1 - 2 * i)

/-- Values of the source.  The coefficients of the two pictures in the resolution of a positive
crossing are `q¹⁻ⁿ` and `-q⁻ⁿ`, and in the resolution of a negative crossing `qⁿ⁻¹` and `-qⁿ`. -/
theorem crossingResolution_apply (n : ℕ) :
    crossingResolution n true false = T (1 - (n : ℤ)) ∧
      crossingResolution n true true = -T (-(n : ℤ)) ∧
      crossingResolution n false false = T ((n : ℤ) - 1) ∧
      crossingResolution n false true = -T (n : ℤ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (1 : LaurentPolynomial ℤ) * T (1 - (n : ℤ)) = _
    rw [one_mul]
  · show (-1 : LaurentPolynomial ℤ) * T (-(n : ℤ)) = _
    rw [neg_one_mul]
  · show (1 : LaurentPolynomial ℤ) * T ((n : ℤ) - 1) = _
    rw [one_mul]
  · show (-1 : LaurentPolynomial ℤ) * T (n : ℤ) = _
    rw [neg_one_mul]

/-- Example. For `n = 2` a positive crossing is `q⁻¹ Γ⁰ - q⁻² Γ¹` and a negative crossing is
`q Γ⁰ - q² Γ¹`. -/
theorem crossingResolution_two :
    crossingResolution 2 true false = T (-1) ∧ crossingResolution 2 true true = -T (-2) ∧
      crossingResolution 2 false false = T 1 ∧ crossingResolution 2 false true = -T 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := crossingResolution_apply 2
  refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_, h4.trans ?_⟩ <;> norm_num

/-- Non-example. The resolutions of a positive and of a negative crossing are different
combinations, for every `n`: for `n ≠ 1` the coefficients of `Γ⁰` differ, and for `n = 1` those
of `Γ¹`. -/
theorem crossingResolution_true_ne_false (n : ℕ) :
    crossingResolution n true ≠ crossingResolution n false := by
  obtain ⟨h1, h2, h3, h4⟩ := crossingResolution_apply n
  have hT : Function.Injective (T : ℤ → LaurentPolynomial ℤ) := fun a b hab =>
    WithBot.coe_injective (by rw [← degree_T (R := ℤ) a, ← degree_T (R := ℤ) b, hab])
  intro h
  have e1 : (1 : ℤ) - n = n - 1 := hT (by rw [← h1, ← h3, h])
  have e2 : -(n : ℤ) = n := hT (neg_injective (by rw [← h2, ← h4, h]))
  omega

/-- Property of the source, its first figure with `a = qⁿ` and `b = q - q⁻¹`: `qⁿ` times the
resolution of a positive crossing minus `q⁻ⁿ` times the resolution of a negative crossing is
`q - q⁻¹` times the oriented resolution; the pictures with a wide edge cancel. -/
theorem crossingResolution_skein (n : ℕ) (wide : Bool) :
    T (n : ℤ) * crossingResolution n true wide - T (-(n : ℤ)) * crossingResolution n false wide
      = if wide = true then 0 else T 1 - T (-1) := by
  obtain ⟨h1, h2, h3, h4⟩ := crossingResolution_apply n
  cases wide
  · rw [h1, h3, ← T_add, ← T_add, if_neg (by decide)]
    congr 2 <;> ring
  · rw [h2, h4, mul_neg, mul_neg, ← T_add, ← T_add, if_pos rfl, add_neg_cancel, neg_add_cancel,
      sub_self]

/-- Property of the source: a curl can be removed.  At a curl the oriented resolution splits off
a circle, of value `[n]`, and the resolution with a wide edge is a wide edge closed up on one
side, of value `[n - 1]`; with the coefficients of the resolution of a positive or of a negative
crossing the two values add up to `1`, the value of the strand without the curl. -/
theorem crossingResolution_curl (n : ℕ) (positive : Bool) :
    crossingResolution (n + 1) positive false * quantumNat (n + 1)
      + crossingResolution (n + 1) positive true * quantumNat n = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := crossingResolution_apply (n + 1)
  cases positive
  · rw [h3, h4]
    unfold quantumNat
    rw [Finset.mul_sum, Finset.mul_sum]
    simp only [← T_add, neg_mul, Finset.sum_neg_distrib]
    rw [Finset.sum_range_succ]
    have e1 : ∀ i ∈ Finset.range n,
        (T (((n + 1 : ℕ) : ℤ) + (((n : ℕ) : ℤ) - 1 - 2 * (i : ℤ))) : LaurentPolynomial ℤ)
          = T (((n + 1 : ℕ) : ℤ) - 1 + (((n + 1 : ℕ) : ℤ) - 1 - 2 * (i : ℤ))) := by
      intro i _
      congr 1
      push_cast
      ring
    rw [Finset.sum_congr rfl e1]
    have e2 : ((n + 1 : ℕ) : ℤ) - 1 + (((n + 1 : ℕ) : ℤ) - 1 - 2 * (n : ℤ)) = 0 := by
      push_cast
      ring
    rw [e2, T_zero]
    abel
  · rw [h1, h2]
    unfold quantumNat
    rw [Finset.mul_sum, Finset.mul_sum]
    simp only [← T_add, neg_mul, Finset.sum_neg_distrib]
    rw [Finset.sum_range_succ']
    have e1 : ∀ i ∈ Finset.range n,
        (T (-((n + 1 : ℕ) : ℤ) + (((n : ℕ) : ℤ) - 1 - 2 * (i : ℤ))) : LaurentPolynomial ℤ)
          = T (1 - ((n + 1 : ℕ) : ℤ) + (((n + 1 : ℕ) : ℤ) - 1 - 2 * ((i + 1 : ℕ) : ℤ))) := by
      intro i _
      congr 1
      push_cast
      ring
    rw [Finset.sum_congr rfl e1]
    have e2 : 1 - ((n + 1 : ℕ) : ℤ) + (((n + 1 : ℕ) : ℤ) - 1 - 2 * ((0 : ℕ) : ℤ)) = 0 := by
      push_cast
      ring
    rw [e2, T_zero]
    abel

/-- Property. The resolutions of a positive and of a negative crossing are exchanged by the
substitution of `q⁻¹` for `q`: a crossing and its mirror image. -/
theorem invert_crossingResolution (n : ℕ) (positive wide : Bool) :
    LaurentPolynomial.invert (crossingResolution n positive wide)
      = crossingResolution n (!positive) wide := by
  obtain ⟨h1, h2, h3, h4⟩ := crossingResolution_apply n
  cases positive <;> cases wide
  · rw [h3, invert_T]
    refine Eq.trans ?_ h1.symm
    congr 1
    ring
  · rw [h4, map_neg, invert_T]
    exact h2.symm
  · rw [h1, invert_T]
    refine Eq.trans ?_ h3.symm
    congr 1
    ring
  · rw [h2, map_neg, invert_T, neg_neg]
    exact h4.symm

/-- Value of the source. A positive crossing, which has local writhe `-1`, is the combination
`q¹⁻ⁿ Γ⁰ - q⁻ⁿ Γ¹` of the picture `Γ⁰` with the two arcs from `x₄` to `x₁` and from `x₃` to `x₂`
and of the picture `Γ¹` with one wide edge. -/
theorem crossingExpansion_of_sign_eq_neg_one (n : ℕ) (D : PD) (o : D.Orientation) (c : D.Crossing)
    (h : D.sign o c = -1) :
    crossingExpansion n D o c
      = Finsupp.single (([] : List (Fin 4 → D.Edge)),
          [(resolutionMarks D o c 0, resolutionMarks D o c 3),
            (resolutionMarks D o c 1, resolutionMarks D o c 2)]) (T (1 - (n : ℤ)))
        - Finsupp.single ([resolutionMarks D o c], ([] : List (D.Edge × D.Edge)))
            (T (-(n : ℤ))) := by
  unfold crossingExpansion
  rw [decide_eq_true h]
  rfl

/-- Value of the source. A negative crossing, which has local writhe `1`, is the combination
`qⁿ⁻¹ Γ⁰ - qⁿ Γ¹` of the same two pictures. -/
theorem crossingExpansion_of_sign_eq_one (n : ℕ) (D : PD) (o : D.Orientation) (c : D.Crossing)
    (h : D.sign o c = 1) :
    crossingExpansion n D o c
      = Finsupp.single (([] : List (Fin 4 → D.Edge)),
          [(resolutionMarks D o c 0, resolutionMarks D o c 3),
            (resolutionMarks D o c 1, resolutionMarks D o c 2)]) (T ((n : ℤ) - 1))
        - Finsupp.single ([resolutionMarks D o c], ([] : List (D.Edge × D.Edge)))
            (T (n : ℤ)) := by
  unfold crossingExpansion
  rw [decide_eq_false (sign_ne_neg_one h)]
  rfl

/-- Property. The two pictures of a crossing are the only ones that enter its expansion, and both
enter it: a picture with a wide edge and an arc, or without any edge, has coefficient zero. -/
theorem crossingExpansion_apply_ne_zero_iff (n : ℕ) (D : PD) (o : D.Orientation) (c : D.Crossing)
    (Γ : List (Fin 4 → D.Edge) × List (D.Edge × D.Edge)) :
    crossingExpansion n D o c Γ ≠ 0 ↔
      Γ = ([], [(resolutionMarks D o c 0, resolutionMarks D o c 3),
          (resolutionMarks D o c 1, resolutionMarks D o c 2)]) ∨
        Γ = ([resolutionMarks D o c], []) := by
  classical
  have hne : (([] : List (Fin 4 → D.Edge)),
      [(resolutionMarks D o c 0, resolutionMarks D o c 3),
        (resolutionMarks D o c 1, resolutionMarks D o c 2)])
      ≠ ([resolutionMarks D o c], ([] : List (D.Edge × D.Edge))) := by
    intro h
    exact absurd (congrArg (fun p => p.1.length) h) (by simp)
  have hT : ∀ a : ℤ, (T a : LaurentPolynomial ℤ) ≠ 0 := fun a => (isUnit_T a).ne_zero
  unfold crossingExpansion crossingPicture
  simp only [Bool.false_eq_true, if_false, if_true, Finsupp.sub_apply, Finsupp.single_apply]
  constructor
  · intro h
    by_contra hΓ
    rw [not_or] at hΓ
    rw [if_neg (fun e => hΓ.1 e.symm), if_neg (fun e => hΓ.2 e.symm), sub_zero] at h
    exact h rfl
  · rintro (rfl | rfl)
    · rw [if_pos rfl, if_neg (fun e => hne e.symm), sub_zero]
      exact hT _
    · rw [if_neg hne, if_pos rfl, zero_sub, neg_ne_zero]
      exact hT _

/-- The coefficient of the oriented resolution in the expansion of a crossing. -/
theorem crossingExpansion_apply_oriented (n : ℕ) (D : PD) (o : D.Orientation) (c : D.Crossing) :
    crossingExpansion n D o c ([], [(resolutionMarks D o c 0, resolutionMarks D o c 3),
        (resolutionMarks D o c 1, resolutionMarks D o c 2)])
      = T (if D.sign o c = -1 then 1 - (n : ℤ) else n - 1) := by
  classical
  have hne : (([] : List (Fin 4 → D.Edge)),
      [(resolutionMarks D o c 0, resolutionMarks D o c 3),
        (resolutionMarks D o c 1, resolutionMarks D o c 2)])
      ≠ ([resolutionMarks D o c], ([] : List (D.Edge × D.Edge))) := by
    intro h
    exact absurd (congrArg (fun p => p.1.length) h) (by simp)
  rcases D.sign_eq_one_or o c with h | h
  · rw [crossingExpansion_of_sign_eq_one n D o c h, Finsupp.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hne, sub_zero, h, if_neg (by decide)]
  · rw [crossingExpansion_of_sign_eq_neg_one n D o c h, Finsupp.sub_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, sub_zero, if_pos h]

/-- The coefficient of the resolution with a wide edge in the expansion of a crossing. -/
theorem crossingExpansion_apply_wide (n : ℕ) (D : PD) (o : D.Orientation) (c : D.Crossing) :
    crossingExpansion n D o c ([resolutionMarks D o c], [])
      = -T (if D.sign o c = -1 then -(n : ℤ) else n) := by
  classical
  have hne : ([resolutionMarks D o c], ([] : List (D.Edge × D.Edge)))
      ≠ (([] : List (Fin 4 → D.Edge)),
      [(resolutionMarks D o c 0, resolutionMarks D o c 3),
        (resolutionMarks D o c 1, resolutionMarks D o c 2)]) := by
    intro h
    exact absurd (congrArg (fun p => p.1.length) h) (by simp)
  rcases D.sign_eq_one_or o c with h | h
  · rw [crossingExpansion_of_sign_eq_one n D o c h, Finsupp.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hne, zero_sub, h, if_neg (by decide)]
  · rw [crossingExpansion_of_sign_eq_neg_one n D o c h, Finsupp.sub_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, zero_sub, if_pos h]

/-- Value of the source, through the picture of the crossing.  Seen with both strands pointing
upwards, a crossing at which the strand from the lower left to the upper right passes behind is
positive for Khovanov and Rozansky: its oriented resolution has the coefficient `q¹⁻ⁿ`; at the
other crossings the coefficient is `qⁿ⁻¹`. -/
theorem crossingExpansion_apply_oriented_of_isOver (n : ℕ) (D : PD) (o : D.Orientation)
    (c : D.Crossing) :
    crossingExpansion n D o c ([], [(resolutionMarks D o c 0, resolutionMarks D o c 3),
        (resolutionMarks D o c 1, resolutionMarks D o c 2)])
      = T (if D.isOver (c, linkOutIndex D o c) = false then 1 - (n : ℤ) else n - 1) := by
  rw [crossingExpansion_apply_oriented]
  by_cases h : D.sign o c = -1
  · rw [if_pos h, if_pos ((sign_eq_neg_one_iff D o c).1 h)]
  · rw [if_neg h, if_neg fun h' => h ((sign_eq_neg_one_iff D o c).2 h')]

/-- Example. The diagram of the unknot with one crossing of local writhe `-1`, which has two
arcs: `a` through the darts `0` and `1`, and `b` through the darts `2` and `3`.  Its crossing is
positive for Khovanov and Rozansky and is `q¹⁻ⁿ Γ⁰ - q⁻ⁿ Γ¹`, where `Γ⁰` consists of two
circles, the arc from `b` to `b` and the arc from `a` to `a`, and `Γ¹` has one wide edge, which
each of the arcs `a` and `b` leaves and enters: the marks around it are `b`, `a`, `a`, `b`. -/
theorem crossingExpansion_kinkCode (n : ℕ) :
    let a := (kinkCode false).edgeOf ((0 : Fin 1), 0)
    let b := (kinkCode false).edgeOf ((0 : Fin 1), 2)
    crossingExpansion n (kinkCode false) (kinkCodeOrientation false) (0 : Fin 1)
      = Finsupp.single ([], [(b, b), (a, a)]) (T (1 - (n : ℤ)))
        - Finsupp.single ([![b, a, a, b]], []) (T (-(n : ℤ))) := by
  intro a b
  have h : (kinkCode false).sign (kinkCodeOrientation false) (0 : Fin 1) = -1 := by decide
  have e : resolutionMarks (kinkCode false) (kinkCodeOrientation false) (0 : Fin 1)
      = ![b, a, a, b] := by
    funext i
    revert i
    decide
  rw [crossingExpansion_of_sign_eq_neg_one n _ _ _ h, e]
  rfl

/-- The expansion of the crossing `c` in the diagram obtained from `D` by changing `c`, read on
the arcs of `D`: a crossing change keeps the arcs and their directions. -/
noncomputable def expansionAfterChange (n : ℕ) (D : PD) (o : D.Orientation) (c : D.Crossing) :
    (List (Fin 4 → D.Edge) × List (D.Edge × D.Edge)) →₀ LaurentPolynomial ℤ :=
  crossingExpansion n (D.crossingChange c) (o.crossingChange c) c

/-- Property of the source, its first figure with `a = qⁿ` and `b = q - q⁻¹`. Let `c` be a
positive crossing of `D`; changing it gives a diagram in which `c` is negative, with the same
arcs.  Then `qⁿ` times the expansion of the positive crossing minus `q⁻ⁿ` times the expansion of
the negative crossing is `q - q⁻¹` times the oriented resolution. -/
theorem crossingExpansion_skein (n : ℕ) (D : PD) (o : D.Orientation) (c : D.Crossing)
    (h : D.sign o c = -1) :
    (T (n : ℤ) : LaurentPolynomial ℤ) • crossingExpansion n D o c
        - (T (-(n : ℤ)) : LaurentPolynomial ℤ) • expansionAfterChange n D o c
      = (T 1 - T (-1) : LaurentPolynomial ℤ) •
          Finsupp.single (([] : List (Fin 4 → D.Edge)),
            [(resolutionMarks D o c 0, resolutionMarks D o c 3),
              (resolutionMarks D o c 1, resolutionMarks D o c 2)]) 1 := by
  have h' : (D.crossingChange c).sign (o.crossingChange c) c = 1 := by
    rw [D.sign_crossingChange_self o c, h]
    rfl
  have e' : expansionAfterChange n D o c
      = Finsupp.single (([] : List (Fin 4 → D.Edge)),
          [(resolutionMarks D o c 0, resolutionMarks D o c 3),
            (resolutionMarks D o c 1, resolutionMarks D o c 2)]) (T ((n : ℤ) - 1))
        - Finsupp.single ([resolutionMarks D o c], ([] : List (D.Edge × D.Edge)))
            (T (n : ℤ)) :=
    crossingExpansion_of_sign_eq_one n (D.crossingChange c) (o.crossingChange c) c h'
  rw [e', crossingExpansion_of_sign_eq_neg_one n D o c h]
  simp only [smul_sub, Finsupp.smul_single, smul_eq_mul, ← T_add, sub_smul, mul_one]
  have e1 : (n : ℤ) + (1 - n) = 1 := by ring
  have e2 : -(n : ℤ) + (n - 1) = -1 := by ring
  rw [e1, e2, add_neg_cancel, neg_add_cancel]
  abel

/-- Property of the source: a curl can be removed.  At a curl the oriented resolution splits off
a circle, of value `[n]`, and the resolution with a wide edge is a wide edge closed up on one
side, of value `[n - 1]`; with the coefficients of the expansion of the crossing, positive or
negative, the two values add up to `1`, the value of the strand without the curl. -/
theorem crossingExpansion_curl (n : ℕ) (D : PD) (o : D.Orientation) (c : D.Crossing) :
    crossingExpansion (n + 1) D o c ([], [(resolutionMarks D o c 0, resolutionMarks D o c 3),
        (resolutionMarks D o c 1, resolutionMarks D o c 2)]) * quantumNat (n + 1)
      + crossingExpansion (n + 1) D o c ([resolutionMarks D o c], []) * quantumNat n = 1 := by
  rw [crossingExpansion_apply_oriented, crossingExpansion_apply_wide]
  obtain ⟨h1, h2, h3, h4⟩ := crossingResolution_apply (n + 1)
  rcases D.sign_eq_one_or o c with h | h
  · rw [h, if_neg (by decide), if_neg (by decide), ← h3, ← h4]
    exact crossingResolution_curl n false
  · rw [if_pos h, if_pos h, ← h1, ← h2]
    exact crossingResolution_curl n true

/-- Link with the complex of a crossing.  The coefficient of the oriented resolution is `qᵃ` for
the shift `a` with which its factorization `C(Γ⁰)` stands in the complex of factorizations of the
crossing, in cohomological degree `0`. -/
theorem crossingExpansion_apply_oriented_eq_shift (n : ℕ) (D : PD) (o : D.Orientation)
    (c : D.Crossing) :
    ∃ a : ℤ,
      crossingExpansion n D o c ([], [(resolutionMarks D o c 0, resolutionMarks D o c 3),
        (resolutionMarks D o c 1, resolutionMarks D o c 2)]) = T a ∧
      Nonempty ((crossingComplexB n (decide (D.sign o c = -1)) (resolutionMarks D o c 0)
          (resolutionMarks D o c 1) (resolutionMarks D o c 2) (resolutionMarks D o c 3)).X 0
        ≅ (resolutionZero n (resolutionMarks D o c 0) (resolutionMarks D o c 1)
          (resolutionMarks D o c 2) (resolutionMarks D o c 3)).gradingShift a) := by
  rcases D.sign_eq_one_or o c with h | h
  · refine ⟨(n : ℤ) - 1, ?_, ?_⟩
    · rw [crossingExpansion_apply_oriented, h, if_neg (by decide)]
    · rw [decide_eq_false (sign_ne_neg_one h)]
      unfold crossingComplexB
      rw [if_neg (by decide)]
      exact ⟨HomologicalComplex.doubleXIso₁ _ _ (by decide)⟩
  · refine ⟨1 - (n : ℤ), ?_, ?_⟩
    · rw [crossingExpansion_apply_oriented, if_pos h]
    · rw [decide_eq_true h]
      unfold crossingComplexB
      rw [if_pos rfl]
      exact ⟨HomologicalComplex.doubleXIso₀ _ _⟩

/-- Link with the complex of a crossing.  The coefficient of the resolution with a wide edge is
`-qᵃ` for the shift `a` with which its factorization `C(Γ¹)` stands in the complex of
factorizations of the crossing, in the odd cohomological degree `1` at a positive crossing and
`-1` at a negative one. -/
theorem crossingExpansion_apply_wide_eq_shift (n : ℕ) (D : PD) (o : D.Orientation)
    (c : D.Crossing) :
    ∃ a : ℤ,
      crossingExpansion n D o c ([resolutionMarks D o c], []) = -T a ∧
      Nonempty ((crossingComplexB n (decide (D.sign o c = -1)) (resolutionMarks D o c 0)
          (resolutionMarks D o c 1) (resolutionMarks D o c 2) (resolutionMarks D o c 3)).X
            (if D.sign o c = -1 then 1 else -1)
        ≅ (resolutionOne n (resolutionMarks D o c 0) (resolutionMarks D o c 1)
          (resolutionMarks D o c 2) (resolutionMarks D o c 3)).gradingShift a) := by
  rcases D.sign_eq_one_or o c with h | h
  · refine ⟨(n : ℤ), ?_, ?_⟩
    · rw [crossingExpansion_apply_wide, h, if_neg (by decide)]
    · rw [decide_eq_false (sign_ne_neg_one h)]
      unfold crossingComplexB
      rw [if_neg (by decide), if_neg (sign_ne_neg_one h)]
      exact ⟨HomologicalComplex.doubleXIso₀ _ _⟩
  · refine ⟨-(n : ℤ), ?_, ?_⟩
    · rw [crossingExpansion_apply_wide, if_pos h]
    · rw [decide_eq_true h]
      unfold crossingComplexB
      rw [if_pos rfl, if_pos h]
      exact ⟨HomologicalComplex.doubleXIso₁ _ _ (by decide)⟩

/-- The local exponent in terms of the local writhe `ε` of the crossing: `ε (n - 1)` for the
oriented resolution and `ε n` for the resolution with a wide edge. -/
theorem localExponent_decide_sign (n : ℕ) (D : PD) (o : D.Orientation) (c : D.Crossing)
    (b : Bool) :
    localExponent n (decide (D.sign o c = -1)) b
      = ((n : ℤ) - 1) * D.sign o c + if b = true then D.sign o c else 0 := by
  rcases D.sign_eq_one_or o c with h | h
  · rw [decide_eq_false (sign_ne_neg_one h), h]
    cases b <;> simp [localExponent]
  · rw [decide_eq_true h, h]
    cases b <;> simp [localExponent]
    ring

/-- Property. The exponent of a resolution through the usual signs of crossings: it is
`(n - 1) w`, where `w` is the writhe of the diagram, plus the sum of the local writhes of the
crossings at which a wide edge is chosen. -/
theorem diagramResolutionExponent_eq_writhe (n : ℕ) (D : PD) (o : D.Orientation)
    (s : Fin D.numCrossings → Bool) :
    diagramResolutionExponent n D o s
      = ((n : ℤ) - 1) * D.writhe o + ∑ c, if s c = true then D.sign o c else 0 := by
  unfold diagramResolutionExponent Diagram.PD.writhe
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => localExponent_decide_sign n D o c (s c)

/-- Value. The resolution in which every crossing is replaced by its oriented resolution, the
diagram of Seifert circles, has the exponent `(n - 1) w`, where `w` is the writhe of the diagram
for the usual signs of crossings. -/
theorem diagramResolutionExponent_oriented (n : ℕ) (D : PD) (o : D.Orientation) :
    diagramResolutionExponent n D o (fun _ => false) = ((n : ℤ) - 1) * D.writhe o := by
  rw [diagramResolutionExponent_eq_writhe]
  simp

/-- Value. The resolution with a wide edge at every crossing has the exponent `n w`. -/
theorem diagramResolutionExponent_wide (n : ℕ) (D : PD) (o : D.Orientation) :
    diagramResolutionExponent n D o (fun _ => true) = (n : ℤ) * D.writhe o := by
  rw [diagramResolutionExponent_eq_writhe]
  simp only [if_true]
  unfold Diagram.PD.writhe
  ring

/-- Property. Replacing the oriented resolution of a crossing by its resolution with a wide edge
changes the exponent by the local writhe of the crossing: it lowers the exponent by `1` at a
positive crossing of the source and raises it by `1` at a negative one. -/
theorem diagramResolutionExponent_update (n : ℕ) (D : PD) (o : D.Orientation)
    (s : Fin D.numCrossings → Bool) (c : D.Crossing) (h : s c = false) :
    diagramResolutionExponent n D o (Function.update s c true)
      = diagramResolutionExponent n D o s + D.sign o c := by
  rw [diagramResolutionExponent_eq_writhe, diagramResolutionExponent_eq_writhe, add_assoc]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
    ← Finset.add_sum_erase (f := fun c => if s c = true then D.sign o c else 0) _
      (Finset.mem_univ c)]
  simp only [Function.update_self, if_true, h, Bool.false_eq_true, if_false, zero_add]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun c' hc' => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hc')]

/-- Property. In the mirror image, with the same directions of the strands, positive and negative
crossings are exchanged and every resolution has the opposite exponent. -/
theorem diagramResolutionExponent_mirror (n : ℕ) (D : PD) (o : D.Orientation)
    (o' : D.mirror.Orientation) (h : o'.out = o.out) (s : Fin D.numCrossings → Bool) :
    diagramResolutionExponent n D.mirror o' (fun c => s c)
      = -diagramResolutionExponent n D o s := by
  have e : ∀ c : D.Crossing, D.mirror.sign o' c = -D.sign o c := D.mirror_sign o o' h
  unfold diagramResolutionExponent
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [localExponent_decide_sign n D o c (s c)]
  refine (localExponent_decide_sign n D.mirror o' c (s c)).trans ?_
  rw [e c]
  split_ifs <;> ring

/-- Example. The two diagrams of the unknot with one crossing, for `n = 2`.  If the crossing has
local writhe `1`, it is negative for Khovanov and Rozansky and the two resolutions have the
exponents `1` and `2`; if it has local writhe `-1`, it is positive and the exponents are `-1` and
`-2`. -/
theorem diagramResolutionExponent_kinkCode :
    diagramResolutionExponent 2 (kinkCode true) (kinkCodeOrientation true) (fun _ => false)
        = 1 ∧
      diagramResolutionExponent 2 (kinkCode true) (kinkCodeOrientation true) (fun _ => true)
        = 2 ∧
      diagramResolutionExponent 2 (kinkCode false) (kinkCodeOrientation false) (fun _ => false)
        = -1 ∧
      diagramResolutionExponent 2 (kinkCode false) (kinkCodeOrientation false) (fun _ => true)
        = -2 := by
  decide

/-- Example. The standard diagram of the Hopf link, directed so that both crossings have local
writhe `-1`: both are positive for Khovanov and Rozansky, and for `n = 3` the four resolutions
have the exponents `-4`, `-5`, `-5` and `-6`. -/
theorem diagramResolutionExponent_hopfCode :
    diagramResolutionExponent 3 hopfCode hopfCodeOrientation ![false, false] = -4 ∧
      diagramResolutionExponent 3 hopfCode hopfCodeOrientation ![true, false] = -5 ∧
      diagramResolutionExponent 3 hopfCode hopfCodeOrientation ![false, true] = -5 ∧
      diagramResolutionExponent 3 hopfCode hopfCodeOrientation ![true, true] = -6 := by
  decide

/-- Example. The standard diagrams of the two trefoils, for `n = 2`.  The three crossings of the
left-handed trefoil are positive for Khovanov and Rozansky: the resolution into Seifert circles
has the exponent `-3` and the resolution with three wide edges the exponent `-6`.  For the
right-handed trefoil the exponents are `3` and `6`. -/
theorem diagramResolutionExponent_trefoilCode :
    diagramResolutionExponent 2 (trefoilCode true) (trefoilCodeOrientation true) (fun _ => false)
        = -3 ∧
      diagramResolutionExponent 2 (trefoilCode true) (trefoilCodeOrientation true) (fun _ => true)
        = -6 ∧
      diagramResolutionExponent 2 (trefoilCode false) (trefoilCodeOrientation false)
        (fun _ => false) = 3 ∧
      diagramResolutionExponent 2 (trefoilCode false) (trefoilCodeOrientation false) (fun _ => true)
        = 6 := by
  decide

/-- Non-example. For `n = 2` no resolution of a diagram of the unknot with one crossing has the
exponent `0`. -/
theorem diagramResolutionExponent_kinkCode_ne_zero :
    (∀ s, diagramResolutionExponent 2 (kinkCode true) (kinkCodeOrientation true) s ≠ 0) ∧
      ∀ s, diagramResolutionExponent 2 (kinkCode false) (kinkCodeOrientation false) s ≠ 0 := by
  decide

/-- The coefficient of each of the two pictures of a crossing in its expansion: the power of `q`
with the local exponent of the picture, with the sign `-` for the resolution with a wide edge. -/
theorem crossingExpansion_apply_crossingPicture (n : ℕ) (D : PD) (o : D.Orientation)
    (c : D.Crossing) (wide : Bool) :
    crossingExpansion n D o c (crossingPicture (resolutionMarks D o c) wide)
      = (if wide = true then -1 else 1)
        * T (localExponent n (decide (D.sign o c = -1)) wide) := by
  rcases D.sign_eq_one_or o c with h | h <;> cases wide
  · rw [if_neg (by decide), one_mul, decide_eq_false (sign_ne_neg_one h)]
    refine (crossingExpansion_apply_oriented n D o c).trans ?_
    rw [h, if_neg (by decide)]
    rfl
  · rw [if_pos rfl, neg_one_mul, decide_eq_false (sign_ne_neg_one h)]
    refine (crossingExpansion_apply_wide n D o c).trans ?_
    rw [h, if_neg (by decide)]
    rfl
  · rw [if_neg (by decide), one_mul, decide_eq_true h]
    refine (crossingExpansion_apply_oriented n D o c).trans ?_
    rw [if_pos h]
    rfl
  · rw [if_pos rfl, neg_one_mul, decide_eq_true h]
    refine (crossingExpansion_apply_wide n D o c).trans ?_
    rw [if_pos h]
    rfl

/-- Link between the two notions.  In the product of the expansions of all crossings, the
resolution chosen by `s` enters with the product of the coefficients of the pictures chosen,
which is `(-1)ᵏ q ^ α(Γ)`, where `k` is the number of wide edges chosen and `α(Γ)` the exponent of
the resolution. -/
theorem prod_crossingExpansion_eq_diagramResolutionExponent (n : ℕ) (D : PD) (o : D.Orientation)
    (s : Fin D.numCrossings → Bool) :
    ∏ c, crossingExpansion n D o c (crossingPicture (resolutionMarks D o c) (s c))
      = (-1) ^ (Finset.univ.filter fun c => s c = true).card
        * T (diagramResolutionExponent n D o s) := by
  have hT : ∀ (t : Finset D.Crossing) (f : D.Crossing → ℤ),
      (∏ c ∈ t, T (f c) : LaurentPolynomial ℤ) = T (∑ c ∈ t, f c) := by
    intro t f
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, T_add]
  rw [Finset.prod_congr rfl fun c _ => crossingExpansion_apply_crossingPicture n D o c (s c),
    Finset.prod_mul_distrib, hT, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
    mul_one]
  rfl

/-- Link between the two forms of the resolution of a crossing.  The coefficients of the two
pictures in the expansion of a crossing of a diagram are the coefficients
`KhovanovRozansky.crossingResolution` of the resolution of a positive crossing if the crossing
has local writhe `-1`, and of a negative crossing if it has local writhe `1`. -/
theorem crossingExpansion_apply_eq_crossingResolution (n : ℕ) (D : PD) (o : D.Orientation)
    (c : D.Crossing) (wide : Bool) :
    crossingExpansion n D o c (crossingPicture (resolutionMarks D o c) wide)
      = crossingResolution n (decide (D.sign o c = -1)) wide := by
  rw [crossingExpansion_apply_crossingPicture]
  rfl

/-- Well defined on graphs.  The exponent is attached to the resolution as a planar graph: two
choices that give the same graph `KhovanovRozansky.resolution D o s` are equal, and so have the
same exponent. -/
theorem diagramResolutionExponent_eq_of_resolution_eq (n : ℕ) (D : PD) (o : D.Orientation)
    (s s' : Fin D.numCrossings → Bool) (h : resolution D o s = resolution D o s') :
    s = s' ∧ diagramResolutionExponent n D o s = diagramResolutionExponent n D o s' := by
  have hinj : Function.Injective (resolutionMarks D o) := by
    intro c c' hc
    have h1 : D.edgeOf (c, linkOutIndex D o c) = D.edgeOf (c', linkOutIndex D o c') :=
      congrFun hc 1
    have h2 : (Quotient.mk D.edgeSetoid (c, linkOutIndex D o c))
        = Quotient.mk D.edgeSetoid (c', linkOutIndex D o c') := Sum.inl.inj h1
    have ho : o.out (c, linkOutIndex D o c) = true :=
      (out_iff_linkOutIndex D o c _).2 (Or.inr rfl)
    have ho' : o.out (c', linkOutIndex D o c') = true :=
      (out_iff_linkOutIndex D o c' _).2 (Or.inr rfl)
    rcases Quotient.exact h2 with e | e
    · exact (congrArg Prod.fst e).symm
    · rw [e, o.out_edge, ho] at ho'
      exact absurd ho' (by decide)
  have hw : resolutionWide D o s = resolutionWide D o s' := congrArg ClosedGraph.wide h
  have hf : (List.finRange D.numCrossings).filter s = (List.finRange D.numCrossings).filter s' :=
    (List.map_injective_iff.2 hinj) hw
  have hs : s = s' := by
    funext c
    have hc : c ∈ (List.finRange D.numCrossings).filter s
        ↔ c ∈ (List.finRange D.numCrossings).filter s' := by rw [hf]
    simp only [List.mem_filter, List.mem_finRange, true_and] at hc
    exact Bool.eq_iff_iff.2 hc
  exact ⟨hs, by rw [hs]⟩

/-- Link with the complex of a diagram.  The crossings that count as positive here are those that
`KhovanovRozansky.complex` takes as positive, for the link diagram seen as a tangle diagram
without end points: the exponent of a resolution is the sum of the local exponents for the signs
of the complex. -/
theorem diagramResolutionExponent_eq_sum_isPositive (n : ℕ) (D : PD) (o : D.Orientation)
    (s : Fin D.numCrossings → Bool) :
    diagramResolutionExponent n D o s
      = ∑ c : D.Crossing,
          if complex.isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c = true then
            (if s c = true then -(n : ℤ) else 1 - n)
          else (if s c = true then (n : ℤ) else n - 1) := by
  unfold diagramResolutionExponent
  refine Finset.sum_congr rfl fun c _ => ?_
  have e : complex.isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c
      = decide (D.sign o c = -1) := by
    rw [isPositive_eq_mirror_isOver, outIndex_linkOrientation, Bool.eq_iff_iff,
      decide_eq_true_iff, sign_eq_neg_one_iff]
    show (!D.isOver (c, linkOutIndex D o c)) = true ↔ D.isOver (c, linkOutIndex D o c) = false
    cases D.isOver (c, linkOutIndex D o c) <;> simp
  rw [e]
  rfl

/-- Link with the resolutions of the diagram.  A picture that enters the expansion of the crossing
`c` is a part of every resolution `KhovanovRozansky.resolution D o s` of the diagram that makes
the same choice at `c`: its wide edge, if it has one, is a wide edge of the resolution, and its
arcs are arcs of the resolution. -/
theorem crossingExpansion_subset_resolution (n : ℕ) (D : PD) (o : D.Orientation) (c : D.Crossing)
    (Γ : List (Fin 4 → D.Edge) × List (D.Edge × D.Edge)) (hΓ : crossingExpansion n D o c Γ ≠ 0)
    (s : Fin D.numCrossings → Bool) (hs : s c = !Γ.1.isEmpty) :
    Γ.1 ⊆ (resolution D o s).wide ∧ Γ.2 ⊆ (resolution D o s).arcs := by
  rcases (crossingExpansion_apply_ne_zero_iff n D o c Γ).1 hΓ with rfl | rfl
  · refine ⟨List.nil_subset _, ?_⟩
    have hc : c ∈ (List.finRange D.numCrossings).filter fun c => !s c := by
      simpa using hs
    intro a ha
    show a ∈ resolutionArcs D o s
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨c, hc, ha⟩)
  · refine ⟨?_, List.nil_subset _⟩
    have hc : c ∈ (List.finRange D.numCrossings).filter s := by
      simpa using hs
    intro t ht
    show t ∈ resolutionWide D o s
    rw [List.mem_singleton] at ht
    exact List.mem_map.2 ⟨c, hc, ht.symm⟩

/-- Conversely, every wide edge of a resolution of the diagram is the wide edge of the picture
`Γ¹` in the expansion of a crossing where the resolution chooses a wide edge. -/
theorem exists_crossingExpansion_of_mem_wide_resolution (n : ℕ) (D : PD) (o : D.Orientation)
    (s : Fin D.numCrossings → Bool) (t : Fin 4 → D.Edge) (ht : t ∈ (resolution D o s).wide) :
    ∃ c, s c = true ∧ crossingExpansion n D o c ([t], []) ≠ 0 := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (show t ∈ resolutionWide D o s from ht)
  exact ⟨c, (List.mem_filter.1 hc).2,
    (crossingExpansion_apply_ne_zero_iff n D o c _).2 (Or.inr rfl)⟩

/-- Every arc of a resolution of the diagram is an arc of the picture `Γ⁰` in the expansion of a
crossing where the resolution chooses the oriented resolution, or it is a component of the
diagram without crossings. -/
theorem exists_crossingExpansion_of_mem_arcs_resolution (n : ℕ) (D : PD) (o : D.Orientation)
    (s : Fin D.numCrossings → Bool) (a : D.Edge × D.Edge) (ha : a ∈ (resolution D o s).arcs) :
    (∃ c, s c = false ∧
        ∃ Γ : List (Fin 4 → D.Edge) × List (D.Edge × D.Edge),
          crossingExpansion n D o c Γ ≠ 0 ∧ a ∈ Γ.2) ∨
      ∃ l : Fin D.loops, a = (loopArc D l, loopArc D l) := by
  rcases List.mem_append.1 (show a ∈ resolutionArcs D o s from ha) with h | h
  · obtain ⟨c, hc, hac⟩ := List.mem_flatMap.1 h
    refine Or.inl ⟨c, by simpa using (List.mem_filter.1 hc).2, _,
      (crossingExpansion_apply_ne_zero_iff n D o c _).2 (Or.inl rfl), hac⟩
  · obtain ⟨l, -, rfl⟩ := List.mem_map.1 h
    exact Or.inr ⟨l, rfl⟩

end KhovanovRozansky.CrossingExpansionSanity
