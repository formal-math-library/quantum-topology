import Canon.Braid.Closure
import Canon.Knot.Standard
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosedBraid.FigureEight
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.Supplements.ReversedBraid
import Canon.Lemmas.Knot.TrefoilChiral
import Canon.Lemmas.Knot.TrefoilKnotted
import Canon.Lemmas.ReshetikhinTuraev.ClosedBraidLinking

/-!
# Tests for the closure of a braid

Examples and values of `Braid.IsClosure`, the closure of a braid, and of the closed braid of a
word (`Braid.IsClosedBraid`), the curve from which it is formed:

* the round circle is the closed braid of the empty word on one strand, and the closures of the
  trivial braid on one strand are exactly the trivial knots;
* the left trefoil is a closure of `σ₀⁻³` and the right trefoil is a closure of `σ₀³` on two
  strands, the closures of `σ₀⁻³` are exactly the knots isotopic to the left trefoil, and the
  unknot is not one of them;
* the figure-eight knot is a closure of `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands, the closures of this
  braid are exactly the knots isotopic to it, and the closed braids of this word are such knots;
* the closed braid of a generator on two strands, with the place and the sign of its crossing;
* the letters and the sign of the crossings: a closed braid of the word `σ₀ σ₀ σ₀`, three times
  the letter `(0, true)`, is a right trefoil and no left trefoil, and a closed braid of the word
  `σ₀⁻¹ σ₀⁻¹ σ₀⁻¹`, three times the letter `(0, false)`, is a left trefoil and no right trefoil;
* every word and every braid has a closure; the number of components is the number of cycles of
  the permutation, so that a knot is not a closure of the trivial braid on two strands;
* a closed braid of a word is unique up to equivalence, it turns counterclockwise around the
  axis, and it is the geometric braid of the word wrapped around the axis; conversely a link
  that turns counterclockwise around the axis is a closure of a braid;
* the closure of a braid is well defined up to equivalence of oriented links, whatever word is
  chosen for the braid; conjugate braids have the same closures, as have the braids
  `σ₀² σ₁³ σ₀⁴ σ₁` and `σ₀² σ₁ σ₀⁴ σ₁³` on three strands, and so have a braid and its
  stabilisations on one more strand, so that the unknot is a closure of the generator on two
  strands; inverting every letter of a word replaces the closures by their mirror images, while
  reading a word backwards may change them;
* the two components of a closure of `σ₀²` have linking number `1`, as they run the same way
  around the axis.
-/

namespace Braid

namespace ClosureSanity

open scoped Manifold

open ClosedBraid

section Examples

/-- Example. The round circle `t ↦ (cos t, sin t, 0)`, the standard unknot, is the closed braid
of the empty word on one strand. -/
theorem isClosedBraid_nil_unknot :
    IsClosedBraid ([] : List (Fin (1 - 1) × Bool)) Knot.unknot :=
  ClosedBraid.isClosedBraid_nil_unknot

/-- Example. The unknot is a closure of the trivial braid on one strand. -/
theorem isClosure_one_unknot : IsClosure (1 : BraidGroup 1) Knot.unknot :=
  ClosedBraid.isClosure_one_unknot

/-- Example, and the sign of the crossings. The left trefoil
`t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)` is a closure of the braid `σ₀⁻³` on two
strands: three negative crossings. -/
theorem isClosure_inv_cube_leftTrefoil :
    IsClosure ((BraidGroup.σ 0)⁻¹ ^ 3 : BraidGroup 2) Knot.leftTrefoil :=
  ClosedBraid.isClosure_leftTrefoil

/-- Example. The right trefoil `t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, -sin 3t)`, the
mirror image of the left trefoil, is a closure of the braid `σ₀³` on two strands: three positive
crossings. -/
theorem isClosure_cube_rightTrefoil :
    IsClosure (BraidGroup.σ 0 ^ 3 : BraidGroup 2) Knot.rightTrefoil :=
  ClosedBraid.isClosure_rightTrefoil

/-- Example. The figure-eight knot `t ↦ ((2 + cos 2t) cos 3t, (2 + cos 2t) sin 3t, sin 4t)` is a
closure of the braid `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands. -/
theorem isClosure_figureEight :
    IsClosure (BraidGroup.σ 0 * (BraidGroup.σ 1)⁻¹ * BraidGroup.σ 0 * (BraidGroup.σ 1)⁻¹ :
      BraidGroup 3) Knot.figureEight :=
  ClosedBraid.isClosure_figureEight

/-- Example. The figure-eight knot is also a closure of the braid `σ₀⁻¹ σ₁ σ₀⁻¹ σ₁` on three
strands, in which every letter is inverted. -/
theorem isClosure_figureEight_inv :
    IsClosure ((BraidGroup.σ 0)⁻¹ * BraidGroup.σ 1 * (BraidGroup.σ 0)⁻¹ * BraidGroup.σ 1 :
      BraidGroup 3) Knot.figureEight :=
  ClosedBraid.isClosure_figureEight_inv

end Examples

section Count

/-- Property. A closure of a braid `β` has as many components as the permutation of `β` has
cycles, fixed strands included. -/
theorem card_components_eq_card_cycles {n m : ℕ} {β : BraidGroup n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosure β L) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (BraidGroup.toPerm n β))) = m :=
  h.card_eq

/-- Non-example. A knot is not a closure of the trivial braid on two strands, whose closures
have two components. -/
theorem not_isClosure_one_of_knot
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ IsClosure (1 : BraidGroup 2) K := by
  intro h
  have h1 := h.card_eq
  have hf : ∀ k : Fin 2, ∃! c : Fin 2,
      (BraidGroup.toPerm 2 (1 : BraidGroup 2)).SameCycle (id c) k := by
    intro k
    rw [map_one]
    exact ⟨k, Equiv.Perm.SameCycle.refl _ _, fun c hc => Equiv.Perm.sameCycle_one.1 hc⟩
  have h2 := card_quotient_sameCycle_eq hf
  omega

/-- Non-example. A link with two components is not a closure of the generator of the braid group
on two strands, whose closures are knots. -/
theorem not_isClosure_σ_of_two_components
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2) :
    ¬ IsClosure (BraidGroup.σ 0 : BraidGroup 2) L := by
  intro h
  have h1 := h.card_eq
  have hf : ∀ k : Fin 2, ∃! c : Fin 1,
      (BraidGroup.toPerm 2 (BraidGroup.σ 0 : BraidGroup 2)).SameCycle ((fun _ => 0) c) k := by
    intro k
    refine ⟨0, ?_, fun c _ => Subsingleton.elim _ _⟩
    rw [BraidGroup.toPerm_σ_eq_swap]
    revert k
    decide
  have h2 := card_quotient_sameCycle_eq hf
  omega

/-- Non-example. The link without components is not a closed braid of the empty word on one
strand: every strand lies on a component. -/
theorem not_isClosedBraid_nil_of_empty
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0) :
    ¬ IsClosedBraid ([] : List (Fin (1 - 1) × Bool)) L := by
  rintro ⟨f, hf, -⟩
  obtain ⟨c, -⟩ := hf 0
  exact c.elim0

end Count

section Values

/-- Value. The closed braid of the generator on two strands, a closure of the generator, is a knot
that turns twice around the axis. It starts in the outer slot, at distance `2` from the axis, and is
in the inner slot, at distance `1`, after one turn. The crossing lies half a turn from the start, at
distance `3 / 2` from the axis: there the knot passes at height `-1 / 2` on its first turn, on which
it moves towards the axis, and at height `1 / 2` on its second turn, on which it moves away from the
axis. So the strand that moves away from the axis passes over the other: a positive crossing. -/
theorem isClosedBraid_σ_crossing :
    ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsClosedBraid ([(0, true)] : List (Fin (2 - 1) × Bool)) L ∧
        IsClosure (BraidGroup.mk 2 (FreeGroup.mk ([(0, true)] : List (Fin (2 - 1) × Bool)))) L ∧
        L 0 0 = !₂[2, 0, 0] ∧ L 0 Real.pi = !₂[1, 0, 0] ∧
        L 0 (Real.pi / 2) = !₂[-(3 / 2), 0, -(1 / 2)] ∧
        L 0 (3 * Real.pi / 2) = !₂[-(3 / 2), 0, 1 / 2] := by
  have hρ0 : strandPerm ([(0, true)] : List (Fin (2 - 1) × Bool)) 0 = 1 := by decide
  have hρ1 : strandPerm ([(0, true)] : List (Fin (2 - 1) × Bool)) 1 = 0 := by decide
  have hf : ∀ k : Fin 2, ∃! c : Fin 1,
      (strandPerm ([(0, true)] : List (Fin (2 - 1) × Bool))).SameCycle ((fun _ => 0) c) k := by
    intro k
    refine ⟨0, ?_, fun c _ => Subsingleton.elim _ _⟩
    revert k
    decide
  have hd :
      Function.minimalPeriod (strandPerm ([(0, true)] : List (Fin (2 - 1) × Bool))) 0 = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    apply Function.minimalPeriod_eq_prime
    · rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ, Function.iterate_one,
        Function.comp_apply, hρ0, hρ1]
    · rw [Function.IsFixedPt, hρ0]
      decide
  have hexp : Complex.exp (-(Real.pi / 2) * Complex.I) = -Complex.I := by
    rw [Complex.exp_mul_I]
    simp
  have hs0 : strandPos ([(0, true)] : List (Fin (2 - 1) × Bool)) 0 Real.pi = (3 / 2, -(1 / 2)) := by
    rw [strandPos_of_mem_Ico _ _ Real.pi_pos.le (by linarith [Real.pi_pos])]
    have h1 : ((([(0, true)] : List (Fin (2 - 1) × Bool)).length : ℝ)) * (Real.pi / (2 * Real.pi))
        = 1 / 2 := by
      have := Real.pi_pos.ne'
      simp only [List.length_singleton, Nat.cast_one]
      field_simp
    rw [h1, strand_cons_of_le _ _ _ (by norm_num), halfTurn_left _ (by rfl),
      turnAngle_true_half]
    push_cast
    rw [hexp]
    simp [pagePos]
    norm_num
  have hs1 : strandPos ([(0, true)] : List (Fin (2 - 1) × Bool)) 1 Real.pi = (3 / 2, 1 / 2) := by
    rw [strandPos_of_mem_Ico _ _ Real.pi_pos.le (by linarith [Real.pi_pos])]
    have h1 : ((([(0, true)] : List (Fin (2 - 1) × Bool)).length : ℝ)) * (Real.pi / (2 * Real.pi))
        = 1 / 2 := by
      have := Real.pi_pos.ne'
      simp only [List.length_singleton, Nat.cast_one]
      field_simp
    rw [h1, strand_cons_of_le _ _ _ (by norm_num), halfTurn_right _ (by rfl),
      turnAngle_true_half]
    push_cast
    rw [hexp]
    simp [pagePos]
    norm_num
  refine ⟨closedBraid _ (fun _ => 0) hf, isClosedBraid_closedBraid _ _ hf,
    isClosure_of_isClosedBraid (isClosedBraid_closedBraid _ _ hf), ?_, ?_, ?_, ?_⟩
  · rw [closedBraid_apply, mul_zero, strandPos_zero]
    simp [cyl]
  · rw [closedBraid_apply, hd]
    have h2 : ((2 : ℕ) : ℝ) * Real.pi = 0 + 2 * Real.pi := by push_cast; ring
    rw [h2, strandPos_add_two_pi, hρ0, strandPos_zero]
    simp [cyl]
    norm_num
  · rw [closedBraid_apply, hd]
    have h2 : ((2 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi := by push_cast; ring
    rw [h2, hs0]
    simp [cyl]
  · rw [closedBraid_apply, hd]
    have h2 : ((2 : ℕ) : ℝ) * (3 * Real.pi / 2) = Real.pi + 2 * Real.pi := by push_cast; ring
    rw [h2, strandPos_add_two_pi, hρ0, hs1]
    simp [cyl]

/-- Value. On three strands the closed braid of the first generator, a closure of this generator,
has two components. The strand in the last slot, which the word does not move, closes up to the unit
circle `t ↦ (cos t, sin t, 0)`: the last slot is the one nearest to the axis. -/
theorem isClosedBraid_σ_three_strands :
    ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2,
      IsClosedBraid ([(0, true)] : List (Fin (3 - 1) × Bool)) L ∧
        IsClosure (BraidGroup.mk 3 (FreeGroup.mk ([(0, true)] : List (Fin (3 - 1) × Bool)))) L ∧
        ∀ t, L 1 t = !₂[Real.cos t, Real.sin t, 0] := by
  have hρ2 : strandPerm ([(0, true)] : List (Fin (3 - 1) × Bool)) 2 = 2 := by decide
  have hf : ∀ k : Fin 3, ∃! c : Fin 2,
      (strandPerm ([(0, true)] : List (Fin (3 - 1) × Bool))).SameCycle (![0, 2] c) k := by
    unfold ExistsUnique
    decide
  have hd : Function.minimalPeriod (strandPerm ([(0, true)] : List (Fin (3 - 1) × Bool))) 2 = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.2 hρ2
  have hpow : ∀ j : ℤ, (strandPerm ([(0, true)] : List (Fin (3 - 1) × Bool)) ^ j) 2 = 2 :=
    fun j => Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hρ2 j
  refine ⟨closedBraid _ ![0, 2] hf, isClosedBraid_closedBraid _ _ hf,
    isClosure_of_isClosedBraid (isClosedBraid_closedBraid _ _ hf), fun t => ?_⟩
  rw [closedBraid_apply]
  have h2 : (![0, 2] : Fin 2 → Fin 3) 1 = 2 := rfl
  rw [h2, hd]
  have hs : ∀ θ, strandPos ([(0, true)] : List (Fin (3 - 1) × Bool)) 2 θ = (1, 0) := by
    intro θ
    unfold strandPos
    rw [hpow]
    rcases le_or_gt ((([(0, true)] : List (Fin (3 - 1) × Bool)).length : ℝ) *
        Int.fract (θ / (2 * Real.pi))) 1 with h | h
    · rw [strand_cons_of_le _ _ _ h, halfTurn_other _ (by decide) (by decide)]
      simp [pagePos]
      norm_num
    · rw [strand_cons_of_one_le _ _ _ h.le, strand_nil]
      have : BraidGroup.adjSwap 3 ((0, true) : Fin (3 - 1) × Bool).1 2 = 2 := by decide
      rw [this]
      simp [pagePos]
      norm_num
  rw [hs]
  simp [cyl]

end Values

section Properties

/-- Property. Every word in the generators and their inverses has a closed braid. -/
theorem exists_isClosedBraid_of_word {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    ∃ (m : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
      IsClosedBraid w L :=
  ⟨_, exists_isClosedBraid w⟩

/-- Property. Every braid has a closure. -/
theorem exists_isClosure_of_braid {n : ℕ} (β : BraidGroup n) :
    ∃ (m : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
      IsClosure β L :=
  exists_link_isClosure β

/-- Property. The closed braid of a word is a closure of the braid that the word represents. -/
theorem isClosure_mk_of_isClosedBraid {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraid w L) : IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L :=
  isClosure_of_isClosedBraid h

/-- Property. The closed braid of a word is unique up to the numbering of its components and the
choice of their starting points: two closed braids of the same word are equivalent as oriented
links. -/
theorem equivalent_of_isClosedBraid {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraid w L) (h' : IsClosedBraid w L') : L.Equivalent L' :=
  h.equivalent h'

/-- Property. The components of a closed braid may be numbered in any order: a renumbering of a
closed braid of a word is a closed braid of the same word. -/
theorem isClosedBraid_reindex {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraid w L) (σ : Equiv.Perm (Fin m)) : IsClosedBraid w (L.reindex σ) :=
  h.reindex σ

/-- Property. Being a closure of a braid is a property of the oriented link type: a link
equivalent to a closure of `β`, that is, isotopic to it after a renumbering of the components, is
a closure of `β`. -/
theorem isClosure_of_equivalent {n m : ℕ} {β : BraidGroup n}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosure β L) (h' : L.Equivalent L') : IsClosure β L' :=
  h.of_equivalent h'

/-- Property. A closed braid turns counterclockwise around the axis: seen from above, every
component has positive angular velocity about the vertical axis at every time. -/
theorem angular_velocity_pos_of_isClosedBraid {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraid w L) (c : Fin m) (t : ℝ) :
    0 < L c t 0 * deriv (L c) t 1 - L c t 1 * deriv (L c) t 0 :=
  h.angular_velocity_pos c t

/-- Property. Conversely, a link that turns counterclockwise around the axis is isotopic to a
closed braid of a word: it is enough that every component has positive angular velocity about
the vertical axis at every time. -/
theorem exists_isClosedBraid_isotopic_of_angular_velocity_pos {m : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (h : ∀ c t, 0 < L c t 0 * deriv (L c) t 1 - L c t 1 * deriv (L c) t 0) :
    ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool))
      (C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
      IsClosedBraid w C ∧ L.IsotopicB C := by
  obtain ⟨n, w, C, hC, hw, hiso⟩ := IsBraided.exists_isClosedBraid_upright_isotopic h
  exact ⟨n, w, C, hw, hiso.toLink⟩

/-- Property. A link that turns counterclockwise around the axis is a closure of a braid. -/
theorem exists_isClosure_of_angular_velocity_pos {m : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (h : ∀ c t, 0 < L c t 0 * deriv (L c) t 1 - L c t 1 * deriv (L c) t 0) :
    ∃ (n : ℕ) (β : BraidGroup n), IsClosure β L :=
  IsBraided.exists_isClosure h

/-- Property. A closed braid of the word `w` is the geometric braid of `w` wrapped around the
axis: its image is the image of `Braid.geometricBraid w`, drawn in a box of height `1`, under the
map that sends the point `(x, y, h)` of the box to the point at distance `n - x` from the axis,
at the angle `2π (1 - h)` and at height `-y`. -/
theorem carrier_eq_wrapped_geometricBraid {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraid w L) :
    L.carrier = (fun p : EuclideanSpace ℝ (Fin 3) =>
      (!₂[((n : ℝ) - p 0) * Real.cos (2 * Real.pi * (1 - p 2)),
        ((n : ℝ) - p 0) * Real.sin (2 * Real.pi * (1 - p 2)), -p 1] :
          EuclideanSpace ℝ (Fin 3))) '' geometricBraid w :=
  h.carrier_eq_image_geometricBraid

end Properties

section WellDefined

/-- Property. The closure of a braid is well defined: any two closures of a braid, with their
components numbered by the same set, are equivalent as oriented links. In particular the choice
of the word that represents the braid does not matter. -/
theorem equivalent_of_isClosure {n m : ℕ} {β : BraidGroup n}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosure β L) (h' : IsClosure β L') : L.Equivalent L' :=
  h.equivalent h'

/-- Property. Closed braids of two words that represent the same braid are equivalent as oriented
links. -/
theorem equivalent_of_mk_eq {n m : ℕ} {w w' : List (Fin (n - 1) × Bool)}
    (hw : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w'))
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraid w L) (h' : IsClosedBraid w' L') : L.Equivalent L' :=
  h.equivalent_of_mk_eq hw h'

/-- Property (the first Markov move). Conjugate braids have the same closures. -/
theorem isClosure_conj_iff_isClosure {n m : ℕ} (β γ : BraidGroup n)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m} :
    IsClosure (γ * β * γ⁻¹) L ↔ IsClosure β L :=
  isClosure_conj_iff γ

/-- Property (the second Markov move). A braid `β` on `n` strands and its stabilisations have
the same closures: the stabilisations are the braids `β σₙ` and `β σₙ⁻¹` on `n + 1` strands,
where `β` is read as a braid on `n + 1` strands and `σₙ`, the generator `σ i` with `i + 1 = n`
in the numbering from `0`, crosses the last two strands. -/
theorem isClosure_stabilisation_iff_isClosure {n m : ℕ} (β : BraidGroup n) (i : Fin (n + 1 - 1))
    (hi : i.val + 1 = n) (b : Bool)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m} :
    IsClosure (BraidGroup.inclSucc n β * (if b then BraidGroup.σ i else (BraidGroup.σ i)⁻¹)) L ↔
      IsClosure β L :=
  ⟨IsClosure.destabilise i hi b, fun h => h.stabilise i hi b⟩

/-- Example (two braids on three strands with the same closures). The braids `σ₀² σ₁³ σ₀⁴ σ₁` and
`σ₀² σ₁ σ₀⁴ σ₁³` have the same closures: by the braid relation the first is the conjugate of the
second by `σ₀`, so that one Markov move of the first kind carries one to the other. -/
theorem isClosure_flype_iff {m : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m} :
    IsClosure (BraidGroup.σ 0 ^ 2 * BraidGroup.σ 1 ^ 3 * BraidGroup.σ 0 ^ 4 * BraidGroup.σ 1 :
        BraidGroup 3) L ↔
      IsClosure (BraidGroup.σ 0 ^ 2 * BraidGroup.σ 1 * BraidGroup.σ 0 ^ 4 * BraidGroup.σ 1 ^ 3 :
        BraidGroup 3) L := by
  have h : (BraidGroup.σ 0 : BraidGroup 3) * BraidGroup.σ 1 * BraidGroup.σ 0 =
      BraidGroup.σ 1 * BraidGroup.σ 0 * BraidGroup.σ 1 :=
    BraidGroup.σ_braid (i := (0 : Fin (3 - 1))) (j := (1 : Fin (3 - 1))) rfl
  generalize (BraidGroup.σ 0 : BraidGroup 3) = a at h ⊢
  generalize (BraidGroup.σ 1 : BraidGroup 3) = b at h ⊢
  have h1 : ∀ k : ℕ, a ^ k * b * a = b * a * b ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc a ^ (k + 1) * b * a = a * (a ^ k * b * a) := by rw [pow_succ']; simp only [mul_assoc]
        _ = a * b * a * b ^ k := by rw [ih]; simp only [mul_assoc]
        _ = b * a * b ^ (k + 1) := by rw [h, pow_succ']; simp only [mul_assoc]
  have h2 : ∀ k : ℕ, a * b * a ^ k = b ^ k * a * b := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc a * b * a ^ (k + 1) = a * b * a ^ k * a := by rw [pow_succ]; simp only [mul_assoc]
        _ = b ^ k * (a * b * a) := by rw [ih]; simp only [mul_assoc]
        _ = b ^ (k + 1) * a * b := by rw [h, pow_succ]; simp only [mul_assoc]
  have key : a ^ 2 * b ^ 3 * a ^ 4 * b = a * (a ^ 2 * b * a ^ 4 * b ^ 3) * a⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    calc a ^ 2 * b ^ 3 * a ^ 4 * b * a = a ^ 2 * b ^ 3 * (a ^ 4 * b * a) := by
          simp only [mul_assoc]
      _ = a ^ 2 * b ^ 3 * (b * a * b ^ 4) := by rw [h1 4]
      _ = a ^ 2 * (b ^ 4 * a * b) * b ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = a ^ 2 * (a * b * a ^ 4) * b ^ 3 := by rw [h2 4]
      _ = a * (a ^ 2 * b * a ^ 4 * b ^ 3) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [key]
  exact isClosure_conj_iff a

/-- Value. The unknot is a closure of the generator of the braid group on two strands, and of
its inverse: these are the stabilisations of the trivial braid on one strand. -/
theorem isClosure_σ_unknot :
    IsClosure (BraidGroup.σ 0 : BraidGroup 2) Knot.unknot ∧
      IsClosure ((BraidGroup.σ 0)⁻¹ : BraidGroup 2) Knot.unknot := by
  have h := fun b : Bool => ClosedBraid.isClosure_one_unknot.stabilise (0 : Fin (1 + 1 - 1)) rfl b
  have h1 := h true
  have h2 := h false
  simp only [map_one, one_mul, if_true, Bool.false_eq_true, if_false] at h1 h2
  exact ⟨h1, h2⟩

/-- Value. A knot that is a closed braid of the generator on two strands, or of its inverse, is
a trivial knot. -/
theorem isotopic_unknot_of_isClosedBraid_σ (b : Bool)
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsClosedBraid ([(0, b)] : List (Fin (2 - 1) × Bool)) K) : K.IsotopicB Knot.unknot := by
  have h1 := isClosure_of_isClosedBraid h
  cases b
  · exact Knot.Link.equivalent_iff_isotopic.1 (h1.equivalent isClosure_σ_unknot.2)
  · exact Knot.Link.equivalent_iff_isotopic.1 (h1.equivalent isClosure_σ_unknot.1)

/-- Value. The closures of the trivial braid on one strand are exactly the trivial knots. -/
theorem isClosure_one_iff_isotopic_unknot
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    IsClosure (1 : BraidGroup 1) K ↔ K.IsotopicB Knot.unknot :=
  ⟨fun h => Knot.Link.equivalent_iff_isotopic.1 (h.equivalent ClosedBraid.isClosure_one_unknot),
    fun h => ClosedBraid.isClosure_one_unknot.of_isotopic h.symm⟩

/-- Value. The closures of the braid `σ₀⁻³` on two strands are exactly the knots isotopic to the
left trefoil. -/
theorem isClosure_inv_cube_iff_isotopic_leftTrefoil
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    IsClosure ((BraidGroup.σ 0)⁻¹ ^ 3 : BraidGroup 2) K ↔ K.IsotopicB Knot.leftTrefoil :=
  ⟨fun h => Knot.Link.equivalent_iff_isotopic.1 (h.equivalent ClosedBraid.isClosure_leftTrefoil),
    fun h => ClosedBraid.isClosure_leftTrefoil.of_isotopic h.symm⟩

/-- Value. The closures of the braid `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands are exactly the knots
isotopic to the figure-eight knot. -/
theorem isClosure_iff_isotopic_figureEight
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    IsClosure (BraidGroup.σ 0 * (BraidGroup.σ 1)⁻¹ * BraidGroup.σ 0 * (BraidGroup.σ 1)⁻¹ :
      BraidGroup 3) K ↔ K.IsotopicB Knot.figureEight :=
  ⟨fun h => Knot.Link.equivalent_iff_isotopic.1 (h.equivalent ClosedBraid.isClosure_figureEight),
    fun h => ClosedBraid.isClosure_figureEight.of_isotopic h.symm⟩

/-- Value. A knot that is a closed braid of the word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands is
isotopic to the figure-eight knot `t ↦ ((2 + cos 2t) cos 3t, (2 + cos 2t) sin 3t, sin 4t)`. -/
theorem isotopic_figureEight_of_isClosedBraid
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsClosedBraid ([(0, true), (1, false), (0, true), (1, false)] :
      List (Fin (3 - 1) × Bool)) K) : K.IsotopicB Knot.figureEight := by
  have h1 := isClosure_of_isClosedBraid h
  rw [ClosedBraid.mk_figureEightWord] at h1
  exact isClosure_iff_isotopic_figureEight.1 h1

/-- Value, the letter of a generator. A knot that is a closed braid of the word `σ₀ σ₀ σ₀` on two
strands, three times the letter `(0, true)`, is isotopic to the right trefoil
`t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, -sin 3t)` and not to the left trefoil, its mirror
image: the letter `(0, true)` is the generator, and it gives a positive crossing. -/
theorem isotopic_rightTrefoil_of_isClosedBraid_cube
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsClosedBraid ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool)) K) :
    K.IsotopicB Knot.rightTrefoil ∧ ¬ K.IsotopicB Knot.leftTrefoil := by
  have h1 := isClosure_of_isClosedBraid h
  have h2 : (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, true)] :
      FreeGroup (Fin (2 - 1))) = FreeGroup.of 0 ^ 3 := rfl
  rw [h2, map_pow, BraidGroup.mk_of] at h1
  have h3 : K.IsotopicB Knot.rightTrefoil :=
    Knot.Link.equivalent_iff_isotopic.1 (h1.equivalent ClosedBraid.isClosure_rightTrefoil)
  exact ⟨h3, fun h4 => Knot.not_isotopic_leftTrefoil_rightTrefoil (h4.symm.trans h3)⟩

/-- Value, the letter of the inverse of a generator. A knot that is a closed braid of the word
`σ₀⁻¹ σ₀⁻¹ σ₀⁻¹` on two strands, three times the letter `(0, false)`, is isotopic to the left
trefoil `t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)` and not to the right trefoil:
the letter `(0, false)` is the inverse of the generator, and it gives a negative crossing. -/
theorem isotopic_leftTrefoil_of_isClosedBraid_inv_cube
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsClosedBraid ([(0, false), (0, false), (0, false)] : List (Fin (2 - 1) × Bool)) K) :
    K.IsotopicB Knot.leftTrefoil ∧ ¬ K.IsotopicB Knot.rightTrefoil := by
  have h1 := isClosure_of_isClosedBraid h
  have h2 : (FreeGroup.mk [((0 : Fin (2 - 1)), false), (0, false), (0, false)] :
      FreeGroup (Fin (2 - 1))) = (FreeGroup.of 0)⁻¹ ^ 3 := rfl
  rw [h2, map_pow, map_inv, BraidGroup.mk_of] at h1
  have h3 : K.IsotopicB Knot.leftTrefoil := isClosure_inv_cube_iff_isotopic_leftTrefoil.1 h1
  exact ⟨h3, fun h4 => Knot.not_isotopic_leftTrefoil_rightTrefoil (h3.symm.trans h4)⟩

/-- Non-example. The unknot is not a closure of the braid `σ₀⁻³` on two strands: the trefoil is
knotted. -/
theorem not_isClosure_inv_cube_unknot :
    ¬ IsClosure ((BraidGroup.σ 0)⁻¹ ^ 3 : BraidGroup 2) Knot.unknot := fun h =>
  Knot.not_isotopic_leftTrefoil_unknot
    (isClosure_inv_cube_iff_isotopic_leftTrefoil.1 h).symm

/-- Non-example. The left trefoil is not a closure of the trivial braid on one strand. -/
theorem not_isClosure_one_leftTrefoil : ¬ IsClosure (1 : BraidGroup 1) Knot.leftTrefoil :=
  fun h => Knot.not_isotopic_leftTrefoil_unknot (isClosure_one_iff_isotopic_unknot.1 h)

/-- Property. The mirror image of a closed braid of a word is a closed braid of the word in which
every letter is replaced by its inverse. -/
theorem isClosedBraid_map_not_mirror {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraid w L) : IsClosedBraid (w.map fun a => (a.1, !a.2)) L.mirror :=
  h.mirror

/-- Property. Inverting every letter of a word replaces the closures of its braid by their mirror
images. -/
theorem isClosure_map_not_mirror {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L) :
    IsClosure (BraidGroup.mk n (FreeGroup.mk (w.map fun a => (a.1, !a.2)))) L.mirror := by
  obtain ⟨w', L', hw, hL', hiso⟩ := h
  obtain ⟨L'', hL'', hiso'⟩ := hL'.exists_isotopic_of_mk_eq hw
  exact (isClosure_of_isClosedBraid hL''.mirror).of_isotopic
    ((hiso'.symm.trans hiso).map _ _ _ _)

/-- Non-example, and the order of the letters. The closed braid of a word need not be a closure of the
braid of the word read backwards, as for `σ₀ σ₁⁻¹ σ₀ σ₁⁻³ σ₀³ σ₁⁻¹` on three strands. -/
theorem exists_not_isClosure_reverse :
    ∃ (w : List (Fin (3 - 1) × Bool)) (m : ℕ)
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
      IsClosedBraid w L ∧ ¬ IsClosure (BraidGroup.mk 3 (FreeGroup.mk w.reverse)) L :=
  ⟨_, Supplements.exists_isClosedBraid_not_isClosure_reverse⟩

end WellDefined

section Linking

/-- Value, orientation and sign. The two components of a closure of `σ₀²` have linking number `1`: both run the same way around the axis and both crossings are positive. -/
theorem linkingNumber_of_isClosure_sq {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2}
    (h : IsClosure (BraidGroup.σ 0 ^ 2 : BraidGroup 2) L) : L.linkingNumber 0 1 = 1 := by
  classical
  have hw : BraidGroup.mk 2 (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true)]) = BraidGroup.σ 0 ^ 2 := by
    rw [show (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true)] : FreeGroup (Fin (2 - 1))) =
      FreeGroup.of 0 ^ 2 from rfl, map_pow, BraidGroup.mk_of]
  have hf : ∀ k : Fin 2, ∃! c : Fin 2,
      (strandPerm ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))).SameCycle (id c) k := by
    unfold ExistsUnique; decide
  have hC := ClosedBraid.isClosedBraid_closedBraid _ _ hf
  have h1 := isClosure_of_isClosedBraid hC
  rw [hw] at h1
  obtain ⟨σ, hσ⟩ := (h1.equivalent h)
  have key : (closedBraid _ id hf).linkingNumber 0 1 = 1 := by
    rw [ReshetikhinTuraev.linkingNumber_eq_linkingMatrix (f := id) (w := [(0, true), (0, true)])
      (by exact ⟨hf, fun c t => ClosedBraid.closedBraid_apply _ _ hf c t⟩) (by decide)]
    decide +kernel
  rw [← hσ.linkingNumber_eq, Knot.Link.linkingNumber_reindex]
  obtain hh | hh : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
    have := σ.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
    omega
  · rw [hh.1, hh.2]; exact key
  · rw [hh.1, hh.2, Knot.Link.linkingNumber_symm]; exact key

end Linking

end ClosureSanity

end Braid
