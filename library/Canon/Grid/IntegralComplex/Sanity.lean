/-
Tests for the grid complex over the integers.
-/
import Canon.Grid.IntegralComplex
import Canon.Grid.Complex.Sanity
import Canon.Grid.Filtered.Sanity
import Canon.Lemmas.Grid.ComplexGauge

/-!
# Tests for the grid complex over the integers

The examples are the `2 × 2` grid diagram of the unknot, `Grid.Diagram.unknotTwo`, with the
sign assignment `Grid.TwoGrid.lowerRowSign`, and the `4 × 4` grid diagram of the Hopf link,
`Grid.ComplexSanity.hopf`, whose link has two components.

* The differential: its coefficients are the signed counts of empty rectangles weighted by the
  `O`s; in the unknot diagram the identity state is sent to `U_0 - U_1` times the other state and
  the other state to zero, so that the homology is `ℤ[U_0, U_1] / (U_0 - U_1)`; the differential
  squares to zero, although the count of the rectangles without signs does not; modulo `2` it is
  the differential over the field with two elements; two sign assignments give isomorphic
  complexes.
* The Maslov grading: a generator `U^m · x` has the degree `M(x) - 2 ∑ m_i`, and no other; the
  degrees in the unknot diagram; the pieces decompose the module and the differential lowers the
  degree by one.
* The Alexander filtration: a generator `U^m · x` lies in the level `s` exactly when
  `A(x) - ∑ m_i g(i) ≤ s`; the levels in the unknot diagram and, with two coordinates, in the Hopf
  diagram; the differential preserves every level.
* The three data form a filtered chain complex over the polynomial ring.
-/

namespace Grid

namespace IntegralComplexSanity

open Equiv
open ComplexSanity (hopf)
open Diagram (unknotTwo)
open TwoGrid (rect)

variable {n : ℕ}

/-! ### The three data -/

/-- The differential of the grid complex over the integers is the differential of the grid
complex over the ring of integers, for the signs of the sign assignment. -/
theorem integralGridComplex_fst (G : Diagram n) (S : SignAssignment n) :
    (G.integralGridComplex S).1 = G.gridDifferential ℤ S.sign :=
  rfl

/-- The Maslov pieces of the grid complex over the integers are the Maslov pieces of the grid
complex over the ring of integers. -/
theorem integralGridComplex_snd_fst (G : Diagram n) (S : SignAssignment n) (d : ℤ) :
    (G.integralGridComplex S).2.1 d = G.maslovPiece ℤ d :=
  rfl

/-- The levels of the Alexander filtration of the grid complex over the integers are those of
the grid complex over the ring of integers. -/
theorem integralGridComplex_snd_snd (G : Diagram n) (S : SignAssignment n)
    (s : G.Component → ℚ) : (G.integralGridComplex S).2.2 s = G.alexanderFiltration ℤ s :=
  rfl

/-! ### The differential -/

/-- The coefficient of the state `y` in the differential of the state `x` is the sum, over the
empty rectangles from `x` to `y`, of the sign of the rectangle times the monomial recording the
`O`s in the rectangle. -/
theorem differential_single_apply (G : Diagram n) (S : SignAssignment n) (x y : State n) :
    (G.integralGridComplex S).1 (Finsupp.single x 1) y =
      ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x ∧ r.tgt = y),
        (((S.sign r : ℤˣ) : ℤ) : MvPolynomial (Fin n) ℤ) *
          ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^
            (r.rect.chain (i, G.O i)).toNat :=
  ComplexSanity.gridDifferential_single_apply G ℤ S.sign (Or.inr ⟨S, rfl⟩) x y

/-- In the unknot diagram, with the sign assignment that gives `+1` to the rectangles of the
lower row and `-1` to those of the upper row, the differential of the identity state is
`U_0 - U_1` times the other state. -/
theorem unknot_differential_one :
    (unknotTwo.integralGridComplex TwoGrid.lowerRowSign).1
        (Finsupp.single (Equiv.refl (Fin 2)) 1) =
      Finsupp.single (swap 0 1) (MvPolynomial.X 0 - MvPolynomial.X 1) :=
  ComplexSanity.unknot_gridDifferential_one_int

/-- In the unknot diagram, for every sign assignment, the differential of the other state
vanishes: the two rectangles from it have opposite signs and contain no `O`. -/
theorem unknot_differential_swap (T : SignAssignment 2) :
    (unknotTwo.integralGridComplex T).1 (Finsupp.single (swap 0 1) 1) = 0 :=
  ComplexSanity.unknot_gridDifferential_swap_sign ℤ T

/-- In the unknot diagram, for every sign assignment, the differential of a chain is the other
state times the coefficient of the identity state in the chain times `± (U_0 - U_1)`. -/
theorem unknot_differential_apply (T : SignAssignment 2)
    (c : State 2 →₀ MvPolynomial (Fin 2) ℤ) :
    (unknotTwo.integralGridComplex T).1 c =
      Finsupp.single (swap 0 1)
        (c (Equiv.refl (Fin 2)) *
          ((((T.sign (rect (Equiv.refl (Fin 2)) 0 1 (by decide)) : ℤˣ) : ℤ) :
            MvPolynomial (Fin 2) ℤ) * (MvPolynomial.X 0 - MvPolynomial.X 1))) :=
  ComplexSanity.unknot_gridDifferential_apply ℤ T c

/-- The homology of the grid complex over the integers of the `2 × 2` diagram of the unknot,
for any sign assignment: there is a linear map from the cycles onto `ℤ[U_0, U_1] / (U_0 - U_1)`
whose kernel is formed by the boundaries. -/
theorem unknot_homology (T : SignAssignment 2) :
    ∃ f : LinearMap.ker (unknotTwo.integralGridComplex T).1 →ₗ[MvPolynomial (Fin 2) ℤ]
        MvPolynomial (Fin 2) ℤ ⧸
          Ideal.span {(MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ)},
      Function.Surjective f ∧
        LinearMap.ker f = (LinearMap.range (unknotTwo.integralGridComplex T).1).submoduleOf
          (LinearMap.ker (unknotTwo.integralGridComplex T).1) :=
  ComplexSanity.unknot_homology ℤ T

/-- The differential squares to zero. -/
theorem differential_comp_differential (G : Diagram n) (S : SignAssignment n) :
    (G.integralGridComplex S).1 ∘ₗ (G.integralGridComplex S).1 = 0 :=
  ComplexSanity.gridDifferential_comp_gridDifferential G ℤ S.sign

/-- The signs are needed over the integers: in the unknot diagram the count of the empty
rectangles with all signs `1` does not square to zero, so it is the differential of no sign
assignment. -/
theorem unknot_differential_ne_count (T : SignAssignment 2) :
    (unknotTwo.integralGridComplex T).1 ≠ unknotTwo.differential ℤ fun _ => 1 := by
  intro h
  have h0 : unknotTwo.differential ℤ (fun _ => 1) ∘ₗ unknotTwo.differential ℤ (fun _ => 1) = 0 := by
    rw [← h]
    exact differential_comp_differential unknotTwo T
  exact ComplexSanity.unknot_differential_comp_differential_ne_zero h0

/-- Modulo `2` the differential is the differential of the grid complex over the field with two
elements, in which all signs are `1`: the two differentials commute with the reduction of the
coefficients of the chains. -/
theorem mapRange_differential (G : Diagram n) (S : SignAssignment n)
    (c : State n →₀ MvPolynomial (Fin n) ℤ) :
    Finsupp.mapRange (MvPolynomial.map (Int.castRingHom (ZMod 2))) (map_zero _)
        ((G.integralGridComplex S).1 c) =
      G.gridDifferential (ZMod 2) (fun _ => 1)
        (Finsupp.mapRange (MvPolynomial.map (Int.castRingHom (ZMod 2))) (map_zero _) c) := by
  classical
  rw [integralGridComplex_fst, G.gridDifferential_sign ℤ S,
    G.gridDifferential_of_two_eq_zero (ZMod 2) _ (by decide)]
  set φ : MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) (ZMod 2) :=
    MvPolynomial.map (Int.castRingHom (ZMod 2)) with hφ
  have hsign : ∀ u : ℤˣ, φ ((u : ℤ) : MvPolynomial (Fin n) ℤ) = 1 := by
    intro u
    rcases Int.units_eq_one_or u with h | h
    · rw [h]
      simp
    · rw [h]
      have h2 : (-1 : MvPolynomial (Fin n) (ZMod 2)) = 1 := by
        have h3 : (-1 : ZMod 2) = 1 := by decide
        rw [← map_one (MvPolynomial.C (σ := Fin n) (R := ZMod 2)), ← map_neg, h3]
      simp [h2]
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ => rw [map_add, Finsupp.mapRange_add (map_add φ), h₁, h₂,
      Finsupp.mapRange_add (map_add φ), map_add]
  | single x p =>
    rw [Finsupp.mapRange_single]
    unfold Diagram.differential
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, Finset.smul_sum,
      Finset.smul_sum]
    have hadd : ∀ (s : Finset (EmptyRectB n))
        (f : EmptyRectB n → State n →₀ MvPolynomial (Fin n) ℤ),
        Finsupp.mapRange φ (map_zero _) (∑ r ∈ s, f r) =
          ∑ r ∈ s, Finsupp.mapRange φ (map_zero _) (f r) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha,
          Finsupp.mapRange_add (map_add φ), ih]
    rw [hadd]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finsupp.smul_single, Finsupp.smul_single, Finsupp.mapRange_single, smul_eq_mul,
      smul_eq_mul, map_mul, map_mul, hsign, map_prod]
    simp [hφ]

/-- The complexes of two sign assignments are isomorphic: an automorphism of the module over the
polynomial ring intertwines the two differentials and maps every Maslov piece and every level of
the Alexander filtration onto itself. -/
theorem exists_linearEquiv (G : Diagram n) (S₁ S₂ : SignAssignment n) :
    ∃ e : (State n →₀ MvPolynomial (Fin n) ℤ) ≃ₗ[MvPolynomial (Fin n) ℤ]
        (State n →₀ MvPolynomial (Fin n) ℤ),
      (∀ c, e ((G.integralGridComplex S₁).1 c) = (G.integralGridComplex S₂).1 (e c)) ∧
      (∀ (d : ℤ) (c : State n →₀ MvPolynomial (Fin n) ℤ),
        e c ∈ (G.integralGridComplex S₂).2.1 d ↔ c ∈ (G.integralGridComplex S₁).2.1 d) ∧
      ∀ (s : G.Component → ℚ) (c : State n →₀ MvPolynomial (Fin n) ℤ),
        e c ∈ (G.integralGridComplex S₂).2.2 s ↔ c ∈ (G.integralGridComplex S₁).2.2 s := by
  obtain ⟨e, h1, h2, h3⟩ := G.exists_linearEquiv_differential (k := ℤ) S₁ S₂
  refine ⟨e, fun c => ?_, h2, h3⟩
  rw [integralGridComplex_fst, integralGridComplex_fst, G.gridDifferential_sign ℤ S₁,
    G.gridDifferential_sign ℤ S₂]
  exact h1 c

/-! ### The Maslov grading -/

/-- A generator `U^m · x` lies in the piece of degree `d` exactly when
`M(x) - 2 (m_1 + ⋯ + m_n) = d`. -/
theorem single_monomial_mem_maslov_iff (G : Diagram n) (S : SignAssignment n) (x : State n)
    (m : Fin n →₀ ℕ) (d : ℤ) :
    Finsupp.single x (MvPolynomial.monomial m (1 : ℤ)) ∈ (G.integralGridComplex S).2.1 d ↔
      G.maslov x - 2 * ∑ i, (m i : ℤ) = d :=
  ComplexSanity.single_monomial_mem_maslovPiece_iff G ℤ x m d

/-- In the unknot diagram the identity state, at the lower left corners of the squares of the
`O`s, has Maslov grading `-1`, and only this one. -/
theorem unknot_single_one_mem_maslov_iff (T : SignAssignment 2) (d : ℤ) :
    Finsupp.single (Equiv.refl (Fin 2)) 1 ∈ (unknotTwo.integralGridComplex T).2.1 d ↔ d = -1 := by
  have h := single_monomial_mem_maslov_iff unknotTwo T (Equiv.refl (Fin 2)) 0 d
  have hM : unknotTwo.maslov (Equiv.refl (Fin 2)) = -1 := Diagram.unknotTwo_maslov_one
  rw [MvPolynomial.monomial_zero', map_one] at h
  rw [h, hM]
  simp [eq_comm]

/-- In the unknot diagram the other state has Maslov grading `0`, and only this one. -/
theorem unknot_single_swap_mem_maslov_iff (T : SignAssignment 2) (d : ℤ) :
    Finsupp.single (swap 0 1) 1 ∈ (unknotTwo.integralGridComplex T).2.1 d ↔ d = 0 := by
  have h := single_monomial_mem_maslov_iff unknotTwo T (swap 0 1) 0 d
  have hM : unknotTwo.maslov (swap 0 1) = 0 := Diagram.unknotTwo_maslov_swap
  rw [MvPolynomial.monomial_zero', map_one] at h
  rw [h, hM]
  simp [eq_comm]

/-- In the unknot diagram the product of a variable and the identity state has Maslov grading
`-1 - 2 = -3`, and only this one. -/
theorem unknot_single_X_mem_maslov_iff (T : SignAssignment 2) (i : Fin 2) (d : ℤ) :
    Finsupp.single (Equiv.refl (Fin 2)) (MvPolynomial.X i) ∈
        (unknotTwo.integralGridComplex T).2.1 d ↔ d = -3 := by
  have h := single_monomial_mem_maslov_iff unknotTwo T (Equiv.refl (Fin 2)) (Finsupp.single i 1) d
  have hM : unknotTwo.maslov (Equiv.refl (Fin 2)) = -1 := Diagram.unknotTwo_maslov_one
  rw [show (MvPolynomial.X i : MvPolynomial (Fin 2) ℤ) =
    MvPolynomial.monomial (Finsupp.single i 1) 1 from rfl, h, hM]
  have h1 : ∑ j : Fin 2, ((Finsupp.single i 1 : Fin 2 →₀ ℕ) j : ℤ) = 1 := by
    simp [Finsupp.single_apply]
  rw [h1]
  constructor <;> intro h2 <;> linarith

/-- The module is the direct sum of its Maslov pieces. -/
theorem maslov_isInternal (G : Diagram n) (S : SignAssignment n) :
    DirectSum.IsInternal fun d : ℤ => ((G.integralGridComplex S).2.1 d).toAddSubgroup :=
  G.maslovPiece_isInternal ℤ

/-- The differential lowers the Maslov grading by one. -/
theorem differential_mem_maslov (G : Diagram n) (S : SignAssignment n) (d : ℤ)
    (c : State n →₀ MvPolynomial (Fin n) ℤ) (hc : c ∈ (G.integralGridComplex S).2.1 d) :
    (G.integralGridComplex S).1 c ∈ (G.integralGridComplex S).2.1 (d - 1) :=
  ComplexSanity.gridDifferential_mem_maslovPiece G ℤ S.sign d c hc

/-! ### The Alexander filtration -/

/-- A generator `U^m · x` lies in the level `s` exactly when its filtration level
`A(x) - ∑ m_i g(i)` is at most `s`. -/
theorem single_monomial_mem_level_iff (G : Diagram n) (S : SignAssignment n) (x : State n)
    (m : Fin n →₀ ℕ) (s : G.Component → ℚ) :
    Finsupp.single x (MvPolynomial.monomial m (1 : ℤ)) ∈ (G.integralGridComplex S).2.2 s ↔
      ∀ comp : G.Component, G.alexander x comp - ∑ i ∈ G.columns comp, (m i : ℚ) ≤ s comp :=
  ComplexSanity.single_monomial_mem_alexanderFiltration_iff G ℤ x m s

/-- In the unknot diagram the identity state has Alexander grading `-1`: it lies in the level
`s` exactly when `-1 ≤ s`. -/
theorem unknot_single_one_mem_level_iff (T : SignAssignment 2) (s : unknotTwo.Component → ℚ) :
    Finsupp.single (Equiv.refl (Fin 2)) 1 ∈ (unknotTwo.integralGridComplex T).2.2 s ↔
      ∀ c, -1 ≤ s c := by
  have h := single_monomial_mem_level_iff unknotTwo T (Equiv.refl (Fin 2)) 0 s
  rw [MvPolynomial.monomial_zero', map_one] at h
  rw [h]
  refine forall_congr' fun c => ?_
  rw [show unknotTwo.alexander (Equiv.refl (Fin 2)) c = -1 from Diagram.unknotTwo_alexander_one c]
  simp

/-- In the unknot diagram the other state has Alexander grading `0`: it lies in the level `s`
exactly when `0 ≤ s`. -/
theorem unknot_single_swap_mem_level_iff (T : SignAssignment 2) (s : unknotTwo.Component → ℚ) :
    Finsupp.single (swap 0 1) 1 ∈ (unknotTwo.integralGridComplex T).2.2 s ↔ ∀ c, 0 ≤ s c := by
  have h := single_monomial_mem_level_iff unknotTwo T (swap 0 1) 0 s
  rw [MvPolynomial.monomial_zero', map_one] at h
  rw [h]
  refine forall_congr' fun c => ?_
  rw [show unknotTwo.alexander (swap 0 1) c = 0 from Diagram.unknotTwo_alexander_swap c]
  simp

/-- In the Hopf diagram the state `(1, 0, 3, 2)` has Alexander grading `1/2` for the component
through the column `0` and `-3/2` for the component through the column `1`: it lies in the level
`s` exactly when `s` is at least `1/2` at the first and at least `-3/2` at the second. -/
theorem hopf_single_mem_level_iff (T : SignAssignment 4) (s : hopf.Component → ℚ) :
    Finsupp.single (swap 0 1 * swap 2 3) 1 ∈ (hopf.integralGridComplex T).2.2 s ↔
      1 / 2 ≤ s (hopf.comp 0) ∧ -3 / 2 ≤ s (hopf.comp 1) := by
  have h := single_monomial_mem_level_iff hopf T (swap 0 1 * swap 2 3) 0 s
  have h0 : hopf.alexander (swap 0 1 * swap 2 3) (hopf.comp 0) = 1 / 2 := by
    rw [show hopf.alexander (swap 0 1 * swap 2 3) (hopf.comp 0) = mkRat 1 2 by decide]
    norm_num [Rat.mkRat_eq_div]
  have h1 : hopf.alexander (swap 0 1 * swap 2 3) (hopf.comp 1) = -3 / 2 := by
    rw [show hopf.alexander (swap 0 1 * swap 2 3) (hopf.comp 1) = mkRat (-3) 2 by decide]
    norm_num [Rat.mkRat_eq_div]
  rw [MvPolynomial.monomial_zero', map_one] at h
  rw [h, ComplexSanity.hopf_forall_component, h0, h1]
  simp

/-- The differential preserves every level of the Alexander filtration. -/
theorem differential_mem_level (G : Diagram n) (S : SignAssignment n) (s : G.Component → ℚ)
    (c : State n →₀ MvPolynomial (Fin n) ℤ) (hc : c ∈ (G.integralGridComplex S).2.2 s) :
    (G.integralGridComplex S).1 c ∈ (G.integralGridComplex S).2.2 s :=
  ComplexSanity.gridDifferential_mem_alexanderFiltration G ℤ S.sign s c hc

/-! ### The filtered chain complex -/

/-- The three data of the grid complex over the integers form a filtered chain complex over the
polynomial ring; the variable of a column has as degree the basis vector of the component of the
`O` of that column. -/
theorem isFilteredComplex (G : Diagram n) (S : SignAssignment n) :
    IsFilteredComplex (fun i : Fin n => Pi.single (G.comp i) (1 : ℚ))
      (fun e => ((G.integralGridComplex S).2.1 e).toAddSubgroup) (G.integralGridComplex S).2.2
      (G.integralGridComplex S).1 :=
  FilteredSanity.gridComplex_int G S

end IntegralComplexSanity

end Grid
