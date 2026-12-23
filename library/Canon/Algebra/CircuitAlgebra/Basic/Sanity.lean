import Canon.Algebra.CircuitAlgebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.IntervalCases

universe u v

namespace CircuitAlgebra.Sanity

/-- Plumbing (pure Mathlib): a point of period `6` that is not of period `1`, `2` or `3` has
minimal period `6`. Cited by `pair_id_comp_cup`. -/
theorem minimalPeriod_eq_six {X : Type*} {f : X → X} {x : X} (h6 : f^[6] x = x)
    (h1 : f^[1] x ≠ x) (h2 : f^[2] x ≠ x) (h3 : f^[3] x ≠ x) :
    Function.minimalPeriod f x = 6 := by
  have hp : Function.IsPeriodicPt f 6 x := h6
  have hpos := hp.minimalPeriod_pos (by norm_num)
  have hdvd := hp.minimalPeriod_dvd
  have hper := Function.isPeriodicPt_minimalPeriod f x
  have hle := Nat.le_of_dvd (by norm_num) hdvd
  obtain ⟨m, hm⟩ : ∃ m, Function.minimalPeriod f x = m := ⟨_, rfl⟩
  rw [hm] at hpos hdvd hper hle ⊢
  interval_cases m
  exacts [absurd hper h1, absurd hper h2, absurd hper h3, by omega, by omega, rfl]

/-- The cup with `c` closed circles: no inputs (`k = 0`: the input family is Mathlib's
`Fin.elim0` over the empty index type `Fin 0`), output legs `0` and `1` paired. -/
def cupN (c : ℕ) : WiringDiagram Fin.elim0 2 where
  pair := Sum.elim (fun i => .inl i.rev) (fun p => p.1.elim0)
  pair_involutive := by intro x; revert x; decide
  pair_ne := by decide
  circles := c

/-- The cap with `c` closed circles: one input of two legs, no outputs, the two input legs
paired. -/
def capN (c : ℕ) : WiringDiagram (fun _ : Fin 1 => 2) 0 where
  pair := Sum.elim (fun i => i.elim0) (fun p => .inr ⟨p.1, p.2.rev⟩)
  pair_involutive := by intro x; revert x; decide
  pair_ne := by decide
  circles := c

/-- The cup with no closed circle. -/
abbrev cup : WiringDiagram Fin.elim0 2 := cupN 0

/-- The cap with no closed circle. -/
abbrev cap : WiringDiagram (fun _ : Fin 1 => 2) 0 := capN 0

/-- The wiring diagram with no legs and no closed circle (`k = 0`, `n = 0`). -/
def emptyDiagram : WiringDiagram Fin.elim0 0 where
  pair := fun x => x
  pair_involutive := fun _ => rfl
  pair_ne := fun x => x.elim (fun i => i.elim0) (fun p => p.1.elim0)
  circles := 0

/-- Two inputs of one leg each and two outputs, output leg `i` paired with the leg of input `i`,
no closed circle. -/
def pairTwo : WiringDiagram (fun _ : Fin 2 => 1) 2 where
  pair := Sum.elim (fun i => .inr ⟨i, 0⟩) (fun p => .inl p.1)
  pair_involutive := by intro x; revert x; decide
  pair_ne := by decide
  circles := 0

/-- A wiring diagram of the printed shape (`k = 3`, `n = 6`, `n_i = 4`, one closed circle):
output leg `o` goes to leg `o % 2` of input `o / 2`, and leg `2` of input `i` to leg `3` of input
`i + 1`. This follows the shape of the printed example, not its picture.
Catalogue: qt-def-wiring-diagram-circuit-algebras. -/
def shapeExample : WiringDiagram (fun _ : Fin 3 => 4) 6 where
  pair
    | .inl o => .inr ⟨⟨o.val / 2, by have := o.isLt; omega⟩, ⟨o.val % 2, by omega⟩⟩
    | .inr ⟨i, l⟩ =>
      if h : l.val < 2 then .inl ⟨2 * i.val + l.val, by have := i.isLt; omega⟩
      else if l.val = 2 then .inr ⟨i + 1, 3⟩ else .inr ⟨i - 1, 2⟩
  pair_involutive := by intro x; revert x; decide
  pair_ne := by decide
  circles := 1

/-- Characterisation (footnote 7: a pairing is an involution without fixed point, so the boundary
`n ∐ n_1 ∐ ⋯ ∐ n_k` of a compact 1-manifold has an even number of points): the total number of
legs is even. Catches a pairing allowed to fix a leg, or one that is not an involution (a
three-cycle on three legs).
Catalogue: qt-def-wiring-diagram-circuit-algebras. -/
theorem even_card_legs {ι : Type} [Fintype ι] {ins : ι → ℕ} {n : ℕ} (D : WiringDiagram ins n) :
    Even (n + ∑ i, ins i) := by
  classical
  let σ := Function.Involutive.toPerm D.pair D.pair_involutive
  have hσ : σ ^ 2 ^ 1 = 1 := by
    ext x
    simp [σ, sq, D.pair_involutive x]
  have hs : σ.supportᶜ = ∅ := by
    ext x
    simp [σ, Equiv.Perm.mem_support, D.pair_ne x]
  have h := Equiv.Perm.card_compl_support_modEq (p := 2) (n := 1) hσ
  rw [hs, Finset.card_empty, Fintype.card_sum, Fintype.card_sigma] at h
  simp only [Fintype.card_fin] at h
  exact Nat.even_iff.mpr h.symm

/-- Non-instance (footnote 7): a single loose leg cannot be paired, so there is no wiring diagram
with one output and no inputs. Catches a pairing allowed to fix a leg.
Catalogue: qt-def-wiring-diagram-circuit-algebras. -/
theorem isEmpty_one_leg : IsEmpty (WiringDiagram (Fin.elim0 : Fin 0 → ℕ) 1) := by
  refine ⟨fun D => ?_⟩
  rcases h : D.pair (.inl 0) with a | ⟨i, _⟩
  · exact D.pair_ne (.inl 0) (by rw [h, Subsingleton.elim a 0])
  · exact i.elim0

/-- Characterisation (Definition 2.9, where a wiring diagram is given by a pairing of its legs
together with a number of closed circles): two wiring diagrams with the same pairing are equal
exactly when their circle counts are equal. Catches a carrier that forgets the closed circles.
Catalogue: qt-def-wiring-diagram-circuit-algebras. -/
theorem mk_eq_mk_iff_circles {ι : Type} [Fintype ι] {ins : ι → ℕ} {n : ℕ}
    (p : Fin n ⊕ (Σ i, Fin (ins i)) → Fin n ⊕ (Σ i, Fin (ins i)))
    (h₁ : Function.Involutive p) (h₂ : ∀ x, p x ≠ x) (c c' : ℕ) :
    WiringDiagram.mk p h₁ h₂ c = WiringDiagram.mk p h₁ h₂ c' ↔ c = c' := by
  simp

/-- Catches a circle count that drops the new circles, the outer or the inner circles, or counts orbits of the product of the two involutions
(which gives `a + b + 2`).
Catalogue: qt-con-composition-of-wiring-diagrams. -/
theorem circles_capN_comp_cupN (a b : ℕ) :
    ((capN a).comp fun _ => cupN b).circles = a + b + 1 := by
  unfold WiringDiagram.comp
  simp only [capN, cupN, Finset.univ_unique, Finset.sum_singleton]
  rw [Nat.card_eq_one_iff_exists.mpr ?_]
  refine ⟨⟨Quot.mk _ (Sum.inr (Sum.inl ⟨0, 0⟩)), ?_⟩, ?_⟩
  · rintro ((a | ⟨⟨_, i⟩, _⟩) | (g | g)) _
    · exact a.elim0
    · exact i.elim0
    · simp
    · simp
  · rintro ⟨c, -⟩
    apply Subtype.ext
    induction c using Quot.ind with
    | _ x =>
      rcases x with ((a | ⟨⟨_, i⟩, _⟩) | (⟨j, l⟩ | ⟨j, l⟩))
      · exact a.elim0
      · exact i.elim0
      · fin_cases j; fin_cases l
        · rfl
        · exact Quot.sound (Or.inl rfl)
      · fin_cases j; fin_cases l
        · exact Quot.sound (Or.inr rfl)
        · refine Eq.trans (b := Quot.mk _ (Sum.inr (Sum.inr ⟨0, 0⟩))) ?_ ?_
          · exact Quot.sound (Or.inl rfl)
          · exact Quot.sound (Or.inr rfl)

/-- Test (cap-cup probe, no circle before gluing): the composite has exactly one closed circle.
Catches a circle count that drops the circles created by gluing.
Catalogue: qt-con-composition-of-wiring-diagrams. -/
theorem circles_cap_comp_cup : (cap.comp fun _ => cup).circles = 1 :=
  circles_capN_comp_cupN 0 0

/-- Characterisation (after the source, where composing a cap with a cup closes a circle): the
cap-cup composite has a positive number of circles.
Catches a carrier that forgets the circle count and a count that drops new circles.
Catalogue: qt-con-composition-of-wiring-diagrams. -/
theorem circles_cap_comp_cup_pos : 0 < (cap.comp fun _ => cup).circles := by
  rw [circles_cap_comp_cup]
  exact Nat.one_pos

/-- Test (leg-following through the glued points): in the identity diagram on two legs with the
cup glued into its input, output leg `0` is paired with output leg `1` (output, glued leg, cup,
glued leg, output: three steps of the alternating walk, minimal period `6`). Catches a partner
taken at the wrong step of the walk, or a gluing of output leg `l` to another input leg.
Catalogue: qt-con-composition-of-wiring-diagrams. -/
theorem pair_id_comp_cup :
    ((WiringDiagram.id 2).comp fun _ => cup).pair (.inl 0) = .inl 1 := by
  have key : ∀ {A B : Type} (y : A ⊕ B) (h : y.isLeft = true) (a : A),
      y = Sum.inl a → y.getLeft h = a := by
    rintro _ _ _ _ _ rfl; rfl
  unfold WiringDiagram.comp
  dsimp only
  apply key
  rw [minimalPeriod_eq_six]
  · rfl
  · rfl
  · decide
  · decide
  · decide

/-- Catalogue: qt-def-circuit-algebra (auxiliary `CircuitAlgebra.WiringDiagram.id`). -/
theorem pair_id_inl (n : ℕ) (i : Fin n) : (WiringDiagram.id n).pair (.inl i) = .inr ⟨0, i⟩ :=
  rfl

/-- In the identity diagram on three legs, output leg `0` is paired with input leg `0`.
Catches the reversed identity (output `i` to input `n - 1 - i`).
Catalogue: qt-def-circuit-algebra (auxiliary `CircuitAlgebra.WiringDiagram.id`). -/
theorem pair_id_three : (WiringDiagram.id 3).pair (.inl 0) = .inr ⟨0, 0⟩ := by
  decide

/-- The identity diagram on three legs has no closed circle. Catches an identity diagram
carrying a circle.
Catalogue: qt-def-circuit-algebra (auxiliary `CircuitAlgebra.WiringDiagram.id`). -/
theorem circles_id_three : (WiringDiagram.id 3).circles = 0 := by
  decide

/-- Re-indexing `pairTwo` along the swap of its two inputs pairs output leg `0` with the
leg of input `1`, where `pairTwo` pairs it with the leg of input `0`. Catches a re-indexing that
does not move the inputs.
Catalogue: qt-def-circuit-algebra (auxiliary `CircuitAlgebra.WiringDiagram.reindex`). -/
theorem pair_reindex_swap :
    (pairTwo.reindex (Equiv.swap 0 1)).pair (.inl 0) = .inr ⟨1, 0⟩ := by
  decide

/-- Characterisation: re-indexing keeps the closed circles. Catches a re-indexing that drops them.
Catalogue: qt-def-circuit-algebra (auxiliary `CircuitAlgebra.WiringDiagram.reindex`). -/
theorem circles_reindex {ι ι' : Type} [Fintype ι] [Fintype ι'] {ins : ι → ℕ} {n : ℕ}
    (e : ι ≃ ι') (D : WiringDiagram ins n) : (D.reindex e).circles = D.circles :=
  rfl

/-- A circuit algebra of sets: `C n = ℕ` for every `n`, a wiring diagram acting by adding its
inputs. Nondegenerate: every `C n` is infinite and the action reads every input.
Catalogue: qt-def-circuit-algebra. -/
def sumCircuitAlgebra : CircuitAlgebra.{0} where
  C _ := ℕ
  act _ x := ∑ i, x i
  act_id n x := by simp
  act_comp D Ds x := by simp [Fintype.sum_sigma]
  act_reindex e _ x := Equiv.sum_comp e.symm x

/-- Characterisation (Definition 2.10): a circuit algebra is exactly a leg-graded family of sets
with an operation per wiring diagram, the identity law and the composition law. Catches an
ungraded carrier, a missing identity law, a missing composition law.
Catalogue: qt-def-circuit-algebra. -/
theorem act_mk (C : ℕ → Type u)
    (act : ∀ {ι : Type} [Fintype ι] {ins : ι → ℕ} {n : ℕ},
      WiringDiagram ins n → (∀ i, C (ins i)) → C n)
    (hid : ∀ (n : ℕ) (x : C n), act (WiringDiagram.id n) (fun _ => x) = x)
    (hcomp : ∀ {ι : Type} [Fintype ι] {ins : ι → ℕ} {n : ℕ}
      (D : WiringDiagram ins n) {κ : ι → Type} [∀ j, Fintype (κ j)]
      {ins' : ∀ j, κ j → ℕ} (Ds : ∀ j, WiringDiagram (ins' j) (ins j))
      (x : ∀ p : Σ j, κ j, C (ins' p.1 p.2)),
      act (D.comp Ds) x = act D (fun j => act (Ds j) (fun i => x ⟨j, i⟩)))
    (hre : ∀ {ι ι' : Type} [Fintype ι] [Fintype ι'] {ins : ι → ℕ} {n : ℕ} (e : ι ≃ ι')
      (D : WiringDiagram ins n) (x : ∀ i, C (ins i)),
      act (D.reindex e) (fun i' => x (e.symm i')) = act D x)
    {ι : Type} [Fintype ι] {ins : ι → ℕ} {n : ℕ} (D : WiringDiagram ins n)
    (x : ∀ i, C (ins i)) :
    (CircuitAlgebra.mk C act hid hcomp hre).act D x = act D x :=
  rfl

/-- Characterisation (identity and composition laws together): gluing a diagram `D` into the
identity diagram acts as `D`. Catches a missing identity law or composition law.
Catalogue: qt-def-circuit-algebra. -/
theorem act_id_comp (A : CircuitAlgebra.{u}) {ι : Type} [Fintype ι] {ins : ι → ℕ} {n : ℕ}
    (D : WiringDiagram ins n) (x : ∀ i, A.C (ins i)) :
    A.act ((WiringDiagram.id n).comp fun _ => D) (fun p => x p.2) = A.act D x := by
  simp only [A.act_comp]
  exact A.act_id n _

/-- Degenerate case (Definition 2.10: `C_n` for every `n ≥ 0`, an operation for every wiring
diagram, `k = 0` included): the diagram with no legs and no inputs acts as a constant, so every
circuit algebra has a circuit with no legs. Catches an ungraded carrier and operations only
for diagrams with inputs.
Catalogue: qt-def-circuit-algebra. -/
theorem nonempty_C_zero (A : CircuitAlgebra.{u}) : Nonempty (A.C 0) :=
  ⟨A.act emptyDiagram fun i => i.elim0⟩

/-- Test (Definition 2.10: one operation for each diagram with inputs `n_1, …, n_k`): in every
circuit algebra, the diagram with two inputs of one leg, each paired with an output, and the same
diagram with its two inputs listed the other way act alike on the swapped inputs. Catches a
circuit algebra whose operations on two indexings of the same inputs are unrelated (the law
`act_reindex` dropped).
Catalogue: qt-def-circuit-algebra. -/
theorem act_reindex_swap (A : CircuitAlgebra.{u}) (x : Fin 2 → A.C 1) :
    A.act ((⟨Sum.elim (fun i => .inr ⟨i, 0⟩) (fun p => .inl p.1),
        by intro y; revert y; decide, by decide, 0⟩ : WiringDiagram (fun _ : Fin 2 => 1) 2).reindex
        (Equiv.swap 0 1)) (fun i => x (Equiv.swap 0 1 i)) =
      A.act (⟨Sum.elim (fun i => .inr ⟨i, 0⟩) (fun p => .inl p.1),
        by intro y; revert y; decide, by decide, 0⟩ : WiringDiagram (fun _ : Fin 2 => 1) 2) x :=
  A.act_reindex (Equiv.swap 0 1) _ x

/-- Characterisation (Definition 2.10, composition of wiring diagrams, the composite being a
diagram with inputs `(n_ij)`): for `D` with inputs over `Fin m` and `Ds j` with inputs over
`Fin (k j)`, the composite with its inputs listed over `Fin (∑ j, k j)` acts as `D` on the actions
of the `Ds j`. Catches a circuit algebra without the law `act_reindex`.
Catalogue: qt-def-circuit-algebra. -/
theorem act_comp_fin (A : CircuitAlgebra.{u}) {m : ℕ} {ins : Fin m → ℕ} {n : ℕ}
    (D : WiringDiagram ins n) {k : Fin m → ℕ} {ins' : ∀ j, Fin (k j) → ℕ}
    (Ds : ∀ j, WiringDiagram (ins' j) (ins j)) (x : ∀ p : Σ j, Fin (k j), A.C (ins' p.1 p.2)) :
    A.act ((D.comp Ds).reindex finSigmaFinEquiv) (fun i => x (finSigmaFinEquiv.symm i)) =
      A.act D (fun j => A.act (Ds j) (fun i => x ⟨j, i⟩)) := by
  rw [A.act_reindex, A.act_comp]

section Linear

variable {R : Type u} [CommRing R] {C : ℕ → Type v} [∀ n, AddCommGroup (C n)]
  [∀ n, Module R (C n)]

/-- A linear circuit algebra over a commutative ring `R` (`R = ℤ` the printed case): `C n = R`
for every `n`, a wiring diagram acting by the product of its inputs, a multilinear map. Built
under the section's binder block, `R` implicit, so that it is a closed inhabitant.
Catalogue: qt-def-linear-circuit-algebra. -/
def prodLinear : LinearCircuitAlgebra R (fun _ => R) where
  act _ := MultilinearMap.mkPiAlgebra R _ R
  act_id n x := by simp
  act_comp D Ds x := by simp [Fintype.prod_sigma]
  act_reindex e _ x := by
    rw [MultilinearMap.mkPiAlgebra_apply, MultilinearMap.mkPiAlgebra_apply]
    exact Equiv.prod_comp e.symm x

/-- Test (the printed case `R = ℤ`): the cap acting on `3` in the two-leg slot of the product
algebra over `ℤ` gives `3`.
Catalogue: qt-def-linear-circuit-algebra. -/
theorem prodLinear_int_cap : (prodLinear (R := ℤ)).act cap (fun _ => 3) = 3 := by
  simp [prodLinear]

/-- Characterisation (Definition 2.10, the module reading): a linear circuit algebra is exactly a
multilinear operation per wiring diagram with the identity and composition laws. Catches the
tensor product read as the product (operations linear on `C_{n_1} × ⋯ × C_{n_k}`) and a
definition with a missing identity law.
Catalogue: qt-def-linear-circuit-algebra. -/
theorem linear_act_mk
    (act : ∀ {ι : Type} [Fintype ι] {ins : ι → ℕ} {n : ℕ},
      WiringDiagram ins n → MultilinearMap R (fun i => C (ins i)) (C n))
    (hid : ∀ (n : ℕ) (x : C n), act (WiringDiagram.id n) (fun _ => x) = x)
    (hcomp : ∀ {ι : Type} [Fintype ι] {ins : ι → ℕ} {n : ℕ}
      (D : WiringDiagram ins n) {κ : ι → Type} [∀ j, Fintype (κ j)]
      {ins' : ∀ j, κ j → ℕ} (Ds : ∀ j, WiringDiagram (ins' j) (ins j))
      (x : ∀ p : Σ j, κ j, C (ins' p.1 p.2)),
      act (D.comp Ds) x = act D (fun j => act (Ds j) (fun i => x ⟨j, i⟩)))
    (hre : ∀ {ι ι' : Type} [Fintype ι] [Fintype ι'] {ins : ι → ℕ} {n : ℕ} (e : ι ≃ ι')
      (D : WiringDiagram ins n) (x : ∀ i, C (ins i)),
      act (D.reindex e) (fun i' => x (e.symm i')) = act D x)
    {ι : Type} [Fintype ι] {ins : ι → ℕ} {n : ℕ} (D : WiringDiagram ins n) :
    (LinearCircuitAlgebra.mk act hid hcomp hre).act D = act D :=
  rfl

/-- Characterisation (the operation is linear on `C_{n_1} ⊗ ⋯ ⊗ C_{n_k}`, so multilinear): a zero
input gives zero. Catches the tensor product read as the product (a linear map on the product
sends a tuple with one zero entry anywhere).
Catalogue: qt-def-linear-circuit-algebra. -/
theorem linear_act_update_zero (A : LinearCircuitAlgebra R C) {ι : Type} [Fintype ι]
    [DecidableEq ι] {ins : ι → ℕ} {n : ℕ} (D : WiringDiagram ins n) (x : ∀ i, C (ins i))
    (i : ι) : A.act D (Function.update x i 0) = 0 :=
  (A.act D).map_update_zero x i

/-- Characterisation (identity and composition laws together): gluing a diagram `D` into the
identity diagram acts as `D`. Catches a missing identity law.
Catalogue: qt-def-linear-circuit-algebra. -/
theorem linear_act_id_comp (A : LinearCircuitAlgebra R C) {ι : Type} [Fintype ι] {ins : ι → ℕ}
    {n : ℕ} (D : WiringDiagram ins n) (x : ∀ i, C (ins i)) :
    A.act ((WiringDiagram.id n).comp fun _ => D) (fun p => x p.2) = A.act D x := by
  simp only [A.act_comp]
  exact A.act_id n _

/-- Test (Definition 2.10, the module reading: one linear operation for each diagram with
inputs `n_1, …, n_k`): in every linear circuit algebra, the diagram with two inputs of one leg,
each paired with an output, and the same diagram with its two inputs listed the other way act
alike on the swapped inputs. Catches a linear circuit algebra whose operations on two indexings of
the same inputs are unrelated (the law `act_reindex` dropped).
Catalogue: qt-def-linear-circuit-algebra. -/
theorem linear_act_reindex_swap (A : LinearCircuitAlgebra R C) (x : Fin 2 → C 1) :
    A.act ((⟨Sum.elim (fun i => .inr ⟨i, 0⟩) (fun p => .inl p.1),
        by intro y; revert y; decide, by decide, 0⟩ : WiringDiagram (fun _ : Fin 2 => 1) 2).reindex
        (Equiv.swap 0 1)) (fun i => x (Equiv.swap 0 1 i)) =
      A.act (⟨Sum.elim (fun i => .inr ⟨i, 0⟩) (fun p => .inl p.1),
        by intro y; revert y; decide, by decide, 0⟩ : WiringDiagram (fun _ : Fin 2 => 1) 2) x :=
  A.act_reindex (Equiv.swap 0 1) _ x

/-- Characterisation (Definition 2.10, the module reading, compatibility with composition, the
composite being a diagram with inputs `(n_ij)`): the composite with its inputs listed over
`Fin (∑ j, k j)` acts as `D` on the actions of the `Ds j`. Catches a linear circuit algebra
without the law `act_reindex`.
Catalogue: qt-def-linear-circuit-algebra. -/
theorem linear_act_comp_fin (A : LinearCircuitAlgebra R C) {m : ℕ} {ins : Fin m → ℕ} {n : ℕ}
    (D : WiringDiagram ins n) {k : Fin m → ℕ} {ins' : ∀ j, Fin (k j) → ℕ}
    (Ds : ∀ j, WiringDiagram (ins' j) (ins j)) (x : ∀ p : Σ j, Fin (k j), C (ins' p.1 p.2)) :
    A.act ((D.comp Ds).reindex finSigmaFinEquiv) (fun i => x (finSigmaFinEquiv.symm i)) =
      A.act D (fun j => A.act (Ds j) (fun i => x ⟨j, i⟩)) := by
  rw [A.act_reindex, A.act_comp]

end Linear

end CircuitAlgebra.Sanity
