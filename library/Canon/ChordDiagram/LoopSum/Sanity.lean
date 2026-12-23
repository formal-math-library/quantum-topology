/-
Tests for `Canon.ChordDiagram.LoopSum`: the space `Ω` of chord diagrams on numbered loops.
-/
import Canon.ChordDiagram.LoopSum
import Canon.ChordDiagram.Space.Sanity
import Canon.Lemmas.ChordDiagram.BaseChange
import Canon.Lemmas.ChordDiagram.DegreeSmall
import Canon.Lemmas.ChordDiagram.OrderCount

/-!
# Tests for the space `Ω` of chord diagrams on numbered loops

* The classes of the chord diagrams on `n` loops, for all `n`, span `Ω` over the complex numbers,
  and they satisfy the four-term relations, for instance the relation between the two diagrams
  with three chords on one loop.
* `Ω` is the direct sum of the spaces of chord diagrams with complex coefficients on `n` loops,
  by an equivalence that matches the classes of the diagrams: complexifying `Ω_n` gives the chord
  diagrams with complex coefficients.
* No class of a diagram is zero, in particular not the class of the diagram with one isolated
  chord; a complex multiple of a class vanishes only for the multiple zero; diagrams on different
  numbers of loops have different classes, and the empty diagrams on `0`, `1`, `2`, … loops are
  linearly independent; the two diagrams with two chords on one loop are linearly independent;
  on no loops there is one diagram.
-/

namespace ChordDiagram

namespace LoopSumSanity

open SpaceSanity

open scoped TensorProduct DirectSum

/-- A complex multiple of the class of a diagram, written in the summand of its number of
loops. -/
theorem smul_of (z : ℂ) (n : ℕ) (D : OnCircles n) :
    z • LoopSum.of n D = DirectSum.of (fun n => ℂ ⊗[ℚ] Space ℚ n) n (z ⊗ₜ[ℚ] Space.of ℚ D) := by
  unfold LoopSum.of
  erw [← DirectSum.of_smul]
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-! ### Generators and relations -/

/-- The classes of the chord diagrams on `n` numbered loops, for all `n`, span `Ω` over the
complex numbers. -/
theorem span_range_of :
    Submodule.span ℂ (Set.range fun p : Σ n, OnCircles n => LoopSum.of p.1 p.2) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x using DirectSum.induction_on with
  | zero => exact Submodule.zero_mem _
  | of n y =>
    induction y using TensorProduct.induction_on with
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | tmul z v =>
      obtain ⟨y, rfl⟩ := Space.mkQ_surjective ℚ v
      induction y using Finsupp.induction_linear with
      | zero =>
        rw [map_zero, TensorProduct.tmul_zero, map_zero]
        exact Submodule.zero_mem _
      | add a b ha hb =>
        rw [map_add, TensorProduct.tmul_add, map_add]
        exact Submodule.add_mem _ ha hb
      | single D r =>
        have h1 : Space.mkQ ℚ n (Finsupp.single D r) = r • Space.of ℚ D := by
          rw [Space.of_eq_mkQ, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [h1, TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← smul_of]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨n, D⟩, rfl⟩)
    | add a b ha hb =>
      rw [map_add]
      exact Submodule.add_mem _ ha hb
  | add a b ha hb => exact Submodule.add_mem _ ha hb

/-- The four-term relation in `Ω`: let the words `w` on `n` loops name the chord `b` once and
every other chord twice, and let the chord `a` be named at the place `i₁` of the loop `c₁` and at
the place `i₂` of the loop `c₂`, two different places. The four diagrams in which the missing
foot of `b` stands just before and just after the first of these feet of `a`, and just before and
just after the second, have classes with alternating sum zero. -/
theorem of_sub_of_add_of_sub_of (n : ℕ) (w : Fin n → List ℕ) (a b : ℕ) (c₁ c₂ : Fin n)
    (i₁ i₂ : ℕ) (h₁ : IsCode (insertAt w c₁ i₁ b)) (h₂ : IsCode (insertAfter w c₁ i₁ b))
    (h₃ : IsCode (insertAt w c₂ i₂ b)) (h₄ : IsCode (insertAfter w c₂ i₂ b))
    (ha₁ : (w c₁)[i₁]? = some a) (ha₂ : (w c₂)[i₂]? = some a) (hne : (c₁, i₁) ≠ (c₂, i₂)) :
    LoopSum.of n (OnCircles.mk _ h₁) - LoopSum.of n (OnCircles.mk _ h₂)
      + LoopSum.of n (OnCircles.mk _ h₃) - LoopSum.of n (OnCircles.mk _ h₄) = 0 := by
  have h := congrArg
    (fun v => DirectSum.of (fun n => ℂ ⊗[ℚ] Space ℚ n) n ((1 : ℂ) ⊗ₜ[ℚ] v))
    (Space.of_sub_of_add_of_sub_of ℚ w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne)
  simp only [TensorProduct.tmul_sub, TensorProduct.tmul_add, map_sub, map_add,
    TensorProduct.tmul_zero, map_zero] at h
  exact h

/-- A four-term relation among diagrams with three chords on one loop: the diagram of three
chords side by side and the diagram of three parallel chords have the same class in `Ω`. -/
theorem of_threeApart_eq_of_threeParallel :
    LoopSum.of 1 (OnCircles.mk ![[0, 0, 1, 1, 2, 2]] (by decide)) =
      LoopSum.of 1 (OnCircles.mk ![[0, 0, 1, 2, 2, 1]] (by decide)) := by
  unfold LoopSum.of
  rw [of_three_parallel ℚ]

/-! ### Complex coefficients -/

/-- `Ω` is the direct sum, over the number `n` of loops, of the spaces of chord diagrams on `n`
loops with complex coefficients, by a linear equivalence that matches the classes of the
diagrams: the complexification of `Ω_n` is the space of chord diagrams with complex
coefficients. -/
theorem exists_linearEquiv_directSum :
    ∃ e : LoopSum ≃ₗ[ℂ] ⨁ n : ℕ, Space ℂ n,
      ∀ (n : ℕ) (D : OnCircles n),
        e (LoopSum.of n D) = DirectSum.of (fun n => Space ℂ n) n (Space.of ℂ D) := by
  choose e he using fun n => Space.exists_baseChange_linearEquiv ℚ ℂ n
  refine ⟨DFinsupp.mapRange.linearEquiv e, fun n D => ?_⟩
  refine (DFinsupp.mapRange_single (f := fun n => e n) (hf := fun n => (e n).map_zero)
    (i := n) (b := (1 : ℂ) ⊗ₜ[ℚ] Space.of ℚ D)).trans ?_
  rw [he, one_smul]
  rfl

/-- No chord diagram has class zero in `Ω`. -/
theorem of_ne_zero (n : ℕ) (D : OnCircles n) : LoopSum.of n D ≠ 0 := by
  obtain ⟨e, he⟩ := exists_linearEquiv_directSum
  intro h
  have h1 := congrArg e h
  rw [he, map_zero] at h1
  exact Space.of_ne_zero ℂ D (DirectSum.of_injective (β := fun n => Space ℂ n) n
    (h1.trans (map_zero _).symm))

/-- The class of the diagram with one chord on one loop is not zero, although the chord is
isolated: the diagrams with an isolated chord are not divided out. -/
theorem of_oneChord_ne_zero : LoopSum.of 1 (OnCircles.mk ![[0, 0]] (by decide)) ≠ 0 :=
  of_ne_zero 1 _

/-- The class of a diagram spans a complex line: a complex multiple of it is zero only for the
multiple zero. -/
theorem smul_of_eq_zero_iff (z : ℂ) (n : ℕ) (D : OnCircles n) :
    z • LoopSum.of n D = 0 ↔ z = 0 :=
  ⟨fun h => (smul_eq_zero.mp h).resolve_right (of_ne_zero n D), fun h => by rw [h, zero_smul]⟩

/-- Diagrams on different numbers of loops have different classes in `Ω`. -/
theorem of_ne_of {n m : ℕ} (h : n ≠ m) (D : OnCircles n) (D' : OnCircles m) :
    LoopSum.of n D ≠ LoopSum.of m D' := by
  obtain ⟨e, he⟩ := exists_linearEquiv_directSum
  intro h'
  have h1 := congrArg e h'
  rw [he, he] at h1
  have h2 := DFunLike.congr_fun h1 n
  rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ h] at h2
  exact Space.of_ne_zero ℂ D h2

/-- The empty diagrams on `0`, `1`, `2`, … loops are linearly independent in `Ω`: the number of
loops is part of a diagram, and the summands of `Ω` for the different numbers of loops are
independent. -/
theorem linearIndependent_of_empty :
    LinearIndependent ℂ fun n : ℕ =>
      LoopSum.of n (OnCircles.mk (fun _ : Fin n => []) isCode_empty) := by
  obtain ⟨e, he⟩ := exists_linearEquiv_directSum
  rw [← LinearMap.linearIndependent_iff e.toLinearMap e.ker]
  rw [linearIndependent_iff]
  intro l hl
  ext n
  have h1 := DFunLike.congr_fun hl n
  rw [Finsupp.linearCombination_apply, Finsupp.sum, DirectSum.zero_apply] at h1
  have h2 : (∑ m ∈ l.support, l m • (e.toLinearMap ∘ fun n : ℕ =>
      LoopSum.of n (OnCircles.mk (fun _ : Fin n => []) isCode_empty)) m) n
      = l n • Space.of ℂ (OnCircles.mk (fun _ : Fin n => []) isCode_empty) := by
    rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single n]
    · rw [Function.comp_apply, LinearEquiv.coe_coe, he, DirectSum.smul_apply,
        DirectSum.of_eq_same]
    · intro m _ hm
      rw [Function.comp_apply, LinearEquiv.coe_coe, he, DirectSum.smul_apply,
        DirectSum.of_eq_of_ne _ _ _ hm.symm, smul_zero]
    · intro hn
      rw [Finsupp.notMem_support_iff.mp hn, zero_smul, DirectSum.zero_apply]
  rw [h2] at h1
  exact (smul_eq_zero.mp h1).resolve_right (Space.of_ne_zero ℂ _)

/-- The two diagrams with two chords on one loop, side by side and crossing, have linearly
independent classes in `Ω`. -/
theorem linearIndependent_of_twoDiagram :
    LinearIndependent ℂ ![LoopSum.of 1 (OnCircles.mk ![[0, 0, 1, 1]] (by decide)),
      LoopSum.of 1 (OnCircles.mk ![[0, 1, 0, 1]] (by decide))] := by
  obtain ⟨e, he⟩ := exists_linearEquiv_directSum
  have e0 : OnCircles.mk ![[0, 0, 1, 1]] (by decide) = twoDiagram 0 := by decide
  have e1 : OnCircles.mk ![[0, 1, 0, 1]] (by decide) = twoDiagram 1 := by decide
  rw [e0, e1, ← LinearMap.linearIndependent_iff e.toLinearMap e.ker]
  have h := (Space.linearIndependent_twoDiagram ℂ).map' (DirectSum.lof ℂ ℕ (fun n => Space ℂ n) 1)
    (LinearMap.ker_eq_bot.mpr (DirectSum.of_injective (β := fun n => Space ℂ n) 1))
  convert h using 1
  funext i
  fin_cases i
  · exact he 1 _
  · exact he 1 _

/-- On no loops there is one chord diagram, the empty one: all diagrams on `0` loops have the
same class in `Ω`. -/
theorem of_zero_eq (D D' : OnCircles 0) : LoopSum.of 0 D = LoopSum.of 0 D' := by
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  obtain ⟨w', hw', rfl⟩ := D'.exists_mk
  obtain rfl : w = w' := Subsingleton.elim _ _
  rfl

end LoopSumSanity

end ChordDiagram
