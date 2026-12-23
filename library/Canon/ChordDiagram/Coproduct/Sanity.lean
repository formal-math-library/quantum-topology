/-
Tests for `Canon.ChordDiagram.Coproduct`: the coproduct of chord diagrams.
-/
import Canon.ChordDiagram.Coproduct
import Canon.Lemmas.ChordDiagram.Coproduct
import Canon.Lemmas.ChordDiagram.OrderCountTensor

/-!
# Tests for the coproduct of chord diagrams

* The formula of the source: `δ(D) = ∑ D_J ⊗ D_J̄` over all sets `J` of chords of `D`, with
  `2 ^ n` terms for a diagram with `n` chords, the term of `J` in degrees `|J|` and `n - |J|`.
* Values: the diagram without chords, the diagram `Θ` with one chord, the two diagrams with two
  chords, the diagram with three chords of which one crosses the two others, and a diagram on two
  circles.
* Properties: the coproduct is cocommutative, respects the grading and satisfies the counit law;
  `Θ` is primitive, the diagram with two crossing chords is not, and `Θ` is not group-like.
-/

noncomputable section

open scoped TensorProduct

namespace ChordDiagram

namespace CoproductSanity

open Finset

variable (R : Type*) [CommRing R]

/-- The diagram `D_J` of the source, on Gauss codes: only the chords named in `J` are kept. -/
theorem restrict_examples :
    restrict ![[0, 1, 0, 2, 1, 2]] {0, 1} = ![[0, 1, 0, 1]] ∧
      restrict ![[0, 1, 0, 2, 1, 2]] {2} = ![[2, 2]] ∧
      restrict ![[0, 1, 0, 2, 1, 2]] ∅ = ![[]] ∧
      restrict ![[0, 1, 0, 2, 1, 2]] {0, 1, 2} = ![[0, 1, 0, 2, 1, 2]] ∧
      restrict ![[0, 1], [1, 0]] {1} = ![[1], [1]] := by
  decide

/-- The branch of the definition that is taken. The sums of the tensors vanish on the four-term
relations, so that `comul` is the map that they induce on the space of chord diagrams, not the
zero default of `LinearMap.liftQOrZero`: it sends the class of a diagram to the sum of the
tensors of the diagram. -/
theorem comul_of_comulSum {k : ℕ} :
    fourTerm R k ≤ LinearMap.ker
        (Finsupp.linearCombination R
          (OnCircles.comulSum : OnCircles k → Space R k ⊗[R] Space R k)) ∧
      ∀ D : OnCircles k, comul R k (Space.of R D) = D.comulSum :=
  ⟨OnCircles.fourTerm_le_ker_comulSum R, comul_of R⟩

/-- The formula of the source. Let `D` be the diagram with the Gauss code `w`, whose letters are
the chords of `D`. The coproduct sends the class of `D` to `∑ D_J ⊗ D_J̄`, the sum over all sets
`J` of chords of `D`, where `D_J` is the diagram with the code `w` in which only the letters of
`J` are left and `D_J̄` the diagram with the code `w` in which only the other letters are
left. -/
theorem comul_of_mk {k : ℕ} {w : Fin k → List ℕ} (hw : IsCode w) :
    comul R k (Space.of R (OnCircles.mk w hw))
      = ∑ J ∈ (flat w).toFinset.powerset,
          Space.of R (OnCircles.mk (restrict w J) (hw.restrict J))
            ⊗ₜ[R] Space.of R
              (OnCircles.mk (restrict w ((flat w).toFinset \ J)) (hw.restrict _)) :=
  ChordDiagram.comul_of_mk R hw

/-- The sum of the source has `2 ^ n` terms for a diagram with `n` chords. -/
theorem card_powerset_eq_two_pow_order {k : ℕ} {w : Fin k → List ℕ} (hw : IsCode w) :
    (flat w).toFinset.powerset.card = 2 ^ (OnCircles.mk w hw).order := by
  rw [card_powerset, OnCircles.order_mk_eq_card hw]

/-- The term of `J` lies in the degrees `|J|` and `n - |J|`: the diagram `D_J` has `|J|` chords
and the diagram `D_J̄` has the other `n - |J|` chords. -/
theorem order_mk_restrict {k : ℕ} {w : Fin k → List ℕ} (hw : IsCode w) {J : Finset ℕ}
    (hJ : J ⊆ (flat w).toFinset) :
    (OnCircles.mk (restrict w J) (hw.restrict J)).order = J.card ∧
      (OnCircles.mk (restrict w ((flat w).toFinset \ J)) (hw.restrict _)).order
        = (OnCircles.mk w hw).order - J.card := by
  rw [OnCircles.order_mk_restrict hw hJ, OnCircles.order_mk_restrict hw sdiff_subset,
    card_sdiff_of_subset hJ, OnCircles.order_mk_eq_card hw]
  exact ⟨rfl, rfl⟩

/-- The coproduct of a Gauss code whose set of letters is known. -/
theorem comul_of_mk_eq_sum {k : ℕ} {w : Fin k → List ℕ} (hw : IsCode w) (L : Finset ℕ)
    (hL : (flat w).toFinset = L) :
    comul R k (Space.of R (OnCircles.mk w hw))
      = ∑ J ∈ L.powerset,
          Space.ofWords R (restrict w J) ⊗ₜ[R] Space.ofWords R (restrict w (L \ J)) := by
  rw [comul_of, OnCircles.comulSum_mk R hw, ← hL]
  rfl

/-- The diagram without chords is group-like: `δ(1) = 1 ⊗ 1`. -/
theorem comul_empty {k : ℕ} :
    comul R k (Space.of R (OnCircles.mk (fun _ => []) isCode_empty))
      = Space.of R (OnCircles.mk (fun _ => []) isCode_empty)
        ⊗ₜ[R] Space.of R (OnCircles.mk (fun _ => []) isCode_empty) := by
  rw [comul_of_mk_eq_sum R isCode_empty ∅ (by simp [flat]), powerset_empty, sum_singleton,
    show restrict (fun _ : Fin k => ([] : List ℕ)) ∅ = fun _ => [] from rfl,
    show restrict (fun _ : Fin k => ([] : List ℕ)) (∅ \ ∅) = fun _ => [] from rfl,
    Space.ofWords_of_isCode R isCode_empty]

/-- The diagram `Θ` with one chord is primitive: `δ(Θ) = Θ ⊗ 1 + 1 ⊗ Θ`. -/
theorem comul_theta :
    comul R 1 (Space.of R (OnCircles.mk ![[0, 0]] (by decide)))
      = Space.of R (OnCircles.mk ![[0, 0]] (by decide))
          ⊗ₜ[R] Space.of R (OnCircles.mk ![[]] (by decide))
        + Space.of R (OnCircles.mk ![[]] (by decide))
          ⊗ₜ[R] Space.of R (OnCircles.mk ![[0, 0]] (by decide)) := by
  rw [comul_of_mk_eq_sum R _ (insert 0 ∅) (by decide), sum_powerset_insert (notMem_empty _),
    powerset_empty, sum_singleton, sum_singleton,
    show restrict ![[0, 0]] ∅ = ![[]] by decide,
    show restrict ![[0, 0]] (insert 0 ∅ \ ∅) = ![[0, 0]] by decide,
    show restrict ![[0, 0]] (insert 0 ∅) = ![[0, 0]] by decide,
    show restrict ![[0, 0]] (insert 0 ∅ \ insert 0 ∅) = ![[]] by decide,
    Space.ofWords_of_isCode R (by decide : IsCode ![[0, 0]]),
    Space.ofWords_of_isCode R (by decide : IsCode ![[]])]
  abel

/-- The diagram `X` with two crossing chords: `δ(X) = X ⊗ 1 + 2 Θ ⊗ Θ + 1 ⊗ X`. -/
theorem comul_cross :
    comul R 1 (Space.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide)))
      = Space.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide))
          ⊗ₜ[R] Space.of R (OnCircles.mk ![[]] (by decide))
        + 2 • (Space.of R (OnCircles.mk ![[0, 0]] (by decide))
          ⊗ₜ[R] Space.of R (OnCircles.mk ![[0, 0]] (by decide)))
        + Space.of R (OnCircles.mk ![[]] (by decide))
          ⊗ₜ[R] Space.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) := by
  rw [comul_of_mk_eq_sum R _ (insert 0 (insert 1 ∅)) (by decide),
    sum_powerset_insert (by decide), sum_powerset_insert (by decide),
    sum_powerset_insert (by decide), powerset_empty]
  simp only [sum_singleton]
  rw [show restrict ![[0, 1, 0, 1]] ∅ = ![[]] by decide,
    show restrict ![[0, 1, 0, 1]] (insert 0 (insert 1 ∅) \ ∅) = ![[0, 1, 0, 1]] by decide,
    show restrict ![[0, 1, 0, 1]] (insert 0 ∅) = ![[0, 0]] by decide,
    show restrict ![[0, 1, 0, 1]] (insert 0 (insert 1 ∅) \ insert 0 ∅) = ![[1, 1]] by decide,
    show restrict ![[0, 1, 0, 1]] (insert 1 ∅) = ![[1, 1]] by decide,
    show restrict ![[0, 1, 0, 1]] (insert 0 (insert 1 ∅) \ insert 1 ∅) = ![[0, 0]] by decide,
    show restrict ![[0, 1, 0, 1]] (insert 0 (insert 1 ∅)) = ![[0, 1, 0, 1]] by decide,
    show restrict ![[0, 1, 0, 1]] (insert 0 (insert 1 ∅) \ insert 0 (insert 1 ∅)) = ![[]] by decide]
  rw [Space.ofWords_of_isCode R (by decide : IsCode ![[]]),
    Space.ofWords_of_isCode R (by decide : IsCode ![[0, 1, 0, 1]]),
    Space.ofWords_of_isCode R (by decide : IsCode ![[0, 0]]),
    Space.ofWords_of_isCode R (by decide : IsCode ![[1, 1]]),
    show OnCircles.mk ![[1, 1]] (by decide) = OnCircles.mk ![[0, 0]] (by decide) by decide]
  abel

/-- The diagram `Θ ^ 2` with two chords side by side: `δ(Θ ^ 2) = Θ ^ 2 ⊗ 1 + 2 Θ ⊗ Θ + 1 ⊗ Θ ^ 2`,
the square of `δ(Θ)`. -/
theorem comul_parallel :
    comul R 1 (Space.of R (OnCircles.mk ![[0, 0, 1, 1]] (by decide)))
      = Space.of R (OnCircles.mk ![[0, 0, 1, 1]] (by decide))
          ⊗ₜ[R] Space.of R (OnCircles.mk ![[]] (by decide))
        + 2 • (Space.of R (OnCircles.mk ![[0, 0]] (by decide))
          ⊗ₜ[R] Space.of R (OnCircles.mk ![[0, 0]] (by decide)))
        + Space.of R (OnCircles.mk ![[]] (by decide))
          ⊗ₜ[R] Space.of R (OnCircles.mk ![[0, 0, 1, 1]] (by decide)) := by
  rw [comul_of_mk_eq_sum R _ (insert 0 (insert 1 ∅)) (by decide),
    sum_powerset_insert (by decide), sum_powerset_insert (by decide),
    sum_powerset_insert (by decide), powerset_empty]
  simp only [sum_singleton]
  rw [show restrict ![[0, 0, 1, 1]] ∅ = ![[]] by decide,
    show restrict ![[0, 0, 1, 1]] (insert 0 (insert 1 ∅) \ ∅) = ![[0, 0, 1, 1]] by decide,
    show restrict ![[0, 0, 1, 1]] (insert 0 ∅) = ![[0, 0]] by decide,
    show restrict ![[0, 0, 1, 1]] (insert 0 (insert 1 ∅) \ insert 0 ∅) = ![[1, 1]] by decide,
    show restrict ![[0, 0, 1, 1]] (insert 1 ∅) = ![[1, 1]] by decide,
    show restrict ![[0, 0, 1, 1]] (insert 0 (insert 1 ∅) \ insert 1 ∅) = ![[0, 0]] by decide,
    show restrict ![[0, 0, 1, 1]] (insert 0 (insert 1 ∅)) = ![[0, 0, 1, 1]] by decide,
    show restrict ![[0, 0, 1, 1]] (insert 0 (insert 1 ∅) \ insert 0 (insert 1 ∅)) = ![[]] by decide]
  rw [Space.ofWords_of_isCode R (by decide : IsCode ![[]]),
    Space.ofWords_of_isCode R (by decide : IsCode ![[0, 0, 1, 1]]),
    Space.ofWords_of_isCode R (by decide : IsCode ![[0, 0]]),
    Space.ofWords_of_isCode R (by decide : IsCode ![[1, 1]]),
    show OnCircles.mk ![[1, 1]] (by decide) = OnCircles.mk ![[0, 0]] (by decide) by decide]
  abel

/-- The example of the source: for the diagram `D` with three chords of which one crosses the two
others, the eight tensors of `δ(D)` collect to
`D ⊗ 1 + 2 X ⊗ Θ + Θ ^ 2 ⊗ Θ + Θ ⊗ Θ ^ 2 + 2 Θ ⊗ X + 1 ⊗ D`, where `X` is the diagram with two
crossing chords and `Θ ^ 2` the diagram with two chords side by side. -/
theorem comul_three :
    comul R 1 (Space.of R (OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide)))
      = Space.of R (OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide))
          ⊗ₜ[R] Space.of R (OnCircles.mk ![[]] (by decide))
        + 2 • (Space.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide))
          ⊗ₜ[R] Space.of R (OnCircles.mk ![[0, 0]] (by decide)))
        + Space.of R (OnCircles.mk ![[0, 0, 1, 1]] (by decide))
          ⊗ₜ[R] Space.of R (OnCircles.mk ![[0, 0]] (by decide))
        + Space.of R (OnCircles.mk ![[0, 0]] (by decide))
          ⊗ₜ[R] Space.of R (OnCircles.mk ![[0, 0, 1, 1]] (by decide))
        + 2 • (Space.of R (OnCircles.mk ![[0, 0]] (by decide))
          ⊗ₜ[R] Space.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide)))
        + Space.of R (OnCircles.mk ![[]] (by decide))
          ⊗ₜ[R] Space.of R (OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide)) := by
  rw [comul_of_mk_eq_sum R _ (insert 0 (insert 1 (insert 2 ∅))) (by decide),
    sum_powerset_insert (by decide), sum_powerset_insert (by decide),
    sum_powerset_insert (by decide), sum_powerset_insert (by decide),
    sum_powerset_insert (by decide), sum_powerset_insert (by decide),
    sum_powerset_insert (by decide), powerset_empty]
  simp only [sum_singleton]
  rw [show restrict ![[0, 1, 0, 2, 1, 2]] ∅ = ![[]] by decide,
    show restrict ![[0, 1, 0, 2, 1, 2]]
        (insert 0 (insert 1 (insert 2 ∅)) \ ∅) = ![[0, 1, 0, 2, 1, 2]] by decide,
    show restrict ![[0, 1, 0, 2, 1, 2]] (insert 0 ∅) = ![[0, 0]] by decide,
    show restrict ![[0, 1, 0, 2, 1, 2]]
        (insert 0 (insert 1 (insert 2 ∅)) \ insert 0 ∅) = ![[1, 2, 1, 2]] by decide,
    show restrict ![[0, 1, 0, 2, 1, 2]] (insert 1 ∅) = ![[1, 1]] by decide,
    show restrict ![[0, 1, 0, 2, 1, 2]]
        (insert 0 (insert 1 (insert 2 ∅)) \ insert 1 ∅) = ![[0, 0, 2, 2]] by decide,
    show restrict ![[0, 1, 0, 2, 1, 2]] (insert 2 ∅) = ![[2, 2]] by decide,
    show restrict ![[0, 1, 0, 2, 1, 2]]
        (insert 0 (insert 1 (insert 2 ∅)) \ insert 2 ∅) = ![[0, 1, 0, 1]] by decide,
    show restrict ![[0, 1, 0, 2, 1, 2]] (insert 0 (insert 1 ∅)) = ![[0, 1, 0, 1]] by decide,
    show restrict ![[0, 1, 0, 2, 1, 2]]
        (insert 0 (insert 1 (insert 2 ∅)) \ insert 0 (insert 1 ∅)) = ![[2, 2]] by decide,
    show restrict ![[0, 1, 0, 2, 1, 2]] (insert 0 (insert 2 ∅)) = ![[0, 0, 2, 2]] by decide,
    show restrict ![[0, 1, 0, 2, 1, 2]]
        (insert 0 (insert 1 (insert 2 ∅)) \ insert 0 (insert 2 ∅)) = ![[1, 1]] by decide,
    show restrict ![[0, 1, 0, 2, 1, 2]] (insert 1 (insert 2 ∅)) = ![[1, 2, 1, 2]] by decide,
    show restrict ![[0, 1, 0, 2, 1, 2]]
        (insert 0 (insert 1 (insert 2 ∅)) \ insert 1 (insert 2 ∅)) = ![[0, 0]] by decide,
    show restrict ![[0, 1, 0, 2, 1, 2]]
        (insert 0 (insert 1 (insert 2 ∅))) = ![[0, 1, 0, 2, 1, 2]] by decide,
    show restrict ![[0, 1, 0, 2, 1, 2]]
        (insert 0 (insert 1 (insert 2 ∅)) \ insert 0 (insert 1 (insert 2 ∅))) = ![[]] by decide]
  rw [Space.ofWords_of_isCode R (by decide : IsCode ![[]]),
    Space.ofWords_of_isCode R (by decide : IsCode ![[0, 1, 0, 2, 1, 2]]),
    Space.ofWords_of_isCode R (by decide : IsCode ![[0, 0]]),
    Space.ofWords_of_isCode R (by decide : IsCode ![[1, 2, 1, 2]]),
    Space.ofWords_of_isCode R (by decide : IsCode ![[1, 1]]),
    Space.ofWords_of_isCode R (by decide : IsCode ![[0, 0, 2, 2]]),
    Space.ofWords_of_isCode R (by decide : IsCode ![[2, 2]]),
    Space.ofWords_of_isCode R (by decide : IsCode ![[0, 1, 0, 1]]),
    show OnCircles.mk ![[1, 2, 1, 2]] (by decide) = OnCircles.mk ![[0, 1, 0, 1]] (by decide) by
      decide,
    show OnCircles.mk ![[1, 1]] (by decide) = OnCircles.mk ![[0, 0]] (by decide) by decide,
    show OnCircles.mk ![[0, 0, 2, 2]] (by decide) = OnCircles.mk ![[0, 0, 1, 1]] (by decide) by
      decide,
    show OnCircles.mk ![[2, 2]] (by decide) = OnCircles.mk ![[0, 0]] (by decide) by decide]
  abel

/-- On two circles: the diagram with one chord joining the circles is primitive. -/
theorem comul_joining :
    comul R 2 (Space.of R (OnCircles.mk ![[0], [0]] (by decide)))
      = Space.of R (OnCircles.mk ![[0], [0]] (by decide))
          ⊗ₜ[R] Space.of R (OnCircles.mk ![[], []] (by decide))
        + Space.of R (OnCircles.mk ![[], []] (by decide))
          ⊗ₜ[R] Space.of R (OnCircles.mk ![[0], [0]] (by decide)) := by
  rw [comul_of_mk_eq_sum R _ (insert 0 ∅) (by decide),
    sum_powerset_insert (by decide), powerset_empty]
  simp only [sum_singleton]
  rw [show restrict ![[0], [0]] ∅ = ![[], []] by decide,
    show restrict ![[0], [0]] (insert 0 ∅ \ ∅) = ![[0], [0]] by decide,
    show restrict ![[0], [0]] (insert 0 ∅) = ![[0], [0]] by decide,
    show restrict ![[0], [0]] (insert 0 ∅ \ insert 0 ∅) = ![[], []] by decide]
  rw [Space.ofWords_of_isCode R (by decide : IsCode ![[], []]),
    Space.ofWords_of_isCode R (by decide : IsCode ![[0], [0]])]
  abel

/-- The coproduct is cocommutative: exchanging the two factors does not change it. -/
theorem comm_comul {k : ℕ} (x : Space R k) :
    TensorProduct.comm R (Space R k) (Space R k) (comul R k x) = comul R k x :=
  ChordDiagram.comm_comul R x

/-- The coproduct respects the grading, as in the source: it maps the part of degree `n` into
the sum over `p + q = n` of the tensor products of the parts of degrees `p` and `q`. -/
theorem comul_mem_iSup_range_map {k n : ℕ} {x : Space R k} (hx : x ∈ Space.degree R k n) :
    comul R k x ∈ ⨆ p : Fin (n + 1), LinearMap.range
      (TensorProduct.map (Space.degree R k p).subtype (Space.degree R k (n - p)).subtype) :=
  ChordDiagram.comul_mem_iSup_range_map R hx

/-- The counit law: applying the counit of the algebra of chord diagrams, the coefficient of the
diagram without chords, to one factor of the coproduct gives the element back. -/
theorem counit_comul (x : Space R 1) :
    TensorProduct.lid R (Space R 1)
        (LinearMap.rTensor (Space R 1) (Space.unitCounit R).2 (comul R 1 x)) = x ∧
      TensorProduct.rid R (Space R 1)
        (LinearMap.lTensor (Space R 1) (Space.unitCounit R).2 (comul R 1 x)) = x := by
  refine ⟨lid_rTensor_counit_comul R x, ?_⟩
  have h : TensorProduct.rid R (Space R 1)
      (LinearMap.lTensor (Space R 1) (Space.unitCounit R).2
        (TensorProduct.comm R (Space R 1) (Space R 1) (comul R 1 x)))
      = TensorProduct.lid R (Space R 1)
        (LinearMap.rTensor (Space R 1) (Space.unitCounit R).2 (comul R 1 x)) := by
    induction comul R 1 x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  rw [← ChordDiagram.comm_comul R x, h, lid_rTensor_counit_comul]

/-- Over a ring that is not zero the diagram `Θ` is not group-like, and its coproduct has both
the term of the empty set of chords and the term of the full set: `δ(Θ)` is none of `Θ ⊗ Θ`,
`Θ ⊗ 1` and `1 ⊗ Θ`. -/
theorem comul_theta_ne [Nontrivial R] :
    comul R 1 (Space.of R (OnCircles.mk ![[0, 0]] (by decide)))
        ≠ Space.of R (OnCircles.mk ![[0, 0]] (by decide))
          ⊗ₜ[R] Space.of R (OnCircles.mk ![[0, 0]] (by decide)) ∧
      comul R 1 (Space.of R (OnCircles.mk ![[0, 0]] (by decide)))
        ≠ Space.of R (OnCircles.mk ![[0, 0]] (by decide))
          ⊗ₜ[R] Space.of R (OnCircles.mk ![[]] (by decide)) ∧
      comul R 1 (Space.of R (OnCircles.mk ![[0, 0]] (by decide)))
        ≠ Space.of R (OnCircles.mk ![[]] (by decide))
          ⊗ₜ[R] Space.of R (OnCircles.mk ![[0, 0]] (by decide)) := by
  rw [comul_theta]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 := congrArg (Space.orderCountTensor R 1 1 0) h
    rw [map_add, Space.orderCountTensor_of_tmul_of, Space.orderCountTensor_of_tmul_of,
      Space.orderCountTensor_of_tmul_of, if_pos (by decide), if_neg (by decide),
      if_neg (by decide), add_zero] at h1
    exact one_ne_zero h1
  · have h1 := congrArg (Space.orderCountTensor R 1 0 1) h
    rw [map_add, Space.orderCountTensor_of_tmul_of, Space.orderCountTensor_of_tmul_of,
      if_neg (by decide), if_pos (by decide), zero_add] at h1
    exact one_ne_zero h1
  · have h1 := congrArg (Space.orderCountTensor R 1 1 0) h
    rw [map_add, Space.orderCountTensor_of_tmul_of, Space.orderCountTensor_of_tmul_of,
      if_pos (by decide), if_neg (by decide), add_zero] at h1
    exact one_ne_zero h1

/-- The diagram `X` with two crossing chords is not primitive: over the rationals `δ(X)` is not
`X ⊗ 1 + 1 ⊗ X`, because of the terms of the sets of one chord. -/
theorem comul_cross_ne :
    comul ℚ 1 (Space.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)))
      ≠ Space.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))
          ⊗ₜ[ℚ] Space.of ℚ (OnCircles.mk ![[]] (by decide))
        + Space.of ℚ (OnCircles.mk ![[]] (by decide))
          ⊗ₜ[ℚ] Space.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) := by
  rw [comul_cross]
  intro h
  have h1 := congrArg (Space.orderCountTensor ℚ 1 1 1) h
  simp only [map_add, map_nsmul, Space.orderCountTensor_of_tmul_of] at h1
  rw [if_neg (by decide), if_pos (by decide), if_neg (by decide)] at h1
  norm_num at h1

end CoproductSanity

end ChordDiagram

end
