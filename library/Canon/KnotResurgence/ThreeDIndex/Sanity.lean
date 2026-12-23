/-
Tests of index structures, the 3D index and the rotated index.
-/
import Canon.KnotResurgence.CuspLoop.Sanity
import Canon.KnotResurgence.ThreeDIndex
import Canon.Lemmas.ComplementaryLemmas.ThreeDIndex.IndexStructure
import Canon.Lemmas.KnotResurgence.IndexStructureExamples
import Canon.Lemmas.KnotResurgence.FigureEightIndex
import Canon.Lemmas.KnotResurgence.FigureEightQuads

/-!
# Tests: the 3D index

* The figure-eight triangulation has an index structure; the doubled tetrahedron has none, nor
  has a gluing that forces an angle to vanish though it has generalised angle structures, nor
  one that forces a negative angle.
* With torus cusps an index structure means 1-efficiency, and with one cusp that the index exists.
* The index of the figure-eight knot at zero begins `1 - 2q`, the rotated index along the
  loop of two steps, a peripheral simple closed curve, begins `1 - 8q`; the index asks for one
  cusp, and the rotated index for a peripheral simple closed curve.
-/

noncomputable section

open Finset HahnSeries ThreeDIndex

namespace TuraevViro.GluedTetrahedra.ThreeDIndexSanity

open IdealExamples

/-! ### Index structures -/

/-- The figure-eight triangulation has an index structure: the regular angles. -/
theorem hasIndexStructure_figureEight : figureEight.HasIndexStructure := by
  refine fun _ => ⟨fun _ _ => 1 / 3, fun _ => ?_, fun e => ?_, fun _ => by norm_num⟩
  · norm_num [Fin.sum_univ_three]
  · rcases edge_cases e with rfl | rfl <;>
      erw [Fintype.sum_bool] <;>
      norm_num [edgeCount_edges_figureEight, Fin.sum_univ_three] <;>
      rw [show ∀ a b c : ℕ, (![a, b, c] : Fin 3 → ℕ) 2 = c from fun _ _ _ => rfl,
        show ∀ a b c : ℕ, (![a, b, c] : Fin 3 → ℕ) 2 = c from fun _ _ _ => rfl] <;>
      norm_num

/-- The doubled tetrahedron, with six edges, has no generalised angle structure at all. -/
theorem not_hasIndexStructure_doubled : ¬doubled.HasIndexStructure := fun h => by
  obtain ⟨α, ht, he, -⟩ := h fun _ => 0
  have a := ht false
  have b := ht true
  have e0 := he (doubled.edge false ⟨{0, 1}, rfl⟩)
  have e1 := he (doubled.edge false ⟨{0, 2}, rfl⟩)
  have e2 := he (doubled.edge false ⟨{0, 3}, rfl⟩)
  simp +decide [edgeCount_edges_doubled, TetEdge.parameterIndex, Fin.sum_univ_three] at a b e0 e1 e2
  linarith

/-- A forced angle `0` leaves generalised angle structures but no index structure. -/
theorem not_hasIndexStructure_forcedAngle : ¬ForcedAngle.gluing.HasIndexStructure := fun h => by
  obtain ⟨α, ht, he, hQ⟩ := h fun _ => 1
  have a := ht false
  have b := ht true
  have e5 := he (ForcedAngle.gluing.edge false (ForcedAngle.rep true))
  have q := hQ false
  simp [ForcedAngle.edgeCount_rep, Fin.sum_univ_three] at a b e5
  linarith

/-- The same gluing has generalised angle structures, positive at some choices of pairs. -/
theorem exists_angles_forcedAngle :
    ∃ (Q : Bool → Fin 3) (α : Bool → Fin 3 → ℝ), (∀ t, ∑ j, α t j = 1) ∧
      (∀ e, ∑ t, ∑ j, (ForcedAngle.gluing.edgeCount e t j : ℝ) * α t j = 2) ∧
      ∀ t, 0 < α t (Q t) := by
  refine ⟨fun _ => 0, fun t j => if j = 1 then if t then 1 / 2 else 0
    else if t then 1 / 4 else 1 / 2, fun t => ?_, fun e => ?_, fun t => ?_⟩
  · cases t <;> norm_num +decide [Fin.sum_univ_three]
  · rcases ForcedAngle.edge_cases e with rfl | rfl <;>
      erw [Fintype.sum_bool] <;>
      norm_num +decide [ForcedAngle.edgeCount_rep, Fin.sum_univ_three] <;>
      rw [show ∀ a b c : ℕ, (![a, b, c] : Fin 3 → ℕ) 2 = c from fun _ _ _ => rfl,
        show ∀ a b c : ℕ, (![a, b, c] : Fin 3 → ℕ) 2 = c from fun _ _ _ => rfl] <;>
      norm_num
  · cases t <;> norm_num +decide

/-- A forced negative angle leaves no index structure. -/
theorem not_hasIndexStructure_forcedNegative :
    ¬ForcedNegative.gluing.HasIndexStructure := fun h => by
  obtain ⟨α, ht, he, hQ⟩ := h fun _ => 2
  have a := ht (0 : Fin 3)
  have b := ht (1 : Fin 3)
  have e0 := he (ForcedNegative.gluing.edge 0 (ForcedNegative.rep 0))
  have e2 := he (ForcedNegative.gluing.edge 0 (ForcedNegative.rep 2))
  have q := hQ (1 : Fin 3)
  simp only [ForcedNegative.edgeCount_rep] at e0 e2
  erw [Fin.sum_univ_three] at e0 e2
  simp [Fin.sum_univ_three] at a b e0 e2
  linarith

/-- An edge of valence one forces a positive angle, which index structures allow. -/
theorem hasIndexStructure_degreeOne : DegreeOne.gluing.HasIndexStructure := by
  refine fun Q => ⟨fun t j => if t then 1 / 3 else if j = 0 then 2 else if j = Q false then 1
    else if Q false = 0 then -1 / 2 else -2, fun t => ?_, fun e => ?_, fun t => ?_⟩
  · cases t <;> (generalize Q false = q; fin_cases q <;> norm_num +decide [Fin.sum_univ_three])
  · rcases DegreeOne.edge_cases e with rfl | rfl <;>
      erw [Fintype.sum_bool] <;>
      norm_num +decide [DegreeOne.edgeCount_rep, Fin.sum_univ_three] <;>
      rw [show ∀ a b c : ℕ, (![a, b, c] : Fin 3 → ℕ) 2 = c from fun _ _ _ => rfl,
        show ∀ a b c : ℕ, (![a, b, c] : Fin 3 → ℕ) 2 = c from fun _ _ _ => rfl] <;>
      generalize Q false = q <;> fin_cases q <;> norm_num +decide
  · cases t <;> (generalize h : Q _ = q; fin_cases q <;> norm_num +decide [h])

/-! ### The figure-eight knot -/

/-- The weighted edge. -/
abbrev edgeA : figureEight.Edge := figureEight.edge false ⟨{0, 1}, rfl⟩

/-- The omitted edge. -/
abbrev edgeB : figureEight.Edge := figureEight.edge false ⟨{0, 2}, rfl⟩

theorem sum_edge {R : Type*} [AddCommMonoid R] (f : figureEight.Edge → R) :
    ∑ x, f x = f edgeA + f edgeB := by
  classical
  have h : (univ : Finset figureEight.Edge) = {edgeA, edgeB} := by
    ext x; rcases edge_cases x with rfl | rfl <;> simp
  rw [h, sum_pair edges_figureEight_ne]

theorem isOneCusped : figureEight.IsOneCusped :=
  CuspLoopSanity.isOneCusped_figureEight

/-- The loop of two steps is a peripheral simple closed curve. -/
theorem isPeripheralCurve_twoStepLoop : twoStepLoop.IsPeripheralCurve :=
  FigureEightQuads.isPeripheralCurve_of_periods (by decide +kernel)
    (by simp +decide [IndexExamples.periods, CuspLoop.flux, Fin.sum_univ_succ])

open Classical in
/-- Weights that vanish at the omitted edge are integers. -/
def weights : ℤ ≃ {k : figureEight.Edge → ℤ // k edgeB = 0} where
  toFun k := ⟨fun x => if x = edgeA then k else 0, if_neg edges_figureEight_ne.symm⟩
  invFun k := k.1 edgeA
  left_inv k := if_pos rfl
  right_inv k := Subtype.ext <| funext fun x => by
    rcases edge_cases x with rfl | rfl
    · exact if_pos rfl
    · exact (if_neg edges_figureEight_ne.symm).trans k.2.symm

/-- `e` times the row of the loop. -/
abbrev row (e : ℤ) : Bool → Fin 3 → ℤ := fun t j => e * twoStepLoop.cornerCount t j

theorem indexSummand_eq (k e : ℤ) :
    figureEight.indexSummand (row e) (weights k).1 = FigureEight.summand k (-e) := by
  have hA : (weights k).1 edgeA = k := if_pos rfl
  have hB : (weights k).1 edgeB = 0 := (weights k).2
  simp only [GluedTetrahedra.indexSummand, weightedRow, row, sum_edge, hA, hB,
    Fintype.prod_bool, cornerCount_twoStepLoop, edgeA, edgeCount_edges_figureEight]
  simp [FigureEight.summand, mul_comm 2 k, add_comm (-e)]

theorem coeff_indexSummand_eq_zero {k e d : ℤ} (h : d < FigureEight.degree k (-e)) :
    (figureEight.indexSummand (row e) (weights k).1).coeff d = 0 := by
  rw [indexSummand_eq]; exact FigureEight.coeff_summand_eq_zero h

/-- The summands of the index at `e`. -/
def indexFamily (e : ℤ) :
    SummableFamily ℤ ℤ {k : figureEight.Edge → ℤ // k edgeB = 0} where
  toFun k := figureEight.indexSummand (row e) k.1
  isPWO_iUnion_support' := by
    refine BddBelow.isWF ⟨-1, ?_⟩ |>.isPWO
    rintro d ⟨_, ⟨k, rfl⟩, hd⟩
    obtain ⟨k, rfl⟩ := weights.surjective k
    by_contra h
    have := FigureEight.le_degree k (-e)
    exact hd (coeff_indexSummand_eq_zero (by
      have := abs_nonneg k; have := abs_nonneg (-e); omega))
  finite_co_support' d := by
    refine ((Set.finite_Icc (-(d + 1)) (d + 1)).image weights).subset fun k hk => ?_
    obtain ⟨k, rfl⟩ := weights.surjective k
    refine ⟨k, ?_, rfl⟩
    by_contra h
    exact hk (coeff_indexSummand_eq_zero (by
      have := FigureEight.le_degree k (-e)
      have := abs_nonneg (-e)
      simp only [Set.mem_Icc, ← abs_le] at h
      omega))

theorem coeff_index (e d : ℤ) :
    (indexFamily e).hsum.coeff d = ∑ᶠ k, (FigureEight.summand k (-e)).coeff d := by
  rw [SummableFamily.coeff_hsum, ← finsum_comp_equiv weights]
  exact finsum_congr fun k => congrArg (fun x : LaurentSeries ℤ => x.coeff d) (indexSummand_eq k e)

theorem isThreeDIndex_indexFamily (e : ℤ) :
    figureEight.IsThreeDIndex (row e) (indexFamily e).hsum :=
  (figureEight.isThreeDIndex_iff isOneCusped edgeB _ _).2 ⟨indexFamily e, fun _ => rfl, rfl⟩

/-- The indices at all multiples of the loop. -/
def rotatedFamily : SummableFamily ℤ ℤ ℤ where
  toFun e := (indexFamily e).hsum
  isPWO_iUnion_support' := by
    refine BddBelow.isWF ⟨-1, ?_⟩ |>.isPWO
    rintro d ⟨_, ⟨e, rfl⟩, hd⟩
    by_contra h
    refine hd ((coeff_index e d).trans (finsum_eq_zero_of_forall_eq_zero fun k => ?_))
    exact FigureEight.coeff_summand_eq_zero (by
      have := FigureEight.le_degree k (-e); have := abs_nonneg k; have := abs_nonneg e
      have := abs_neg e; omega)
  finite_co_support' d := by
    refine (Set.finite_Icc (-(d + 1)) (d + 1)).subset fun e he => ?_
    by_contra h
    refine he ((coeff_index e d).trans (finsum_eq_zero_of_forall_eq_zero fun k => ?_))
    exact FigureEight.coeff_summand_eq_zero (by
      have := FigureEight.le_degree k (-e)
      have := abs_neg e
      have := abs_nonneg k
      simp only [Set.mem_Icc, ← abs_le] at h
      omega)

/-- The index at zero begins `1 - 2q`. -/
theorem threeDIndex_figureEight :
    ∃ I, figureEight.IsThreeDIndex (fun _ _ => 0) I ∧ I.coeff 0 = 1 ∧ I.coeff 2 = -2 := by
  have h := isThreeDIndex_indexFamily 0
  rw [show row 0 = fun _ _ => 0 by funext t j; simp [row]] at h
  exact ⟨_, h, by rw [coeff_index, neg_zero, FigureEight.finsum_coeff_zero, if_pos rfl],
    by rw [coeff_index, FigureEight.finsum_coeff_two]; decide⟩

/-- The index at one turn of the loop begins `-2q`, whichever edge is omitted. -/
theorem threeDIndex_shortLoop :
    ∃ I, figureEight.IsThreeDIndex (fun t j => twoStepLoop.cornerCount t j) I ∧
      I.coeff 0 = 0 ∧ I.coeff 2 = -2 ∧
      ∀ e₀, ∃ s : SummableFamily ℤ ℤ {k : figureEight.Edge → ℤ // k e₀ = 0},
        (∀ k, s k = figureEight.indexSummand (fun t j => twoStepLoop.cornerCount t j) k.1) ∧
          s.hsum = I := by
  have h := isThreeDIndex_indexFamily 1
  rw [show row 1 = fun t j => twoStepLoop.cornerCount t j by funext t j; simp [row]] at h
  exact ⟨_, h, by rw [coeff_index, FigureEight.finsum_coeff_zero]; decide,
    by rw [coeff_index, FigureEight.finsum_coeff_two]; decide,
    fun e₀ => (figureEight.isThreeDIndex_iff isOneCusped e₀ _ _).1 h⟩

/-- The rotated index along the loop begins `1 - 8q`: the multiples `0, ±1, ±2` give
`-2, -2, -2, -1, -1` at `q`. -/
theorem rotatedIndex_figureEight :
    ∃ I, figureEight.IsRotatedIndex twoStepLoop I ∧ I.coeff 0 = 1 ∧ I.coeff 2 = -8 := by
  refine ⟨rotatedFamily.hsum,
    ⟨isPeripheralCurve_twoStepLoop, rotatedFamily,
      fun e => by show GluedTetrahedra.IsThreeDIndex _ _ (indexFamily e).hsum; with_reducible exact isThreeDIndex_indexFamily e, rfl⟩,
    ?_, ?_⟩
  · rw [SummableFamily.coeff_hsum, finsum_eq_single _ 0 fun e he => ?_]
    · exact (coeff_index 0 0).trans (by rw [neg_zero, FigureEight.finsum_coeff_zero, if_pos rfl])
    · exact (coeff_index e 0).trans (by rw [FigureEight.finsum_coeff_zero, if_neg (neg_ne_zero.2 he)])
  · have v : ∀ e, (rotatedFamily e).coeff 2 = if |e| ≤ 1 then -2 else if |e| = 2 then -1 else 0 :=
      fun e => (coeff_index e 2).trans (by rw [FigureEight.finsum_coeff_two, abs_neg])
    rw [SummableFamily.coeff_hsum_eq_sum_of_subset (t := ({0, 1, -1, 2, -2} : Finset ℤ))]
    · simp only [v]; decide
    · intro e he
      simp only [Set.mem_ofPred_eq, v] at he
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      by_contra h
      rw [if_neg (by rw [abs_le]; omega), if_neg (fun h' => by
        rcases abs_choice e with h'' | h'' <;> omega)] at he
      exact he rfl

/-- Weight `1` at both edges gives the summand of weight `0`, which begins with `1`; the row of
the loop enters the summands. -/
theorem coeff_indexSummand_values :
    (figureEight.indexSummand (fun _ _ => 0) fun _ => 1).coeff 0 = 1 ∧
      (figureEight.indexSummand (fun t j => twoStepLoop.cornerCount t j) fun _ => 0).coeff 0 = 0 := by
  have h0 : (weights 0).1 = fun _ => 0 := funext fun x => by
    rcases edge_cases x with rfl | rfl
    · exact if_pos rfl
    · exact (weights 0).2
  have r0 : row 0 = fun _ _ => 0 := by funext t j; simp [row]
  have r1 : row 1 = fun t j => twoStepLoop.cornerCount t j := by funext t j; simp [row]
  refine ⟨?_, ?_⟩
  · rw [show (fun _ : figureEight.Edge => (1 : ℤ)) = fun x => (fun _ => (0 : ℤ)) x + 1 by simp,
      figureEight.indexSummand_add_const _ _ _ isOneCusped.2.2.1, ← h0, ← r0,
      indexSummand_eq, neg_zero, FigureEight.coeff_summand_origin.1]
  · rw [← h0, ← r1, coeff_indexSummand_eq_zero (show (0 : ℤ) < FigureEight.degree 0 (-1) by decide)]

/-- The three pairs of opposite edges enter separately: weight `1` at one turn starts above
degree `0`. -/
theorem coeff_indexSummand_pairs :
    (figureEight.indexSummand (row 1) (weights 1).1).coeff 0 = 0 := by
  rw [coeff_indexSummand_eq_zero (show (0 : ℤ) < FigureEight.degree 1 (-1) by decide)]

/-- The zero series is not the rotated index: the index is unique. -/
theorem not_isRotatedIndex_zero : ¬figureEight.IsRotatedIndex twoStepLoop 0 := fun h => by
  obtain ⟨I, hI, h0, -⟩ := rotatedIndex_figureEight
  rw [← h.unique hI] at h0
  simp at h0

open Classical in
/-- The summand along a linking circle of an edge is `q ^ (-1)` times one at zero: the row of an
edge only moves the weight of that edge by one. -/
theorem indexSummand_linkingLoop (k : figureEight.Edge → ℤ) :
    figureEight.indexSummand
        (fun t j => (FigureEightCusp.linkingLoop true).cornerCount t j) k =
      negVarPow (-2) * figureEight.indexSummand (fun _ _ => 0)
        (fun x => k x + if x = edgeA then 1 else 0) := by
  have hA : (if edgeA = edgeA then (1 : ℤ) else 0) = 1 := if_pos rfl
  have hB : (if edgeB = edgeA then (1 : ℤ) else 0) = 0 := if_neg edges_figureEight_ne.symm
  have hr : ∀ t j, figureEight.weightedRow (fun x => k x + if x = edgeA then 1 else 0)
      (fun _ _ => 0) t j = figureEight.weightedRow k
        (fun t j => (FigureEightCusp.linkingLoop true).cornerCount t j) t j := by
    intro t j
    simp only [weightedRow, sum_edge, hB, CuspLoopSanity.cornerCount_linkingLoop, if_true]
    ring
  have hs : ∑ x, (k x + if x = edgeA then (1 : ℤ) else 0) = ∑ x, k x + 1 := by
    simp only [sum_edge, hB, if_true]
    ring
  simp only [GluedTetrahedra.indexSummand, hr, hs, ← mul_assoc, ← negVarPow_add]
  congr 2
  ring

/-- The sense of the meridian does not matter: a loop with the opposite turning numbers has the
same rotated index. -/
theorem isRotatedIndex_neg {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    {L L' : T.CuspLoop} (hL : ∀ t j, L'.cornerCount t j = -L.cornerCount t j)
    (hL' : L'.IsPeripheralCurve) {I : LaurentSeries ℤ} (h : T.IsRotatedIndex L I) :
    T.IsRotatedIndex L' I := by
  obtain ⟨-, s, hs, rfl⟩ := h
  refine ⟨hL', SummableFamily.Equiv (Equiv.neg ℤ) s, fun e => ?_, SummableFamily.hsum_equiv _ _⟩
  rw [SummableFamily.Equiv_toFun]
  have h' : (fun t j => e * L'.cornerCount t j) = fun t j => -e * L.cornerCount t j :=
    funext fun t => funext fun j => by rw [hL]; ring
  rw [h']
  exact hs (-e)

/-! ### Which triangulations have an index -/

/-- On a triangulation with one cusp the index converges at the trivial class, or at every class,
exactly when there is an index structure, and exactly when the only connected normal surfaces of
non-negative Euler characteristic are the vertex links. -/
theorem tfae_hasIndexStructure {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    (hT : T.IsOneCusped) : List.TFAE [T.HasIndexStructure, T.IsOneEfficient,
      ∃ I, T.IsThreeDIndex 0 I, ∀ ω, ∃ I, T.IsThreeDIndex ω I] := by
  have h := ComplementaryLemmas.IndexStructure.hasIndexStructure_iff_exists_isThreeDIndex hT
  tfae_have 1 ↔ 2 := ComplementaryLemmas.IndexStructure.hasIndexStructure_iff_isOneEfficient
    (FurtherTheory.KnotResurgence.isTorusCusped_of_isOneCusped hT)
  tfae_have 1 ↔ 3 := h.1
  tfae_have 1 → 4 := h.2
  tfae_have 4 → 3 := fun h' => h' 0
  tfae_finish

/-- Index structures are the same as 1-efficiency for any number of torus cusps. -/
theorem isOneEfficient_iff_hasIndexStructure {M : Type*} [TopologicalSpace M]
    {T : GluedTetrahedra M} (hT : T.IsTorusCusped) : T.IsOneEfficient ↔ T.HasIndexStructure :=
  (ComplementaryLemmas.IndexStructure.hasIndexStructure_iff_isOneEfficient hT).symm

/-! ### Gluings without an index -/

/-- The index is defined for one cusp: there is none where two cusps leave a second direction
free, none where the signs have no meaning and none on the empty gluing. -/
theorem not_isThreeDIndex (I : LaurentSeries ℤ) :
    ¬TwoCopies.gluing.IsThreeDIndex (fun _ _ => 0) I ∧
      ¬doubled.IsThreeDIndex (fun _ _ => 0) I ∧
      ¬ForcedAngle.gluing.IsThreeDIndex (fun _ _ => 0) I ∧
      ¬EmptyGluing.gluing.IsThreeDIndex (fun _ _ => 0) I :=
  ⟨fun h => CuspLoopSanity.not_isOneCusped_disconnected.1.1 h.1,
    fun h => CuspLoopSanity.not_isOneCusped_doubled h.1,
    fun h => CuspLoopSanity.not_isOneCusped_forcedAngle.1 h.1,
    fun h => CuspLoopSanity.not_isOneCusped_disconnected.2 h.1⟩

/-- Hence there is no rotated index there. -/
theorem not_isRotatedIndex_doubled (I : LaurentSeries ℤ) :
    ¬doubled.IsRotatedIndex vertexLoop I := by
  rintro ⟨-, s, hs, -⟩
  exact CuspLoopSanity.not_isOneCusped_doubled (hs 0).1

/-- The meridian must be a simple curve: the loop run twice has indices at all its multiples, yet
no rotated index, since the index is defined along a fixed meridian. -/
theorem not_isRotatedIndex_twice :
    (∀ e : ℤ, ∃ J, figureEight.IsThreeDIndex (fun t j => e * twoStepLoop.twice.cornerCount t j) J) ∧
      ∀ I : LaurentSeries ℤ, ¬figureEight.IsRotatedIndex twoStepLoop.twice I := by
  refine ⟨fun e => ⟨(indexFamily (e * 2)).hsum, ?_⟩, fun I h => ?_⟩
  · have hc : ∀ t j, twoStepLoop.twice.cornerCount t j = 2 * twoStepLoop.cornerCount t j := by
      intro t j
      rw [cornerCount_twoStepLoop]
      cases t <;> fin_cases j <;> simp +decide [CuspLoop.cornerCount, Fin.sum_univ_succ]
    rw [show (fun t j => e * twoStepLoop.twice.cornerCount t j) = row (e * 2) by
      funext t j; simp only [row, hc]; ring]
    exact isThreeDIndex_indexFamily _
  · obtain ⟨x, γ, hγ⟩ := h.1.1
    exact CuspLoop.not_isSimpleRealization_twice
      (fun i => decide (Equiv.Perm.sign (twoStepLoop.step i).2 = 1))
      (fun i => (CuspLoop.corner_succ_iff FigureEightCusp.isOrientedIdeal_figureEight twoStepLoop
        i).trans
        (by rcases Int.units_eq_one_or (Equiv.Perm.sign (twoStepLoop.step i).2) with a | a <;>
          rcases Int.units_eq_one_or (Equiv.Perm.sign (twoStepLoop.step (i + 1)).2) with b | b <;>
          simp [a, b])) γ hγ

end TuraevViro.GluedTetrahedra.ThreeDIndexSanity

end
