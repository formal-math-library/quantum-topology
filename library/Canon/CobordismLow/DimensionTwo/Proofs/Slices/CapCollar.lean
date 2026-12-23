import Canon.CobordismLow.DimensionTwo.Proofs.Generation.PairBoxes
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.Attached
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Regular

/-!
# The collar of the standard minimum

Over the last intervals the standard minimum is an annulus without critical points, here cut
about the middle of the first time.  The cut annulus is the start of a family of such annuli
over the interval, whose circles on the middle level move to the cut unit circle of the plane of
one coordinate and the first time.

## Main definitions

* `CobordismLow.Slices.collarFamily`: the annuli over a simplex of the interval.

## Main results

* `CobordismLow.Slices.isRegular_collarFamily`: the annuli have no critical points.
-/

open CategoryTheory Simplicial Opposite Set Function Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed (labelType)
open CobordismLow.Opens (fieldBord value)
open scoped ContDiff

noncomputable section

namespace CobordismLow.Slices

/-- The indices of an edge in the first direction. -/
abbrev edgeIndex : Fin 2 → SimplexCategory := fun i ↦ ⦋1 - i.val⦌

/-- The indices of an edge in the first direction with one cut. -/
abbrev cutEdgeIndex : Fin 2 → SimplexCategory := fun i ↦ ⦋2 - 2 * i.val⦌

/-- The intervals of the collar at a stage. -/
def collarGrid : MovingGrid unitInterval (fun i ↦ (cutEdgeIndex i).len) where
  lo r j := if r = 0
    then ⟨fun u ↦ (u : ℝ) - 4 + (j : ℕ) * (3 - (u : ℝ) / 2), by fun_prop⟩
    else ⟨fun u ↦ 2 - 7 / 4 * (u : ℝ), by fun_prop⟩
  hi r j := if r = 0
    then ⟨fun u ↦ -2 + (j : ℕ) * (3 - (u : ℝ) / 2), by fun_prop⟩
    else ⟨fun u ↦ 4 - 13 / 4 * (u : ℝ), by fun_prop⟩
  lo_lt_hi r j u := by split_ifs <;> simp <;> linarith [u.2.1, u.2.2]
  monotone_lo r u j j' h := by
    have : ((j : ℕ) : ℝ) ≤ (j' : ℕ) := Nat.cast_le.2 h
    dsimp only
    split_ifs
    · show (u : ℝ) - 4 + _ ≤ _
      have : (0 : ℝ) ≤ 3 - u / 2 := by linarith [u.2.2]
      simp only [ContinuousMap.coe_mk]
      gcongr
    · exact le_rfl
  monotone_hi r u j j' h := by
    have : ((j : ℕ) : ℝ) ≤ (j' : ℕ) := Nat.cast_le.2 h
    dsimp only
    split_ifs
    · show -2 + _ ≤ (_ : ℝ)
      have : (0 : ℝ) ≤ 3 - u / 2 := by linarith [u.2.2]
      simp only [ContinuousMap.coe_mk]
      gcongr
    · exact le_rfl

/-- The times of a point of the collar. -/
def collarTimes (q : (Fin 2 → ℝ) × unitInterval) : Fin 2 → ℝ :=
  ![q.1 0, (1 - (q.2 : ℝ) / 2) * (q.1 0 * q.1 0 + q.1 1 * q.1 1)]

/-- The positions of a point of the collar: on the way from the plane to its second coordinate. -/
def collarPosition (q : (Fin 2 → ℝ) × unitInterval) : Fin 2 → ℝ :=
  ![(1 - (q.2 : ℝ)) * q.1 0 + q.2 * q.1 1, (1 - (q.2 : ℝ)) * q.1 1]

/-- The collar as a patch. -/
abbrev collarPatches : Patches unitInterval 2 1 where
  num := 1
  coords := 2
  label _ := 0
  dom _ := {q | collarTimes q ∈ collarGrid.span q.2}
  param _ q := (collarPosition q, collarTimes q)
  frame _ _ j := Pi.single j 1

/-- The points over the span: the first time between the ends, the last one above. -/
theorem mem_span_collar {q : (Fin 2 → ℝ) × unitInterval} :
    collarTimes q ∈ collarGrid.span q.2 ↔ q.1 0 ∈ Ioo ((q.2 : ℝ) - 4) (4 - (q.2 : ℝ)) ∧
      collarTimes q 1 ∈ Ioo (2 - 7 / 4 * (q.2 : ℝ)) (4 - 13 / 4 * (q.2 : ℝ)) := by
  simp only [MovingGrid.span, mem_ofPred_eq, Fin.forall_fin_two]
  norm_num [collarGrid, collarTimes]
  intros
  constructor <;> intro <;> linarith

/-- On the collar the first time is between the intervals and the plane point is not zero. -/
theorem collar_bounds {q : (Fin 2 → ℝ) × unitInterval} (hq : collarTimes q ∈ collarGrid.span q.2) :
    q.1 0 * q.1 0 < 4 ∧ q.1 1 * q.1 1 < 4 ∧ 0 < q.1 0 * q.1 0 + q.1 1 * q.1 1 := by
  obtain ⟨-, h₁, h₂⟩ := mem_span_collar.1 hq
  simp only [collarTimes, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h₁ h₂
  have h := q.2.2
  refine ⟨?_, ?_, ?_⟩ <;>
    nlinarith [h.1, h.2, mul_self_nonneg (q.1 0), mul_self_nonneg (q.1 1)]

/-- The derivative of the collar. -/
theorem deriv_collar (q : (Fin 2 → ℝ) × unitInterval) (v : Fin 2 → ℝ) :
    collarPatches.deriv (0 : Fin 1) q v = (collarPosition (v, q.2),
      ![v 0, (1 - (q.2 : ℝ) / 2) * (2 * q.1 0 * v 0 + 2 * q.1 1 * v 1)]) := by
  let A : ∀ i : Fin 2, (Fin 2 → ℝ) →L[ℝ] ℝ := fun i ↦ ContinuousLinearMap.proj i
  have hA : ∀ i, HasFDerivAt (fun w : Fin 2 → ℝ ↦ w i) (A i) q.1 := fun i ↦ hasFDerivAt_apply i q.1
  have hsq := (((hA 0).mul (hA 0)).add ((hA 1).mul (hA 1))).const_mul (1 - (q.2 : ℝ) / 2)
  have h₀ := ((hA 0).const_mul (1 - (q.2 : ℝ))).add ((hA 1).const_mul (q.2 : ℝ))
  have h₁ := (hA 1).const_mul (1 - (q.2 : ℝ))
  have hp : HasFDerivAt (fun w : Fin 2 → ℝ ↦ collarPosition (w, q.2))
      (ContinuousLinearMap.pi ![(1 - (q.2 : ℝ)) • A 0 + (q.2 : ℝ) • A 1, (1 - (q.2 : ℝ)) • A 1])
      q.1 := hasFDerivAt_pi.2 (Fin.forall_fin_two.2 ⟨by simpa [collarPosition, Pi.add_def] using h₀,
        by simpa [collarPosition] using h₁⟩)
  have ht : HasFDerivAt (fun w : Fin 2 → ℝ ↦ collarTimes (w, q.2))
      (ContinuousLinearMap.pi ![A 0, (1 - (q.2 : ℝ) / 2) •
        ((q.1 0 • A 0 + q.1 0 • A 0) + (q.1 1 • A 1 + q.1 1 • A 1))]) q.1 :=
    hasFDerivAt_pi.2 (Fin.forall_fin_two.2 ⟨by simpa [collarTimes] using hA 0,
      by simpa [collarTimes] using hsq⟩)
  show fibreDeriv (collarPatches.param 0) q v = _
  rw [show fibreDeriv (collarPatches.param 0) q = _ from (hp.prodMk ht).fderiv]
  refine Prod.ext ?_ ?_ <;> refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
    simp [collarPosition, A]
  all_goals ring

/-- At a point of the collar some vector moves the last time only as wanted. -/
theorem exists_deriv_collar {q : (Fin 2 → ℝ) × unitInterval}
    (hq : collarTimes q ∈ collarGrid.span q.2) (w : Fin 2 → ℝ) :
    ∃ v, ∀ r', (1 : Fin 2) ≤ r' → (collarPatches.deriv (0 : Fin 1) q v).2 r' = w r' := by
  have h := (collar_bounds hq).2.2
  have hc : 0 < 1 - (q.2 : ℝ) / 2 := by linarith [q.2.2.2]
  refine ⟨(w 1 / (2 * (1 - (q.2 : ℝ) / 2) * (q.1 0 * q.1 0 + q.1 1 * q.1 1))) • q.1,
    fun r' hr' ↦ ?_⟩
  obtain rfl : r' = 1 := le_antisymm (Fin.le_last r') hr'
  rw [map_smul, deriv_collar]
  simp only [Prod.smul_snd, Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    smul_eq_mul]
  field_simp
  rw [mul_assoc, mul_div_cancel_right₀]
  exact mul_ne_zero (by linarith [q.2.2.2]) (by nlinarith [h])

/-- The times of the collar are continuous. -/
theorem continuous_collarTimes : Continuous collarTimes :=
  continuous_pi (Fin.forall_fin_two.2 ⟨by simp [collarTimes]; fun_prop,
    by simp [collarTimes]; fun_prop⟩)

/-- Over the intervals of the first time some vector moves both times as wanted: the annulus is
cut away from its turning points. -/
theorem exists_deriv_collar_cut {q : (Fin 2 → ℝ) × unitInterval}
    (hq : collarTimes q ∈ collarGrid.span q.2) {j : Fin ((cutEdgeIndex 0).len + 1)}
    (hj : collarTimes q 0 ∈ Icc (collarGrid.lo 0 j q.2) (collarGrid.hi 0 j q.2))
    (w : Fin 2 → ℝ) : ∃ v, (collarPatches.deriv (0 : Fin 1) q v).2 = w := by
  have hb := (collar_bounds hq).1
  have hu := q.2.2
  have hc : 0 < 1 - (q.2 : ℝ) / 2 := by linarith [hu.2]
  have h1 : q.1 1 ≠ 0 := fun h1 ↦ by
    obtain ⟨-, hlo, -⟩ := mem_span_collar.1 hq
    obtain ⟨h₀, h₁⟩ := hj
    simp [collarTimes, h1] at hlo
    fin_cases j <;> simp [collarGrid, collarTimes] at h₀ h₁
    · nlinarith
    · have h2 : q.1 0 * q.1 0 ≤ 1 - 3 / 4 * (q.2 : ℝ) := by
        have : q.1 0 * q.1 0 ≤ (1 - (q.2 : ℝ) / 2) ^ 2 := by nlinarith
        nlinarith [hu.1, hu.2]
      have := mul_le_mul_of_nonneg_left h2 hc.le
      nlinarith [hu.1, hu.2]
    · nlinarith
  refine ⟨![w 0, (w 1 / (2 * (1 - (q.2 : ℝ) / 2)) - q.1 0 * w 0) / q.1 1], ?_⟩
  rw [deriv_collar]
  refine funext (Fin.forall_fin_two.2 ⟨by simp, ?_⟩)
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero]
  have hne : (2 : ℝ) - q.2 ≠ 0 := by linarith [hu.2]
  field_simp
  ring

/-- The position and the first time determine a point of the collar. -/
theorem eq_of_collarPosition_eq {v v' : Fin 2 → ℝ} {s : unitInterval}
    (h : collarPosition (v, s) = collarPosition (v', s)) (h' : v 0 = v' 0) : v = v' := by
  refine funext (Fin.forall_fin_two.2 ⟨h', ?_⟩)
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  simp [collarPosition] at h₀ h₁
  rw [h'] at h₀
  rcases h₁ with h | h
  · exact h
  · nlinarith

/-- The positions of the collar are bounded. -/
theorem isBounded_collarPosition :
    Bornology.IsBounded (collarPosition '' {q | collarTimes q ∈ collarGrid.span q.2}) := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 4)).subset ?_
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨h₀, h₁, -⟩ := collar_bounds hq
  have hb : ∀ x : ℝ, x * x < 4 → -2 < x ∧ x < 2 := fun x hx ↦
    ⟨by nlinarith, by nlinarith⟩
  have h₀' := hb _ h₀
  have h₁' := hb _ h₁
  refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by norm_num)).2
    (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) <;> rw [Real.norm_eq_abs, abs_le] <;>
    simp only [collarPosition, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;>
    constructor <;> nlinarith [q.2.2.1, q.2.2.2, h₀'.1, h₀'.2, h₁'.1, h₁'.2]

/-- The collar is placed. -/
theorem isPlaced_collar : collarPatches.IsPlaced collarGrid where
  isOpen _ := by
    show IsOpen {q | collarTimes q ∈ collarGrid.span q.2}
    rw [show {q | collarTimes q ∈ collarGrid.span q.2} = ⋂ r : Fin 2,
      {q | collarGrid.lo r 0 q.2 < collarTimes q r} ∩
        {q | collarTimes q r < collarGrid.hi r (Fin.last _) q.2} by
      ext q; simp [MovingGrid.span]]
    refine isOpen_iInter_of_finite fun r ↦ ?_
    exact (isOpen_lt (by fun_prop) ((continuous_apply r).comp continuous_collarTimes)).inter
      (isOpen_lt ((continuous_apply r).comp continuous_collarTimes) (by fun_prop))
  smooth i := by
    let g : (Fin 2 → ℝ) × ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ) := fun z ↦
      (![(1 - z.2) * z.1 0 + z.2 * z.1 1, (1 - z.2) * z.1 1],
        ![z.1 0, (1 - z.2 / 2) * (z.1 0 * z.1 0 + z.1 1 * z.1 1)])
    have hg : ContDiff ℝ ∞ g :=
      (contDiff_pi.2 (Fin.forall_fin_two.2 ⟨by simp; fun_prop, by simp; fun_prop⟩)).prodMk
        (contDiff_pi.2 (Fin.forall_fin_two.2 ⟨by simp; fun_prop, by simp; fun_prop⟩))
    exact IsSmoothAlongFibres.of_contDiff_param hg continuous_subtype_val _
  continuousOn_frame _ := continuousOn_const
  inj {s i i' v v'} _ _ e := by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : i' = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨rfl,
      eq_of_collarPosition_eq (congrArg Prod.fst e) (congrFun (congrArg Prod.snd e) 0)⟩
  injective_deriv {i q} _ v v' e := by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [deriv_collar, deriv_collar] at e
    exact eq_of_collarPosition_eq (congrArg Prod.fst e) (congrFun (congrArg Prod.snd e) 0)
  frame_indep _ := by
    convert (Pi.basisFun ℝ (Fin 2)).linearIndependent using 1
    ext j
    simp
  mem_span hq := hq
  proper i K hK hKD := by
    have hc : Continuous fun q : (Fin 2 → ℝ) × unitInterval ↦ (collarTimes q, q.2) :=
      continuous_collarTimes.prodMk continuous_snd
    refine ((isCompact_closedBall (0 : Fin 2 → ℝ) 2).prod isCompact_univ).of_isClosed_subset ?_
      fun q hq ↦ ⟨?_, mem_univ _⟩
    · convert hK.isClosed.preimage hc using 1
      ext q
      exact ⟨fun hq ↦ hq.2, fun hq ↦ ⟨hKD _ hq, hq⟩⟩
    · obtain ⟨h₀, h₁, -⟩ := collar_bounds hq.1
      refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_two).2
        (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) <;> rw [Real.norm_eq_abs, abs_le] <;>
        constructor <;> nlinarith
  bounded _ := isBounded_collarPosition
  regular {i q} hq r j hj w := by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rcases Fin.exists_fin_two.1 ⟨r, rfl⟩ with rfl | rfl
    · obtain ⟨v, hv⟩ := exists_deriv_collar_cut hq hj w
      exact ⟨v, fun r' _ ↦ congrFun hv r'⟩
    · exact exists_deriv_collar hq w

/-- The tag of the collar. -/
theorem continuousOn_collarTag (i : Fin 1) :
    ContinuousOn (fun _ : (Fin 2 → ℝ) × unitInterval ↦ ((0, 0) : ℝ × ℝ)) (collarPatches.dom i) :=
  continuousOn_const

variable {a : SimplexCategory}

/-- The annuli over a simplex of the interval, with labels zero. -/
def collarFamily (g : C(Canon.TopologicalSimplex a.len, unitInterval)) :
    StructuredFamily (fieldStructure labelType) 1 (fun i ↦ (cutEdgeIndex i).len) a :=
  isPlaced_collar.labelled (tag := fun _ _ ↦ (0, 0)) continuousOn_collarTag g

/-- The annuli as simplices of labelled bordisms. -/
abbrev collarSimplex {L : SimplexCategoryᵒᵖ}
    (g : C(Canon.TopologicalSimplex L.unop.len, unitInterval)) :
    ((fieldBord labelType).obj (Local.Index.mk 1 cutEdgeIndex)).obj L :=
  collarFamily g

/-- **The annuli have no critical points of the last time.** -/
theorem isRegular_collarFamily (g : C(Canon.TopologicalSimplex a.len, unitInterval)) :
    IsRegular (collarFamily g).family := by
  intro p hp w
  obtain ⟨i, v, hv, he⟩ := (isPlaced_collar.mem_total_family_iff g p).1 hp
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨x, hx⟩ := exists_deriv_collar hv w
  refine ⟨inclLinear 2 2 (collarPatches.deriv (0 : Fin 1) (v, g p.2) x), ?_, fun r hr ↦ hx r hr⟩
  show _ ∈ verticalTangent (isPlaced_collar.family g).total p
  rw [isPlaced_collar.total_family, isPlaced_collar.verticalTangent_piece g _ trivial hv he]
  exact Submodule.mem_map_of_mem (LinearMap.mem_range_self _ x)

end CobordismLow.Slices
