import Canon.CobordismSingularities.Cone
import Canon.CobordismSingularities.FreeBoundaryInclusion
import Canon.Lemmas.CobordismSingularities.Test.ConePath
import Canon.Lemmas.CobordismSingularities.Test.Forget

/-!
# The cone on the point and the half-interval

For a datum of length one whose link is the point with the frame of the half-interval, forgetting
the stratum takes the cone on the link to the curve cell of the height of the cone, so to the
component of the half-interval.

## Main results

* `CobordismSingularities.Test.forgetStratum_cone`: the forgotten cone is the bent cone.
* `CobordismSingularities.Test.π₀_mk_forgetStratum_cone`: the component of the forgotten cone.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord CobordismProgram CobordismProgram.Fold

noncomputable section

namespace CobordismSingularities.Test

variable {n : ℕ} (X : SingularityDatum (n + 1) 1) (hX : IsPointLink X.toShape)
  (x : X.Label (Fin.last 1))

/-- The rise along the cone is the height of the bend. -/
theorem bendHeight_eq_coneRise : bendHeight = coneRise := by
  funext σ
  simp only [bendHeight, coneRise, neg_mul]

/-- The coordinates of a combination of the frame of the half-interval but the last are the
coefficients of the directions after the first. -/
theorem sum_halfIntervalFrame_castSucc (u : Fin (n + 1) → ℝ) (j : Fin n) :
    (∑ i, u i • halfIntervalFrame n i : EuclideanSpace ℝ (Fin (n + 1))) j.castSucc = u j.succ := by
  have e : ∀ i, (halfIntervalFrame n i) j.castSucc = if i = j.succ then 1 else 0 := fun i => by
    rw [halfIntervalFrame, OrthonormalBasis.reindex_apply, EuclideanSpace.basisFun_apply,
      PiLp.single_apply]
    refine if_congr ?_ rfl rfl
    rw [eq_comm, Equiv.symm_apply_eq, finRotate_apply, Fin.coeSucc_eq_succ]
  simp [e]

/-- A point of the embedded link is the origin. -/
theorem shiftInf_linkEmb_zero (a : ℝ) :
    shiftInf a (linkEmb 0 0 0) = extendZero 1 fun _ => a := by
  funext q
  rw [linkEmb_zero]
  cases q <;> simp [shiftInf, extendZero]

include hX in
/-- **The open stratum of the cone**, its label forgotten, is the half of the curve cell. -/
theorem unlabel_coneGraphs :
    unlabel '' X.coneGraphs x 0 0 =
      curveGraph (pathIntervals n 0) (fun _ => 0) (pathProfile isConeHeight_bendHeight)
          (fun τ => 1 + max τ 0) ∩
        GraphInf.halfSpace (EuclideanSpace ℝ (Fin (n + 1)))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0 := by
  have hval : ∀ σ : ℝ, (pathProfile isConeHeight_bendHeight).toFun 0 σ = coneRadial σ := fun σ => by
    show (1 - 0) * (σ - bendHeight σ) + 0 * (σ / 2) = _
    rw [bendHeight_eq_coneRise, coneRadial]
    ring
  have hslope : ∀ σ : ℝ, (pathProfile isConeHeight_bendHeight).slope 0 σ = 1 - deriv coneRise σ :=
    fun σ => by
    show (1 - 0) * (1 - (deriv bendSide σ + deriv bendSide (-σ))) + 0 * (1 / 2) = _
    rw [← bendHeight_eq_coneRise, (hasDerivAt_bendHeight σ).deriv]
    ring
  rw [show X.coneGraphs x 0 0 = bendGraph X.coneDirection
    (linkGraph 0 0 '' X.link (Fin.last 0) x 0) from X.coneGraphs_castSucc x 0 0]
  ext z
  constructor
  · rintro ⟨_, ⟨s, ⟨hs0, hs1⟩, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨hy1, hy2, hy3⟩ := hX.mem x y hy
    have hbox : (y.1.1.2 : (Fin (n + 1) → ℝ) × ExtSimplex 0) ∈
        boxFamily (linkIntervals (n + 1) 0) :=
      ((X.isLink (Fin.last 0) x).1.1 0).subset_box 0 hy
    have hx0 : shiftInf (coneRadial s) (linkEmb 0 0 y.1.1.1) = extendZero 1 fun _ => coneRadial s :=
      by rw [hy1]; exact shiftInf_linkEmb_zero _
    have hσ : coneRadial s + (1 / 2 + coneRise s) - 1 / 2 = s := by
      linarith [coneRadial_add_coneRise s]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · show shiftInf (coneRadial s) (linkEmb 0 0 y.1.1.1) =
        extendZero 1 fun _ => shiftInf (coneRadial s) (linkEmb 0 0 y.1.1.1) 0
      rw [hx0, extendZero_one_zero]
    · refine fun d => ?_
      show _ < Function.update y.1.1.2.1 X.coneDirection (1 / 2 + coneRise s) d ∧ _ < _
      induction d using Fin.cases with
      | zero =>
        rw [show X.coneDirection = (0 : Fin (n + 1)) from rfl, Function.update_self]
        show (0 : ℝ) < 1 / 2 + coneRise s ∧ 1 / 2 + coneRise s < (1 : ℝ)
        have h1 := coneRise_nonneg hs0
        have h2 := (coneRise_lt_half_iff hs0).2 hs1
        constructor <;> linarith
      | succ j =>
        rw [show X.coneDirection = (0 : Fin (n + 1)) from rfl,
          Function.update_of_ne (Fin.succ_ne_zero j)]
        have h := hbox j.succ
        simp [linkIntervals, IntSimplex.unitFamily] at h
        exact h
    · show shiftInf (coneRadial s) (linkEmb 0 0 y.1.1.1) 0 =
        (pathProfile isConeHeight_bendHeight).toFun _ _
      rw [ExtSimplex.stepTime_zero, hval]
      show coneRadial s = coneRadial (coneRadial s +
        Function.update y.1.1.2.1 X.coneDirection (1 / 2 + coneRise s) 0 - 1 / 2)
      rw [show X.coneDirection = (0 : Fin (n + 1)) from rfl, Function.update_self, hσ]
    · rw [ExtSimplex.stepTime_zero, hslope, sum_curveFrame]
      show ((shiftInf ((1 - deriv coneRise s) * y.1.2.2 X.coneDirection) (linkEmb 0 0 y.1.2.1),
          Function.update y.1.2.2 X.coneDirection (deriv coneRise s * y.1.2.2 X.coneDirection)) :
            (ℕ → ℝ) × (Fin (n + 1) → ℝ)) = _
      have hl : frameCoord (unlabel (bendPoint X.coneDirection s (linkGraph 0 0 y))) (Fin.last n) =
          y.1.2.2 0 := by
        show (y.2.snd : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) = _
        rw [hy3]
        exact sum_halfIntervalFrame_last n _
      have hc : ∀ j : Fin n, frameCoord (unlabel (bendPoint X.coneDirection s (linkGraph 0 0 y)))
          j.castSucc = y.1.2.2 j.succ := fun j => by
        show (y.2.snd : EuclideanSpace ℝ (Fin (n + 1))) j.castSucc = _
        rw [hy3]
        exact sum_halfIntervalFrame_castSucc _ j
      have hσ' : (unlabel (bendPoint X.coneDirection s (linkGraph 0 0 y))).1.1.1 0 +
          (unlabel (bendPoint X.coneDirection s (linkGraph 0 0 y))).1.1.2.1 0 - 1 / 2 = s := by
        show coneRadial s +
          Function.update y.1.1.2.1 X.coneDirection (1 / 2 + coneRise s) 0 - 1 / 2 = s
        rw [show X.coneDirection = (0 : Fin (n + 1)) from rfl, Function.update_self, hσ]
      rw [hy2, hσ', hl, show X.coneDirection = (0 : Fin (n + 1)) from rfl, shiftInf_linkEmb_zero]
      refine Prod.ext ?_ (funext fun d => ?_)
      · funext q
        cases q <;> simp [extendZeroProd, extendZero]
        ring
      · induction d using Fin.cases with
        | zero => simp [extendZeroProd]; ring
        | succ j =>
          simp [extendZeroProd]
          exact (hc j).symm
    · exact coneRadial_nonneg_iff.2 hs0
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
    rw [ExtSimplex.stepTime_zero, hval] at h3
    rw [ExtSimplex.stepTime_zero, hslope, sum_curveFrame] at h4
    set σ := z.1.1.1 0 + z.1.1.2.1 0 - 1 / 2 with hσ
    have hσ0 : 0 ≤ σ := coneRadial_nonneg_iff.1 (h3 ▸ h5)
    have hrise : z.1.1.2.1 0 = 1 / 2 + coneRise σ := by
      have := coneRadial_add_coneRise σ
      linarith
    have hσ1 : σ < 3 / 2 := (coneRise_lt_half_iff hσ0).1 (by
      have := (mem_pathBox h2).2
      linarith)
    let u : Fin (n + 1) → ℝ := Fin.cases
      (frameCoord z (Fin.last n)) fun j => frameCoord z j.castSucc
    obtain ⟨y, hy, hyu⟩ := hX.exists_mem x u
    obtain ⟨hy1, hy2, hy3⟩ := hX.mem x y hy
    let t : Fin (n + 1) → ℝ := Function.update z.1.1.2.1 0 (7 / 8)
    have ht : ((t, y.1.1.2.2) : (Fin (n + 1) → ℝ) × ExtSimplex 0) ∈
        boxFamily (linkIntervals (n + 1) 0) := by
      intro d
      induction d using Fin.cases with
      | zero =>
        simp [t, linkIntervals, upperInterval]
        norm_num
      | succ j =>
        have h := h2 j.succ
        change (0 : ℝ) < _ ∧ _ < (1 : ℝ) at h
        simpa [t, linkIntervals, IntSimplex.unitFamily] using h
    have hy' := ((X.isLink (Fin.last 0) x).2 0 y hy).2 t
      (fun d hd => absurd hd (Nat.not_lt_zero _)) ht
    refine ⟨_, ⟨σ, ⟨hσ0, hσ1⟩, _, ⟨_, hy', rfl⟩, rfl⟩, ?_⟩
    refine Prod.ext (Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Subsingleton.elim _ _))) ?_) ?_
    · show shiftInf (coneRadial σ) (linkEmb 0 0 y.1.1.1) = _
      rw [hy1, shiftInf_linkEmb_zero, h1, ← h3]
    · show Function.update t X.coneDirection (1 / 2 + coneRise σ) = _
      rw [show X.coneDirection = (0 : Fin (n + 1)) from rfl, ← hrise]
      simp [t]
    · show ((shiftInf ((1 - deriv coneRise σ) * y.1.2.2 X.coneDirection) (linkEmb 0 0 y.1.2.1),
          Function.update y.1.2.2 X.coneDirection (deriv coneRise σ * y.1.2.2 X.coneDirection)) :
            (ℕ → ℝ) × (Fin (n + 1) → ℝ)) = _
      rw [h4, hy2, show X.coneDirection = (0 : Fin (n + 1)) from rfl, shiftInf_linkEmb_zero, hyu]
      refine Prod.ext ?_ (funext fun d => ?_)
      · funext q
        cases q <;> simp [u, extendZeroProd, extendZero]
        ring
      · induction d using Fin.cases with
        | zero => simp [u, extendZeroProd]; ring
        | succ j => simp [u, extendZeroProd]
    · refine TotalSpace.ext rfl (heq_of_eq ?_)
      show (y.2.snd : EuclideanSpace ℝ (Fin (n + 1))) = frameCoord z
      rw [hy3, hyu]
      refine PiLp.ext (Fin.lastCases ?_ fun j => ?_)
      · exact sum_halfIntervalFrame_last n u
      · exact sum_halfIntervalFrame_castSucc u j

/-- The intervals of the cone are those of the half-interval, at the other name of the
multi-index. -/
theorem coneIntervals_eq :
    coneIntervals (n + 1) 0 = fun d => (pathIntervals n 0 d).reindex
      ((eqToHom (morphismIndex_one_eq n)) d).toOrderHom := by
  funext d
  have hv : ∀ j, ((((eqToHom (morphismIndex_one_eq n)) d).toOrderHom j : ℕ)) = (j : ℕ) := by
    intro j
    have h : ∀ {a b : Fin (n + 1) → SimplexCategory} (e : a = b) (i : Fin ((a d).len + 1)),
        ((((eqToHom e) d).toOrderHom i : ℕ)) = (i : ℕ) := by
      rintro a b rfl i
      rfl
    exact h _ j
  induction d using Fin.cases with
  | zero =>
    refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
    all_goals
      have key : ∀ i : Fin 2, (i : ℕ) = (j : ℕ) →
          (if (j : ℕ) = 0 then (0 : ℝ) else 3 / 4) = ![0, 3 / 4] i ∧
            (if (j : ℕ) = 0 then (1 : ℝ) / 4 else 1) = ![1 / 4, 1] i :=
        Fin.forall_fin_two.2 ⟨fun h => by simp [← h], fun h => by simp [← h]⟩
    · exact (key _ (hv j)).1
    · exact (key _ (hv j)).2
  | succ i => simp [coneIntervals, pathIntervals]; rfl

include hX in
/-- The forgotten cone is the bent cone at the other name of the multi-index. -/
theorem forgetStratum_cone [Unique (X.toShape.Label 0)]
    [Unique (X.toShape.Label (0 : Fin 1).succ)] :
    (((forgetStratum (X := X.toShape) hX).app (1 : ℕ)).app
        (op (morphismIndex (n + 1) 1))).app _ (X.cone x) =
      (((freeBoundaryBord n).obj (1 : ℕ)).map (eqToHom (morphismIndex_one_eq n)).op).app _
        (coneVertex n isConeHeight_bendHeight) := by
  refine Subtype.ext (Subtype.ext (Prod.ext coneIntervals_eq (funext fun β => ?_)))
  obtain rfl : β = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  refine (unlabel_coneGraphs X hX x).trans (Set.inter_eq_left.2 fun z hz => ?_).symm
  intro d
  have h := hz.1.2.1 d
  have hJ := congrFun (coneIntervals_eq (n := n)) d
  show ((pathIntervals n 0 d).reindex _).a 0 _ < _ ∧ _ < ((pathIntervals n 0 d).reindex _).b _ _
  erw [← hJ]
  erw [(SingularityDatum.coneIntervals_span d _).1, (SingularityDatum.coneIntervals_span d _).2]
  induction d using Fin.cases with
  | zero => exact h
  | succ i => exact h

include hX in
/-- **The forgotten cone lies in the component of the half-interval.** -/
theorem π₀_mk_forgetStratum_cone [Unique (X.toShape.Label 0)]
    [Unique (X.toShape.Label (0 : Fin 1).succ)] :
    SSet.π₀.mk ((((forgetStratum (X := X.toShape) hX).app (1 : ℕ)).app
        (op (morphismIndex (n + 1) 1))).app _ (X.cone x)) =
      SSet.π₀.mk (halfIntervalCell n) := by
  rw [forgetStratum_cone X hX x]
  exact congrArg (SSet.mapπ₀ (((freeBoundaryBord n).obj (1 : ℕ)).map
    (eqToHom (morphismIndex_one_eq n)).op)) (π₀_mk_coneVertex isConeHeight_bendHeight)

end CobordismSingularities.Test
