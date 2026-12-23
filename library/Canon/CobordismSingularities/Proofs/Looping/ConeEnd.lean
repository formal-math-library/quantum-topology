import Canon.CobordismSingularities.FreeBoundaryInclusion
import Canon.CobordismSingularities.Proofs.Looping.Cone

/-!
# The end of the unlooped cone

Over the intervals of the target the cone of the bent height is at the constant height `1` of
`ℝ^∞`.  So its target is the framed point, moved off the hyperplane, over the intervals
`[3/4, 1] × [0, 1]^n` with the frame `∂₁, …, ∂ₙ, ∂₀`.  Stretching the first interval joins this
point to the turned standard one, so maps out of the pointed cell given by it are seen as
equivalences by targets with duals.

## Main definitions

* `CobordismSingularities.Looping.coneEnd n`: the framed bordism at the end of the cone.

## Main results

* `CobordismSingularities.Looping.map_coneTargetHom_coneVertex`: the target of the cone is the
  end, moved off the hyperplane.
* `CobordismSingularities.Looping.isEquivFor_cellNat_coneEnd`: its map out of the pointed cell.
-/

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherBord CobordismLow CobordismLow.Local
  CobordismProgram CobordismProgram.Retract
open CobordismSingularities.Test
open CobordismProgram.Fold (FrGraph frameCoord)

noncomputable section

namespace CobordismSingularities.Looping

variable {n l : ℕ}

/-! ### The bent height over the target -/

/-- Where the bent height is above `1/4` the parameter is beyond `5/4`. -/
theorem lt_of_lt_bendHeight {σ : ℝ} (h : 1 / 4 < bendHeight σ) : 5 / 4 < σ := by
  by_contra hσ
  push Not at hσ
  rw [bendHeight_eq] at h
  rcases le_or_gt σ 1 with h₁ | h₁
  · rw [bendSide_of_le h₁] at h
    rcases le_or_gt (-σ) 1 with h₂ | h₂
    · rw [bendSide_of_le h₂] at h
      linarith
    · linarith [(bendSide_mem h₂.le).1]
  · rw [bendSide_of_le (show -σ ≤ 1 by linarith)] at h
    linarith [(bendSide_mem h₁.le).2]

/-- From `5/4` on the bent height is the parameter minus one. -/
theorem bendHeight_of_ge {σ : ℝ} (hσ : 5 / 4 ≤ σ) : bendHeight σ = σ - 1 := by
  rw [bendHeight_eq, bendSide_of_ge hσ, bendSide_of_le (show -σ ≤ 1 by linarith), sub_zero]

/-- Beyond `5/4` it grows at the speed one. -/
theorem deriv_bendHeight_of_gt {σ : ℝ} (hσ : 5 / 4 < σ) :
    deriv bendSide σ + deriv bendSide (-σ) = 1 :=
  (hasDerivAt_bendHeight σ).unique (((hasDerivAt_id σ).sub_const 1).congr_of_eventuallyEq
    ((eventually_ge_nhds hσ).mono fun _ hs => bendHeight_of_ge hs))

/-! ### The end -/

/-- The vertex `1` of the first direction of the arrow: its target. -/
def coneTargetHom (n : ℕ) : zeroIndex (n + 1) ⟶ arrowIndex n :=
  Fin.cases targetEnd fun _ => 𝟙 ⦋0⦌

/-- The intervals of the target of the cone: `[3/4, 1]` and unit intervals. -/
def coneEndIntervals (n l : ℕ) (i : Fin (n + 1)) :
    IntSimplex (zeroIndex (n + 1) i).len l :=
  (pathIntervals n l i).reindex (coneTargetHom n i).toOrderHom

/-- A change of the parameter keeps the intervals. -/
theorem coneEndIntervals_spatial {l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1)) :
    (fun i => (coneEndIntervals n l i).spatial f) = coneEndIntervals n l' :=
  funext fun i => by induction i using Fin.cases <;> rfl

/-- The automorphism of `ℝ^(n+1)` whose frame is that of the half-interval. -/
def coneEndTurn (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (halfIntervalFrame n).repr.symm.toLinearEquiv

/-- The last coordinate of a turned vector is the first one. -/
theorem coneEndTurn_last (u : Fin (n + 1) → ℝ) :
    coneEndTurn n (WithLp.toLp 2 u) (Fin.last n) = u 0 := by
  show (halfIntervalFrame n).repr.symm (WithLp.toLp 2 u) (Fin.last n) = _
  rw [← OrthonormalBasis.sum_repr_symm]
  exact sum_halfIntervalFrame_last n u

/-- The other coordinates of a turned vector are the later ones. -/
theorem coneEndTurn_castSucc (u : Fin (n + 1) → ℝ) (j : Fin n) :
    coneEndTurn n (WithLp.toLp 2 u) j.castSucc = u j.succ := by
  show (halfIntervalFrame n).repr.symm (WithLp.toLp 2 u) j.castSucc = _
  rw [← OrthonormalBasis.sum_repr_symm]
  have e : ∀ i, (halfIntervalFrame n i) j.castSucc = if i = j.succ then 1 else 0 := fun i => by
    rw [halfIntervalFrame, OrthonormalBasis.reindex_apply, EuclideanSpace.basisFun_apply,
      PiLp.single_apply]
    refine if_congr ?_ rfl rfl
    rw [eq_comm, Equiv.symm_apply_eq, finRotate_apply, Fin.coeSucc_eq_succ]
  simp [e]

/-- The linear isomorphism that frames the end. -/
abbrev coneEndFrame (n : ℕ) : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm.trans (coneEndTurn n)

/-- The framed box at the end. -/
abbrev coneEndBox (n : ℕ) (I : ∀ i : Fin (n + 1), IntSimplex (zeroIndex (n + 1) i).len l) :
    StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) 0 (n + 1) (n + 1)
      (fun i => (zeroIndex (n + 1) i).len) l :=
  StrSimplex.box I PUnit.unit (coneEndFrame n)

/-- The end of the cone: the turned point over the intervals of the target. -/
def coneEnd (n : ℕ) :
    (((PBordFrGamma (n + 1) (n + 1)).obj (1 : ℕ)).obj (op (zeroIndex (n + 1)))) _⦋0⦌ :=
  ⟨(coneEndIntervals n 0, fun _ => (coneEndBox n (coneEndIntervals n 0)).graphInf),
    ⟨0, fun _ => ⟨_, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- **The target of the cone is the end, moved off the hyperplane.** -/
theorem map_coneTargetHom_coneVertex (n : ℕ) :
    (((freeBoundaryBord n).obj (1 : ℕ)).map (coneTargetHom n).op).app (op ⦋0⦌)
        (coneVertex n isConeHeight_bendHeight) =
      (((freeBoundaryInclusion n).app (1 : ℕ)).app (op (zeroIndex (n + 1)))).app (op ⦋0⦌)
        (coneEnd n) := by
  refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β => Set.ext fun z => ?_)))
  show (z ∈ curveGraph (pathIntervals n 0) (fun _ => 0) (pathProfile isConeHeight_bendHeight)
      (fun τ => 1 + max τ 0) ∧ 0 ≤ z.1.1.1 0) ∧ z.1.1.2 ∈ boxFamily (coneEndIntervals n 0) ↔
    z ∈ GraphInf.shift 1 '' (coneEndBox n (coneEndIntervals n 0)).graphInf
  have hsub : boxFamily (coneEndIntervals n 0) ⊆ boxFamily (pathIntervals n 0) :=
    HigherBord.boxFamily_reindex_subset _ _
  constructor
  · rintro ⟨⟨⟨h₁, -, h₃, h₄⟩, -⟩, hb⟩
    rw [ExtSimplex.stepTime_zero] at h₃ h₄
    change z.1.1.1 0 = (1 - 0) * (_ - bendHeight _) + 0 * (_ / 2) at h₃
    have ht : (3 / 4 : ℝ) < z.1.1.2.1 0 := (hb 0).1
    have hσ := lt_of_lt_bendHeight
      (σ := z.1.1.1 0 + z.1.1.2.1 0 - 1 / 2) (by linarith)
    have hx : z.1.1.1 0 = 1 := by
      rw [bendHeight_of_ge hσ.le] at h₃
      linarith
    rw [sum_curveFrame] at h₄
    simp only [pathProfile, deriv_bendHeight_of_gt hσ, sub_self, sub_zero, mul_zero, zero_mul,
      add_zero, max_self, mul_one] at h₄
    refine ⟨((((0 : ℕ → ℝ), z.1.1.2), ((0 : ℕ → ℝ), z.1.2.2)), z.2),
      (StrSimplex.mem_graphInf_box _ _ _ _).2 ⟨rfl, hb, rfl, ?_⟩,
      Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) rfl⟩
    · refine TotalSpace.ext rfl (heq_of_eq (PiLp.ext (Fin.lastCases ?_ fun j => ?_)))
      · refine Eq.trans ?_ (coneEndTurn_last z.1.2.2).symm
        rw [h₄]
        rfl
      · refine Eq.trans ?_ (coneEndTurn_castSucc z.1.2.2 j).symm
        rw [h₄]
        rfl
    · rw [h₁]
      funext i
      cases i with
      | zero => simp [GraphInf.shift, shiftInf, extendZero, hx]
      | succ i => simp [GraphInf.shift, shiftInf, extendZero]
    · rw [h₄]
      funext i
      cases i <;> simp [GraphInf.shift, shiftInf, extendZeroProd, extendZero]
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨a, hb, c, e⟩ := (StrSimplex.mem_graphInf_box _ _ _ _).1 hw
    have ht : (3 / 4 : ℝ) < w.1.1.2.1 0 := (hb 0).1
    have hσ : (5 / 4 : ℝ) < 1 + w.1.1.2.1 0 - 1 / 2 := by linarith
    have el : ∀ i, frameCoord (GraphInf.shift 1 w) i = coneEndTurn n (WithLp.toLp 2 w.1.2.2) i := by
      intro i
      show (show EuclideanSpace ℝ (Fin (n + 1)) from w.2.snd) i = _
      rw [e]
      rfl
    refine ⟨⟨⟨?_, hsub hb, ?_, ?_⟩, ?_⟩, hb⟩
    · funext i
      cases i with
      | zero => simp [GraphInf.shift, shiftInf, extendZero]
      | succ i => simp [GraphInf.shift, shiftInf, extendZero, a]
    · rw [ExtSimplex.stepTime_zero]
      show (1 : ℝ) = (1 - 0) * (1 + w.1.1.2.1 0 - 1 / 2 - bendHeight (1 + w.1.1.2.1 0 - 1 / 2)) +
        0 * ((1 + w.1.1.2.1 0 - 1 / 2) / 2)
      rw [bendHeight_of_ge hσ.le]
      ring
    · rw [ExtSimplex.stepTime_zero, sum_curveFrame]
      have hs : (pathProfile isConeHeight_bendHeight).slope 0 ((GraphInf.shift 1 w).1.1.1 0 +
          (GraphInf.shift 1 w).1.1.2.1 0 - 1 / 2) = 0 := by
        show (1 - 0) * (1 - (deriv bendSide _ + deriv bendSide _)) + 0 * (1 / 2) = (0 : ℝ)
        rw [deriv_bendHeight_of_gt]
        · ring
        · exact hσ
      rw [hs]
      show (shiftInf 0 w.1.2.1, w.1.2.2) = extendZeroProd 1 (n + 1) (_, _)
      refine Prod.ext (funext fun i => ?_) (funext fun q => ?_)
      · cases i <;> simp [shiftInf, extendZeroProd, extendZero, c]
      · simp only [el, coneEndTurn_last]
        induction q using Fin.cases with
        | zero => simp [extendZeroProd]
        | succ j => simp [extendZeroProd, coneEndTurn_castSucc]
    · exact (zero_le_one' ℝ)

/-! ### The component of the end -/

/-- The intervals of the path: from those of the target to the unit ones. -/
def coneEndPathIntervals (n : ℕ) (i : Fin (n + 1)) : IntSimplex (zeroIndex (n + 1) i).len 1 :=
  IntSimplex.conv edgeTime (coneEndIntervals n 1 i) (IntSimplex.unitFamily 0 1)

/-- The path that stretches the first interval of the end. -/
def coneEndPath (n : ℕ) :
    (((PBordFrGamma (n + 1) (n + 1)).obj (1 : ℕ)).obj (op (zeroIndex (n + 1)))) _⦋1⦌ :=
  ⟨(coneEndPathIntervals n, fun _ => (coneEndBox n (coneEndPathIntervals n)).graphInf),
    ⟨0, fun _ => ⟨_, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- The path starts at the end. -/
theorem coneEndPath_start :
    (((PBordFrGamma (n + 1) (n + 1)).obj (1 : ℕ)).obj (op (zeroIndex (n + 1)))).map
        (SimplexCategory.δ (1 : Fin 2)).op (coneEndPath n) = coneEnd n := by
  have hI : (fun i => (coneEndPathIntervals n i).spatial
      (SimplexCategory.δ (1 : Fin 2)).toOrderHom) = coneEndIntervals n 0 :=
    funext fun i => (IntSimplex.conv_spatial _ edgeTime _ _).trans
      ((congrArg (fun c => IntSimplex.conv c _ _) edgeTime_vertex.1).trans
        ((IntSimplex.conv_eq_left (fun _ => rfl) _ _).trans
          (congrFun (coneEndIntervals_spatial _) i)))
  refine Subtype.ext (Prod.ext hI (funext fun _ => ?_))
  exact (StrSimplex.preimage_graphInf_box _ _ _ _).trans
    (congrArg (fun I => (coneEndBox n I).graphInf) hI)

/-- The path ends at the turned point. -/
theorem coneEndPath_finish :
    (((PBordFrGamma (n + 1) (n + 1)).obj (1 : ℕ)).obj (op (zeroIndex (n + 1)))).map
        (SimplexCategory.δ (0 : Fin 2)).op (coneEndPath n) =
      ((turnMap (coneEndTurn n)).app (Index.mk 1 (zeroIndex (n + 1)))).app (op ⦋0⦌)
        (PBordFrGamma.point (n + 1)) := by
  have hI : (fun i => (coneEndPathIntervals n i).spatial
      (SimplexCategory.δ (0 : Fin 2)).toOrderHom) = fun _ => IntSimplex.unitFamily 0 0 :=
    funext fun i => (IntSimplex.conv_spatial _ edgeTime _ _).trans
      ((congrArg (fun c => IntSimplex.conv c _ _) edgeTime_vertex.2).trans
        ((IntSimplex.conv_eq_right (fun _ => rfl) _ _).trans rfl))
  refine Subtype.ext (Prod.ext hI (funext fun β => Set.ext fun z => ?_))
  obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
  refine Iff.trans ?_ (mem_turn_point_graph (n + 1) (coneEndTurn n) z).symm
  refine (Set.ext_iff.1 ((StrSimplex.preimage_graphInf_box _ _ _ _).trans
    (congrArg (fun I => (coneEndBox n I).graphInf) hI)) z).trans ?_
  exact StrSimplex.mem_graphInf_box _ _ _ z

/-- **The end is in the component of the turned point.** -/
theorem π₀_mk_coneEnd (n : ℕ) :
    SSet.π₀.mk (coneEnd n) = SSet.π₀.mk (((turnMap (coneEndTurn n)).app
      (Index.mk 1 (zeroIndex (n + 1)))).app (op ⦋0⦌) (PBordFrGamma.point (n + 1))) :=
  SSet.π₀.sound
    { edge := coneEndPath n
      src_eq := coneEndPath_start
      tgt_eq := coneEndPath_finish }

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}

/-- **The end of the cone classifies objects**: the map out of the pointed cell given by it is
seen as an equivalence by targets with duals. -/
theorem isEquivFor_cellNat_coneEnd (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) :
    IsEquivFor C ((UnitPart.looped 0 (zeroIndex (n + 1))).cellNat (coneEnd n)
      (isTrivialOn_looped_zero (coneEnd n))) :=
  isEquivFor_cellNat_point hC hD (coneEndTurn n) (π₀_mk_coneEnd n)

end CobordismSingularities.Looping
