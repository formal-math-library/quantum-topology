/-
The standard sheet is a point, up to a path.
-/
import Canon.Lemmas.CircleCore.Labels.Values
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.CompleteObjects
import Canon.Lemmas.HigherFusion.GappedBoundary.CircleArms
import Canon.Lemmas.HigherFusion.GappedBoundary.GraphChart
import Canon.Lemmas.HigherFusion.GappedBoundary.PlanarSurfaces
import Canon.Lemmas.Skein.SmoothTransitionHalf

/-!
# The standard sheet and the point

The sheet `t₁ = -x` can be pushed flat, while its frame makes a quarter turn. So it is joined to a
framed point, and a field theory that is constant on sheets has there, up to equivalence, its value
at the point.

## Main definition

* `AdditionalLemmas.CircleCore.flatChart`: the motion of the sheet.

## Main results

* `AdditionalLemmas.CircleCore.π₀_mk_unit`: the standard sheet is joined to the point.
* `AdditionalLemmas.CircleCore.IsConstantOnSheets.isEquivalentObj_point`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion HigherFusion.Arm Bundle
open scoped ContDiff
open BdryChart (deriv_at moving_zero moving_one)

noncomputable section

namespace AdditionalLemmas.CircleCore

/-- The height of the standard sheet over `ℝ³`, while it is pushed flat. -/
def flatHeight (q : ℝ × (Fin 3 → ℝ)) : ℝ := (q.1 - 1) * q.2 1

/-- The standard sheet, pushed flat while its frame turns. -/
def flatChart : BdryChart 2 0 :=
  BdryChart.graphOf flatHeight (by unfold flatHeight; fun_prop)
    (fun q => turnBasis ((1 - q.1) / 2, q.2))
    (turnChart.continuous_basis.comp (by fun_prop)) fun _ => turnChart.linearIndependent_basis _

/-- The derivative of the chart. -/
theorem deriv_flatChart (τ : ℝ) (p v : Fin 3 → ℝ) :
    flatChart.deriv (τ, p) v = (fun _ => (τ - 1) * v 1, v) := by
  refine (BdryChart.deriv_graphOf (g := fun τ _ => ![0, τ - 1, 0]) (fun τ p v => ?_) τ p v).trans ?_
  · simp only [flatHeight, Fin.sum_univ_three]
    have h : HasDerivAt (fun ε : ℝ => (τ - 1) * (p 1 + ε * v 1)) ((τ - 1) * v 1) 0 :=
      ((hasDerivAt_mul_const (v 1)).const_add (p 1)).const_mul _
    simpa using h
  · simp [Fin.sum_univ_three]

/-- The unit intervals. -/
abbrev unitInts : ∀ i : Fin 3, IntSimplex ((fun _ => 0 : Fin 3 → ℕ) i) 0 :=
  fun _ => IntSimplex.unitFamily 0 0

/-- The moving sheet is a bordism. -/
theorem isBordism_flatChart : flatChart.IsBordism unitInts unitInts where
  isBounded := by
    refine ⟨1, fun τ hτ p hp => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => ?_⟩
    have h := hp 1
    simp [BdryChart.intA, BdryChart.intB, IntSimplex.unitFamily, flatChart,
      BdryChart.graphOf] at h
    show |(τ - 1) * p 1| ≤ 1
    rw [abs_le]
    constructor <;> nlinarith [h.1, h.2, hτ.1, hτ.2]
  cut _ _ τ _ p _ _ _ t := ⟨t, fun _ _ => by rw [deriv_flatChart]⟩

/-- The end of the motion is the half-turned point. -/
theorem bordism_flatChart_one :
    (BdryChart.bordism isBordism_flatChart fun _ : Fin 1 => (1 : ℝ)) = pointCell := by
  refine BdryChart.bordism_eq_bordism _ isBordism_pointChart _ _ ?_ (Equiv.refl _) fun s p _ => ?_
  · rw [moving_one, moving_zero]
  · simp only [ExtSimplex.stepTime_zero, ExtSimplex.stepTime_one, Equiv.refl_apply]
    refine ⟨congrArg _ (Prod.ext (funext fun _ => ?_) rfl), fun i => congrArg _ ?_⟩
    · simp [flatChart, BdryChart.graphOf, flatHeight, pointChart, BdryChart.at_, turnChart, turnPos]
    · simp only [BdryChart.frame, deriv_flatChart, pointChart, deriv_at, deriv_turnChart]
      refine Prod.ext (funext fun _ => ?_) ?_
      · simp
      · simp [flatChart, BdryChart.graphOf, BdryChart.at_, turnChart]

/-- The frame of the standard sheet. -/
theorem sum_frame_flatChart (a p : Fin 3 → ℝ) : ∑ i, a i • flatChart.frame (0, p) i =
    ((fun _ => a 0 : Fin 1 → ℝ), ![a 1, -a 0, a 2]) := by
  have h : flatChart.basis (0, p) = ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]] := by
    have h' : Real.pi * Real.smoothTransition ((1 - 0) / 2) = Real.pi / 2 := by
      rw [sub_zero, Skein.smoothTransition_half]
      ring
    change turnBasis ((1 - 0) / 2, p) = _
    simp only [turnBasis, h', Real.cos_pi_div_two, Real.sin_pi_div_two, neg_zero]
  simp only [BdryChart.frame, deriv_flatChart, h]
  refine (Fin.sum_univ_three _).trans (Prod.ext (funext fun _ => ?_) (funext fun m => ?_))
  · simp
  · fin_cases m <;> simp

/-- The beginning of the motion is the standard sheet. -/
theorem bordism_flatChart_zero :
    (BdryChart.bordism isBordism_flatChart fun _ : Fin 1 => (0 : ℝ)) =
      (Sheet.unit (fun _ => 0) 0).toFamily.toTuple := by
  refine Subtype.ext (Prod.ext (moving_zero _ _) (funext fun β => ?_))
  rw [Discs.toTuple_eq_framedGraph]
  ext z
  change z ∈ flatChart.graph _ _ _ ↔ _
  have hb : z.1.1.2.1 ∈ BdryChart.box unitInts unitInts
      (ExtSimplex.stepTime (fun _ : Fin 1 => (0 : ℝ)) z.1.1.2.2) ↔
        z.1.1.2 ∈ boxFamily unitInts := by
    rw [← BdryChart.mem_boxFamily_moving (q := z.1.1.2), moving_zero]
  have hh (s : ExtSimplex 0) (q : ℝ × ℝ) :
      HasFDerivAt (fun q => (Sheet.unit (fun _ => 0) 0).height (s.1, q))
        (-ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
    have h : (fun q => (Sheet.unit (fun _ => 0) 0).height (s.1, q)) = fun q => -q.1 :=
      funext fun q => ((Sheet.unit _ 0).height_apply s q).trans (by simp [Sheet.unit])
    rw [h]
    exact hasFDerivAt_fst.neg
  have hsum (p : Fin 3 → ℝ) : ∑ i, CobordismProgram.Fold.frameCoord z i • flatChart.frame (0, p) i =
      ((fun _ => CobordismProgram.Fold.frameCoord z 0 : Fin 1 → ℝ),
        ![CobordismProgram.Fold.frameCoord z 1, -CobordismProgram.Fold.frameCoord z 0,
          CobordismProgram.Fold.frameCoord z 2]) := sum_frame_flatChart _ p
  simp only [BdryChart.graph, ExtSimplex.stepTime_zero, Set.mem_ofPred_eq, hsum] at hb ⊢
  have hv (s : ExtSimplex 0) (q : ℝ × ℝ) : (Sheet.unit (fun _ => 0) 0).height (s.1, q) = -q.1 :=
    ((Sheet.unit _ 0).height_apply s q).trans (by simp [Sheet.unit])
  have hd (s : ExtSimplex 0) (q v : ℝ × ℝ) :
      fderiv ℝ (fun q => (Sheet.unit (fun _ => 0) 0).height (s.1, q)) q v = -v.1 := by
    rw [(hh s q).fderiv]
    rfl
  constructor
  · rintro ⟨h₁, p, hp, hu⟩
    have hp₁ : z.1.1.1 = extendZero 1 fun _ => (0 - 1) * p 1 := congrArg Prod.fst hp
    have hp₂ : z.1.1.2.1 = p := congrArg Prod.snd hp
    let c := CobordismProgram.Fold.frameCoord z
    refine ⟨(fun _ => (0 - 1) * p 1, p, z.1.1.2.2), (fun _ => c 0, ![c 1, -c 0, c 2]),
      ?_, (hv _ _).trans ?_, (hd _ _ _).trans rfl, ?_⟩
    · have h₂ := hb.1 h₁
      exact (show ((p, z.1.1.2.2) : (Fin 3 → ℝ) × ExtSimplex 0) = z.1.1.2 from
        Prod.ext hp₂.symm rfl) ▸ h₂
    · simp
    · refine Prod.ext (Prod.ext (Prod.ext hp₁.symm (Prod.ext hp₂.symm rfl)) hu.symm)
        (congrArg (TotalSpace.mk PUnit.unit) (WithLp.ofLp_injective 2 (funext fun i => ?_)))
      fin_cases i <;> rfl
  · rintro ⟨x, u, hx, h₁, h₂, rfl⟩
    have h₁ := (hv _ _).symm.trans h₁
    have h₂ := (hd _ _ _).symm.trans h₂
    refine ⟨hb.2 hx, x.2.1, Prod.ext (congrArg (extendZero 1) (funext fun i => ?_)) rfl,
      Prod.ext (congrArg (extendZero 1) (funext fun i => ?_)) (funext fun i => ?_)⟩
    · obtain rfl := Fin.fin_one_eq_zero i
      simp [flatChart, BdryChart.graphOf, flatHeight, ← h₁]
    · obtain rfl := Fin.fin_one_eq_zero i
      rfl
    · fin_cases i
      · rfl
      · exact h₂.symm
      · rfl

/-- **The standard sheet is joined to the point.** -/
theorem π₀_mk_unit : SSet.π₀.mk (X := ((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op (zeroIndex 3)))
    (Sheet.unit (fun _ => 0) 0).toFamily.toTuple = SSet.π₀.mk (PBordFrGamma.point 3) :=
  (congrArg SSet.π₀.mk bordism_flatChart_zero.symm).trans
    ((BdryChart.π₀_mk_bordism_eq (K := zeroIndex 3) isBordism_flatChart).trans
      ((congrArg SSet.π₀.mk bordism_flatChart_one).trans π₀_mk_pointCell))

/-- **The value at sheets is the value at the point**, up to equivalence. -/
theorem IsConstantOnSheets.isEquivalentObj_point {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    {f : PBordFrGamma 3 3 ⟶ R} {x : (R.obj (1 : ℕ)).Obj} (hf : IsConstantOnSheets f x)
    (hR : IsCompleteNFoldSegal (R.obj (1 : ℕ))) :
    IsEquivalentObj (R.obj (1 : ℕ)) x (objMap (f.app (1 : ℕ)) (PBordFrGamma.point 3)) := by
  have h : objMap (f.app (1 : ℕ)) (Sheet.unit (fun _ => 0) 0).toFamily.toTuple = x := by
    refine (congrArg (fun g => g.app (op ⦋0⦌) (Sheet.unit (fun _ => 0) 0))
      (hf (op (zeroIndex 3)))).trans ?_
    have h' : (toZero (zeroIndex 3)).op = 𝟙 (op (zeroIndex 3)) :=
      Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)
    have h'' (y : ((R.obj (1 : ℕ)).obj (op (zeroIndex 3))) _⦋0⦌) :
        ((R.obj (1 : ℕ)).obj (op (zeroIndex 3))).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y :=
      (congrArg (fun s => ((R.obj (1 : ℕ)).obj (op (zeroIndex 3))).map s.op y)
        (by decide : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _)).trans (by simp)
    exact (h'' _).trans (congrArg (fun g => g.app (op ⦋0⦌) x)
      ((congrArg (R.obj (1 : ℕ)).map h').trans ((R.obj (1 : ℕ)).map_id _)))
  rw [FurtherTheory.FusionLoops.HigherCat.isEquivalentObj_iff_of_isCompleteNFoldSegal hR, ← h]
  exact (SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ _) π₀_mk_unit).trans
    (SSet.mapπ₀_mk _ _))

end AdditionalLemmas.CircleCore

end
