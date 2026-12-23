import Canon.HigherFusion.GappedBoundary.Proofs.BoundaryValue
import Canon.HigherFusion.GappedBoundary.Proofs.Sheets.VertexLift
import Canon.Lemmas.HigherFusion.GappedBoundary.GraphChart

/-!
# Graph cells in the fully dualizable part

The chart of a function on `ℝ³` which gives a cell is a sheet, and the cell is the positive part
of that sheet.  So a boundary theory has its value there in the fully dualizable part.

## Main definitions

* `HigherFusion.Sheets.gridOf`: intervals over a point as a grid.
* `HigherFusion.Sheets.graphSheet`: the sheet of the chart of a function.

## Main results

* `HigherFusion.exists_app_eq_evalAt_graphCell`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismProgram
open Canon.Bordism (IntervalGrid IsSmoothAlongFibres inclLinear)
open CobordismLow.Opens (value)
open HigherCat.NUpleSimplicialSpace (objMap)
open scoped ContDiff
attribute [local instance] Canon.TopologicalSimplex.uniqueZero

noncomputable section

namespace HigherFusion

namespace Sheets

/-- Intervals over the extended simplex of dimension zero as a grid over a point. -/
def gridOf {d : ℕ} {k : Fin d → ℕ} (J : ∀ i, IntSimplex (k i) 0) : IntervalGrid k 0 := fun i ↦
  { lo := fun j _ ↦ (J i).a j (ExtSimplex.vertex 0)
    hi := fun j _ ↦ (J i).b j (ExtSimplex.vertex 0)
    continuous_lo := fun _ ↦ continuous_const
    continuous_hi := fun _ ↦ continuous_const
    lo_lt_hi := fun j _ ↦ (J i).lt j _
    monotone_lo := fun _ _ _ h ↦ (J i).a_mono _ _ h _
    monotone_hi := fun _ _ _ h ↦ (J i).b_mono _ _ h _ }

variable {K : Fin 3 → SimplexCategory} {h : ℝ × (Fin 3 → ℝ) → ℝ} {hh : ContDiff ℝ ∞ h}
  {b : ℝ × (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ} {hb : Continuous b}
  {hli : ∀ q, LinearIndependent ℝ (b q)} {J : ∀ i, IntSimplex (K i).len 0}

/-- A time in the box of the grid is one in the box of the chart. -/
theorem mem_box_gridOf {x : (Fin 3 → ℝ) × Canon.TopologicalSimplex 0} :
    x ∈ (gridOf (k := fun i ↦ (K i).len) J).box ↔ x.1 ∈ BdryChart.box J J 0 :=
  forall_congr' fun i ↦ by simp [gridOf, BdryChart.intA_self, BdryChart.intB_self]

/-- The derivative of the chart of a function at the time zero. -/
theorem deriv_graphOf_zero (p v : Fin 3 → ℝ) :
    (BdryChart.graphOf h hh b hb hli).deriv (0, p) v =
      (fun _ ↦ fderiv ℝ (fun e ↦ h (0, e)) p v, v) := by
  refine BdryChart.deriv_apply_eq _ ?_
  have hl : HasDerivAt (fun ε : ℝ ↦ p + ε • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  exact (hasDerivAt_pi.2 fun _ ↦ (((hh.comp (contDiff_const.prodMk contDiff_id)).differentiable
    (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp))).prodMk hl

variable (hc : (BdryChart.graphOf h hh b hb hli).IsCell J J)

include hc

/-- Along the zeros the first vectors of the basis keep the function and the last raises it. -/
theorem inward_graphOf {p : Fin 3 → ℝ} (hp : p ∈ BdryChart.box J J 0) (h0 : h (0, p) = 0) :
    (∀ i, i ≠ Fin.last 2 → fderiv ℝ (fun e ↦ h (0, e)) p (b (0, p) i) = 0) ∧
      0 < fderiv ℝ (fun e ↦ h (0, e)) p (b (0, p) (Fin.last 2)) := by
  have key := fun i (t : ℝ) ↦ hc.inward 0 ⟨le_rfl, zero_le_one⟩ p hp h0 (Pi.single i t)
  have hsum : ∀ i (t : ℝ), (∑ m, (Pi.single i t : Fin 3 → ℝ) m •
      (BdryChart.graphOf h hh b hb hli).frame (0, p) m).1 0 =
        t * fderiv ℝ (fun e ↦ h (0, e)) p (b (0, p) i) := fun i t ↦ by
    rw [Prod.fst_sum, Finset.sum_apply, Finset.sum_eq_single i (fun m _ hm ↦ by simp [hm])
      (by simp), Pi.single_eq_same, BdryChart.frame, deriv_graphOf_zero]
    rfl
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · have h₁ := key i 1
    rw [hsum, Pi.single_eq_of_ne hi.symm, one_mul, sign_zero] at h₁
    exact sign_eq_zero_iff.1 h₁.symm
  · have h₁ := key (Fin.last 2) 1
    rw [hsum, Pi.single_eq_same, one_mul, sign_one] at h₁
    exact sign_eq_one_iff.1 h₁.symm

/-- **The chart of a function as a sheet.** -/
def graphSheet : Sheet (fun i ↦ (K i).len) (⦋0⦌ : SimplexCategory).len where
  grid := gridOf J
  height x := h (0, x.1)
  frame x := b (0, x.1)
  smooth := IsSmoothAlongFibres.of_contDiff
    (g := fun e : Fin 3 → ℝ ↦ h (0, e)) (hh.comp (contDiff_const.prodMk contDiff_id))
  bounded := hc.isBounded.imp fun R hR x hx ↦
    le_trans (Real.norm_eq_abs _).ge ((norm_le_pi_norm (fun _ : Fin 1 ↦ h (0, x.1)) 0).trans
      (hR 0 ⟨le_rfl, zero_le_one⟩ x.1 (mem_box_gridOf.1 hx)))
  continuousOn_frame := (hb.comp (continuous_const.prodMk continuous_fst)).continuousOn
  frame_indep x _ := hli _
  inward x hx h0 c hc' := by
    obtain rfl : c = Fin.last 2 := Fin.ext (by simp; omega)
    exact (inward_graphOf hc (mem_box_gridOf.1 hx) h0).2
  crosses x hx h0 i j hj := by
    obtain ⟨v, hv, hv'⟩ := hc.cut_wall i j 0 ⟨le_rfl, zero_le_one⟩ x.1 (mem_box_gridOf.1 hx) h0
      (by rw [BdryChart.intA_self]; exact hj.1) (by rw [BdryChart.intB_self]; exact hj.2)
    rw [deriv_graphOf_zero] at hv
    simp only [deriv_graphOf_zero] at hv'
    by_contra hne
    push Not at hne
    refine hv ?_
    show fderiv ℝ (fun e ↦ h (0, e)) x.1 v = 0
    rw [pi_eq_sum_univ' v, map_sum]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [map_smul]
    rcases lt_or_ge c i with hci | hci
    · rw [show fderiv ℝ (fun e ↦ h (0, e)) x.1 (Pi.single c 1) = 0 from hne c hci, smul_zero]
    · rw [show v c = 0 from hv' c hci, zero_smul]

/-- **The cell of the chart of a function is the positive part of a wall bordism which is the
sheet** in the continuous model. -/
theorem exists_plusPart_eq_graphCell :
    ∃ y : (((PBordFrWallGamma 2 3).obj (1 : ℕ)).obj (op K)) _⦋0⦌,
      ((Wall.toWallSide 2).app ((1 : ℕ), op K)).app (op ⦋0⦌) y =
          ((sheetToSide 2).app (op K)).app (op ⦋0⦌) (graphSheet hc).point ∧
        (((PBordFrWallGamma.plusPart 2 3).app (1 : ℕ)).app (op K)).app (op ⦋0⦌) y =
          BdryChart.cell hc (fun _ : Fin 1 ↦ (0 : ℝ)) := by
  let S := graphSheet hc
  have hval : ∀ p : S.family.family.total, value S.family p = S.frameVec (p.1.1.2, p.1.2) :=
    S.value_family
  obtain ⟨y, hy, hI, hmem⟩ := exists_toWallSide_eq
    (((sheetToSide 2).app (op K)).app (op ⦋0⦌) S.point) (τ := S.family) rfl fun p h0 a ha ↦ by
      rw [S.fst_zero_eq_height p.2] at h0
      rw [S.value_family p]
      have hd := (inward_graphOf hc (mem_box_gridOf.1 (S.mem_total_family p.2).1) h0).1 a ha
      exact (show (S.frameVec (Canon.Bordism.timeParam p.1) a).1 0 =
        fderiv ℝ (fun e ↦ h (0, e)) p.1.1.2 (b (0, p.1.1.2) a) by
          simp [Sheet.frameVec, inclLinear]; rfl).trans hd
  refine ⟨y, hy, Subtype.ext (Subtype.ext (Prod.ext ?_ (funext fun β ↦ Set.ext fun z ↦ ?_)))⟩
  · refine Eq.trans (funext fun i ↦ ?_) (BdryChart.moving_zero J J).symm
    refine IntSimplex.ext (funext fun j ↦ funext fun s ↦ ?_) (funext fun j ↦ funext fun s ↦ ?_)
    · rw [Subsingleton.elim s (ExtSimplex.vertex 0)]
      exact (hI i j).1
    · rw [Subsingleton.elim s (ExtSimplex.vertex 0)]
      exact (hI i j).2
  · refine and_congr_left fun _ ↦ (hmem β z).trans ?_
    have hτ : ExtSimplex.stepTime (fun _ : Fin 1 ↦ (0 : ℝ)) z.1.1.2.2 = 0 := by
      simp [ExtSimplex.stepTime, ExtSimplex.affine]
    have hext : ∀ u : (Fin 1 → ℝ) × (Fin 3 → ℝ), extendZeroProd 1 3 u = inclLinear 3 1 u :=
      fun u ↦ Prod.ext (funext fun j ↦ by
        cases j <;> simp [extendZeroProd, extendZero, inclLinear]) rfl
    show _ ↔ z.1.1.2.1 ∈ BdryChart.box J J _ ∧ _
    rw [hτ]
    constructor
    · rintro ⟨hp, e⟩
      obtain ⟨hbox, hpt⟩ := S.mem_part_family.1 hp
      refine ⟨mem_box_gridOf.1 hbox, z.1.1.2.1, ?_, e.trans ?_⟩
      · rw [hext]
        exact hpt.symm
      · rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, hext, BdryChart.frame, deriv_graphOf_zero]
        exact congrArg (z.2.2.ofLp i • ·) (congrFun (hval ⟨_, Set.mem_iUnion.2 ⟨β, hp⟩⟩) i)
    · rintro ⟨hbox, p, hp, e⟩
      obtain rfl : z.1.1.2.1 = p := congrArg Prod.snd hp
      have hp' : (((z.1.1.1, z.1.1.2.1), default) : Canon.Bordism.Point 3 0) ∈
          S.family.family.part β := by
        refine S.mem_part_family.2 ⟨mem_box_gridOf.2 hbox, ?_⟩
        rw [← hext]
        exact hp.symm
      refine ⟨hp', e.trans ?_⟩
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hext, BdryChart.frame, deriv_graphOf_zero]
      exact congrArg (z.2.2.ofLp i • ·) (congrFun (hval ⟨_, Set.mem_iUnion.2 ⟨β, hp'⟩⟩) i).symm

end Sheets

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- **A boundary theory has its value at a graph cell in the fully dualizable part.** -/
theorem exists_app_eq_evalAt_graphCell (E : FusEmbedding C)
    (Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj) {K : Fin 3 → SimplexCategory}
    {h : ℝ × (Fin 3 → ℝ) → ℝ} {hh : ContDiff ℝ ∞ h}
    {b : ℝ × (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ} {hb : Continuous b}
    {hli : ∀ q, LinearIndependent ℝ (b q)} {J : ∀ i, IntSimplex (K i).len 0}
    (hc : (BdryChart.graphOf h hh b hb hli).IsCell J J) :
    ∃ u : ((E.part.obj (1 : ℕ)).obj (op K)) _⦋0⦌,
      ((E.partι.app (1 : ℕ)).app (op K)).app (op ⦋0⦌) u =
        (symmMonoidalFun.evalAt C (op K)
          (BdryChart.cell hc (fun _ : Fin 1 ↦ (0 : ℝ)))).app (op ⦋0⦌) Zb := by
  obtain ⟨y, hy, hplus⟩ := Sheets.exists_plusPart_eq_graphCell hc
  obtain ⟨D, ι, -, hD, hd, hval⟩ := Sheets.exists_part_sheets E.isPart.1
    (objMap (symmMonoidalFun.precomp (PBordFrWallGamma.plusPart 2 3) C) Zb)
  obtain ⟨t, ht⟩ := hval K y _ hy
  obtain ⟨κ, rfl⟩ := exists_comp_eq_of_isFullyDualizablePart E.isPart
    ((isFullyDualizableCategory_iff_complete_and_hasDuals D (by decide)).2 ⟨hD, hd⟩) ι
  refine ⟨((κ.app (1 : ℕ)).app (op K)).app (op ⦋0⦌) t, ?_⟩
  refine ht.trans ((evalAt_precomp (PBordFrWallGamma.plusPart 2 3) _ _ Zb).trans ?_)
  exact congrArg (fun p ↦ (symmMonoidalFun.evalAt C (op K) p).app (op ⦋0⦌) Zb) hplus

end HigherFusion
