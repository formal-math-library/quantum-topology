import Canon.HigherFusion.GappedBoundary.Proofs.Sheets.CellCurve
import Canon.HigherFusion.GappedBoundary.Proofs.Sheets.ClockPath
import Canon.HigherFusion.GappedBoundary.Proofs.Sheets.CurvePart
import Canon.HigherFusion.GappedBoundary.Proofs.Sheets.GraphSheet
import Canon.Lemmas.FurtherNotions.HalfIntervalProduct.FreeBoundary

/-!
# A curve times the half-interval in the fully dualizable part

The product of a closed curve with a half-interval is the positive part of a bordism with a domain
wall, which in the continuous model is the sheet raised along the direction of the half-interval,
over the curve with the second time kept.  So a boundary theory has its value there in the fully
dualizable part.

## Main definitions

* `HigherFusion.Sheets.halfSheet`: the sheet rising at a given time.

## Main results

* `HigherFusion.exists_app_eq_evalAt_timesHalfInterval`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismProgram
open Canon.Bordism (IntervalGrid IsSmoothAlongFibres fibreDeriv Point timeParam)
open CobordismLow.Opens (value)
open HigherCat.NUpleSimplicialSpace (objMap loopIndex)
open scoped ContDiff
attribute [local instance] Canon.TopologicalSimplex.uniqueZero

noncomputable section

namespace HigherFusion

namespace Sheets

variable {K : Fin 2 → SimplexCategory}

/-- The first time less a number changes as the first time. -/
theorem fibreDeriv_fst_sub (c : ℝ) (x : (Fin 2 → ℝ) × Canon.TopologicalSimplex 0) (v : Fin 2 → ℝ) :
    fibreDeriv (fun y : (Fin 2 → ℝ) × Canon.TopologicalSimplex 0 ↦ y.1 0 - c) x v = v 0 := by
  have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
    (x := x.1)).sub_const c
  exact congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ L v) h.fderiv

/-- **The sheet rising at the time `c`**, with the second time as the first vector of its frame. -/
def halfSheet (J : ∀ i : Fin 2, IntSimplex (K i).len 0) (c : ℝ) (hK : (K 0).len = 1)
    (hb : (J 0).b 0 (ExtSimplex.vertex 0) < c)
    (ha : c < (J 0).a (Fin.last _) (ExtSimplex.vertex 0)) :
    Sheet (fun i ↦ (K i).len) (⦋0⦌ : SimplexCategory).len where
  grid := gridOf J
  height x := x.1 0 - c
  frame _ := ![Pi.single 1 1, Pi.single 0 1]
  smooth := IsSmoothAlongFibres.of_contDiff (g := fun e : Fin 2 → ℝ ↦ e 0 - c)
    ((contDiff_apply ℝ ℝ (0 : Fin 2)).sub contDiff_const)
  bounded := ⟨|(J 0).a 0 (ExtSimplex.vertex 0)| + |(J 0).b (Fin.last _)
      (ExtSimplex.vertex 0)| + |c|,
    fun x hx ↦ by
      have h₁ : (J 0).a 0 (ExtSimplex.vertex 0) < x.1 0 := (hx 0).1
      have h₂ : x.1 0 < (J 0).b (Fin.last _) (ExtSimplex.vertex 0) := (hx 0).2
      refine abs_le.2 ⟨?_, ?_⟩ <;>
        linarith [neg_abs_le ((J 0).a 0 (ExtSimplex.vertex 0)),
          le_abs_self ((J 0).b (Fin.last _) (ExtSimplex.vertex 0)), neg_abs_le c, le_abs_self c,
          abs_nonneg ((J 0).a 0 (ExtSimplex.vertex 0)),
          abs_nonneg ((J 0).b (Fin.last _) (ExtSimplex.vertex 0))]⟩
  continuousOn_frame := continuousOn_const
  frame_indep _ _ := Fintype.linearIndependent_iff.2 fun g hg i ↦ by
    have h₀ := congrFun hg 0
    have h₁ := congrFun hg 1
    simp [Fin.sum_univ_two] at h₀ h₁
    fin_cases i
    · exact h₁
    · exact h₀
  inward x _ _ r hr := by
    obtain rfl : r = 1 := Fin.ext (by simp; omega)
    rw [fibreDeriv_fst_sub]
    simp
  crosses x hx h0 i j hj := by
    have h0' : x.1 0 = c := sub_eq_zero.1 h0
    cases i using Fin.cases with
    | zero =>
      exfalso
      obtain e | e : (j : ℕ) = 0 ∨ j = Fin.last _ := by
        rcases Nat.eq_zero_or_pos (j : ℕ) with e | e
        · exact Or.inl e
        · exact Or.inr (Fin.ext (by have := j.2; simp [Fin.val_last]; omega))
      · have h : x.1 0 ≤ (J 0).b j (ExtSimplex.vertex 0) := hj.2
        rw [show j = 0 from Fin.ext e] at h
        linarith
      · have h : (J 0).a j (ExtSimplex.vertex 0) ≤ x.1 0 := hj.1
        rw [e] at h
        linarith
    | succ i => exact ⟨0, Fin.succ_pos i, by rw [fibreDeriv_fst_sub]; simp⟩

variable {T : Canon.Bordism.StructuredFamily
    (Canon.Bordism.fieldStructure (Canon.Bordism.frameType 2 2)) 1 ![1, 0] ⦋0⦌}
  (hT : IsClosedCurve T)

/-- The clock which keeps the time runs at rate one. -/
theorem rate_keep {S : Sheet (fun i ↦ (K i).len) (⦋0⦌ : SimplexCategory).len} (hS)
    (x : ℝ × Canon.TopologicalSimplex 0) : (S.keep (T := T) hS).rate x = 1 :=
  DFunLike.congr_fun (hasFDerivAt_id (𝕜 := ℝ) x.1).fderiv 1

variable {J : ∀ i : Fin 2, IntSimplex (K i).len 0} {c : ℝ} {hK : (K 0).len = 1}
  {hb : (J 0).b 0 (ExtSimplex.vertex 0) < c} {ha : c < (J 0).a (Fin.last _) (ExtSimplex.vertex 0)}
  (hS : ∀ x ∈ (halfSheet J c hK hb ha).grid.box, x.1 1 ∈ Set.Ioo
    ((T.family.intervals 1).lo 0 default) ((T.family.intervals 1).hi (Fin.last _) default))

/-- The points of the family over the curve and the rising sheet. -/
theorem mem_part_keptFamily {β : Fin 1} {x : ℕ → ℝ} {t : Fin 3 → ℝ} :
    ((x, t), default) ∈ (keptFamily hT (halfSheet J c hK hb ha) hS).family.part β ↔
      ((t, default) : (Fin 3 → ℝ) × Canon.TopologicalSimplex 0) ∈
          (curveGrid T.family.intervals (gridOf J)).box ∧
        x 0 = t 1 - c ∧ (((fun j ↦ x (j + 1), ![t 0, t 2]), default) : Point 2 0) ∈
          T.family.total := by
  have hs : Canon.TopologicalSimplex.map (𝟙 ⦋0⦌) (default : Canon.TopologicalSimplex 0) = default :=
    Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _
  constructor
  · rintro ⟨-, β', -, hp⟩
    rw [hs] at hp
    exact hp
  · intro hp
    refine ⟨fun i ↦ ?_, β, rfl, ?_⟩
    · cases i using Fin.cases with
      | zero => exact hp.1 0
      | succ i => exact hp.1 i.succ
    · rw [hs]
      exact hp

/-- The frame of the family over the curve and the rising sheet: the vectors of the curve, and
one along the rise. -/
theorem value_keptFamily {x : ℕ → ℝ} {t : Fin 3 → ℝ}
    (hp : ((x, t), default) ∈ (keptFamily hT (halfSheet J c hK hb ha) hS).family.total)
    (hq : (((fun j ↦ x (j + 1), ![t 0, t 2]), default) : Point 2 0) ∈ T.family.total) :
    value (keptFamily hT (halfSheet J c hK hb ha) hS) ⟨_, hp⟩ (Fin.last 2) =
        ((Nat.rec 1 fun _ _ ↦ 0 : ℕ → ℝ), ![0, 1, 0]) ∧
      ∀ i : Fin 2, value (keptFamily hT (halfSheet J c hK hb ha) hS) ⟨_, hp⟩ i.castSucc =
        ((Nat.rec 0 fun j _ ↦ (value T ⟨_, hq⟩ i).1 j : ℕ → ℝ),
          ![(value T ⟨_, hq⟩ i).2 0, 0, (value T ⟨_, hq⟩ i).2 1]) := by
  let S := halfSheet J c hK hb ha
  let b := CobordismLow.Opens.basePoint ((S.keep hS).family hT) some (levelMap K) (𝟙 ⦋0⦌) ⟨_, hp⟩
  have hb' : b.1 = ((x, t), default) :=
    Prod.ext rfl (Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _)
  have hv : value (keptFamily hT S hS) ⟨_, hp⟩ = (S.keep hS).frameVec
      ⟨b.1, ((S.keep hS).mem_total_family hT).1 b.2⟩ := rfl
  have hbe : (S.keep hS).beside ⟨b.1, ((S.keep hS).mem_total_family hT).1 b.2⟩ = ⟨_, hq⟩ :=
    Subtype.ext (by
      show curvePoint S (S.keep hS) b.1 = _
      rw [hb']
      rfl)
  refine ⟨(congrFun hv _).trans ?_, fun i ↦ (congrFun hv _).trans ?_⟩
  · rw [Clock.frameVec_last]
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · cases j with
      | zero =>
        show fibreDeriv (fun y : (Fin 2 → ℝ) × Canon.TopologicalSimplex 0 ↦ y.1 0 - c) _ _ = _
        rw [fibreDeriv_fst_sub]
        simp [S, halfSheet]
      | succ j => simp [curveLift, S, halfSheet]
    · cases j using Fin.cases with
      | zero => simp [curveLift, S, halfSheet]
      | succ j =>
        simp only [curveLift, Fin.cons_succ]
        fin_cases j <;> simp [S, halfSheet]
  · rw [Clock.frameVec_castSucc, hbe, rate_keep]
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · cases j with
      | zero =>
        show fibreDeriv (fun y : (Fin 2 → ℝ) × Canon.TopologicalSimplex 0 ↦ y.1 0 - c) _ _ = _
        rw [fibreDeriv_fst_sub]
        simp [S, halfSheet]
      | succ j => simp [curveLift, S, halfSheet]
    · cases j using Fin.cases with
      | zero => simp [curveLift, S, halfSheet]
      | succ j =>
        simp only [curveLift, Fin.cons_succ]
        fin_cases j <;> simp [S, halfSheet]

/-- **A curve times a half-interval is the positive part of a bordism with a domain wall** which
is, up to paths, a sheet over the curve. -/
theorem exists_plusPart_eq_timesHalfInterval
    {q : (((PBordFrGamma 2 2).obj (1 : ℕ)).obj (op K)) _⦋0⦌}
    {p : (((freeBoundaryBord 2).obj (1 : ℕ)).obj
      (op ((Canon.MultiSimplex.cons 2).obj (⦋1⦌, K)))) _⦋0⦌}
    (hKl : ∀ i, (![1, 0] : Fin 2 → ℕ) i = (K i).len) (hq : IsClosedCell 1 q)
    (hp : IsTimesHalfInterval 1 (Fin.last 2) q p.1.1.1 (p.1.1.2 0)) :
    ∃ (y : (((PBordFrWallGamma 2 3).obj (1 : ℕ)).obj
        (op ((Canon.MultiSimplex.cons 2).obj (⦋1⦌, K)))) _⦋0⦌)
      (σ : ((sheetSpace 2).obj (op K)) _⦋0⦌),
      SSet.π₀.mk (((Wall.toWallSide 2).app
            ((1 : ℕ), op ((Canon.MultiSimplex.cons 2).obj (⦋1⦌, K)))).app (op ⦋0⦌) y) =
          SSet.π₀.mk (((curveSheet (isClosedCurve_cellCurve hKl q hq)).app (op K)).app
            (op ⦋0⦌) σ) ∧
        (((PBordFrWallGamma.plusPart 2 3).app (1 : ℕ)).app
          (op ((Canon.MultiSimplex.cons 2).obj (⦋1⦌, K)))).app (op ⦋0⦌) y = p := by
  obtain ⟨-, -, hJ, c, hb, ha, hgr⟩ := FurtherNotions.HalfInterval.toColoured_iff.1 hp
  let J : ∀ i : Fin 2, IntSimplex (K i).len 0 := fun i ↦ p.1.1.1 i.succ
  have hK0 : (K 0).len = 1 := (hKl 0).symm
  let S := halfSheet J c hK0 hb ha
  let hT := isClosedCurve_cellCurve hKl q hq
  have e00 : curveSteps hKl 1 0 = 0 := Fin.ext rfl
  have e01 : curveSteps hKl 1 (Fin.last _) = Fin.last _ := Fin.ext (hKl 1)
  have hS : ∀ x ∈ S.grid.box, x.1 1 ∈ Set.Ioo
      (((cellCurve hKl q).family.intervals 1).lo 0 default)
      (((cellCurve hKl q).family.intervals 1).hi (Fin.last _) default) := fun x hx ↦ by
    rw [(intervals_cellCurve hKl q 1 0).1, (intervals_cellCurve hKl q 1 (Fin.last _)).2, e00, e01,
      ← (hJ 1 0 0 rfl).1, ← (hJ 1 (Fin.last _) (Fin.last _) rfl).2]
    exact hx 1
  obtain ⟨y, hy, hI, hmem⟩ := exists_toWallSide_eq
    (⟨keptFamily hT S hS, isAdmissible_keptFamily hT S hS⟩ :
      ((Excision.sideSub (Wall.wallSide 2)).toDiagram.obj
        ((1 : ℕ), op ((Canon.MultiSimplex.cons 2).obj (⦋1⦌, K)))) _⦋0⦌)
    (τ := keptFamily hT S hS) rfl fun z _ a ha' ↦ by
      obtain ⟨⟨⟨x, t⟩, s⟩, hz⟩ := z
      obtain rfl : s = default := Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _
      obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hz
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 ha'
      rw [(value_keptFamily hT hS hz ((mem_part_keptFamily hT hS).1 hβ).2.2).2 i]
      rfl
  refine ⟨y, S.point, (congrArg SSet.π₀.mk hy).trans (π₀_mk_keptFamily hT S hS),
    Subtype.ext (Subtype.ext (Prod.ext ?_ (funext fun β ↦ Set.ext fun z ↦ ?_)))⟩
  · funext i
    refine IntSimplex.ext (funext fun j ↦ funext fun s ↦ ?_) (funext fun j ↦ funext fun s ↦ ?_)
    all_goals rw [Subsingleton.elim s (ExtSimplex.vertex 0)]
    · refine (hI i j).1.trans ?_
      cases i using Fin.cases with
      | zero =>
        exact ((intervals_cellCurve hKl q 0 _).1).trans (hJ 0 j _ rfl).1.symm
      | succ i => rfl
    · refine (hI i j).2.trans ?_
      cases i using Fin.cases with
      | zero =>
        exact ((intervals_cellCurve hKl q 0 _).2).trans (hJ 0 j _ rfl).2.symm
      | succ i => rfl
  · obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
    refine Iff.trans ?_ (hgr z).symm
    have hrem : ∀ u : Fin 3 → ℝ, (1 : Fin 3).removeNth u = ![u 0, u 2] := fun u ↦ by
      funext i
      fin_cases i <;> rfl
    have hbox : z.1.1.2 ∈ boxFamily p.1.1.1 ↔
        ((z.1.1.2.1, default) : (Fin 3 → ℝ) × Canon.TopologicalSimplex 0) ∈
          (curveGrid (cellCurve hKl q).family.intervals (gridOf J)).box := by
      refine forall_congr' fun i ↦ ?_
      rw [show z.1.1.2.2 = ExtSimplex.vertex 0 from Subsingleton.elim _ _]
      cases i using Fin.cases with
      | zero =>
        show _ ↔ z.1.1.2.1 0 ∈ Set.Ioo (((cellCurve hKl q).family.intervals 0).lo 0 default)
          (((cellCurve hKl q).family.intervals 0).hi (Fin.last _) default)
        rw [(intervals_cellCurve hKl q 0 0).1, (intervals_cellCurve hKl q 0 (Fin.last _)).2,
          ← (hJ 0 0 (curveSteps hKl 0 0) rfl).1,
          ← (hJ 0 (Fin.last _) (curveSteps hKl 0 (Fin.last _)) rfl).2]
        exact Iff.rfl
      | succ i => exact Iff.rfl
    rw [mem_cell_iff_cellCurve hKl q (dropHalfInterval 1 z)]
    simp only [dropHalfInterval, hrem, GraphInf.lastCoord]
    constructor
    · rintro ⟨hz, h0⟩
      obtain ⟨hz, e⟩ := (hmem 0 z).1 hz
      obtain ⟨hB, hx, hq'⟩ := (mem_part_keptFamily hT hS).1 hz
      obtain ⟨hl, hc'⟩ := value_keptFamily hT hS (Set.mem_iUnion.2 ⟨0, hz⟩) hq'
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_two, hl, hc', hc'] at e
      refine ⟨h0, hbox.2 hB, hx, ?_, ?_, hq', ?_⟩
      · have e₁ := congrFun (congrArg Prod.fst e) 0
        have e₂ := congrFun (congrArg Prod.snd e) 1
        simp at e₁ e₂ ⊢
        rw [e₁, e₂]
      · have e₂ := congrFun (congrArg Prod.snd e) 1
        simp at e₂ ⊢
        exact e₂.symm
      · rw [Fin.sum_univ_two]
        refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ ?_)
        · simpa using congrFun (congrArg Prod.fst e) (r + 1)
        · fin_cases r
          · simpa using congrFun (congrArg Prod.snd e) 0
          · simpa using congrFun (congrArg Prod.snd e) 2
    · rintro ⟨h0, hB, hx, hu, hlast, hq', e⟩
      have hz := (mem_part_keptFamily hT hS (β := 0)).2 ⟨hbox.1 hB, hx, hq'⟩
      refine ⟨(hmem 0 z).2 ⟨hz, ?_⟩, h0⟩
      obtain ⟨hl, hc'⟩ := value_keptFamily hT hS (Set.mem_iUnion.2 ⟨0, hz⟩) hq'
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_two, hl, hc', hc']
      rw [Fin.sum_univ_two] at e
      have e₁ := congrArg Prod.fst e
      have e₂ := congrArg Prod.snd e
      refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ ?_)
      · cases r with
        | zero => simp; exact hu.trans hlast.symm
        | succ r => simpa using congrFun e₁ r
      · fin_cases r
        · simpa using congrFun e₂ 0
        · simp; exact hlast.symm
        · simpa using congrFun e₂ 1

end Sheets

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- **A boundary theory has its value at a curve times the half-interval in the fully dualizable
part.** -/
theorem exists_app_eq_evalAt_timesHalfInterval (E : FusEmbedding C)
    (Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj)
    {q : (((PBordFrGamma 2 2).obj (1 : ℕ)).obj (op (loopIndex 1 (zeroIndex 1)))) _⦋0⦌}
    {p : (((freeBoundaryBord 2).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 1)))) _⦋0⦌}
    (hq : IsClosedCell 1 q)
    (hp : IsTimesHalfInterval 1 (Fin.last 2) q p.1.1.1 (p.1.1.2 0)) :
    ∃ u : ((E.part.obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 1)))) _⦋0⦌,
      ((E.partι.app (1 : ℕ)).app (op (loopIndex 2 (zeroIndex 1)))).app (op ⦋0⦌) u =
        (symmMonoidalFun.evalAt C (op (loopIndex 2 (zeroIndex 1))) p).app (op ⦋0⦌) Zb := by
  have hK : loopIndex 2 (zeroIndex 1) =
      (Canon.MultiSimplex.cons 2).obj (⦋1⦌, loopIndex 1 (zeroIndex 1)) :=
    funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
  suffices h : ∀ (K : Fin 3 → SimplexCategory)
      (_ : K = (Canon.MultiSimplex.cons 2).obj (⦋1⦌, loopIndex 1 (zeroIndex 1)))
      (p : (((freeBoundaryBord 2).obj (1 : ℕ)).obj (op K)) _⦋0⦌),
      IsTimesHalfInterval 1 (Fin.last 2) q p.1.1.1 (p.1.1.2 0) →
      ∃ u : ((E.part.obj (1 : ℕ)).obj (op K)) _⦋0⦌,
        ((E.partι.app (1 : ℕ)).app (op K)).app (op ⦋0⦌) u =
          (symmMonoidalFun.evalAt C (op K) p).app (op ⦋0⦌) Zb from h _ hK p hp
  rintro K rfl p hp
  have hKl : ∀ i, (![1, 0] : Fin 2 → ℕ) i = ((loopIndex 1 (zeroIndex 1)) i).len := fun i ↦ by
    rw [hq.2.1 i]
    fin_cases i <;> rfl
  obtain ⟨y, σ, hy, hplus⟩ := Sheets.exists_plusPart_eq_timesHalfInterval hKl hq hp
  obtain ⟨D, ι, -, hD, hd, hval⟩ := Sheets.exists_part_curves
    (Sheets.isClosedCurve_cellCurve hKl q hq) E.isPart.1
    (objMap (symmMonoidalFun.precomp (PBordFrWallGamma.plusPart 2 3) C) Zb)
  obtain ⟨t, ht⟩ := hval _ y σ hy
  obtain ⟨κ, rfl⟩ := exists_comp_eq_of_isFullyDualizablePart E.isPart
    ((isFullyDualizableCategory_iff_complete_and_hasDuals D (by decide)).2 ⟨hD, hd⟩) ι
  refine ⟨((κ.app (1 : ℕ)).app _).app (op ⦋0⦌) t, ?_⟩
  refine ht.trans ((evalAt_precomp (PBordFrWallGamma.plusPart 2 3) _ _ Zb).trans ?_)
  exact congrArg (fun p ↦ (symmMonoidalFun.evalAt C _ p).app (op ⦋0⦌) Zb) hplus

end HigherFusion
