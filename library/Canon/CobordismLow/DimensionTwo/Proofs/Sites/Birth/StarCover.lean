import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.BendMiddle
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.ChartReindex
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.StarPart
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Step.Extrema

/-!
# The star part covers the new families of a step of births

The families with a chart form a part at each index.  They are one allowed part at their step and,
with the class before the births, all of these.  Among them the class before the births contains,
beside the earlier class, the families whose fold descends in every member.  The long boxes off
the boundary have charts.

## Main definitions

* `CobordismLow.Sites.starPart ε d`: the families with a chart.
* `CobordismLow.Sites.PairData.bendData`: a long box off the boundary as moving data.

## Main results

* `CobordismLow.Sites.starPart_sup_saddleSub`, `starPart_sup_maximumSub`: the cover.
* `CobordismLow.Sites.exists_descent_iff_saddle`, `exists_descent_iff_maximum`: the new families
  of the class before the births.
* `CobordismLow.Sites.PairData.bendCylinder_mem_starPart`: the long boxes.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.Framed
open CobordismLow.DimensionTwo.Generation (minimumSub saddleSub birthSub maximumSub)
open CobordismLow.Local (unitIndex vertexMap boundary part corep)
open CobordismLow.Opens (fieldBord)
open scoped unitInterval

noncomputable section

namespace CobordismLow.Sites

variable {ε : ℝ} {d : Local.Index 2} {L : SimplexCategoryᵒᵖ}

/-- The families with a chart of sign `ε`. -/
def starPart (ε : ℝ) (d : Local.Index 2) : ((fieldBord labelType).obj d).Subcomplex where
  obj L :=
    {z | Nonempty (BirthChart ε (z : StructuredFamily (fieldStructure labelType) _ _ L.unop))}
  map f _ h := h.map fun C ↦ C.reindex f.unop

namespace BirthChart

variable {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
  {τ : StructuredFamily (fieldStructure labelType) m k a} (C : BirthChart ε τ)

/-- A family with a chart has the form of a birth. -/
theorem isBirthForm (C : BirthChart ε τ) : IsBirthForm ε τ univ :=
  ⟨C.size, C.dom, C.map, C.profile, C.isPatch, C.smooth, C.third, C.times, C.aligned⟩

variable {Q₀ Q₁ : CriticalData → Prop}

/-- **The new families of the class before the births.** With a chart a family is in the class
before the births and outside the earlier one exactly when its fold descends in every member. -/
theorem forall_exists_deriv_neg_iff (hQ₀ : IsKernelDetermined Q₀) (hQ₁ : IsKernelDetermined Q₁)
    (hmorse : ∀ c κ M t J, IsAligned ε c M t → c ≠ 0 → IsFoldData ε c κ M t J → Q₁ J)
    (hbirth : ∀ κ M t J, IsFoldData ε 0 κ M t J → ¬ Q₁ J)
    (hpair : ∀ c κ M t J, c < 0 → IsFoldData ε c κ M t J → ¬ Q₀ J) :
    (HasCriticalPointsIn Q₁ τ ∧ ¬ HasCriticalPointsIn Q₀ τ) ↔
      ∀ s, ∃ x ∈ C.foldSet s, deriv (fun y ↦ C.profile (y, s)) x < 0 := by
  refine ⟨fun h s ↦ ?_, fun h ↦ ⟨fun p c hc hcrit ↦ ?_, fun hold ↦ ?_⟩⟩
  · rcases C.criticalPoints_dichotomy hQ₁ (fun κ M t J _ _ hJ ↦ hbirth κ M t J hJ) h.1 with
      hno | htwo
    · exact absurd (C.hasCriticalPointsIn_of_forall_deriv_ne_zero hno Q₀) h.2
    · obtain ⟨c₁, -, -, hc₁, -, hd₁, -, hneg, -⟩ := htwo s
      exact C.exists_deriv_neg hc₁ hd₁ hneg.ne
  · obtain ⟨s, x, hx, hd, hdata⟩ := C.exists_of_critical p hc hcrit
    refine hdata hQ₁ fun J hJ ↦ hmorse _ _ _ _ J (by simpa using C.isAligned hx) (fun h₀ ↦ ?_) hJ
    obtain ⟨y, -, hy⟩ := h s
    have hf : ContDiff ℝ 2 fun y ↦ C.profile (y, s) := contDiff_iff_contDiffAt.2 fun y ↦
      (C.smooth.1 (y, s) trivial).of_le (WithTop.coe_le_coe.2 le_top)
    have := (C.third s).deriv_inflection_lt h₀
      ((hf.deriv' (n := 1)).differentiable one_ne_zero) (x := y) (fun e ↦ (e ▸ hy).ne hd)
    exact (hd ▸ this).not_gt hy
  · obtain ⟨y, hy, hy'⟩ := h (stdSimplex.vertex 0)
    obtain ⟨c₁, -, -, hc₁, -, hd₁, -, hneg, -⟩ := C.exists_pair_of_neg hy hy'
    obtain ⟨p, c, hc, hcrit, hdata⟩ := C.exists_criticalData hc₁ hd₁
    exact hdata hQ₀.not (fun κ J _ hJ ↦ hpair _ κ _ _ J hneg hJ) (hold p c hc hcrit)

end BirthChart

/-- Families with charts of sign one are one part at their step. -/
theorem starPart_le_birthStepSub : starPart 1 d ≤ birthStepSub.set d :=
  fun _ _ ⟨C⟩ ↦ (mem_singleSub_stepPart_iff isPartProperty_birthStep isBirthForm_univ).2
    C.isBirthForm.stepPart_birth

/-- Families with charts of sign minus one are one part at their step. -/
theorem starPart_le_secondStepSub : starPart (-1) d ≤ secondStepSub.set d :=
  fun _ _ ⟨C⟩ ↦ (mem_singleSub_stepPart_iff isPartProperty_secondStep isBirthForm_univ).2
    C.isBirthForm.stepPart_second

/-- **The cover at births of indices zero and one.** -/
theorem starPart_sup_saddleSub : starPart 1 d ⊔ saddleSub.set d = birthStepSub.set d :=
  le_antisymm (sup_le starPart_le_birthStepSub fun _ z hz ↦ saddleSub_le_birthStepSub z hz)
    fun L z hz ↦ (em (z ∈ (saddleSub.set d).obj L)).symm.imp
      (fun h ↦ nonempty_birthChart_birthStep hz h) id

/-- **The cover at births of indices one and two.** -/
theorem starPart_sup_maximumSub : starPart (-1) d ⊔ maximumSub.set d = secondStepSub.set d :=
  le_antisymm (sup_le starPart_le_secondStepSub fun _ z hz ↦ maximumSub_le_secondStepSub z hz)
    fun L z hz ↦ (em (z ∈ (maximumSub.set d).obj L)).symm.imp
      (fun h ↦ nonempty_birthChart_secondStep hz h) id

/-- With a chart of sign one a family has only minima and saddles, and not only minima, exactly
when its fold descends in every member. -/
theorem exists_descent_iff_saddle {z : ((fieldBord labelType).obj d).obj L}
    (C : BirthChart 1 (z : StructuredFamily (fieldStructure labelType) _ _ _)) :
    (saddleSub.Mem z ∧ ¬ minimumSub.Mem z) ↔
      ∀ s, ∃ x ∈ C.foldSet s, deriv (fun y ↦ C.profile (y, s)) x < 0 :=
  C.forall_exists_deriv_neg_iff isKernelDetermined_isMinimum
    isOpenCondition_minimum_saddle.isKernelDetermined
    (fun _ _ _ _ _ hA hc hJ ↦ hJ.isMinimum_or_isSaddle hA hc)
    (fun _ _ _ _ hJ ↦ hJ.not_minimum_saddle) fun _ _ _ _ _ hc hJ ↦ hJ.not_minimum hc

/-- With a chart of sign minus one a family is in the class of the maxima and outside the class of
the births of indices zero and one exactly when its fold descends in every member. -/
theorem exists_descent_iff_maximum {z : ((fieldBord labelType).obj d).obj L}
    (C : BirthChart (-1) (z : StructuredFamily (fieldStructure labelType) _ _ _)) :
    (maximumSub.Mem z ∧ ¬ birthSub.Mem z) ↔
      ∀ s, ∃ x ∈ C.foldSet s, deriv (fun y ↦ C.profile (y, s)) x < 0 :=
  C.forall_exists_deriv_neg_iff isOpenCondition_birthZeroOne.isKernelDetermined
    isOpenCondition_maximum.isKernelDetermined
    (fun _ _ _ _ _ hA hc hJ ↦ (hJ.isSaddle_or_isMaximum hA hc).elim (fun h ↦ Or.inr (Or.inl h))
      fun h ↦ Or.inr (Or.inr (Or.inr h)))
    (fun _ _ _ _ hJ ↦ hJ.not_maximumData) fun _ _ _ _ _ hc hJ ↦ hJ.not_birthData hc

/-! ### The long boxes -/

/-- The standard profiles are straight folds on the long boxes which keep the outer ends. -/
theorem isStraightFold_bend {P : Type} [TopologicalSpace P] (z : Local.Index.mk 1 unitIndex ⟶ d)
    (hv : ∀ i, vertexMap z i 0 = (0 : Fin 2) ∧ vertexMap z i (Fin.last _) = (1 : Fin 2)) :
    IsStraightFold (faceGrid (longGrid (P × I)) z) (fun q ↦ pairProfile q.2.2 q.1)
      (ContinuousMap.const _ (-3)) (ContinuousMap.const _ 3) where
  smooth := IsSmoothAlongFibres.of_contDiff_param (g := fun w : ℝ × ℝ ↦ pairProfile w.2 w.1)
    (by unfold pairProfile; fun_prop) (φ := fun p : P × I ↦ (p.2 : ℝ))
    (continuous_subtype_val.comp continuous_snd) univ
  third s := PairData.hasPositiveThird_pairProfile s.2
  inside s := by
    show (longGrid (P × I)).lo 0 (vertexMap z 0 0) s < -3 ∧ (-3 : ℝ) < 3 ∧
      3 < (longGrid (P × I)).hi 0 (vertexMap z 0 (Fin.last _)) s
    rw [(hv 0).1, (hv 0).2]
    exact ⟨show (-4 : ℝ) < -3 by norm_num, by norm_num, show (3 : ℝ) < 4 by norm_num⟩
  first s j := by
    show (longGrid (P × I)).hi 0 (vertexMap z 0 j) s ≤ -3 ∨
      (3 : ℝ) ≤ (longGrid (P × I)).lo 0 (vertexMap z 0 j) s
    generalize vertexMap z 0 j = c
    change Fin 2 at c
    fin_cases c
    · exact Or.inl (show (-3 : ℝ) ≤ -3 from le_rfl)
    · exact Or.inr (show (3 : ℝ) ≤ 3 from le_rfl)
  left s X _ hX := by
    show pairProfile s.2 X ≤ (longGrid (P × I)).lo 1 (vertexMap z 1 0) s ∧ _
    rw [(hv 1).1]
    refine ⟨(pairProfile_left s.2.2.1 hX).trans_eq rfl, ?_⟩
    change 0 < deriv (pairProfile s.2) X
    rw [(iteratedDeriv_pairProfile _ X).1]
    replace hX : X ≤ -3 := hX
    nlinarith [s.2.2.1, mul_le_mul_of_nonpos_left hX (show X ≤ 0 by linarith)]
  right s X hX _ := by
    show (longGrid (P × I)).hi 1 (vertexMap z 1 (Fin.last _)) s ≤ pairProfile s.2 X ∧ _
    rw [(hv 1).2]
    refine ⟨pairProfile_right s.2.2.1 hX, ?_⟩
    change 0 < deriv (pairProfile s.2) X
    rw [(iteratedDeriv_pairProfile _ X).1]
    replace hX : 3 ≤ X := hX
    nlinarith [s.2.2.1, mul_self_le_mul_self (by norm_num) hX]
  rise s X _ j hj := by
    replace hj : pairProfile s.2 X ∈ Icc ((longGrid (P × I)).lo 1 (vertexMap z 1 j) s)
        ((longGrid (P × I)).hi 1 (vertexMap z 1 j) s) := hj
    generalize vertexMap z 1 j = c at hj
    by_contra! hle
    change deriv (pairProfile s.2) X ≤ 0 at hle
    rw [(iteratedDeriv_pairProfile _ X).1] at hle
    have hlt : |pairProfile s.2 X| < 2 := by
      have h0 := s.2.2.1
      have hX : |X| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
      obtain ⟨h₁, h₂⟩ := abs_le.1 hX
      rw [abs_lt, pairProfile]
      constructor <;> nlinarith [s.2.2.2, sq_nonneg X]
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hlt
    change Fin 2 at c
    fin_cases c
    · linarith [show pairProfile s.2 X ≤ -2 from hj.2]
    · linarith [show 2 ≤ pairProfile s.2 X from hj.1]
  window s X _ hd := by
    obtain ⟨h₁, h₂⟩ := abs_le.1 (pairProfile_critical s.2.2.1 hd).1
    show pairProfile s.2 X ∈ Ioo ((longGrid (P × I)).lo 1 (vertexMap z 1 0) s)
      ((longGrid (P × I)).hi 1 (vertexMap z 1 (Fin.last _)) s)
    rw [(hv 1).1, (hv 1).2]
    exact ⟨show (-3 : ℝ) < _ by linarith, show _ < (3 : ℝ) by linarith⟩

namespace PairData

variable {P : Type} [TopologicalSpace P] (A : PairData P ε)

/-- A long box which keeps the label and the outer ends, moving through the birth, as data. -/
def bendData (hε : ε = 1 ∨ ε = -1) (z : Local.Index.mk 1 unitIndex ⟶ d)
    (hz : (colour z).isSome ∧
      ∀ i, vertexMap z i 0 = (0 : Fin 2) ∧ vertexMap z i (Fin.last _) = (1 : Fin 2)) :
    BirthData (P × I) (fun i ↦ (d.2.unop i).len) (Bridge.toCanonGamma.obj d.1).card ε :=
  BirthData.ofPair A hε (isStraightFold_bend z hz.2) ((colour z).get hz.1)
    ⟨Prod.fst, continuous_fst⟩

variable [T2Space P] {S : SSet.{0}} (Rd : DimensionOne.SimplexReading S P)

/-- A long box off the boundary is the family of its data. -/
theorem bendCylinder_eq_family (hε : ε = 1 ∨ ε = -1)
    (z : (((corep (Local.Index.mk 1 unitIndex) ⋙ tensorRight S) ⋙ tensorRight Δ[1]).obj d).obj L)
    (hz : ¬ (part (boundary 1 unitIndex)).Mem z.1.1) :
    (((A.bendCylinder Rd).app d).app L z : StructuredFamily (fieldStructure labelType) _ _ _) =
      (A.bendData hε z.1.1 (isSome_colour_of_notMem (l := L) z.1.1 hz)).family
        (a := L.unop) ((Rd.read z.1.2).prodMk (edgeParam z.2)) :=
  (A.isFoldModel_bend z.1.1).labelled_congr A.bendLabelAt.continuous.continuousOn _ _ _ _
    (Option.some_get _).symm rfl
    (fun _ _ ↦ rfl) fun _ _ _ ↦ ⟨rfl, rfl⟩

/-- **The long boxes off the boundary have charts.** -/
theorem bendCylinder_mem_starPart (hε : ε = 1 ∨ ε = -1)
    (z : (((corep (Local.Index.mk 1 unitIndex) ⋙ tensorRight S) ⋙ tensorRight Δ[1]).obj d).obj L)
    (hz : ¬ (part (boundary 1 unitIndex)).Mem z.1.1) :
    ((A.bendCylinder Rd).app d).app L z ∈ (starPart ε d).obj L := by
  show Nonempty _
  rw [A.bendCylinder_eq_family Rd hε z hz]
  exact ⟨BirthData.chart _ _⟩

end PairData

end CobordismLow.Sites
