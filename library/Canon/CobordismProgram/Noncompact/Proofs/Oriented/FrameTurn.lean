import Canon.CobordismLow.DimensionTwo.Proofs.Framed.ChartJets
import Canon.CobordismProgram.Noncompact.Proofs.StructureExcision.RotateLabels

/-!
# Turning the frames of labelled surfaces, the labels fixed

The orthogonal group acts on the labelled frames of the plane through the frames alone.  A chart
for a turned frame becomes one for the frame after a linear change of coordinates, so turning
keeps the classes of labelled surfaces without critical points and with minima only.

## Main definitions

* `CobordismProgram.Oriented.fixedLabelAction`: the action which fixes the labels.

## Main results

* `CobordismProgram.Oriented.hasCriticalPointsIn_false_rotateField`,
  `hasCriticalPointsIn_isMinimum_rotateField`: the two classes are kept.
-/

open CategoryTheory Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismLow CobordismLow.DimensionTwo.Framed
open CobordismLow.Opens (fieldBord value)
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Oriented

/-- Orthogonal matrices leave the pairs of values of a label as they are. -/
@[instance_reducible]
def fixedLabelAction : MulAction (Matrix.orthogonalGroup (Fin 2) ℝ) (ℝ × ℝ) where
  smul _ l := l
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] fixedLabelAction

/-- Fixing the labels is continuous. -/
theorem continuousSMul_fixedLabel :
    ContinuousSMul (Matrix.orthogonalGroup (Fin 2) ℝ) (ℝ × ℝ) :=
  ⟨continuous_snd⟩

attribute [local instance] continuousSMul_fixedLabel

/-- The change of coordinates from a turned frame to the frame. -/
def turnCoords (o : Matrix.orthogonalGroup (Fin 2) ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (o.1 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + o.1 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (o.1 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + o.1 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The value of the change of coordinates. -/
theorem turnCoords_apply (o : Matrix.orthogonalGroup (Fin 2) ℝ) (w : ℝ × ℝ) :
    turnCoords o w = (o.1 0 0 * w.1 + o.1 0 1 * w.2, o.1 1 0 * w.1 + o.1 1 1 * w.2) := by
  simp [turnCoords]

/-- The sums of products of the columns of an orthogonal matrix. -/
theorem orthogonal_columns (o : Matrix.orthogonalGroup (Fin 2) ℝ) (i k : Fin 2) :
    o.1 0 i * o.1 0 k + o.1 1 i * o.1 1 k = (1 : Matrix (Fin 2) (Fin 2) ℝ) i k := by
  have e := congrFun (congrFun (show (o : Matrix (Fin 2) (Fin 2) ℝ).transpose *
    (o : Matrix (Fin 2) (Fin 2) ℝ) = 1 from (Matrix.mem_orthogonalGroup_iff' _ _).mp o.2) i) k
  simpa [Matrix.mul_apply, Fin.sum_univ_two] using e

/-- The combination of a turned frame at turned coordinates is that of the frame. -/
theorem turnCoords_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (o : Matrix.orthogonalGroup (Fin 2) ℝ) (v : Fin 2 → V) (w : ℝ × ℝ) :
    (turnCoords o w).1 • Canon.frameSMul o v 0 + (turnCoords o w).2 • Canon.frameSMul o v 1 =
      w.1 • v 0 + w.2 • v 1 := by
  have h00 := orthogonal_columns o 0 0
  have h01 := orthogonal_columns o 0 1
  have h11 := orthogonal_columns o 1 1
  simp at h00 h01 h11
  simp only [Canon.frameSMul, Fin.sum_univ_two, turnCoords_apply, smul_add, smul_smul]
  rw [add_add_add_comm, ← add_smul, ← add_smul]
  congr 2
  · linear_combination w.1 * h00 + w.2 * h01
  · linear_combination w.1 * h01 + w.2 * h11

variable {S : Set (Bordism.Ambient 2)} {x : Bordism.Ambient 2} {v : Fin 2 → Bordism.Ambient 2}
  {c : ℝ × ℝ → Bordism.Ambient 2} {o : Matrix.orthogonalGroup (Fin 2) ℝ}

/-- A chart for a turned frame, read in turned coordinates, is a chart for the frame. -/
theorem isFrameChart_comp_turnCoords (hc : IsFrameChart S x (Canon.frameSMul o v) c) :
    IsFrameChart S x v (c ∘ turnCoords o) := by
  have h₀ : turnCoords o 0 = 0 := map_zero _
  have hT : HasFDerivAt (turnCoords o) (turnCoords o) 0 := (turnCoords o).hasFDerivAt
  refine
    { apply_zero := by rw [Function.comp_apply, h₀, hc.apply_zero]
      eventually_mem := ((turnCoords o).continuous.tendsto' 0 0 h₀).eventually hc.eventually_mem
      contDiffAt_fst := fun j ↦ ContDiffAt.comp (g := fun ξ ↦ (c ξ).1 j) 0
        (h₀.symm ▸ hc.contDiffAt_fst j) (turnCoords o).contDiff.contDiffAt
      contDiffAt_snd := ContDiffAt.comp (g := fun ξ ↦ (c ξ).2) 0
        (h₀.symm ▸ hc.contDiffAt_snd) (turnCoords o).contDiff.contDiffAt
      fderiv_fst := fun j w ↦ ?_
      fderiv_snd := fun w ↦ ?_ }
  · show fderiv ℝ ((fun ξ ↦ (c ξ).1 j) ∘ turnCoords o) 0 w = _
    rw [fderiv_comp 0 (h₀.symm ▸ (hc.contDiffAt_fst j).differentiableAt (by simp))
      hT.differentiableAt, hT.fderiv, ContinuousLinearMap.comp_apply, h₀, hc.fderiv_fst]
    simpa using congrFun (congrArg Prod.fst (turnCoords_smul o v w)) j
  · show fderiv ℝ ((fun ξ ↦ (c ξ).2) ∘ turnCoords o) 0 w = _
    rw [fderiv_comp 0 (h₀.symm ▸ hc.contDiffAt_snd.differentiableAt (by simp))
      hT.differentiableAt, hT.fderiv, ContinuousLinearMap.comp_apply, h₀, hc.fderiv_snd]
    simpa using congrArg Prod.snd (turnCoords_smul o v w)

/-- A critical point of a chart is one in turned coordinates. -/
theorem fderiv_comp_turnCoords_eq_zero (hc : IsFrameChart S x (Canon.frameSMul o v) c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0) :
    fderiv ℝ (fun ξ ↦ ((c ∘ turnCoords o) ξ).2 1) 0 = 0 := by
  have h₀ : turnCoords o 0 = 0 := map_zero _
  show fderiv ℝ ((fun ξ ↦ (c ξ).2 1) ∘ turnCoords o) 0 = 0
  rw [fderiv_comp 0 (h₀.symm ▸ (contDiffAt_lastTime hc.contDiffAt_snd).differentiableAt (by simp))
    (turnCoords o).differentiableAt, h₀, hcrit, ContinuousLinearMap.zero_comp]

/-- A minimum in turned coordinates is a minimum. -/
theorem isMinimum_of_comp_turnCoords (hc : IsFrameChart S x (Canon.frameSMul o v) c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0) {l : ℝ × ℝ}
    (h : (criticalData (c ∘ turnCoords o) l).IsMinimum) : (criticalData c l).IsMinimum := by
  have h₀ : turnCoords o 0 = 0 := map_zero _
  have hf := contDiffAt_lastTime hc.contDiffAt_snd
  have hc' := isFrameChart_comp_turnCoords hc
  rw [criticalData_eq_ofJet hc'.contDiffAt_snd] at h
  rw [criticalData_eq_ofJet hc.contDiffAt_snd]
  have hB : ∀ u w, fderiv ℝ (fderiv ℝ fun η ↦ ((c ∘ turnCoords o) η).2 1) 0 u w =
      fderiv ℝ (fderiv ℝ fun η ↦ (c η).2 1) 0 (turnCoords o u) (turnCoords o w) := fun u w ↦ by
    rw [show (fun η ↦ ((c ∘ turnCoords o) η).2 1) = (fun η ↦ (c η).2 1) ∘ turnCoords o from rfl,
      fderiv_fderiv_comp_of_fderiv_eq_zero (h₀.symm ▸ hf) (turnCoords o).contDiff.contDiffAt
        (h₀.symm ▸ hcrit), h₀, (turnCoords o).fderiv]
  obtain ⟨hpos, hdet⟩ := h
  simp only [CriticalData.IsMinimum, CriticalData.det, CriticalData.hessVV, CriticalData.hessXX,
    CriticalData.hessXV, ofJet, chartJet, hB] at hpos hdet ⊢
  have hsym := ((hf.of_le (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp))
    ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ))
  set B := fderiv ℝ (fderiv ℝ fun η ↦ (c η).2 1) 0
  have hlin : ∀ a b : ℝ × ℝ, B a b =
      a.1 * b.1 * B (1, 0) (1, 0) + a.2 * b.2 * B (0, 1) (0, 1) +
        (a.1 * b.2 + a.2 * b.1) * B (1, 0) (0, 1) := fun a b ↦ by
    conv_lhs => rw [show a = a.1 • ((1, 0) : ℝ × ℝ) + a.2 • ((0, 1) : ℝ × ℝ) by ext <;> simp,
      show b = b.1 • ((1, 0) : ℝ × ℝ) + b.2 • ((0, 1) : ℝ × ℝ) by ext <;> simp]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsym]
    ring
  rw [hlin] at hpos
  rw [hlin, hlin (turnCoords o (1, 0)) (turnCoords o (1, 0)), hlin (turnCoords o (1, 0))] at hdet
  simp only [turnCoords_apply, mul_zero, mul_one, add_zero, zero_add] at hpos hdet
  set a := B (1, 0) (1, 0)
  set b := B (1, 0) (0, 1)
  set d := B (0, 1) (0, 1)
  set p := o.1 0 0
  set q := o.1 0 1
  set r := o.1 1 0
  set s := o.1 1 1
  have hD : 0 < (p * s - q * r) ^ 2 * (d * a - b ^ 2) := hdet.trans_eq (by ring)
  have hdet' : 0 < d * a - b ^ 2 := pos_of_mul_pos_right hD (sq_nonneg _)
  refine ⟨?_, hdet'⟩
  by_contra hd
  have hd' : d < 0 := lt_of_le_of_ne (not_lt.1 hd) fun e ↦ by
    rw [e, zero_mul] at hdet'
    nlinarith
  nlinarith [mul_pos (neg_pos.2 hd') hpos, mul_nonneg hdet'.le (sq_nonneg q),
    sq_nonneg (s * d + q * b)]

variable {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
  (g : C(Canon.TopologicalSimplex a.len, Matrix.orthogonalGroup (Fin 2) ℝ))
  {σ : StructuredFamily (fieldStructure (CobordismGeneral.labelType 2 (ℝ × ℝ))) m k a}

/-- Turning keeps the surfaces without critical points. -/
theorem hasCriticalPointsIn_false_rotateField (h : HasCriticalPointsIn (fun _ ↦ False) σ) :
    HasCriticalPointsIn (fun _ ↦ False) (rotateField g σ) :=
  fun p _ hc hcrit ↦ h p _ (isFrameChart_comp_turnCoords (o := g p.1.2) hc)
    (fderiv_comp_turnCoords_eq_zero (o := g p.1.2) hc hcrit)

/-- Turning keeps the surfaces with minima only. -/
theorem hasCriticalPointsIn_isMinimum_rotateField
    (h : HasCriticalPointsIn CriticalData.IsMinimum σ) :
    HasCriticalPointsIn CriticalData.IsMinimum (rotateField g σ) :=
  fun p _ hc hcrit ↦ isMinimum_of_comp_turnCoords (o := g p.1.2) hc hcrit
    (h p _ (isFrameChart_comp_turnCoords (o := g p.1.2) hc)
      (fderiv_comp_turnCoords_eq_zero (o := g p.1.2) hc hcrit))

end CobordismProgram.Oriented
