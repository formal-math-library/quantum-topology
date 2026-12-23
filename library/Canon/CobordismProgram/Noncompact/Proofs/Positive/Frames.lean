import Canon.CobordismProgram.Noncompact.Proofs.Positive.Data
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.CriticalCoords
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Deformation
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold

/-!
# Turned frames and deformations of frames with labels

An invertible matrix turns a frame and the values of a label on it, and a frame chart composed
with it is a frame chart of the turned frame.  Adapted labels are adapted to every turned frame.
A continuous path of invertible matrices and of labels deforms a family without changing its
members, and turns an extension of the frame into one of the last frame.

## Main definitions

* `CobordismProgram.Noncompact.turnMap`, `turnDet`, `turnFrame`, `turnLabel`: turning by a matrix.

## Main results

* `CobordismProgram.Noncompact.isLabelled_turnChart`: adapted labels are adapted to turned frames.
* `CobordismProgram.Noncompact.isCriticalIn_turn`: critical data at a turned point.
* `CobordismProgram.Noncompact.exists_frameDeformation`: deformations of frames with labels.
* `CobordismProgram.Noncompact.isFrameExtension_turn`: turned extensions of frames.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismLow
open CobordismLow.DimensionOne (pullFamily pullPoint fibre_total_pullFamily)
open CobordismLow.DimensionTwo.Framed
open CobordismLow.Generic (atParam)
open CobordismLow.Opens (value)
open scoped ContDiff Topology unitInterval

noncomputable section

namespace CobordismProgram.Noncompact

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The change of coordinates by a matrix, given by the images of the coordinate vectors. -/
def turnMap (M : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  frameMap ![M.1, M.2]

/-- The determinant of a matrix given by the images of the coordinate vectors. -/
def turnDet (M : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  M.1.1 * M.2.2 - M.1.2 * M.2.1

/-- The frame turned by a matrix. -/
def turnFrame (M : (ℝ × ℝ) × (ℝ × ℝ)) (v : Fin 2 → V) : Fin 2 → V :=
  ![M.1.1 • v 0 + M.1.2 • v 1, M.2.1 • v 0 + M.2.2 • v 1]

/-- The values of a label on a turned frame. -/
def turnLabel (M : (ℝ × ℝ) × (ℝ × ℝ)) (l : ℝ × ℝ) : ℝ × ℝ :=
  (labelValue l M.1, labelValue l M.2)

/-- A change of coordinates, in coordinates. -/
theorem turnMap_apply (M : (ℝ × ℝ) × (ℝ × ℝ)) (w : ℝ × ℝ) :
    turnMap M w = (w.1 * M.1.1 + w.2 * M.2.1, w.1 * M.1.2 + w.2 * M.2.2) := by
  rw [turnMap, frameMap_apply]
  rfl

/-- The identity matrix turns nothing. -/
theorem turnFrame_id (v : Fin 2 → V) : turnFrame ((1, 0), (0, 1)) v = v :=
  funext fun i ↦ by fin_cases i <;> simp [turnFrame]

/-- The value of a turned label is the value of the label on the turned vector. -/
theorem labelValue_turnLabel (M : (ℝ × ℝ) × (ℝ × ℝ)) (l w : ℝ × ℝ) :
    labelValue (turnLabel M l) w = labelValue l (turnMap M w) := by
  simp only [labelValue, turnLabel, turnMap_apply]
  ring

/-- Invertible matrices keep frames independent. -/
theorem linearIndependent_turnFrame {M : (ℝ × ℝ) × (ℝ × ℝ)} (hM : turnDet M ≠ 0) {v : Fin 2 → V}
    (hv : LinearIndependent ℝ v) : LinearIndependent ℝ (turnFrame M v) := by
  refine Fintype.linearIndependent_iff.2 fun g hg ↦ ?_
  have h := Fintype.linearIndependent_iff.1 hv
    ![g 0 * M.1.1 + g 1 * M.2.1, g 0 * M.1.2 + g 1 * M.2.2] (by
      rw [← hg]
      simp only [turnFrame, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      module)
  have h₀ : g 0 * M.1.1 + g 1 * M.2.1 = 0 := h 0
  have h₁ : g 0 * M.1.2 + g 1 * M.2.2 = 0 := h 1
  simp only [turnDet] at hM
  exact Fin.forall_fin_two.2 ⟨(mul_eq_zero.1 (show g 0 * (M.1.1 * M.2.2 - M.1.2 * M.2.1) = 0 by
      linear_combination M.2.2 * h₀ - M.2.1 * h₁)).resolve_right hM,
    (mul_eq_zero.1 (show g 1 * (M.1.1 * M.2.2 - M.1.2 * M.2.1) = 0 by
      linear_combination M.1.1 * h₁ - M.1.2 * h₀)).resolve_right hM⟩

/-- Turned frames span inside the span. -/
theorem turnFrame_mem {M : (ℝ × ℝ) × (ℝ × ℝ)} {v : Fin 2 → V} {T : Submodule ℝ V}
    (hv : ∀ i, v i ∈ T) (i : Fin 2) : turnFrame M v i ∈ T := by
  fin_cases i <;> exact T.add_mem (T.smul_mem _ (hv 0)) (T.smul_mem _ (hv 1))

/-- An invertible matrix has an inverse. -/
theorem exists_turnInverse {M : (ℝ × ℝ) × (ℝ × ℝ)} (hM : turnDet M ≠ 0) :
    ∃ M' : (ℝ × ℝ) × (ℝ × ℝ), turnDet M' ≠ 0 ∧ (∀ w, turnMap M' (turnMap M w) = w) ∧
      ∀ (v : Fin 2 → V), turnFrame M' (turnFrame M v) = v := by
  refine ⟨((M.2.2 / turnDet M, -M.1.2 / turnDet M), (-M.2.1 / turnDet M, M.1.1 / turnDet M)),
    ?_, fun w ↦ ?_, fun v ↦ funext fun i ↦ ?_⟩
  · simp only [turnDet] at hM ⊢
    rw [show ∀ d, M.2.2 / d * (M.1.1 / d) - -M.1.2 / d * (-M.2.1 / d) =
      (M.1.1 * M.2.2 - M.1.2 * M.2.1) / (d * d) from fun d ↦ by ring]
    exact div_ne_zero hM (mul_ne_zero hM hM)
  · simp only [turnMap_apply]
    ext <;> field_simp <;> simp only [turnDet] <;> ring
  · fin_cases i <;>
      simp only [turnFrame, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_add, smul_smul] <;> match_scalars <;> field_simp <;> simp only [turnDet] <;> ring

end Algebra

section Charts

variable {S : Set (Ambient 2)} {x : Ambient 2} {v : Fin 2 → Ambient 2} {c : ℝ × ℝ → Ambient 2}

/-- A frame chart composed with a matrix is a frame chart of the turned frame. -/
theorem isFrameChart_turn (hc : IsFrameChart S x v c) (M : (ℝ × ℝ) × (ℝ × ℝ)) :
    IsFrameChart S x (turnFrame M v) fun ξ ↦ c (turnMap M ξ) := by
  have h₀ : turnMap M 0 = 0 := map_zero _
  have hd : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : ℝ × ℝ → W},
      ContDiffAt ℝ ∞ g 0 → ∀ w, fderiv ℝ (fun ξ ↦ g (turnMap M ξ)) 0 w =
        fderiv ℝ g 0 (turnMap M w) := fun {W} _ _ {g} hg w ↦ by
    have h := ((h₀.symm ▸ hg : ContDiffAt ℝ ∞ g (turnMap M 0)).differentiableAt
      (by simp)).hasFDerivAt.comp (0 : ℝ × ℝ) (turnMap M).hasFDerivAt
    rw [show (fun ξ ↦ g (turnMap M ξ)) = g ∘ turnMap M from rfl, h.fderiv, h₀]
    rfl
  exact
    { apply_zero := (congrArg c h₀).trans hc.apply_zero
      eventually_mem := ((turnMap M).continuous.tendsto' 0 0 h₀).eventually hc.eventually_mem
      contDiffAt_fst := fun j ↦
        (h₀.symm ▸ hc.contDiffAt_fst j).comp 0 (turnMap M).contDiff.contDiffAt
      contDiffAt_snd := (h₀.symm ▸ hc.contDiffAt_snd).comp 0 (turnMap M).contDiff.contDiffAt
      fderiv_fst := fun j w ↦ by
        rw [hd (hc.contDiffAt_fst j), hc.fderiv_fst, turnMap_apply]
        simp only [turnFrame, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.fst_add,
          Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      fderiv_snd := fun w ↦ by
        rw [hd hc.contDiffAt_snd, hc.fderiv_snd, turnMap_apply]
        simp only [turnFrame, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.snd_add,
          Prod.smul_snd, smul_add, smul_smul]
        module }

/-- A change of coordinates keeps the critical points. -/
theorem fderiv_lastTime_turn (hc : IsFrameChart S x v c) (M : (ℝ × ℝ) × (ℝ × ℝ))
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0) :
    fderiv ℝ (fun ξ ↦ (c (turnMap M ξ)).2 1) 0 = 0 := by
  have h₀ : turnMap M 0 = 0 := map_zero _
  rw [show (fun ξ ↦ (c (turnMap M ξ)).2 1) = (fun ξ ↦ (c ξ).2 1) ∘ turnMap M from rfl,
    fderiv_comp 0 (h₀.symm ▸ (contDiffAt_lastTime hc.contDiffAt_snd).differentiableAt (by simp))
      (turnMap M).differentiableAt, h₀, hcrit, ContinuousLinearMap.zero_comp]

/-- The Hessian of a chart composed with a matrix is the turned Hessian. -/
theorem hessian_turnChart (hc : IsFrameChart S x v c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0) (M : (ℝ × ℝ) × (ℝ × ℝ)) (l l' a b : ℝ × ℝ) :
    (criticalData (fun ξ ↦ c (turnMap M ξ)) l).hessian a b =
      (criticalData c l').hessian (turnMap M a) (turnMap M b) := by
  rw [criticalData_eq_ofJet (isFrameChart_turn hc M).contDiffAt_snd,
    criticalData_eq_ofJet hc.contDiffAt_snd]
  refine (fderiv_fderiv_comp_of_fderiv_eq_zero (t := fun ξ ↦ (c ξ).2 1) (ψ := turnMap M) (z := 0)
    ?_ (turnMap M).contDiff.contDiffAt ?_ a b).trans ?_
  · rw [map_zero]
    exact contDiffAt_lastTime hc.contDiffAt_snd
  · rwa [map_zero]
  · rw [map_zero, ContinuousLinearMap.fderiv]
    rfl

/-- **Adapted labels are adapted to turned frames.** -/
theorem isLabelled_turnChart (hc : IsFrameChart S x v c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0) {M : (ℝ × ℝ) × (ℝ × ℝ)} (hM : turnDet M ≠ 0)
    {l : ℝ × ℝ} (h : IsLabelled (criticalData c l)) :
    IsLabelled (criticalData (fun ξ ↦ c (turnMap M ξ)) (turnLabel M l)) := by
  obtain ⟨M', -, hleft, -⟩ := exists_turnInverse (V := ℝ) hM
  have hinj : Function.Injective (turnMap M) := Function.LeftInverse.injective hleft
  have hsurj : Function.Surjective (turnMap M) :=
    LinearMap.surjective_of_injective (f := (turnMap M).toLinearMap) hinj
  have hH := hessian_turnChart hc hcrit M (turnLabel M l) l
  have hC : ∀ a, (criticalData (fun ξ ↦ c (turnMap M ξ)) (turnLabel M l)).cubic a =
      (criticalData c l).cubic (turnMap M a) := fun a ↦
    congrArg (fun g ↦ iteratedDeriv 3 g 0)
      (funext fun r ↦ congrArg (fun ξ ↦ (c ξ).2 1) (map_smul (turnMap M) r a))
  refine ⟨fun w hw h0 ↦ ?_, fun w hw hk ↦ ?_⟩
  · rw [hH]
    exact h.positive _ ((map_ne_zero_iff _ hinj).2 hw)
      ((labelValue_turnLabel M l w).symm.trans h0)
  · rw [hC, show labelValue (criticalData _ (turnLabel M l)).label w =
      labelValue l (turnMap M w) from labelValue_turnLabel M l w]
    exact h.kernel _ ((map_ne_zero_iff _ hinj).2 hw) fun z ↦ by
      obtain ⟨y, rfl⟩ := hsurj z
      exact (hH w y).symm.trans (hk y)

end Charts

variable {m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}

/-- At a point where the frame is turned by an invertible matrix the data of the critical charts
are those of the charts of the first frame composed with the matrix, with the new label. -/
theorem isCriticalIn_turn {a : SimplexCategory}
    {y : StructuredFamily (fieldStructure labelType) m k b}
    {z : StructuredFamily (fieldStructure labelType) m k a} {p : y.family.total}
    {q : z.family.total} (hfib : fibre z.family.total q.1.2 = fibre y.family.total p.1.2)
    (hpt : q.1.1 = p.1.1) {M : (ℝ × ℝ) × (ℝ × ℝ)} (hM : turnDet M ≠ 0) {l : ℝ × ℝ}
    (hv : value z q = ((turnFrame M (value y p).1, l) : (Fin 2 → Ambient 2) × (ℝ × ℝ)))
    {Q : CriticalData → Prop}
    (h : ∀ c, IsFrameChart (fibre y.family.total p.1.2) p.1.1 (value y p).1 c →
      fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0 →
        Q (criticalData (fun ξ ↦ c (turnMap M ξ)) l)) :
    IsCriticalIn Q z q := by
  intro c hc hcrit
  rw [hv] at hc ⊢
  obtain ⟨M', -, hleft, hturn⟩ := exists_turnInverse (V := Ambient 2) hM
  have hc' := isFrameChart_turn hc M'
  rw [hturn, hfib, hpt] at hc'
  have hq := h _ hc' (fderiv_lastTime_turn hc M' hcrit)
  rwa [show (fun ξ ↦ c (turnMap M' (turnMap M ξ))) = c from
    funext fun ξ ↦ congrArg c (hleft ξ)] at hq

/-- **Deformations of frames with labels.** A continuous path of invertible matrices and of labels
deforms a family, without changing its members, to the family with the turned frame and the last
labels, and its members are in a class of critical data where the turned frames and the labels
give such data. -/
theorem exists_frameDeformation (x : StructuredFamily (fieldStructure labelType) m k b)
    (M : C(x.family.total × I, (ℝ × ℝ) × (ℝ × ℝ))) (lab : C(x.family.total × I, ℝ × ℝ))
    (hM : ∀ z, turnDet (M z) ≠ 0) (hM₀ : ∀ p, M (p, 0) = ((1, 0), (0, 1)))
    (hlab₀ : ∀ p, lab (p, 0) = (value x p).2) :
    ∃ (y : StructuredFamily (fieldStructure labelType) m k b) (G : Tower.Deformation x y)
      (hy : y.family = x.family),
      (∀ p (hp : p ∈ y.family.total), value y ⟨p, hp⟩ =
        ((turnFrame (M (⟨p, hy ▸ hp⟩, 1)) (value x ⟨p, hy ▸ hp⟩).1, lab (⟨p, hy ▸ hp⟩, 1)) :
          (Fin 2 → Ambient 2) × (ℝ × ℝ))) ∧
      (∀ s r, (G.member s r).family = (atParam x s).family) ∧
      ∀ (Q : CriticalData → Prop) s r,
        (∀ p : x.family.total, p.1.2 = s → ∀ c,
          IsFrameChart (fibre x.family.total p.1.2) p.1.1 (value x p).1 c →
          fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0 →
            Q (criticalData (fun ξ ↦ c (turnMap (M (p, r)) ξ)) (lab (p, r)))) →
        HasCriticalPointsIn Q (G.member s r) := by
  let w : C(x.family.total × I, labelType.Value) :=
    ⟨fun z ↦ ((turnFrame (M z) (value x z.1).1, lab z) : (Fin 2 → Ambient 2) × (ℝ × ℝ)), by
      have h : Continuous fun z : x.family.total × I ↦
          ((value x z.1) : (Fin 2 → Ambient 2) × (ℝ × ℝ)) :=
        (x.str : TangentField labelType x.family.total).continuous_value.comp continuous_fst
      have hv : ∀ i, Continuous fun z : x.family.total × I ↦ (value x z.1).1 i := fun i ↦
        (continuous_apply i).comp h.fst
      refine Continuous.prodMk (continuous_pi fun i ↦ ?_) lab.continuous
      fin_cases i
      · exact (M.continuous.fst.fst.smul (hv 0)).add (M.continuous.fst.snd.smul (hv 1))
      · exact (M.continuous.snd.fst.smul (hv 0)).add (M.continuous.snd.snd.smul (hv 1))⟩
  have hadm : ∀ p r, labelType.IsAdmissible (verticalTangent x.family.total p.1) (w (p, r)) :=
    fun p r ↦
      let h := (x.str : TangentField labelType x.family.total).isAdmissible p
      ⟨linearIndependent_turnFrame (hM (p, r)) h.1, turnFrame_mem h.2⟩
  obtain ⟨y, G, hy, hval, hfam⟩ := Tower.exists_valueDeformation w hadm fun p ↦ by
    refine Prod.ext ?_ (hlab₀ p)
    change turnFrame (M (p, 0)) _ = _
    rw [hM₀, turnFrame_id]
  refine ⟨y, G, hy, hval, fun s r ↦ ?_, fun Q s r h p c hc hcrit ↦ ?_⟩
  · exact (hfam _ _).1
  obtain ⟨hF, hv⟩ := hfam (ContinuousMap.const (TopologicalSimplex 0) s) (ContinuousMap.const _ r)
  let q := pullPoint (ContinuousMap.const (TopologicalSimplex 0) s) x.family ⟨p.1, hF ▸ p.2⟩
  refine isCriticalIn_turn (z := G.member s r) (q := p) (p := q) (M := M (q, r)) (l := lab (q, r))
    ?_ rfl (hM _) (hv p.1 p.2) (h q rfl) c hc hcrit
  rw [congrArg (fun F : BordismFamily 2 m k _ ↦ fibre F.total p.1.2) hF, fibre_total_pullFamily]
  rfl

/-- **Turned extensions.** Turning an extension of the frame by matrices smooth along the fibres
gives an extension of the turned frame. -/
theorem isFrameExtension_turn {N : ℕ} {x y : StructuredFamily (fieldStructure labelType) m k b}
    {W : Set (Coords N × TopologicalSimplex b.len)}
    {f : Coords N × TopologicalSimplex b.len → Fin 2 → Coords N} (hf : IsFrameExtension x W f)
    {M : Coords N × TopologicalSimplex b.len → (ℝ × ℝ) × (ℝ × ℝ)}
    (hM : IsSmoothAlongFibres M W) (hy : y.family = x.family)
    (hval : ∀ q ∈ W, ∀ h : inclPoint N q ∈ y.family.total, (value y ⟨_, h⟩).1 =
      turnFrame (M q) (value x ⟨inclPoint N q, hy ▸ h⟩).1) :
    IsFrameExtension y W fun q ↦ turnFrame (M q) (f q) := by
  refine ⟨hf.1, IsSmoothAlongFibres.comp_contDiff
    (g := fun z : ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin 2 → Coords N) ↦ turnFrame z.1 z.2)
    (contDiff_pi.2 fun i ↦ ?_) (hM.prodMk hf.2.1) hf.1, fun q hq h i ↦ ?_⟩
  · have hu : ∀ j, ContDiff ℝ ∞ fun z : ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin 2 → Coords N) ↦ z.2 j :=
      fun j ↦ (contDiff_apply ℝ (Coords N) j).comp contDiff_snd
    fin_cases i
    · exact (contDiff_fst.fst.fst.smul (hu 0)).add (contDiff_fst.fst.snd.smul (hu 1))
    · exact (contDiff_fst.snd.fst.smul (hu 0)).add (contDiff_fst.snd.snd.smul (hu 1))
  · rw [hval q hq h]
    have e := fun j ↦ hf.2.2 q hq (hy ▸ h) j
    fin_cases i <;> simp [turnFrame, e]

end CobordismProgram.Noncompact
