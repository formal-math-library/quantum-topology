import Canon.CobordismGeneral.FramedFunctions.Proofs.Completion
import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.Core
import Canon.CobordismGeneral.FramedFunctions.Proofs.Globalisation
import Canon.CobordismGeneral.FramedFunctions.Proofs.Retract
import Canon.CobordismGeneral.FramedFunctions.Proofs.Selection
import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.Deformation
import Canon.CobordismGeneral.FramedFunctions.Proofs.Tracking

/-!
# Every labelled family deforms to one of framed functions

The labels are a covector and a list of covectors.  Data are completed when the covector is
adapted to the Hessian and the cubic term and the list completes it.  Completed data form an open
condition, convex in the list, and are data of framed functions.  A family with completed boundary
deforms, keeping the boundary completed, to one with coordinates in position over the boundary,
then by the Euclidean core to an adapted one and then, by a partition of unity in the list alone,
to a completed one.  So forgetting the labels of completed bordisms is local through framed
functions, and evaluation at the point is decided on framed functions.

## Main definitions

* `CobordismGeneral.FramedFunctions.labelCovector`: the covector of a pair of labels;
  `covectorLabel`: its section.
* `CobordismGeneral.FramedFunctions.IsCompletedData`: the completed data.

## Main results

* `CobordismGeneral.FramedFunctions.isOpenCondition_isCompletedData`.
* `CobordismGeneral.FramedFunctions.IsCompletedData.isInFiltration`.
* `CobordismGeneral.FramedFunctions.exists_deformation_isCompletedData`: the deformation;
  `exists_deformation_isCompletedData_tracked`: inside given coordinates and an open set.
* `CobordismGeneral.FramedFunctions.isWeakEquivalence_evalPoint_of_framedSub`.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat HigherBord
open CobordismLow
open CobordismLow.Generic (atParam IsChartBound exists_isChartBound)
open CobordismGeneral.Assembly (framesPoint)

noncomputable section

namespace CobordismGeneral.FramedFunctions

variable {n : ℕ}

/-- The labels of completed data: a covector and a list of covectors. -/
abbrev PairLabel (n : ℕ) : Type :=
  (Fin (n + 1) → ℝ) × (Fin (n + 1) → Fin (n + 1) → ℝ)

/-- The covector of a pair of labels. -/
def labelCovector : PairLabel n →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
  (covectorEquiv (n + 1)).toContinuousLinearMap.comp
    (ContinuousLinearMap.fst ℝ (Fin (n + 1) → ℝ) (Fin (n + 1) → Fin (n + 1) → ℝ))

/-- The covector is given by the first list. -/
@[simp]
theorem labelCovector_apply (l : PairLabel n) : labelCovector l = covectorEquiv (n + 1) l.1 :=
  rfl

/-- A covector as a pair of labels, with the list zero. -/
def covectorLabel : ((Fin (n + 1) → ℝ) →L[ℝ] ℝ) →L[ℝ] PairLabel n :=
  (covectorEquiv (n + 1)).symm.toContinuousLinearMap.prod 0

/-- The covector of the pair of a covector is the covector. -/
theorem labelCovector_covectorLabel (a : (Fin (n + 1) → ℝ) →L[ℝ] ℝ) :
    labelCovector (covectorLabel a) = a :=
  (covectorEquiv (n + 1)).apply_symm_apply a

/-- Completed data: the Hessian is symmetric, the covector is adapted and the list completes it. -/
def IsCompletedData (J : CriticalData (n + 1) (PairLabel n)) : Prop :=
  (∀ v w, J.hessian v w = J.hessian w v) ∧
    IsAdaptedWith labelCovector (fun H l ↦ IsCompleted H (labelCovector l) l.2) J

/-- Completed data are adapted. -/
theorem IsCompletedData.isAdaptedData {J : CriticalData (n + 1) (PairLabel n)}
    (h : IsCompletedData J) : IsAdaptedData labelCovector J :=
  IsAdaptedWith.isAdaptedData h.2

set_option maxSynthPendingDepth 3 in
/-- Completed data form an open condition. -/
theorem isOpenCondition_isCompletedData :
    IsOpenCondition (IsCompletedData (n := n)) := by
  have hopen : IsOpen ({p | IsAdapted p.1.1 p.1.2.1 p.1.2.2 ∧ IsCompleted p.1.1 p.1.2.2 p.2} :
      Set (FlagJet (n + 1) × (Fin (n + 1) → Fin (n + 1) → ℝ))) :=
    (isOpen_setOf_isAdapted.preimage continuous_fst).inter isOpen_setOf_isCompleted
  have h : IsOpenCondition (IsAdaptedWith labelCovector
      fun H l ↦ IsCompleted H (labelCovector l) (l : PairLabel n).2) :=
    isOpenCondition_isAdaptedWith (hopen.preimage
      (f := fun z : ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ) ×
          ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ) ×
            PairLabel n ↦ ((z.1, z.2.1, labelCovector z.2.2), z.2.2.2))
      ((continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        (labelCovector.continuous.comp (continuous_snd.comp continuous_snd)))).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  exact {
    isOpen := by
      convert h.isOpen using 2
      ext z
      exact ⟨And.right, fun hz ↦ ⟨z.2, hz⟩⟩
    isKernelDetermined := fun z z' hs h₁ h₂ h₃ hz ↦
      ⟨fun v w ↦ show z'.1 v w = z'.1 w v by rw [h₁]; exact hs v w,
        h.isKernelDetermined z z' hs h₁ h₂ h₃ hz.2⟩ }

/-- With the covector forgotten, completed data are those of framed functions. -/
theorem IsCompletedData.isInFiltration {J : CriticalData (n + 1) (PairLabel n)}
    (h : IsCompletedData J) :
    CriticalData.IsInFiltration (n + 2) (mapLabel (ContinuousLinearMap.snd ℝ _ _) J) := by
  obtain ⟨hsymm, H, T, hH, hT, ha, hW⟩ := h
  obtain ⟨hess, cub, slope, lab⟩ := J
  obtain rfl : (fun u v ↦ H u v) = hess := funext fun u ↦ funext (hH u)
  obtain rfl : (fun u ↦ T u u u) = cub := funext hT
  exact ha.isInFiltration hsymm hW slope

/-- In the list of covectors the completed data are convex. -/
theorem convex_setOf_isCompletedData_shiftLabel (J : CriticalData (n + 1) (PairLabel n)) :
    Convex ℝ ({v | IsCompletedData (J.shiftLabel (ContinuousLinearMap.inr ℝ _ _ v))} :
      Set (Fin (n + 1) → Fin (n + 1) → ℝ)) := by
  rintro v ⟨hs, H, T, hH, hT, ha, hW⟩ w ⟨-, H', T', hH', -, -, hW'⟩ r r' hr hr' hrr'
  obtain rfl : H = H' := ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun z ↦
    (hH u z).trans (hH' u z).symm
  simp only [CriticalData.shiftLabel, labelCovector_apply, ContinuousLinearMap.inr_apply,
    Prod.fst_add, Prod.snd_add, add_zero] at hW hW' ha
  refine ⟨hs, H, T, hH, hT, ?_, ?_⟩
  · simpa [CriticalData.shiftLabel] using ha
  · have h := convex_setOf_isCompleted hW hW' hr hr' hrr'
    have e : r • (J.label.2 + v) + r' • (J.label.2 + w) = J.label.2 + (r • v + r' • w) := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hrr', one_smul]
    rw [e] at h
    simpa [CriticalData.shiftLabel] using h

/-- The parameters on the boundary of a simplex form a closed set. -/
theorem isClosed_setOf_exists_eq_zero (l : ℕ) :
    IsClosed ({s | ∃ i, s i = 0} : Set (Canon.TopologicalSimplex l)) := by
  simp only [ofPred_exists]
  exact isClosed_iUnion_of_finite fun i ↦
    isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const

variable {m : ℕ} {k : Fin (n + 1) → ℕ} {b : SimplexCategory}

/-- **Deforming into completed data, tracked.** A family with completed boundary in the first `N`
coordinates, inside an open set, deforms, keeping the boundary completed and tracked by moves
inside the set, to a completed one: first to coordinates in position over the boundary, then
to adapted data by the Euclidean core, then by a selection of lists. -/
theorem exists_deformation_isCompletedData_tracked {N : ℕ}
    {U : Set (Coords (n + 1) N × Canon.TopologicalSimplex b.len)}
    (x : StructuredFamily (fieldStructure (labelType (n + 1) (PairLabel n))) m k b)
    (hN : IsChartBound x.family N) (hU : IsOpen U)
    (hxU : ∀ q, inclPoint N q ∈ x.family.total → q ∈ U)
    (hx : ∀ s : Canon.TopologicalSimplex b.len, (∃ i, s i = 0) →
      HasCriticalPointsIn IsCompletedData (atParam x s)) :
    ∃ (z : StructuredFamily (fieldStructure (labelType (n + 1) (PairLabel n))) m k b)
      (K : Tower.Deformation x z),
      IsTracked K N U ∧ K.KeepsOver (HasCriticalPointsIn IsCompletedData) {s | ∃ i, s i = 0} ∧
        HasCriticalPointsIn IsCompletedData z := by
  obtain ⟨y, G, W, ξ, hG, hGt, hξ, hbd, hsep⟩ := exists_deformation_positioned
    labelCovector.continuous x hN hU hxU isOpenCondition_isCompletedData
    (fun _ hJ ↦ (isAdaptedData_ofJet_iff _).1 hJ.isAdaptedData) hx
  obtain ⟨Φ, hΦ⟩ := hGt
  obtain ⟨y', G', hG', hGt', hy'⟩ := exists_deformation_adapted_of_coordinates
    (Euclidean.core (n + 1)) labelCovector_covectorLabel hξ hbd hsep hU
    hΦ.mem_last
  obtain ⟨Ψ, hΨ⟩ := hGt'
  have hG₁ : ∀ s : Canon.TopologicalSimplex b.len, (∃ i, s i = 0) →
      HasCriticalPointsIn IsCompletedData (atParam y s) :=
    fun s hs ↦ by rw [← G.member_one]; exact hG s hs 1
  let ι : (Fin (n + 1) → Fin (n + 1) → ℝ) →L[ℝ] PairLabel n :=
    ContinuousLinearMap.inr ℝ (Fin (n + 1) → ℝ) (Fin (n + 1) → Fin (n + 1) → ℝ)
  obtain ⟨z, F, hFf, hF, hz⟩ := exists_labelSelection (R := IsAdaptedData labelCovector) ι
    (P := IsCompletedData) isOpenCondition_isCompletedData
    (fun J ↦ convex_setOf_isCompletedData_shiftLabel J)
    (fun j hj hR ↦ by
      have hA := (isAdaptedData_ofJet_iff j).1 hR
      obtain ⟨w, hw⟩ := hA.exists_isCompleted hj
      refine ⟨w - j.2.2.2.2, hj, (isAdaptedWith_ofJet_iff
        (j.1, j.2.1, j.2.2.1, j.2.2.2 + (0, w - j.2.2.2.2))).2 ⟨?_, ?_⟩⟩
      · simpa using hA
      · simpa using hw)
    y' hy' (isClosed_setOf_exists_eq_zero _) fun s hs ↦ by
      rw [hG'.atParam_eq hs]; exact hG₁ s hs
  have hFt : IsTracked F N U :=
    .of_family hFf hΨ.mem_last (hΨ.chartBound (hΦ.chartBound hN))
  obtain ⟨K₁, hK₁t, hK₁, -⟩ := exists_concatenation_tracked G' F ⟨Ψ, hΨ⟩ hFt
  obtain ⟨K, hKt, hK, -⟩ := exists_concatenation_tracked G K₁ ⟨Φ, hΦ⟩ hK₁t
  exact ⟨z, K, hKt, hK _ _ hG (hK₁ _ _ (hG'.keepsOver hG₁) hF), hz⟩

/-- **Deforming into completed data.** A family with completed boundary deforms, keeping the
boundary completed, to a completed one. -/
theorem exists_deformation_isCompletedData
    (x : StructuredFamily (fieldStructure (labelType (n + 1) (PairLabel n))) m k b)
    (hx : ∀ s : Canon.TopologicalSimplex b.len, (∃ i, s i = 0) →
      HasCriticalPointsIn IsCompletedData (atParam x s)) :
    ∃ (z : StructuredFamily (fieldStructure (labelType (n + 1) (PairLabel n))) m k b)
      (K : Tower.Deformation x z),
      K.KeepsOver (HasCriticalPointsIn IsCompletedData) {s | ∃ i, s i = 0} ∧
        HasCriticalPointsIn IsCompletedData z :=
  have ⟨_, hN⟩ := exists_isChartBound x.family
  have ⟨z, K, _, hK⟩ := exists_deformation_isCompletedData_tracked x hN isOpen_univ
    (fun _ _ ↦ trivial) hx
  ⟨z, K, hK⟩

/-- **Evaluation at the point from framed functions.** If evaluation at the point with zero labels
is a weak equivalence on the maps out of framed functions into `C`, evaluation of framed field
theories at the point is one. -/
theorem isWeakEquivalence_evalPoint_of_framedSub
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)) (hC : IsSymmetricMonoidalComplete C)
    (x : ((Generation.framedSub n).toDiagram.obj (objectIndex (n + 1))) _⦋0⦌)
    (hx : x.1 = ((Slices.zeroLabels (n + 1)).app (objectIndex (n + 1))).app (op ⦋0⦌)
      (framesPoint (n + 1)))
    (heval : HigherCat.IsWeakEquivalence (coherentNat.evalAt
      (F := (Generation.framedSub n).toDiagram) (G := Functor.uncurry.obj C)
      (objectIndex (n + 1)) x)) :
    HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint (n + 1) C) :=
  isWeakEquivalence_evalPoint_of_deformations
    (ContinuousLinearMap.snd ℝ (Fin (n + 1) → ℝ) (Fin (n + 1) → Fin (n + 1) → ℝ))
    (Q := IsCompletedData) (fun _ hJ ↦ hJ.isInFiltration)
    (fun y hy ↦ exists_deformation_isCompletedData (b := ⦋_⦌) y hy)
    C hC x hx heval

end CobordismGeneral.FramedFunctions
