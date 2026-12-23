/-
The quantisation that the classical interaction makes without loops.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalFlow.Interactions
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalFlow.MasterEquation
import Canon.Lemmas.FieldTheory.BV.Quantum.FromScale.Quantisation

/-!
# Quantisations without loops

The interactions that the classical one makes at the members of a sequence of parametrices that
tends to zero belong to a quantisation if their flows and the Laplacian of the first one have no
terms with loops and the first one has smooth first derivatives.  The master equation holds since
its lowest term does not flow and vanishes in the limit.

## Main results

* `BVTheory.IsScaleLimit.masterDefect_eq_zero`: the master equation.
* `BVTheory.IsScaleLimit.exists_quantisation`: the quantisation.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory

noncomputable section

universe u

namespace BVTheory.IsScaleLimit

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} {Φ : ℕ → Parametrix G}
  {B : ℕ → ℕ → Series T.bundle} {J : ℕ → Series T.bundle}

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M] [BorelSpace M] in
/-- The first interaction has no higher terms. -/
theorem apply_succ (hJ : IsScaleLimit Φ B J) (i : ℕ) : J 0 (i + 1) = 0 := by
  rw [hJ.eq_single]
  exact Pi.single_eq_of_ne i.succ_ne_zero _

omit [SecondCountableTopology M] [BorelSpace M] in
/-- Its terms have smooth first derivatives if those of order zero do. -/
theorem hasSmoothFirstDerivative (hJ : IsScaleLimit Φ B J)
    (hδ : HasSmoothFirstDerivative T.density (J 0 0)) (i : ℕ) :
    HasSmoothFirstDerivative T.density (J 0 i) := by
  rcases i with _ | i
  · exact hδ
  · rw [hJ.apply_succ]
    exact fun k => ⟨0, IsFirstDerivative.zero _ k⟩

/-- The interactions at the members of the sequence. -/
theorem isInteractionSequence (hJ : IsScaleLimit Φ B J) (h : TendsToZero Φ)
    (hp : PropagatorsTendToZero Φ) (hδ : HasSmoothFirstDerivative T.density (J 0 0)) :
    IsInteractionSequence T.interaction Φ J :=
  ⟨hJ.isRGFlow, fun j =>
    have ⟨P, hP⟩ := exists_isPropagatorDifference (Φ 0) (Φ j)
    (hJ.isRGFlow j P hP).hasSmoothFirstDerivative T.isSmoothPositiveDensity hP.isContractionKernel
      (hJ.hasSmoothFirstDerivative hδ) 0, fun _ _ hw => hJ.tendsto_interaction h hp hw⟩

/-- **The master equation** holds at the first parametrix. -/
theorem masterDefect_eq_zero (hJ : IsScaleLimit Φ B J) (h : TendsToZero Φ)
    (hp : PropagatorsTendToZero Φ) (hδ : HasSmoothFirstDerivative T.density (J 0 0))
    {K : Kernel T.bundle 2} (hK : IsRegularisedKernel (Φ 0) K)
    (hloop : ∀ m, 0 < m → ∀ w : Kernel T.bundle m, IsTestKernel w →
      bvLaplacian K (J 0 0 (2 + m)) w = 0) (i : ℕ) {m : ℕ} (hm : 0 < m) {w : Kernel T.bundle m}
    (hw : IsTestKernel w) : masterDefect T.differential K (J 0) i m w = 0 := by
  have hseq := hJ.isInteractionSequence h hp hδ
  have hQ := T.isEllipticComplex.isFieldOperator
  suffices ∀ r i m, seriesRank (i, m) = r → 0 < m → ∀ w : Kernel T.bundle m, IsTestKernel w →
      masterDefect T.differential K (J 0) i m w = 0 from this _ i m rfl hm w hw
  clear! i m
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro i m hr hm w hw
  have hint := hseq.isInteraction
  have hdef : ∀ {j : ℕ} {K' : Kernel T.bundle 2}, IsRegularisedKernel (Φ j) K' → ∀ i,
      masterDefect T.differential K' (J j) i m w = opDerivation T.differential (J j i m) w +
        (hbarShift (fun _ => bvLaplacian K') (J j) i m w +
          (1 / 2 : ℝ) * regularisedBracket K' (J j) (J j) i m w) := fun {j K'} hK' i => by
    rw [masterDefect_apply _ _ _ _ _ hw.1, flowField_eq_bvLaplacian_add hK'.1 hK'.isProper
      (fun x _ => hK'.apply_of_wordDegree_ne x) (hint j) i hm hw]
  rcases i with _ | i
  · choose P hP using fun j => exists_isPropagatorDifference (Φ 0) (Φ j)
    choose K' hK' using fun j => exists_isRegularisedKernel (Φ j)
    refine tendsto_nhds_unique tendsto_const_nhds
      ((h.tendsto_masterEquation hp hseq hK' hm hw).congr fun j => ?_)
    obtain ⟨γ, hγ, h0, h1⟩ := isRGFlow_iff_isInteractionLine.1 (hJ.isRGFlow j _ (hP j))
    have e := hγ.masterDefect_eq hQ (hP j).isContractionKernel hK.1 hK.isProper
      (fun x _ => hK.apply_of_wordDegree_ne x) hm
      (fun j l hjl hl v hv => h0 ▸ ih _ (hr ▸ hjl) j l rfl hl v hv) 1 hw
    rw [one_smul, sub_eq_add_neg, ← hK.sub_eq (hK' j) (hP j), add_sub_cancel, h1, h0] at e
    rw [← e, hdef (hK' j)]
    simp [hbarShift]
  · have hcross : regularisedBracket K (J 0) (J 0) (i + 1) m w = 0 := by
      refine neg_eq_zero.2 (seriesCross_apply_eq_zero fun i₁ i₂ k l hi _ => ?_)
      rcases i₁ with _ | i₁
      · obtain rfl : i₂ = i + 1 := by omega
        rw [hJ.apply_succ, Pi.zero_apply, crossContract_zero_right K ((hint 0).isDistribution _ _),
          Pi.zero_apply]
      · rw [hJ.apply_succ, Pi.zero_apply, crossContract_zero_left, Pi.zero_apply]
    have hlap : hbarShift (fun _ => bvLaplacian K) (J 0) (i + 1) m w = 0 := by
      rcases i with _ | i
      · exact hloop m hm w hw
      · show bvLaplacian K (J 0 (i + 1) (2 + m)) w = 0
        rw [hJ.apply_succ]
        simp [bvLaplacian, contract]
    rw [hdef hK, hcross, hlap, hJ.apply_succ]
    simp [opDerivation]

/-- **The quantisation.** -/
theorem exists_quantisation (hJ : IsScaleLimit Φ B J) (h : TendsToZero Φ)
    (hp : PropagatorsTendToZero Φ) (hδ : HasSmoothFirstDerivative T.density (J 0 0))
    (hloop : ∀ K, IsRegularisedKernel (Φ 0) K → ∀ m, 0 < m → ∀ w : Kernel T.bundle m,
      IsTestKernel w → bvLaplacian K (J 0 0 (2 + m)) w = 0)
    (hsingle : ∀ i j, J j (i + 1) = 0) :
    ∃ I : Quantisation G, ∀ j, I.interaction (Φ j) = J j := by
  have hs : ∀ i k W K, IsDiagonalNhd W → IsCompact K →
      ∀ᶠ j in atTop, IsClusteredOver (distSupport (J j i k)) K W := fun i k W K hW hK => by
    rcases i with _ | i
    · exact hJ.eventually_isClusteredOver h k hW hK
    · refine .of_forall fun j x hx => ?_
      rw [hsingle, Pi.zero_apply, distSupport_zero] at hx
      exact hx.elim
  obtain ⟨I, hI⟩ := QuantisationOf.exists_interaction_eq h hp
    ((hJ.isInteractionSequence h hp hδ).isInteraction 0) (hJ.hasSmoothFirstDerivative hδ)
    hJ.isRGFlow
    (fun K hK i m hm w hw => hJ.masterDefect_eq_zero h hp hδ hK (hloop K hK) i hm hw) hs
    fun k w hw => hJ.tendsto_interaction h hp hw
  exact I.exists_toQuantisationOf_eq.imp fun _ e j => (congrFun e _).trans (hI j)

end BVTheory.IsScaleLimit
