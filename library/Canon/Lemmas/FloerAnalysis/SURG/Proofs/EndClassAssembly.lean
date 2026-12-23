/-
The step between neighbouring winding diagrams at some paths of one choice of data.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.MultiDiagramData
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandCounts
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.EndClassComparison
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.EndClassCycles
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.EndClassInstance
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.EndClassMiddle
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.EndClassParameters
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.EndClassPosition
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.EndClassStepRanks
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.EndClassTopCount
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingPeriodic

/-!
# The step between neighbouring winding diagrams

A band along the longitude and generic small parameters give the quadruple of a step.  It compares
the classes of the winding diagram with `a` and `b + 1` turns with those of the middle diagram,
which are those with `a + 1` and `b` turns; so no class drops along the step.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.exists_step_classes`: the step, from the theorem on triangles
  and the linearised equation of a triangle being Fredholm with the index of the class.
-/

noncomputable section

open Set Function Filter Finsupp Module HeegaardFloer Manifold3
open scoped Manifold ContDiff Topology Real ENNReal TensorProduct

open Metric (sphere)

namespace FloerAnalysis.Surgery.WindingFrame

open Isotopy (wave IsBandFamily)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The step.**  One choice of data of the winding diagrams with `a`, `b + 1` and `a + 1`, `b`
turns has, among the paths of any generic properties, two at which no class of the first has more
rank than the matching class of the second. -/
theorem exists_step_classes (I : BP.MoveInputs) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤)
    (hfred : ∀ (N : MultiDiagram 4) (Δ : MultiAnalyticData N) (i j l : Fin 4),
      i ≠ j → j ≠ l → i ≠ l →
        HasTriangleFredholm (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
          Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
            (complexStructurePath _) 1 p ∧
        HasTriangleFredholmIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
          Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
            (complexStructurePath _) 1 p)
    (htri : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (z : Finset M.Surface),
      M.IsAdmissible → (∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
      (∀ φ, M.IsMultiPeriodicDomain φ → ∑ p ∈ z, φ p = 0) →
      Δ.HoldsForGenericPaths fun J =>
        Δ.HoldsForGenericTriangleFamilies J fun K _ => HS.TriangleFacts M z J K)
    (hY : ∀ a b : ℕ, ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : CompactSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (T : Knot.Tube K) (o : Manifold.Orientation (𝓡 3) N), T.IsZeroFramed ∧
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T
        (fun _ => ((a + b + 1 : ℕ) : ℤ)) (fun _ => 1) o ∧
      ((F.tripleW a b).pair 0 1 (by decide)).IsDiagramOf o ∧
      ((F.tripleZ a b).pair 0 1 (by decide)).IsDiagramOf o)
    {Hb : Fin d → ℝ → ℝ} {M : Fin d → ℝ × ℝ → ℝ} (hM : F.IsBandLifts Hb M) {a b : ℕ}
    {Hw Hw' : Fin d → ℝ → ℝ} (hHw : F.IsWindingLifts a (b + 1) M Hw)
    (hHw' : F.IsWindingLifts (a + 1) b M Hw') (C : ℤ) :
    ∃ (A₀ : AnalyticData (F.windingDiagram a (b + 1)))
      (A₀' : AnalyticData (F.windingDiagram (a + 1) b)),
      ∀ P P', A₀.HoldsForGenericPath P → A₀'.HoldsForGenericPath P' →
        ∃ J J', P J ∧ P' J' ∧
        let lab := fun x : (F.windingDiagram a (b + 1)).Generator =>
          surgeryLabel (a + (b + 1) + 1) (F.winding a (b + 1)) Hw x.1
        let lab' := fun x : (F.windingDiagram (a + 1) b).Generator =>
          surgeryLabel (a + 1 + b + 1) (F.winding (a + 1) b) Hw' x.1
        ∀ t : ℤ, finrank (ZMod 2) (differentialHomology (levelComponent lab lab
            {((C - a - t : ℤ) : ZMod (a + (b + 1) + 1))}
            ((F.windingDiagram a (b + 1)).hatDifferential J))) ≤
          finrank (ZMod 2) (differentialHomology (levelComponent lab' lab'
            {((C - (a + 1 : ℕ) - t : ℤ) : ZMod (a + 1 + b + 1))}
            ((F.windingDiagram (a + 1) b).hatDifferential J'))) := by
  have : CompactSpace S := F.isOfType.compactSpace
  obtain ⟨κ, L, hL⟩ := F.exists_isLongitudeBand
  obtain ⟨e, φ, ψ, he, hφ, hψ, hψ', hoff, hzeros⟩ := hL.exists_stepParameters a b
  obtain ⟨P', hP'⟩ := exists_windingBandLifts hL hHw'
  obtain ⟨c₁, hc₁, hband⟩ := hL.exists_isBandFamily_dippedBand_wPoint
  obtain ⟨c₂, hc₂, η₁, hη₁, hcyc⟩ := hL.exists_isJoinedToWaves he
  set c := min c₁ c₂
  have hc : c ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hc₁.1 hc₂.1, (min_le_left _ _).trans hc₁.2⟩
  have hc' : |c| ≤ 1 := by rw [abs_of_pos hc.1]; exact hc.2
  have hbw := hband (a + 1) b e ψ hc.1 (min_le_left _ _)
  have hb0 : IsBandFamily ∅ (F.dippedBand L (a + 1) b e ψ c) :=
    ⟨hbw.isBand, hbw.eq_of_apply_eq, fun i p _ => notMem_empty _⟩
  -- no periodic domain of the surgery
  have hnone : ∀ χ : S → ℤ, IsPeriodicDomain univ (circleSet F.lower)
      (circleSet (F.winding a (b + 1))) {F.wPoint} χ →
        ∀ x ∉ circleSet F.lower ∪ circleSet (F.winding a (b + 1)), χ x = 0 := fun χ hχ => by
    obtain ⟨Y, _, _, _, _, _, T, o, hz, hN, hD, -⟩ := hY a (b + 1)
    have : LocallyPathConnectedSpace Y :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
    exact hD.eq_zero_of_forall_isNull rfl (Diag.isNull_of_isRationalHomologySphere
      (isRationalHomologySphere_and_firstHomologyOrder hz (by positivity) hN).1)
      (show IsPeriodicDomain univ _ _ (range (F.tripleW a (b + 1)).w) χ by
        rw [show range (F.tripleW a (b + 1)).w = {F.wPoint} from range_const (ι := Fin 1)]
        exact hχ)
  have hadm₁ : (F.windingDiagram a (b + 1)).IsAdmissible := by
    obtain ⟨Y, _, _, _, _, _, T, o, hz, hN, hD, -⟩ := hY a (b + 1)
    exact isAdmissible_of_isOrientedDehnSurgery hz (by positivity) hN hD rfl
  have hadm₂ : (F.windingDiagram (a + 1) b).IsAdmissible := by
    obtain ⟨Y, _, _, _, _, _, T, o, hz, hN, hD, -⟩ := hY (a + 1) b
    exact isAdmissible_of_isOrientedDehnSurgery hz (by positivity) hN hD rfl
  obtain ⟨η₂, hη₂, hmid⟩ := hL.exists_pos_middle_classes_eq I htri
    (Isotopy.hasBandModels_of_fredholm hp hp' hfred) hadm₂ hc' hb0 (fun j k => hoff j c k) hHw' hP'
  obtain ⟨η₃, hη₃, hη₃'⟩ := hL.exists_pos_isStepQuadruple a b he hc hb0 hφ hψ hψ'
    (fun j k => hoff j c k) hzeros
  obtain ⟨A₂, hA₂, htrans⟩ := hL.exists_pos_stepTranslate a b hzeros hnone
  -- the heights
  obtain ⟨hτ₀, hτ₁⟩ := windingTurns_wPoint_mem
  set τ := windingTurns (1 / 2) (1 / 4) 0 0 (-(1 / 4))
  set ρ := min τ (1 - τ)
  have hρ : ρ < 1 := (min_le_left _ _).trans_lt hτ₁
  have hρ0 : 0 < ρ := lt_min hτ₀ (by linarith)
  have hst : 0 < 1 - stepTurns (-(11 / 32)) := by
    rw [stepTurns_eq.1 (by norm_num)]
    have h := Real.strictMonoOn_smoothStep (lo := (-(1 / 2) : ℝ)) (hi := -(1 / 4))
      (a := -(11 / 32)) (b := -(1 / 4)) (by norm_num) (by norm_num) (by norm_num)
    rw [Real.smoothStep_of_ge (by norm_num : (-(1 / 2) : ℝ) < -(1 / 4)) le_rfl] at h
    linarith
  obtain ⟨η, hη0, hη⟩ : ∃ η, 0 < η ∧ ∀ r ∈ [η₁, η₂, η₃, ρ, 1 - stepTurns (-(11 / 32))], η < r := by
    refine ⟨min (min (min (min η₁ η₂) η₃) ρ) (1 - stepTurns (-(11 / 32))) / 2,
      by positivity [hη₁.1, hη₂.1], fun r hr => ?_⟩
    have hpos : 0 < min (min (min (min η₁ η₂) η₃) ρ) (1 - stepTurns (-(11 / 32))) := by
      positivity [hη₁.1, hη₂.1]
    fin_cases hr <;> first
      | exact (half_lt_self hpos).trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans
          ((min_le_left _ _).trans (min_le_left _ _))))
      | exact (half_lt_self hpos).trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans
          ((min_le_left _ _).trans (min_le_right _ _))))
      | exact (half_lt_self hpos).trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans
          (min_le_right _ _)))
      | exact (half_lt_self hpos).trans_le ((min_le_left _ _).trans (min_le_right _ _))
      | exact (half_lt_self hpos).trans_le (min_le_right _ _)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hη
  obtain ⟨hηη₁, hηη₂, hηη₃, hηρ, hηs⟩ := hη
  obtain ⟨ξ, hξ, hwaves⟩ := hcyc c ⟨hc.1, min_le_right _ _⟩ η ⟨hη0, hηη₁⟩
  obtain ⟨A₁, hA₁, hA₁'⟩ := hη₃' η ⟨hη0, hηη₃⟩
  set A := min (min (min A₁ A₂) ξ) (min ρ (1 / 3)) / 3 with hAdef
  have hApos : 0 < min (min (min A₁ A₂) ξ) (min ρ (1 / 3)) := by positivity
  have hle := min_le_left (min (min A₁ A₂) ξ) (min ρ (1 / 3))
  have hle' := (min_le_left (min A₁ A₂) ξ).trans' hle
  have hA : A ∈ Ioo 0 A₁ := ⟨by positivity, by linarith [min_le_left A₁ A₂, hAdef]⟩
  have hA' : A ∈ Ioo 0 A₂ := ⟨hA.1, by linarith [min_le_right A₁ A₂, hAdef]⟩
  have hAρ : A < ρ := by
    linarith [min_le_right (min (min A₁ A₂) ξ) (min ρ (1 / 3)), min_le_left ρ (1 / 3), hAdef]
  set v : ℝ × ℝ := (A * Real.cos φ, -(A * Real.sin φ))
  have hv : |v.1| + |v.2| ≤ 2 * A := by
    simp only [v, abs_neg, abs_mul, abs_of_pos hA.1]
    nlinarith [Real.abs_cos_le_one φ, Real.abs_sin_le_one φ, hA.1]
  have hvξ : |v.1| + |v.2| < ξ := hv.trans_lt (by
    linarith [min_le_right (min A₁ A₂) ξ, hAdef])
  have hv1 : |v.1| + |v.2| < 1 := hv.trans_lt (by
    linarith [min_le_right (min (min A₁ A₂) ξ) (min ρ (1 / 3)), min_le_right ρ (1 / 3), hAdef])
  have h := hA₁' A hA
  have hadm := hL.isAdmissible_middleQuadruple he hc ⟨hη0, hηρ⟩ ⟨hA.1, hAρ⟩ hρ (min_le_left _ _)
    (min_le_right _ _) hφ hψ hψ' hηs.le h hnone
  set Q := F.stepQuadruple h
  have hη1 : |η| < 1 := by rw [abs_of_pos hη0]; linarith
  obtain ⟨hms, hmp, hmb⟩ := F.middleHeight_spec (e := e) (ψ := ψ) hc' hη1
  -- the top
  obtain ⟨u, u', φ₁, φ₂, g, W, θ, θ', θ'', hθ, -, hθ'', hcoef⟩ :=
    hL.exists_stepTriangle_coefficient (r := p) (M := Q) hadm a b he hc ⟨hη0, hηρ⟩ ⟨hA.1, hAρ⟩ hρ
      (min_le_left _ _) (min_le_right _ _) hφ hψ hψ' hηs.le (i := 1) (j := 2) (l := 3) (by decide)
      (by decide) (by decide) rfl rfl rfl fun _ => rfl
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData Q
  obtain ⟨hF, hI⟩ := hfred Q Δ 1 2 3 (by decide) (by decide) (by decide)
  obtain ⟨O₁, hO₁, htop⟩ := hcoef Δ hp hp' hF hI
  obtain ⟨E, hacyc, hdiag, hclass, hone⟩ := htrans A hA' h θ'' hθ''
  obtain ⟨O₂, hO₂, hone⟩ := hone Δ hadm fun τ K E Φ Ψ χ x y z P hR hd hown hx hy hz hwP hP hPo
      hPK hadm' h₁ h₂ h₃ => by
    obtain ⟨hF, hI⟩ := hfred Q Δ 0 1 3 (by decide) (by decide) (by decide)
    exact Δ.eventually_odd_translateTriangle hp hp' hF hI τ K E Φ Ψ χ x y z P hR hd hown hx hy hz
      hwP hP hPo hPK hadm' h₁ h₂ h₃
  obtain ⟨A₀'⟩ := I.nonempty_data (F.windingDiagram (a + 1) b)
  refine ⟨Δ.pairData 0 1 (by decide), A₀', fun R R' hR hR' => ?_⟩
  refine exists_step_ranks (Dm := Q.pair 0 2 (by decide)) (hadm.pair (by decide))
    (Δ.pairData 0 2 (by decide))
    (fun x y χ _ => hP'.surgeryLabel_eq_of_graphDisc hL rfl hms hmp (fun j s => (hmb j s).2) χ)
    (Δ.pairData 0 1 (by decide)) A₀'
    (fun R₁ R₂ h₁ h₂ => ?_) (fun R₁ R₂ h₁ h₂ => ?_) C hR hR'
  · refine hL.exists_classes_le_middle I hM hHw hHw' hP' hms hmp (fun j s => (hmb j s).2) hv1
      hφ.le ?_ h hadm (hwaves a b ψ v hvξ) Δ
      (htri Q Δ ∅ hadm (fun p hp => absurd hp (Finset.notMem_empty p)) fun _ _ => Finset.sum_empty)
      W (θ' := θ') hθ hθ'' hclass hacyc hdiag (inter_mem hO₁ hO₂) ?_ ?_ h₁ h₂
    · simp only [wave, v]; ring
    · exact fun J₁ j₁ J₂ j₂ J₃ j₃ p₁ p₂ p₃ => htop J₁ j₁.1 J₂ j₂.1 J₃ j₃.1 p₁ p₂ p₃
    · exact fun J₁ j₁ J₂ j₂ J₃ j₃ => hone J₁ j₁.2 J₂ j₂.2 J₃ j₃.2
  · exact hmid η ⟨hη0, hηη₂⟩
      ⟨h.middle.isSmoothEmbedding, h.middle.disjoint, fun i => Q.w_notMem i 2, Q.component 2⟩
      h.crosses_middle A₀' (Δ.pairData 0 2 (by decide)) R₁ R₂ h₁ h₂

end FloerAnalysis.Surgery.WindingFrame

end
