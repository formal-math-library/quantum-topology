/-
The ratio of two systems of orientations of a diagram with analytic data.
-/
import Canon.Lemmas.FloerAnalysis.CONT.JoiningFamily
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.Diagram
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.Families
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TorusFraming
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.FlatCharts
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Multiplicative
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Representatives
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.StaticRep
import Canon.Lemmas.FloerAnalysis.TR.PathFamily

/-!
# Two systems of a diagram over a class

For a diagram of positive genus the nearly symmetric paths are joined, every operator has framings
and every deformation transports them, and every class has a representative.  So two systems of
orientations differ over every class by one sign, and these signs multiply under juxtaposition.

## Main results

* `FloerAnalysis.Orientation.exists_framed_operator`: every class has a framed operator.
* `FloerAnalysis.Orientation.exists_hasSignRatio_of_analyticDiagram`: the ratio over a class.
* `FloerAnalysis.Orientation.hasSignRatio_juxtapose_of_analyticDiagram`: ratios multiply.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Orientation

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)

/-- The nearly symmetric paths of a diagram. -/
abbrev diagramPaths :
    Set (EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct) :=
  {J | IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J}

/-- Every nearly symmetric path is almost complex. -/
theorem isAlmostComplexPath_of_mem_diagramPaths :
    ∀ J ∈ diagramPaths D,
      IsAlmostComplexPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J :=
  fun _ hJ => hJ.1

/-- Along every deformation there are framings and a transported sign. -/
theorem hasTransports_of_analyticDiagram :
    HasTransports (diagramPaths D) (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) := by
  intro x y φ J r hJ hJc hr
  obtain ⟨F, hF⟩ := exists_framedTori_of_analyticDiagram D
  obtain ⟨hJ0, hr0⟩ := hJ 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨hJ1, hr1⟩ := hJ 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨b, hb⟩ := (D.isTamedPath hJ0).exists_framing hF hr0
  obtain ⟨b', hb'⟩ := (D.isTamedPath hJ1).exists_framing hF hr1
  obtain ⟨σ, hσ⟩ := exists_transportSign_of_tamed hF
    (fun τ hτ => ⟨D.isTamedPath (hJ τ hτ).1, (hJ τ hτ).2⟩) hJc hr b b'
  exact ⟨b, b', σ, hb, hb', hσ⟩

variable (hg : 0 < D.genus)
include hg

/-- Any two nearly symmetric paths are joined by a continuous path of them. -/
theorem exists_joiningPath {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct}
    (h₀ : J₀ ∈ diagramPaths D) (h₁ : J₁ ∈ diagramPaths D) :
    ∃ K : ℝ → EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct,
      (∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ diagramPaths D) ∧ ContinuousOn K (Icc 0 1) ∧ K 0 = J₀ ∧
        K 1 = J₁ := by
  have hd : 0 < D.genus + 1 - 1 := by omega
  obtain ⟨F, hF, hF0, hF1, hFs⟩ :=
    (AnalyticBridge.data D hd).toNearlySymmetricData.exists_joiningFamily h₀ h₁
  refine ⟨fun τ => F (2 * τ - 1), fun τ _ => hF _,
    (continuousOn_smoothFamily isOpen_univ hFs).comp (by fun_prop) (mapsTo_univ _ _),
    hF0 _ (by norm_num), hF1 _ (by norm_num)⟩

/-- **Every class has a framed operator.** -/
theorem exists_framed_operator {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : D.SymProduct) y) :
    ∃ (J : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)
      (r : StripRep (D.genus + 1 - 1) D.SymProduct) (b : StripBorder (D.genus + 1 - 1)),
      J ∈ diagramPaths D ∧ r.IsOver φ ∧ b.IsFraming (r.operator J)
        (stripSections (D.genus + 1 - 1)) (stripTargets (D.genus + 1 - 1))
        (stripForms (D.genus + 1 - 1)) := by
  have hd : 0 < D.genus + 1 - 1 := by omega
  obtain ⟨F, hF⟩ := exists_framedTori_of_analyticDiagram D
  obtain ⟨k, R, r, -, hr, -⟩ :=
    exists_isOver_static (hasFlatCharts_of_analyticDiagram D) hF x.2 y.2 φ 0
  obtain ⟨J, hJ⟩ : ∃ J, J ∈ diagramPaths D :=
    ⟨_, (AnalyticBridge.data D hd).isPath_complexStructurePath⟩
  obtain ⟨b, hb⟩ := (D.isTamedPath hJ).exists_framing hF hr
  exact ⟨J, r, b, hJ, hr, hb⟩

/-- **The ratio over a class** of two systems of orientations of a diagram. -/
theorem exists_hasSignRatio_of_analyticDiagram (or or₂ : D.Orientations) {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : D.SymProduct) y) :
    ∃ ε : ℤˣ, HasSignRatio or or₂ φ ε :=
  exists_hasSignRatio (hasFlatCharts_of_analyticDiagram D) (hasTransports_of_analyticDiagram D)
    (isAlmostComplexPath_of_mem_diagramPaths D) (fun _ h₀ _ h₁ => exists_joiningPath D hg h₀ h₁)
    or or₂ φ

/-- **The ratios of a diagram multiply** under juxtaposition. -/
theorem hasSignRatio_juxtapose_of_analyticDiagram (or or₂ : D.Orientations) {x y z : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y}
    {φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (y : D.SymProduct) z}
    {ε ε' : ℤˣ} (h : HasSignRatio or or₂ φ ε) (h' : HasSignRatio or or₂ φ' ε') :
    HasSignRatio (x := x) (y := z) or or₂ (juxtapose φ φ') (ε * ε') := by
  have hd : 0 < D.genus + 1 - 1 := by omega
  obtain ⟨F, hF⟩ := exists_framedTori_of_analyticDiagram D
  exact hasSignRatio_juxtapose (hasFlatCharts_of_analyticDiagram D) hF
    (AnalyticBridge.data D hd).isPath_complexStructurePath (fun _ _ _ _ => rfl)
    (exists_hasSignRatio_of_analyticDiagram D hg or or₂ _) h h'

end FloerAnalysis.Orientation
